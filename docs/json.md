# ISN over JSON

`isn json` reads one request on standard input and writes one response on standard output. The workbench's bridge carries this shape between Flutter and the core ([umayl/isn-workbench](https://github.com/umayl/isn-workbench)); the editor extension and the site at isn-lang.org, both in progress, are to use it too. Rust hosts, such as the VISN renderer, get the same values without JSON through [`isn::api`](../src/api.rs) ([IX](#ix-from-rust)).

Every request below is real, and the response under it is what the reference reader returns. [tests/json.rs](../tests/json.rs) sends each request again and fails if a single field differs, and the Rust example in [IX](#ix-from-rust) runs as a doctest, so this file cannot drift from the implementation.

## Contents

* [I. A first request](#i-a-first-request)
* [II. Requests](#ii-requests)
* [III. Responses](#iii-responses)
* [IV. Spans](#iv-spans)
* [V. Readings](#v-readings)
* [VI. Values](#vi-values)
* [VII. Diagnostics](#vii-diagnostics)
* [VIII. Exit codes and versions](#viii-exit-codes-and-versions)
* [IX. From Rust](#ix-from-rust)

## I. A first request

```sh
isn json < request.json
```

A stream, a value to read and a coordinate to read it at:

```json
{"source": "speed() {\n    [0ₜ ⇒ 10ₜ] : 2,\n    [10ₜ ⇒] : 0,\n}\n", "query": "speed", "at": "3"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {"type": "number", "key": "2", "display": "2", "exact": true, "float": 2.0},
    "from": {"in": "source", "start": 14, "end": 34, "line": 2, "col": 5, "end_line": 2, "end_col": 19}
  },
  "display": "2"
}
```

The reading is `2`, supplied by the entry on line 2. Nothing else is needed to draw it, check it or link it back to its source.

## II. Requests

| Field | Type | Meaning |
| --- | --- | --- |
| `source` | string | The program. Required, even if empty. |
| `query` | string | A value to read, such as `ball(0_t)` or `speed + 1`. Needs `at`. |
| `at` | string | The coordinate to read at. It is itself a value, such as `3`, `3/2` or `period * 2`, and must read as a number. Needs `query`. |
| `budget` | integer | The most steps the coordinate and the read may each take. A read that needs more is `unfinished`. Without it, reads are unlimited. |
| `outline` | boolean | Also return the streams, their inputs and their entries. Defaults to `false`. |
| `semantic_tokens` | boolean | Also return semantic tokens for the source. Defaults to `false`. |
| `hover` | object | Opt in to a coordinate-dependent editor reading and winning declaration, described below. |
| `definition` | object | Opt in to static lexical name-definition navigation, described below. |
| `execution` | boolean | Also record stream calls in one unconditional execution of `query` at `at`. Defaults to `false`. |

`hover` has required `line` and `character` fields (zero-based UTF-16 source position, as in LSP)
and `at` (a coordinate expression). Its optional `query` supplies the **enclosing** stream
instance, for example `light(0_t, 3)`, not the name of a stream called inside it. The query must
be that stream's name or a call of it. Without a query, a parameterless enclosing stream is read
at the selected coordinate; a stream with inputs needs an explicit query.

On a declaration name, hover reads the stream. On a name use, call, input or keyed child, the
reader observes that occurrence while evaluating the enclosing instance, preserving its actual
inputs, scope, coordinate and provenance. An occurrence that is not evaluated, has conflicting
observations, or cannot be represented as a reading returns no hover. In particular a stream
passed as an input is not itself a value to hover, although a call through it can be read.
An invalid source, invalid position, or mismatched query also returns no hover. Invalid coordinate
or query text adds diagnostics with the usual `at` or `query` provenance. The request's `budget`
applies independently to evaluating `at` and to the one enclosing read; if that read exhausts the
budget, its hover is `unfinished`.

`definition` takes only `line` and `character` in the same position format. It resolves a
declaration or use to its lexical source name, respecting input shadowing. Free names and reserved
names have no lexical definition. A keyed child identifies its own declaration; its key is not a
lexical binding. This is separate from the coordinate-dependent winner below.

`execution` runs a separate read with the same coordinate and budget, so requesting it costs an
additional read and does not change `reading`. A complete record lists actual stream calls in
execution order. Each call names its caller by the zero-based `parent` index, or `null` at the
root, and includes its call span, stream, evaluated arguments, coordinate and resulting reading.
`coverage` marks calls made while evaluating a scope bound; `cached` marks a result reused from
the reader's memo, for which children were not executed again. Arguments name their parameter and
include its declaration span, whether it is an anchor, the argument's source span, and either
its reading or the stream passed to it. A coordinate has `kind: "value"` and a value, or
`kind: "no_value"` and its non-value reading. `scope` gives the evaluated bounds and source
span of a single winning plain entry, before intersection with enclosing scopes. It is
`null` when no such scope was recorded, including for cached calls and merged blocks. These are
execution events, **not** a proof
that every call contributes to the final value. In particular, scope checks and argument
evaluation can perform reads that are not value dependencies.
When the reader establishes that a winning plain entry directly returned a child call's result,
`direct_result` gives that child's index. It is `null` when that relationship is not established,
including arithmetic, merged blocks and cached calls; it does not claim that no dependency exists.

The execution result has `kind: "complete"` and `calls`, or `kind: "conditional"` when evaluation
splits on a free input, `kind: "depends"` with `names` when it cannot split, or
`kind: "unfinished"` with `steps` when its budget runs out. The latter three do not return a
partial call list. An unavailable or invalid query or coordinate gives `execution: null`.

Editor positions and source spans recognize LF, CRLF and standalone CR as line breaks. This does
not change the parser's layout rules: a standalone CR is still whitespace, not a binding
separator, and does not terminate a line comment.

Text is UTF-8, in either spelling: `0_t => 10_t` and `0ₜ ⇒ 10ₜ` are the same program. The command line ignores a leading byte-order mark. A field the reader does not know is refused rather than skipped, so a misspelt `budjet` cannot silently mean *unlimited* ([VIII](#viii-exit-codes-and-versions)).

A source with an error still answers its query, because the program is built from whatever parsed. One mistake does not blank out every reading:

```json
{"source": "x() {\n    [⇒] : 1,\n}\nx() {\n    [⇒] : 2,\n}\n", "query": "x", "at": "0"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [
    {
      "severity": "error",
      "code": "defined-twice",
      "message": "`x` is defined twice",
      "labels": [
        {
          "span": {"in": "source", "start": 23, "end": 24, "line": 4, "col": 1, "end_line": 4, "end_col": 2},
          "text": "defined again here",
          "primary": true
        },
        {
          "span": {"in": "source", "start": 0, "end": 1, "line": 1, "col": 1, "end_line": 1, "end_col": 2},
          "text": "first defined here",
          "primary": false
        }
      ],
      "notes": []
    }
  ],
  "reading": {
    "kind": "value",
    "value": {"type": "number", "key": "1", "display": "1", "exact": true, "float": 1.0},
    "from": {"in": "source", "start": 10, "end": 19, "line": 2, "col": 5, "end_line": 2, "end_col": 12}
  },
  "display": "1"
}
```

## III. Responses

| Field | Type | Meaning |
| --- | --- | --- |
| `isn_json` | integer | The version of this shape ([VIII](#viii-exit-codes-and-versions)). |
| `diagnostics` | array | The source's diagnostics, then the query's, then the coordinate's ([VII](#vii-diagnostics)). |
| `outline` | object | Present only when the request asks for it. |
| `semantic_tokens` | array | Present only when requested; source-ordered semantic tokens, described below. |
| `reading` | object or `null` | The outcome of the read ([V](#v-readings)). `null` when nothing was asked, or when the query or coordinate could not be read. |
| `display` | string or `null` | The reading written as the README writes readings. It is for people: compare `key`s and compute with `float`s instead of parsing it. |
| `hover` | object or `null` | Omitted unless requested. Contains `range`, `reading`, `display`, and `definition`. |
| `definition` | span or `null` | Omitted unless requested. The static lexical definition. |
| `execution` | object or `null` | Omitted unless requested. An execution record or its explicit unavailable state, described above. |

The hover `range` and `definition` are ordinary source spans. The latter is the winning entry,
not the lexical definition of the name, and is `null` when no unique source entry is established:
for example for a free name, gap, unknown coverage, error, unfinished read, conditional cases
with different winners, or merged block. Cases sharing one winner can navigate to it.
`undefined` is a declaration and can have a winner. Hover preserves separate
conditional cases when equal values came from different entries; the ordinary reading remains
unchanged. A client must choose and communicate the coordinate: this is not static go-to-definition.

The outline lists the streams after shorthands are rewritten: the span of each stream and of its name, its inputs, every entry with its scope, and every block key. `block_keys` contains each key occurrence in source order, with the key text, its source span, and the span of its containing entry. It includes keyed entries and call-shorthand entries, including keys nested in values and keys belonging to entries that never win. These are static source entries; they are not filtered by a reading. An editor needs nothing else for folding, symbols and a timeline. A request with only `source` and `outline` reads nothing:

```json
{
  "source": "light(aₜ, level) {\n    [aₜ ⇒ aₜ + 5ₜ] : level,\n    [aₜ + 5ₜ ⇒] : 0,\n}\n",
  "outline": true
}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "outline": {
    "streams": [
      {
        "name": "light",
        "span": {"in": "source", "start": 0, "end": 85, "line": 1, "col": 1, "end_line": 4, "end_col": 2},
        "name_span": {"in": "source", "start": 0, "end": 5, "line": 1, "col": 1, "end_line": 1, "end_col": 6},
        "params": [
          {
            "name": "a",
            "anchor": true,
            "span": {"in": "source", "start": 6, "end": 10, "line": 1, "col": 7, "end_line": 1, "end_col": 9}
          },
          {
            "name": "level",
            "anchor": false,
            "span": {"in": "source", "start": 12, "end": 17, "line": 1, "col": 11, "end_line": 1, "end_col": 16}
          }
        ],
        "entries": [
          {
            "span": {"in": "source", "start": 25, "end": 55, "line": 2, "col": 5, "end_line": 2, "end_col": 27},
            "scope": {"in": "source", "start": 25, "end": 47, "line": 2, "col": 5, "end_line": 2, "end_col": 19}
          },
          {
            "span": {"in": "source", "start": 61, "end": 82, "line": 3, "col": 5, "end_line": 3, "end_col": 20},
            "scope": {"in": "source", "start": 61, "end": 78, "line": 3, "col": 5, "end_line": 3, "end_col": 16}
          }
        ],
        "block_keys": []
      }
    ]
  },
  "reading": null,
  "display": null
}
```

An input written with `_t` is an anchor (`"anchor": true`); any other input takes a value.

For example, `hidden` is still listed even though its enclosing entry is covered by the later
plain entry:

```json
{"source":"s() { [0_t]: { hidden: 1 }, [0_t]: 2 }\n","outline":true}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "outline": {
    "streams": [
      {
        "name": "s",
        "span": {"in":"source","start":0,"end":38,"line":1,"col":1,"end_line":1,"end_col":39},
        "name_span": {"in":"source","start":0,"end":1,"line":1,"col":1,"end_line":1,"end_col":2},
        "params": [],
        "entries": [
          {
            "span": {"in":"source","start":6,"end":26,"line":1,"col":7,"end_line":1,"end_col":27},
            "scope": {"in":"source","start":6,"end":11,"line":1,"col":7,"end_line":1,"end_col":12}
          },
          {
            "span": {"in":"source","start":28,"end":36,"line":1,"col":29,"end_line":1,"end_col":37},
            "scope": {"in":"source","start":28,"end":33,"line":1,"col":29,"end_line":1,"end_col":34}
          }
        ],
        "block_keys": [
          {
            "key": "hidden",
            "span": {"in":"source","start":15,"end":21,"line":1,"col":16,"end_line":1,"end_col":22},
            "entry_span": {"in":"source","start":15,"end":24,"line":1,"col":16,"end_line":1,"end_col":25}
          }
        ]
      }
    ]
  },
  "reading": null,
  "display": null
}
```

### Semantic tokens

```json
{"source":"f(a_t) { [=>]: a + x }\n","semantic_tokens":true}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "semantic_tokens": [
    {"kind":"stream","modifiers":["declaration"],"span":{"start":{"line":0,"character":0},"end":{"line":0,"character":1}}},
    {"kind":"anchor","modifiers":["declaration"],"span":{"start":{"line":0,"character":2},"end":{"line":0,"character":3}}},
    {"kind":"anchor","modifiers":[],"span":{"start":{"line":0,"character":15},"end":{"line":0,"character":16}}},
    {"kind":"freeName","modifiers":[],"span":{"start":{"line":0,"character":19},"end":{"line":0,"character":20}}}
  ],
  "reading": null,
  "display": null
}
```

Each span has zero-based `line` and UTF-16 `character` positions and an exclusive end; unlike
the other spans in this API, it has no byte offsets. Tokens are non-overlapping and ordered by
source position. The stable kind legend is, in order: `stream`, `anchor`, `valueInput`, `freeName`,
`blockKey`, `undefined`, `native`, `builtin`, `number`, `operator`, `keyword`. The modifier legend is `declaration`,
`shadowedNative`, `neverWins`, `blockKey`, in that order. No name is currently `builtin`; the kind stays in the legend so token indices stay stable.
An unbound native is `native` at a one-argument call; a bare or differently called unbound name
is a `freeName`. A use resolving to an input or stream named like a native retains that kind and
has `shadowedNative`. An explicit key has kind `blockKey`; a call-shorthand entry retains its
resolved kind and has the `blockKey` modifier.

Tokens come from the recovered parse and the reader's name resolution. Duplicate definition bodies
are omitted because the reader does not lower them; a non-name call target has no resolved
callee token because the reader rejects it. `neverWins` is attached only to entries proven
unreachable by `check::never_winning_entries`; each proof's `covered_by()` returns its later
covering entries. The checker uses a shared interval tree and materializes witnesses only on
request. It currently proves whole entries covered by later plain entries, using inclusive,
constant exact-number or infinity endpoints evaluated by the reader, or two catchers. It excludes
streams that might call another stream or an input (including self-reads, which can see earlier
entries). It does not prove per-key coverage, symbolic or approximate bounds, or
cases involving possible calls; overlap alone is not proof. It skips source with parse errors.
For a proven entry, semantic names
and lexer tokens get the modifier; whitespace and comments do not.
Positions recognize CR, LF and CRLF as line endings; the parser currently treats a standalone CR
as whitespace rather than a line break.

For example, the second point covers the first, so the first entry's tokens are marked `neverWins`:

```json
{"source":"s(){[0_t]:aa,[0_t]:bb}","semantic_tokens":true}
```

```json
{
  "isn_json":0,
  "diagnostics":[],
  "semantic_tokens":[
    {"kind":"stream","modifiers":["declaration"],"span":{"start":{"line":0,"character":0},"end":{"line":0,"character":1}}},
    {"kind":"operator","modifiers":["neverWins"],"span":{"start":{"line":0,"character":4},"end":{"line":0,"character":5}}},
    {"kind":"number","modifiers":["neverWins"],"span":{"start":{"line":0,"character":5},"end":{"line":0,"character":6}}},
    {"kind":"operator","modifiers":["neverWins"],"span":{"start":{"line":0,"character":6},"end":{"line":0,"character":8}}},
    {"kind":"operator","modifiers":["neverWins"],"span":{"start":{"line":0,"character":8},"end":{"line":0,"character":9}}},
    {"kind":"operator","modifiers":["neverWins"],"span":{"start":{"line":0,"character":9},"end":{"line":0,"character":10}}},
    {"kind":"freeName","modifiers":["neverWins"],"span":{"start":{"line":0,"character":10},"end":{"line":0,"character":12}}},
    {"kind":"freeName","modifiers":[],"span":{"start":{"line":0,"character":19},"end":{"line":0,"character":21}}}
  ],
  "reading":null,
  "display":null
}
```

## IV. Spans

Every place in the text is a span:

| Field | Meaning |
| --- | --- |
| `in` | The text it points into: `source`, `query` or `at`. |
| `start`, `end` | Byte offsets into that text, end exclusive. |
| `line`, `col`, `end_line`, `end_col` | 1-based. Columns count UTF-16 code units, as editors, the Language Server Protocol and JavaScript strings do. |

Bytes and columns part ways as soon as the source uses the Unicode spelling. In the `undefined` example of [V](#v-readings), `undefined` begins 22 bytes into line 3 (byte 56 of the source) but at column 17: `ₜ` and `⇒` take three bytes each, and one UTF-16 unit each.

A query is a text of its own, so a mistake in it points into the query, not past the end of the source:

```json
{
  "source": "ball(xₜ) {\n    [xₜ ⇒ xₜ + 2ₜ] : {\n        velocity: falling,\n    },\n    [xₜ + 2ₜ ⇒] : {\n        velocity: speed,\n        mass: empty,\n    },\n    [xₜ + 2ₜ] : {\n        velocity: stopped,\n    },\n}\n",
  "query": "ball(0_t",
  "at": "1"
}
```

```json
{
  "isn_json": 0,
  "diagnostics": [
    {
      "severity": "error",
      "code": "syntax",
      "message": "expected `)`, found the end of the file",
      "labels": [
        {
          "span": {"in": "query", "start": 8, "end": 8, "line": 1, "col": 9, "end_line": 1, "end_col": 9},
          "text": "expected `)` to close the call",
          "primary": true
        }
      ],
      "notes": []
    }
  ],
  "reading": null,
  "display": null
}
```

## V. Readings

A reading has a `kind`: one of the six outcomes of README VII.D, or one of two readings that depend on free names.

| `kind` | Fields | Meaning |
| --- | --- | --- |
| `value` | `value`, `from` | A value ([VI](#vi-values)). `from` is the entry that supplied it, or `null` when no entry did, as when the query is `0.1 + 0.2`. |
| `gap` | `stream`, `at` | No scope of `stream` covers the coordinate `at`. |
| `undefined` | `from` | An `undefined` declaration won; `from` is that `undefined`. |
| `unknown` | `endpoint` | A scope end is `undefined`, and the coordinate lies where that scope might reach. |
| `error` | `message`, `span`, `label`, `notes` | The value has no meaning here. `span` may be `null`; `notes` are `note: …` lines. |
| `unfinished` | `steps` | The budget ran out after `steps` steps. |
| `depends` | `names` | The reading depends on these free names in a way the reader does not split. |
| `cases` | `cases` | A reading for each range of a free name. |

**Value.** The ball of README I, at 2. Each key has its own reading and its own `from`: `velocity` comes from line 10 and `mass` from line 7, the *Supplied by* column of the README's table.

```json
{
  "source": "ball(xₜ) {\n    [xₜ ⇒ xₜ + 2ₜ] : {\n        velocity: falling,\n    },\n    [xₜ + 2ₜ ⇒] : {\n        velocity: speed,\n        mass: empty,\n    },\n    [xₜ + 2ₜ] : {\n        velocity: stopped,\n    },\n}\n",
  "query": "ball(0_t)",
  "at": "2"
}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {
      "type": "block",
      "entries": [
        {
          "key": "velocity",
          "reading": {
            "kind": "value",
            "value": {"type": "expression", "key": "stopped", "display": "stopped", "names": ["stopped"]},
            "from": {"in": "source", "start": 187, "end": 204, "line": 10, "col": 9, "end_line": 10, "end_col": 26}
          }
        },
        {
          "key": "mass",
          "reading": {
            "kind": "value",
            "value": {"type": "expression", "key": "empty", "display": "empty", "names": ["empty"]},
            "from": {"in": "source", "start": 137, "end": 148, "line": 7, "col": 9, "end_line": 7, "end_col": 20}
          }
        }
      ]
    },
    "from": {"in": "source", "start": 161, "end": 211, "line": 9, "col": 5, "end_line": 11, "end_col": 6}
  },
  "display": "{ velocity: stopped, mass: empty }"
}
```

**Gap.** Before `speed` begins:

```json
{"source": "speed() {\n    [0ₜ ⇒ 10ₜ] : 2,\n    [10ₜ ⇒] : 0,\n}\n", "query": "speed", "at": "-1"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {"kind": "gap", "stream": "speed", "at": "-1"},
  "display": "no value"
}
```

**Undefined.** The sensor of README II.D, at 3:

```json
{
  "source": "sensor() {\n    [⇒] : 24,\n    [3ₜ ⇒ 4ₜ] : undefined,\n    [5ₜ ⇒] : 30,\n}\n",
  "query": "sensor",
  "at": "3"
}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "undefined",
    "from": {"in": "source", "start": 49, "end": 58, "line": 3, "col": 17, "end_line": 3, "end_col": 26}
  },
  "display": "undefined"
}
```

**Unknown.** The ramp of README II.D. Its second scope starts at an `undefined` end, which could lie anywhere up to 5, so at 3 the reader cannot tell which entry wins. The reading points at that end:

```json
{"source": "ramp() {\n    [⇒] : 0,\n    [undefinedₜ ⇒ 5ₜ] : 1,\n}\n", "query": "ramp", "at": "3"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "unknown",
    "endpoint": {"in": "source", "start": 29, "end": 41, "line": 3, "col": 6, "end_line": 3, "end_col": 16}
  },
  "display": "undefined (unknown coverage)"
}
```

**Error.** Division by zero at 2. The span is the expression that failed:

```json
{"source": "rate(value) {\n    [0_t =>] : 1/(value - 2),\n}\n", "query": "rate(2)", "at": "2"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "error",
    "message": "`1/(value - 2)` has no meaning",
    "span": {"in": "source", "start": 29, "end": 42, "line": 2, "col": 16, "end_line": 2, "end_col": 29},
    "label": "no value",
    "notes": ["note: division by zero"]
  },
  "display": "error: `1/(value - 2)` has no meaning"
}
```

**Unfinished.** A self-call that moves away from its base, while a later entry covers part of its scope. As README III.B says, that later entry might stop the chain, so the reader reports no error and leaves the read to the budget:

```json
{
  "source": "s(aₜ) {\n    [aₜ + 1ₜ ⇒] : s(aₜ - 1ₜ),\n    [aₜ + 2ₜ] : 1,\n}\n",
  "query": "s(0_t)",
  "at": "3",
  "budget": 1000
}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {"kind": "unfinished", "steps": 1001},
  "display": "unfinished after 1001 steps"
}
```

**Cases.** The patient of README IV. Its scope end `rₜ` is free, so on day 100 the reading splits on `r`. Each case has conditions, all of which hold, and a reading of its own. A condition bounds one name: a missing bound is unbounded, `closed` says whether the bound itself is included, and `value` has the fields of a `number` without `type`, since it is always one.

```json
{
  "source": "patient(rₜ) {\n    [⇒] : well,\n    [3ₜ ⇒ rₜ] : sick,\n}\n",
  "query": "patient(r_t)",
  "at": "100"
}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "cases",
    "cases": [
      {
        "when": [
          {
            "name": "r",
            "lo": null,
            "hi": {
              "value": {"key": "100", "display": "100", "exact": true, "float": 100.0},
              "closed": false
            },
            "display": "r < 100"
          }
        ],
        "reading": {
          "kind": "value",
          "value": {"type": "expression", "key": "well", "display": "well", "names": ["well"]},
          "from": {"in": "source", "start": 20, "end": 32, "line": 2, "col": 5, "end_line": 2, "end_col": 15}
        }
      },
      {
        "when": [
          {
            "name": "r",
            "lo": {
              "value": {"key": "100", "display": "100", "exact": true, "float": 100.0},
              "closed": true
            },
            "hi": null,
            "display": "r >= 100"
          }
        ],
        "reading": {
          "kind": "value",
          "value": {"type": "expression", "key": "sick", "display": "sick", "names": ["sick"]},
          "from": {"in": "source", "start": 38, "end": 60, "line": 3, "col": 5, "end_line": 3, "end_col": 21}
        }
      }
    ]
  },
  "display": "well if r < 100; sick if r >= 100"
}
```

**Depends.** When a scope end is not linear in one free name, the reader reports only the names the reading depends on:

```json
{"source": "lamp() {\n    [⇒] : 0,\n    [k·kₜ ⇒] : 1,\n}\n", "query": "lamp", "at": "5"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {"kind": "depends", "names": ["k"]},
  "display": "depends on `k`"
}
```

## VI. Values

A value has a `type`:

| `type` | Fields | Meaning |
| --- | --- | --- |
| `number` | `key`, `display`, `exact`, `float` | A number. |
| `expression` | `key`, `display`, `names` | A value with free names in it. `names` is sorted. |
| `block` | `entries` | Keys in the order they were first written, each with its own reading. |

`key` is canonical: two numbers or two expressions are equal exactly when their keys are. For an exact number it is a fraction in lowest terms, as `3/10` or `-4`, or `inf` or `-inf`; an approximate number starts with `~`. `float` is the nearest double, and `null` for `inf` and `-inf`, which JSON cannot write.

Numbers are exact rationals, so `0.1 + 0.2` is `3/10`, not 0.30000000000000004:

```json
{"source": "", "query": "0.1 + 0.2", "at": "0"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {"type": "number", "key": "3/10", "display": "0.3", "exact": true, "float": 0.3},
    "from": null
  },
  "display": "0.3"
}
```

Among the native functions, `exp`, `sin`, `cos` and `sqrt` are approximate, and they say so. `floor` returns the exact mathematical floor for exact finite rational inputs (`floor(-1/3)` is `-1`); approximate inputs remain approximate, and either infinity is unchanged. The following `sqrt(2)` response shows the approximate marker:

```json
{"source": "", "query": "sqrt(2)", "at": "0"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {
      "type": "number",
      "key": "~1.4142135623730951",
      "display": "≈1.414214e0",
      "exact": false,
      "float": 1.4142135623730951
    },
    "from": null
  },
  "display": "≈1.414214e0"
}
```

Infinity is exact:

```json
{"source": "", "query": "inf", "at": "0"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {"type": "number", "key": "inf", "display": "∞", "exact": true, "float": null},
    "from": null
  },
  "display": "∞"
}
```

An expression keeps its free names:

```json
{"source": "level() {\n    [0ₜ ⇒] : 2·a + 1,\n}\n", "query": "level", "at": "4"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {"type": "expression", "key": "2*a + 1", "display": "2*a + 1", "names": ["a"]},
    "from": {"in": "source", "start": 14, "end": 35, "line": 2, "col": 5, "end_line": 2, "end_col": 21}
  },
  "display": "2*a + 1"
}
```

## VII. Diagnostics

| Field | Meaning |
| --- | --- |
| `severity` | `error`, `warning`, `hint` or `info`. |
| `code` | A stable identifier, for filtering and quick fixes. |
| `message` | One sentence. |
| `labels` | Spans with text. The `primary` label marks the place to underline; the others give context. |
| `notes` | `note: …` and `help: …` lines, in order. |
| `fixes` | Omitted if empty. An array of edits, each with a `span` and `replacement` text. |

Fixes currently replace only invalid source operators `×` and `⋅` with `*`,
or `÷` with `/`. They are not offered for query or coordinate text, comments,
or quote-delimited text. Each span uses the ordinary source byte offsets and
UTF-16 positions above; apply an edit only to the same source revision.

These are the codes the reader reports today:

| Code | Raised by |
| --- | --- |
| `unknown-character` | a character that is not part of the language |
| `syntax` | text that does not parse |
| `juxtaposition` | two values side by side, as in `2v` |
| `ambiguous-division` | a division that can be read two ways, as in `a/2v` |
| `defined-twice` | a name defined twice |
| `tagged-definition` | a definition name with a subscript, as in `xₜ: 1` |
| `arrow-in-value` | `⇒` outside brackets, as in `[0ₜ ⇒ 2ₜ] : 0.6 ⇒ 1` |
| `duplicate-input` | a stream with the same input twice |
| `scoped-entry-in-block` | a scope inside a block value |
| `coordinate` | a coordinate that does not read as a number |
| `read` | a coordinate whose reading is an error |
| `request` | `query` without `at`, or `at` without `query` |

All of them are errors. The checker behind README VII.G is not built yet; when it lands, its warnings, hints and information arrive in this same shape under new codes, such as the warning that `burn` has no value after 5.

A diagnostic in the source:

```json
{"source": "x() {\n    [0ₜ ⇒] : 2v,\n}\n"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [
    {
      "severity": "error",
      "code": "juxtaposition",
      "message": "`2v` is not a product in the language",
      "labels": [
        {
          "span": {"in": "source", "start": 23, "end": 25, "line": 2, "col": 14, "end_line": 2, "end_col": 16},
          "text": "a number followed by a name",
          "primary": true
        }
      ],
      "notes": ["note: juxtaposition belongs to the notation, not the language", "help: write `2*v`"]
    }
  ],
  "reading": null,
  "display": null
}
```

A coordinate is read like any value, with every binding of the source in scope:

```json
{"source": "period: 4\nsample() { [6_t] : 6, }\n", "query": "sample()", "at": "period * 3/2"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {"type": "number", "key": "6", "display": "6", "exact": true, "float": 6.0},
    "from": {"in": "source", "start": 21, "end": 30, "line": 2, "col": 12, "end_line": 2, "end_col": 21}
  },
  "display": "6"
}
```

It must come out as a number:

```json
{"source": "", "query": "t", "at": "b"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [
    {
      "severity": "error",
      "code": "coordinate",
      "message": "a coordinate must be a number, but `b` reads as b",
      "labels": [
        {
          "span": {"in": "at", "start": 0, "end": 1, "line": 1, "col": 1, "end_line": 1, "end_col": 2},
          "text": "not a number",
          "primary": true
        }
      ],
      "notes": []
    }
  ],
  "reading": null,
  "display": null
}
```

`query` and `at` come as a pair:

```json
{"source": "", "query": "t"}
```

```json
{
  "isn_json": 0,
  "diagnostics": [
    {
      "severity": "error",
      "code": "request",
      "message": "a query needs a coordinate: add `at`",
      "labels": [],
      "notes": []
    }
  ],
  "reading": null,
  "display": null
}
```

## VIII. Exit codes and versions

`isn json` exits with 0 whenever it writes a response, even one full of errors: diagnostics are part of the answer. It exits with 2, writing nothing to standard output and one line to standard error, only when the request itself cannot be read:

```text
$ echo '{"source": "", "budjet": 10}' | isn json
invalid request: unknown field `budjet`, expected one of `source`, `query`, `at`, `budget`, `outline` at line 1 column 23
```

`isn check FILE` prints the same diagnostics in the format of README VII.G. It exits with 0 when there are no errors (including warning-only results), 1 when there are errors, and 2 when the file cannot be read.

`isn_json` changes when a field is renamed or removed or changes meaning, and when a new reading `kind` or value `type` appears. New fields and new diagnostic codes can appear without a change, so a host ignores fields it does not know. While it is 0, the shape is still settling.

## IX. From Rust

The same values, without the JSON:

```rust
use isn::api::{Coordinate, Model};

let model = Model::compile("speed() {\n    [0_t => 10_t] : 2,\n    [10_t =>] : 0,\n}\n");
for d in model.diagnostics() {
    eprintln!("{}: {}", d.code, d.message);
}
let speed = model.query("speed").expect("the query parses");
let at = model.coordinate("3/2", None).expect("a number");
let reading = speed.read(&at, Some(10_000));

let frames: Vec<Coordinate> = (0..600).filter_map(|i| Coordinate::ratio(i, 60)).collect();
let readings = speed.read_many(&frames, Some(10_000));
assert_eq!(readings[90], reading); // 90/60 = 3/2
```

A `Model` is compiled once and a `Query` parsed once, then read at as many coordinates as needed. `read_many` returns the readings in the order of the coordinates, each equal to what `read` gives. With the `parallel` feature, which is on by default, the reads run on every core. Builds for targets without threads, such as WebAssembly, turn it off:

```toml
isn = { git = "https://github.com/umayl/isn", default-features = false }
```

`Coordinate::integer`, `Coordinate::ratio` and `Coordinate::approx` build coordinates without parsing text. `Model::compile` takes the source as given, so a host strips any byte-order mark first.
