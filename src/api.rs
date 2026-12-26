//! The boundary for hosts: VISN, the workbench, the editor extension and the command line.
//! Everything here is owned and serializable, in the shape documented in `docs/json.md`. Hosts
//! use only this module, so the reader underneath can change without breaking them.

use crate::ast::{Entry as RawEntry, Expr, ExprKind, Span as RawSpan};
use crate::desugar::{CScope, Program, compile, lower_value};
use crate::diag::Diagnostic as Core;
pub use crate::diag::Severity;
use crate::num::Num;
use crate::parse::parse_value;
use crate::read::{self, Reading as RawReading, Value as RawValue};
use crate::sym::Poly;
pub use crate::semantic::{Position as SemanticPosition, Range as SemanticRange, SemanticToken};
use serde::{Deserialize, Serialize};

pub use crate::editor::{Hover, HoverRequest, Position};

/// The version of the JSON shape. It changes when a field is renamed or removed, or changes meaning.
pub const JSON_VERSION: u32 = 0;

/// The text a span points into.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Origin {
    Source,
    Query,
    At,
}

/// A range of text. Offsets are bytes into the text named by `origin`; lines and columns are
/// 1-based, and columns count UTF-16 code units, as editors do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Span {
    #[serde(rename = "in")]
    pub origin: Origin,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
    pub end_line: usize,
    pub end_col: usize,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Diagnostic {
    pub severity: Severity,
    /// A stable identifier, such as `juxtaposition` or `never-wins`.
    pub code: String,
    pub message: String,
    pub labels: Vec<Label>,
    /// `note: …` and `help: …` lines, in order.
    pub notes: Vec<String>,
    /// Unambiguous edits to the source; omitted when there are none.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fixes: Vec<Fix>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Fix {
    pub span: Span,
    pub replacement: String,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Label {
    pub span: Span,
    pub text: String,
    pub primary: bool,
}

/// The outcome of a read (README VII.D).
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum Reading {
    /// A value, with the entry or child that supplied it.
    Value { value: Value, from: Option<Span> },
    /// No scope covers the coordinate.
    Gap { stream: String, at: String },
    /// An `undefined` declaration won.
    Undefined { from: Span },
    /// A scope end has no value, and the coordinate lies in its possible reach.
    Unknown { endpoint: Span },
    /// `notes` are `note: …` lines, as in a diagnostic.
    Error { message: String, span: Option<Span>, label: String, notes: Vec<String> },
    /// The step budget ran out.
    Unfinished { steps: u64 },
    /// The reading depends on free names in a way the reader does not split.
    Depends { names: Vec<String> },
    /// The reading under each condition on free names.
    Cases { cases: Vec<Case> },
}

#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "lowercase")]
pub enum Value {
    Number(Number),
    /// A value with free names in it, such as `2*a + 1`.
    Expression(Expression),
    /// Keys in the order they were first written.
    Block { entries: Vec<Keyed> },
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Number {
    /// Canonical and exact: `3/2`, `-4`, `~0.1` for an approximate value, `inf`, `-inf`.
    pub key: String,
    /// For people: `1.5`, `≈0.1`, `∞`.
    pub display: String,
    pub exact: bool,
    /// The nearest float. It is infinite for `inf` and `-inf`, which JSON writes as `null`.
    pub float: f64,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Expression {
    pub key: String,
    pub display: String,
    /// The free names, sorted.
    pub names: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Keyed {
    pub key: String,
    pub reading: Reading,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Case {
    /// Every condition holds.
    pub when: Vec<Cond>,
    pub reading: Reading,
}

/// A range of values for one free name. A missing bound is unbounded.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Cond {
    pub name: String,
    pub lo: Option<Bound>,
    pub hi: Option<Bound>,
    pub display: String,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Bound {
    pub value: Number,
    pub closed: bool,
}

/// An unconditional execution's stream reads, or why one execution could not be recorded.
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum Execution {
    Complete { calls: Vec<ExecutionCall> },
    Conditional,
    Depends { names: Vec<String> },
    Unfinished { steps: u64 },
}

/// One actual stream read. Calls in scope checks are marked `coverage`; cached calls have no
/// newly executed children. This records execution, not proven dependencies of the final value.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ExecutionCall {
    pub parent: Option<usize>,
    pub span: Span,
    pub stream: String,
    pub arguments: Vec<ExecutionArgument>,
    pub coordinate: ExecutionCoordinate,
    pub coverage: bool,
    pub cached: bool,
    pub scope: Option<ExecutionScope>,
    /// The child call whose result the winning entry returned directly, if established.
    pub direct_result: Option<usize>,
    pub reading: Reading,
}

/// The evaluated bounds of a single winning plain entry, before intersection with parent scopes.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ExecutionScope {
    pub span: Span,
    pub lo: Value,
    pub hi: Value,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ExecutionArgument {
    pub parameter: String,
    pub parameter_span: Span,
    pub anchor: bool,
    pub span: Span,
    #[serde(flatten)]
    pub value: ExecutionArgumentValue,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum ExecutionArgumentValue {
    Value { reading: Reading },
    Stream { name: String },
}

#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExecutionCoordinate {
    Value { value: Value },
    NoValue { reading: Reading },
}

/// The dependency reads for an unconditional query execution.
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Upflow {
    Complete {
        reading: Reading,
        /// Root node indices for this reading.
        roots: Vec<usize>,
        /// A shared node table; cached reads refer to earlier nodes instead of copying subtrees.
        nodes: Vec<DependencyNode>,
    },
    Conditional,
    Depends { names: Vec<String> },
    Unfinished { steps: u64 },
}

/// One stream read and the reads performed while computing its result.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct DependencyNode {
    pub stream: String,
    pub span: Span,
    pub at: ExecutionCoordinate,
    /// How this read contributes to its parent's result.
    pub kind: DependencyKind,
    /// The scope check that caused this read, when `kind` is `coverage`. Its outcome is only
    /// whether that entry's scope covers the coordinate, not whether it wins per key.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub coverage: Option<CoverageCheck>,
    /// A later keyed child returned its own gap, so this key fell through to an earlier layer.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fallback: Option<FallbackCheck>,
    /// The node whose memoized result this call reused.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cached_from: Option<usize>,
    /// The winning declaration, when the outcome has one.
    pub from: Option<Span>,
    pub reading: Reading,
    /// Indices into the `nodes` table of this upflow result.
    pub dependencies: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DependencyKind {
    /// A stream read used to compute the selected value.
    Value,
    /// A stream read used to evaluate another call's argument.
    Argument,
    /// A stream read used to test an entry's scope.
    Coverage,
    /// A no-value unkeyed child that let an earlier block layer supply the key.
    Fallback,
}

/// The result of checking one entry's scope, independent of later precedence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CoverageOutcome {
    Covers,
    DoesNotCover,
    Indeterminate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct CoverageCheck {
    pub entry: Span,
    pub outcome: CoverageOutcome,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FallbackCheck {
    pub entry: Span,
    pub key: String,
}

/// The streams of a program, after shorthands are rewritten.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Outline {
    pub streams: Vec<StreamOutline>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct StreamOutline {
    pub name: String,
    pub span: Span,
    pub name_span: Span,
    pub params: Vec<ParamOutline>,
    pub entries: Vec<EntryOutline>,
    pub block_keys: Vec<BlockKeyOutline>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ParamOutline {
    pub name: String,
    /// Written with `_t`: the input is an anchor.
    pub anchor: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct EntryOutline {
    pub span: Span,
    pub scope: Span,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct BlockKeyOutline {
    pub key: String,
    pub span: Span,
    pub entry_span: Span,
}

/// A coordinate on the axis.
#[derive(Clone, Debug, PartialEq)]
pub struct Coordinate(Num);

impl Coordinate {
    pub fn integer(n: i64) -> Coordinate {
        Coordinate(Num::int(n))
    }

    /// `numer / denom`, exactly; `None` when `denom` is zero.
    pub fn ratio(numer: i64, denom: i64) -> Option<Coordinate> {
        Num::int(numer).div(&Num::int(denom)).ok().map(Coordinate)
    }

    /// An approximate coordinate; `None` for NaN.
    pub fn approx(x: f64) -> Option<Coordinate> {
        Num::from_f64(x).ok().map(Coordinate)
    }

    pub fn number(&self) -> Number {
        number(&self.0)
    }
}

/// A compiled program. It is built from whatever parsed, so it can be read even with errors.
#[derive(Clone, Debug)]
pub struct Model {
    prog: Program,
    lines: Lines,
    diagnostics: Vec<Diagnostic>,
}

impl Model {
    /// Compiles source text. A leading byte-order mark is source, so a host strips it first.
    pub fn compile(source: &str) -> Model {
        let (prog, diags) = compile(source);
        let lines = Lines::new(source);
        let texts = Texts { full: source, source_len: source.len(), source_lines: &lines, extra: None };
        let diagnostics = diags.iter().map(|d| texts.diagnostic(d)).collect();
        Model { prog, lines, diagnostics }
    }

    pub fn source(&self) -> &str {
        &self.prog.src
    }

    pub(crate) fn source_span(&self, span: RawSpan) -> Span {
        self.texts().span(span)
    }

    pub(crate) fn source_offset(&self, line: usize, character: usize) -> Option<usize> {
        self.lines.offset(self.source(), line, character)
    }

    pub(crate) fn program(&self) -> &Program {
        &self.prog
    }

    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub fn outline(&self) -> Outline {
        let texts = self.texts();
        let streams = self
            .prog
            .streams
            .iter()
            .map(|s| StreamOutline {
                name: s.name.clone(),
                span: texts.span(s.span),
                name_span: texts.span(s.name_span),
                params: s
                    .params
                    .iter()
                    .map(|p| ParamOutline { name: p.name.clone(), anchor: p.anchor, span: texts.span(p.span) })
                    .collect(),
                entries: s
                    .entries
                    .iter()
                    .map(|e| EntryOutline {
                        span: texts.span(e.span),
                        scope: texts.span(match &e.scope {
                            CScope::Range { span, .. } | CScope::Catcher { span } => *span,
                        }),
                    })
                    .collect(),
                block_keys: {
                    let mut block_keys = Vec::new();
                    for entry in &s.entries {
                        entry.value.walk(&mut |expr| {
                            if let ExprKind::Block(body) = &expr.kind {
                                for child in &body.entries {
                                    match child {
                                        RawEntry::Keyed { name, span, .. }
                                        | RawEntry::Call { name, span, .. } => {
                                            block_keys.push(BlockKeyOutline {
                                                key: name.name.clone(),
                                                span: texts.span(name.span),
                                                entry_span: texts.span(*span),
                                            });
                                        }
                                        RawEntry::Scoped { .. } => {}
                                    }
                                }
                            }
                        });
                    }
                    block_keys.sort_by_key(|key| key.span.start);
                    block_keys
                },
            })
            .collect();
        Outline { streams }
    }

    /// Parses a value to read, such as `ball(0_t)`.
    pub fn query(&self, text: &str) -> Result<Query, Vec<Diagnostic>> {
        self.parse(text, Origin::Query)
    }

    /// Evaluates a value to a coordinate, such as `3/2` or `period * 2`.
    pub fn coordinate(&self, text: &str, budget: Option<u64>) -> Result<Coordinate, Vec<Diagnostic>> {
        let q = self.parse(text, Origin::At)?;
        let raw = q.read_raw(&Num::zero(), budget);
        if let Some(n) = raw.as_num() {
            return Ok(Coordinate(n));
        }
        let texts = q.texts();
        let d = match raw.to_diagnostic() {
            Some(d) => texts.diagnostic(&d),
            None => texts.diagnostic(
                &Core::error("coordinate", format!("a coordinate must be a number, but `{text}` reads as {raw}"))
                    .primary(q.expr.span, "not a number"),
            ),
        };
        Err(vec![d])
    }

    fn texts(&self) -> Texts<'_> {
        Texts { full: &self.prog.src, source_len: self.prog.src.len(), source_lines: &self.lines, extra: None }
    }

    fn parse(&self, text: &str, origin: Origin) -> Result<Query, Vec<Diagnostic>> {
        // The reader quotes spans from the program's text. Parsing after blank space as long as the
        // source, then appending the text to the source, gives every span of the query offsets past
        // the source, so a span always says which text it points into.
        let base = self.prog.src.len() + 1;
        let (expr, mut diags) = parse_value(&format!("{}{text}", " ".repeat(base)));
        let expr = lower_value(&expr, &mut diags);
        let mut prog = self.prog.clone();
        prog.src = format!("{}\n{text}", self.prog.src);
        let q = Query { prog, expr, origin, source_len: base - 1, lines: self.lines.clone(), own: Lines::new(text) };
        if diags.is_empty() {
            Ok(q)
        } else {
            let texts = q.texts();
            Err(diags.iter().map(|d| texts.diagnostic(d)).collect())
        }
    }
}

/// A parsed query, ready to read at any coordinate.
#[derive(Clone, Debug)]
pub struct Query {
    prog: Program,
    expr: Expr,
    origin: Origin,
    source_len: usize,
    lines: Lines,
    own: Lines,
}

impl Query {
    /// Reads the query at a coordinate. With a budget, a read that takes more steps is `unfinished`.
    pub fn read(&self, at: &Coordinate, budget: Option<u64>) -> Reading {
        self.texts().reading(&self.read_raw(&at.0, budget))
    }

    /// Records the actual stream calls of one unconditional read, including scope checks.
    pub fn execution(&self, at: &Coordinate, budget: Option<u64>) -> Execution {
        let texts = self.texts();
        match read::execution(&self.prog, &self.expr, &at.0, budget) {
            read::Execution::Complete(calls) => Execution::Complete {
                calls: calls.into_iter().map(|call| ExecutionCall {
                    parent: call.parent,
                    span: texts.span(call.span),
                    stream: call.stream,
                    arguments: call.arguments.into_iter().map(|argument| ExecutionArgument {
                        parameter: argument.parameter,
                        parameter_span: texts.span(argument.parameter_span),
                        anchor: argument.anchor,
                        span: texts.span(argument.span),
                        value: match argument.value {
                            read::ExecutionArgumentValue::Value(reading) =>
                                ExecutionArgumentValue::Value { reading: texts.reading(&reading) },
                            read::ExecutionArgumentValue::Stream(name) => ExecutionArgumentValue::Stream { name },
                        },
                    }).collect(),
                    coordinate: match call.coordinate {
                        Ok(p) => ExecutionCoordinate::Value { value: value(&p) },
                        Err(reading) => ExecutionCoordinate::NoValue { reading: texts.reading(&reading) },
                    },
                    coverage: call.coverage,
                    cached: call.cached,
                    scope: call.scope.map(|scope| ExecutionScope {
                        span: texts.span(scope.span),
                        lo: value(&scope.lo),
                        hi: value(&scope.hi),
                    }),
                    direct_result: call.direct_result,
                    reading: texts.reading(&call.reading.expect("completed call has a reading")),
                }).collect(),
            },
            read::Execution::Conditional => Execution::Conditional,
            read::Execution::Depends(names) => Execution::Depends { names },
            read::Execution::Unfinished(steps) => Execution::Unfinished { steps },
        }
    }

    /// Reads the query and returns its nested stream dependencies.
    pub fn upflow(&self, at: &Coordinate, budget: Option<u64>) -> Upflow {
        let texts = self.texts();
        match read::upflow(&self.prog, &self.expr, &at.0, budget) {
            read::Upflow::Complete { reading, roots, nodes } => Upflow::Complete {
                reading: upflow_reading(&texts, &reading),
                roots,
                nodes: nodes.iter().map(|node| dependency_node(&texts, node)).collect(),
            },
            read::Upflow::Conditional => Upflow::Conditional,
            read::Upflow::Depends(names) => Upflow::Depends { names },
            read::Upflow::Unfinished(steps) => Upflow::Unfinished { steps },
        }
    }

    pub(crate) fn read_with_display(&self, at: &Coordinate, budget: Option<u64>) -> (Reading, String) {
        let raw = read::read_for_editor(&self.prog, &self.expr, &at.0, budget);
        (self.texts().reading(&raw), raw.to_string())
    }

    pub(crate) fn observe(&self, at: &Coordinate, budget: Option<u64>, target: read::Observe) -> Option<(Reading, String)> {
        let raw = read::read_observed(&self.prog, &self.expr, &at.0, budget, target)?;
        Some((self.texts().reading(&raw), raw.to_string()))
    }
    /// Reads at many coordinates, in order. Each read is independent, so they run in parallel.
    pub fn read_many(&self, at: &[Coordinate], budget: Option<u64>) -> Vec<Reading> {
        let texts = self.texts();
        let one = |c: &Coordinate| texts.reading(&self.read_raw(&c.0, budget));
        #[cfg(feature = "parallel")]
        {
            use rayon::prelude::*;
            at.par_iter().map(one).collect()
        }
        #[cfg(not(feature = "parallel"))]
        {
            at.iter().map(one).collect()
        }
    }

    fn read_raw(&self, at: &Num, budget: Option<u64>) -> RawReading {
        read::read(&self.prog, &self.expr, at, budget)
    }

    fn texts(&self) -> Texts<'_> {
        Texts {
            full: &self.prog.src,
            source_len: self.source_len,
            source_lines: &self.lines,
            extra: Some((self.origin, &self.own)),
        }
    }
}

/// One request, for hosts that speak JSON: the command line and the workbench.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub source: String,
    /// A value to read; it needs `at`.
    #[serde(default)]
    pub query: Option<String>,
    /// The coordinate to read at; it needs `query`.
    #[serde(default)]
    pub at: Option<String>,
    /// The step budget for the coordinate and the read; none means unlimited.
    #[serde(default)]
    pub budget: Option<u64>,
    #[serde(default)]
    pub outline: bool,
    /// Return semantic tokens for the source.
    #[serde(default)]
    pub semantic_tokens: bool,
    /// Opt in to a coordinate-dependent hover and winning declaration.
    #[serde(default)]
    pub hover: Option<HoverRequest>,
    /// Opt in to lexical name-definition navigation.
    #[serde(default)]
    pub definition: Option<Position>,
    /// Opt in to recording an unconditional execution's actual stream calls.
    #[serde(default)]
    pub execution: bool,
    /// Opt in to returning the nested dependencies of the reading.
    #[serde(default)]
    pub upflow: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Response {
    pub isn_json: u32,
    /// The source's diagnostics, then the query's, then the coordinate's.
    pub diagnostics: Vec<Diagnostic>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub outline: Option<Outline>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub semantic_tokens: Option<Vec<SemanticToken>>,
    pub reading: Option<Reading>,
    /// The reading as text, as the README writes readings.
    pub display: Option<String>,
    /// Omitted unless requested; null when the position or reading is unavailable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hover: Option<Option<Hover>>,
    /// Omitted unless requested; null when no lexical definition exists.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub definition: Option<Option<Span>>,
    /// Omitted unless requested; null when the query or coordinate is unavailable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub execution: Option<Option<Execution>>,
    /// Omitted unless requested; null when the query or coordinate is unavailable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub upflow: Option<Option<Upflow>>,
}

pub fn respond(req: &Request) -> Response {
    let model = Model::compile(&req.source);
    let mut diagnostics = model.diagnostics.clone();
    let outline = req.outline.then(|| model.outline());
    let semantic_tokens = req.semantic_tokens.then(|| crate::semantic::tokens(&model.prog));
    let (mut reading, mut display) = (None, None);
    let mut execution = req.execution.then_some(None);
    let mut upflow = req.upflow.then_some(None);
    match (&req.query, &req.at) {
        (Some(query), Some(at)) => {
            let q = model.query(query);
            let c = model.coordinate(at, req.budget);
            match (q, c) {
                (Ok(q), Ok(c)) => {
                    let raw = q.read_raw(&c.0, req.budget);
                    reading = Some(q.texts().reading(&raw));
                    display = Some(raw.to_string());
                    if req.execution {
                        execution = Some(Some(q.execution(&c, req.budget)));
                    }
                    if req.upflow {
                        upflow = Some(Some(q.upflow(&c, req.budget)));
                    }
                }
                (q, c) => {
                    diagnostics.extend(q.err().into_iter().flatten());
                    diagnostics.extend(c.err().into_iter().flatten());
                }
            }
        }
        (None, None) => {}
        (Some(_), None) => diagnostics.push(unpaired("a query needs a coordinate: add `at`")),
        (None, Some(_)) => diagnostics.push(unpaired("a coordinate needs a query: add `query`")),
    }
    let hover = req.hover.as_ref().map(|request| crate::editor::hover(&model, request, req.budget, &mut diagnostics));
    let definition = req.definition.as_ref().map(|position| crate::editor::definition(&model, position));
    Response { isn_json: JSON_VERSION, diagnostics, outline, semantic_tokens, reading, display, hover, definition, execution, upflow }
}

fn dependency_node(texts: &Texts<'_>, node: &read::UpflowNode) -> DependencyNode {
    DependencyNode {
        stream: node.stream.clone(),
        span: texts.span(node.span),
        at: match &node.at {
            Ok(p) => ExecutionCoordinate::Value { value: value(p) },
            Err(reading) => ExecutionCoordinate::NoValue { reading: texts.reading(reading) },
        },
        from: node.from.map(|span| texts.span(span)),
        kind: match node.kind {
            read::DependencyKind::Value => DependencyKind::Value,
            read::DependencyKind::Argument => DependencyKind::Argument,
            read::DependencyKind::Coverage => DependencyKind::Coverage,
            read::DependencyKind::Fallback => DependencyKind::Fallback,
        },
        coverage: node.coverage.map(|coverage| CoverageCheck {
            entry: texts.span(coverage.entry),
            outcome: match coverage.outcome {
                read::CoverageOutcome::Covers => CoverageOutcome::Covers,
                read::CoverageOutcome::DoesNotCover => CoverageOutcome::DoesNotCover,
                read::CoverageOutcome::Indeterminate => CoverageOutcome::Indeterminate,
            },
        }),
        fallback: node.fallback.as_ref().map(|fallback| FallbackCheck {
            entry: texts.span(fallback.entry),
            key: fallback.key.clone(),
        }),
        cached_from: node.cached_from,
        reading: upflow_reading(texts, &node.reading),
        dependencies: node.dependencies.clone(),
    }
}

fn upflow_reading(texts: &Texts<'_>, reading: &RawReading) -> Reading {
    let mut reading = texts.reading(reading);
    clear_block_winner_spans(&mut reading);
    reading
}

fn clear_block_winner_spans(reading: &mut Reading) {
    match reading {
        Reading::Value { value: Value::Block { entries }, from } => {
            // A merged block's children have separate winners; there is no single winning span.
            *from = None;
            for entry in entries {
                clear_block_winner_spans(&mut entry.reading);
            }
        }
        Reading::Cases { cases } => {
            for case in cases {
                clear_block_winner_spans(&mut case.reading);
            }
        }
        _ => {}
    }
}

fn unpaired(message: &str) -> Diagnostic {
    Diagnostic { severity: Severity::Error, code: "request".into(), message: message.into(), labels: Vec::new(), notes: Vec::new(), fixes: Vec::new() }
}

fn number(n: &Num) -> Number {
    Number { key: n.key(), display: n.to_string(), exact: n.is_exact(), float: n.to_f64() }
}

fn value(p: &Poly) -> Value {
    match p.as_num() {
        Some(n) => Value::Number(number(&n)),
        None => Value::Expression(Expression { key: p.key(), display: p.to_string(), names: p.atoms() }),
    }
}

/// Byte offsets where lines begin.
#[derive(Clone, Debug)]
struct Lines(Vec<usize>);

impl Lines {
    fn new(text: &str) -> Lines {
        Lines(crate::diag::line_starts(text))
    }

    fn offset(&self, text: &str, line: usize, character: usize) -> Option<usize> {
        let start = *self.0.get(line)?;
        let end = self.0.get(line + 1).copied().unwrap_or(text.len());
        let text = text[start..end].trim_end_matches(['\r', '\n']);
        let mut units = 0;
        for (byte, ch) in text.char_indices() {
            if units == character {
                return Some(start + byte);
            }
            units += ch.len_utf16();
            if units > character {
                return None;
            }
        }
        (units == character).then_some(start + text.len())
    }

    /// The 1-based line and UTF-16 column of a byte offset into `text`.
    fn pos(&self, text: &str, offset: usize) -> (usize, usize) {
        let offset = offset.min(text.len());
        let line = self.0.partition_point(|&s| s <= offset);
        (line, text[self.0[line - 1]..offset].encode_utf16().count() + 1)
    }
}

/// The reader's text: the source, then possibly a newline and one more text.
struct Texts<'a> {
    full: &'a str,
    source_len: usize,
    source_lines: &'a Lines,
    extra: Option<(Origin, &'a Lines)>,
}

impl Texts<'_> {
    fn span(&self, s: RawSpan) -> Span {
        let (origin, base, lines) = match self.extra {
            Some((origin, lines)) if s.start > self.source_len => (origin, self.source_len + 1, lines),
            _ => (Origin::Source, 0, self.source_lines),
        };
        let text = match origin {
            Origin::Source => &self.full[..self.source_len],
            _ => &self.full[base..],
        };
        let (start, end) = (s.start - base, s.end - base);
        let (line, col) = lines.pos(text, start);
        let (end_line, end_col) = lines.pos(text, end);
        Span { origin, start, end, line, col, end_line, end_col }
    }

    fn diagnostic(&self, d: &Core) -> Diagnostic {
        Diagnostic {
            severity: d.severity,
            code: d.code.into(),
            message: d.message.clone(),
            labels: d
                .labels
                .iter()
                .map(|l| Label { span: self.span(l.span), text: l.text.clone(), primary: l.primary })
                .collect(),
            notes: d.notes.clone(),
            fixes: d.fixes.iter().filter_map(|fix| {
                let span = self.span(fix.span);
                (span.origin == Origin::Source).then(|| Fix { span, replacement: fix.replacement.clone() })
            }).collect(),
        }
    }

    fn reading(&self, r: &RawReading) -> Reading {
        match r {
            RawReading::Value { value: RawValue::Sym(p), from } => {
                Reading::Value { value: value(p), from: from.map(|s| self.span(s)) }
            }
            RawReading::Value { value: RawValue::Block(kv), from } => Reading::Value {
                value: Value::Block {
                    entries: kv.iter().map(|(k, r)| Keyed { key: k.clone(), reading: self.reading(r) }).collect(),
                },
                from: from.map(|s| self.span(s)),
            },
            RawReading::Gap { stream, at, .. } => Reading::Gap { stream: stream.clone(), at: at.clone() },
            RawReading::Undefined { from } => Reading::Undefined { from: self.span(*from) },
            RawReading::Unknown { endpoint } => Reading::Unknown { endpoint: self.span(*endpoint) },
            RawReading::Error(e) => Reading::Error {
                message: e.message.clone(),
                span: e.span.map(|s| self.span(s)),
                label: e.label.clone(),
                notes: e.notes.iter().map(|n| format!("note: {n}")).collect(),
            },
            RawReading::Unfinished { steps } => Reading::Unfinished { steps: *steps },
            RawReading::Depends(names) => Reading::Depends { names: names.clone() },
            RawReading::Cases(cases) => Reading::Cases {
                cases: cases
                    .iter()
                    .map(|(conds, r)| Case {
                        when: conds
                            .iter()
                            .map(|c| Cond {
                                name: c.atom.clone(),
                                lo: c.range.lo.as_ref().map(|(n, closed)| Bound { value: number(n), closed: *closed }),
                                hi: c.range.hi.as_ref().map(|(n, closed)| Bound { value: number(n), closed: *closed }),
                                display: c.to_string(),
                            })
                            .collect(),
                        reading: self.reading(r),
                    })
                    .collect(),
            },
        }
    }
}
