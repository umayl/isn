//! Reading: which entry wins at a coordinate (README VII.D). Values are exact; every value keeps
//! the line that supplied it; a comparison against a free name splits the reading into cases.

use crate::ast::{BinOp, Body, Entry, Expr, ExprKind, Link, Span};
use crate::desugar::{CScope, NameResolution, Program, RESERVED};
use crate::diag::Diagnostic;
use crate::num::Num;
use crate::sym::{Poly, SymError};
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Sym(Poly),
    Block(Vec<(String, Reading)>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReadError {
    pub message: String,
    pub span: Option<Span>,
    pub label: String,
    pub notes: Vec<String>,
}

/// The outcome of a read: one of the six of README VII.D, or a reading that depends on free names.
#[derive(Clone, Debug, PartialEq)]
pub enum Reading {
    /// A value, with the entry or child that supplied it.
    Value { value: Value, from: Option<Span> },
    /// No scope covers the coordinate.
    Gap { stream: String, at: String, key: String },
    /// An `undefined` declaration won.
    Undefined { from: Span },
    /// A scope end has no value, and the coordinate lies in its possible reach.
    Unknown { endpoint: Span },
    Error(Box<ReadError>),
    /// The host's step budget ran out.
    Unfinished { steps: u64 },
    /// The reading depends on free names in a way the reader does not split.
    Depends(Vec<String>),
    /// The reading under each condition on free names.
    Cases(Vec<(Vec<Cond>, Reading)>),
}

impl Reading {
    fn value(p: Poly) -> Reading {
        Reading::Value { value: Value::Sym(p), from: None }
    }

    pub fn error(span: Span, message: impl Into<String>, label: impl Into<String>) -> Reading {
        Reading::Error(Box::new(ReadError { message: message.into(), span: Some(span), label: label.into(), notes: Vec::new() }))
    }

    fn with_note(mut self, note: impl Into<String>) -> Reading {
        if let Reading::Error(e) = &mut self {
            e.notes.push(note.into());
        }
        self
    }

    pub fn as_num(&self) -> Option<Num> {
        match self {
            Reading::Value { value: Value::Sym(p), .. } => p.as_num(),
            _ => None,
        }
    }

    pub fn is_no_value(&self) -> bool {
        matches!(self, Reading::Gap { .. } | Reading::Undefined { .. } | Reading::Unknown { .. })
    }

    /// Canonical text without provenance: equal keys mean equal readings.
    pub fn key(&self) -> String {
        match self {
            Reading::Value { value: Value::Sym(p), .. } => p.key(),
            Reading::Value { value: Value::Block(kv), .. } => {
                let inner: Vec<String> = kv.iter().map(|(k, r)| format!("{k}:{}", r.key())).collect();
                format!("{{{}}}", inner.join(","))
            }
            Reading::Gap { .. } => "gap".into(),
            Reading::Undefined { .. } => "undefined".into(),
            Reading::Unknown { .. } => "unknown".into(),
            Reading::Error(e) => format!("error:{}", e.message),
            Reading::Unfinished { .. } => "unfinished".into(),
            Reading::Depends(v) => format!("depends:{}", v.join(",")),
            Reading::Cases(c) => {
                let inner: Vec<String> = c
                    .iter()
                    .map(|(conds, r)| {
                        let cs: Vec<String> = conds.iter().map(|c| c.to_string()).collect();
                        format!("{}=>{}", cs.join("&"), r.key())
                    })
                    .collect();
                format!("cases[{}]", inner.join(";"))
            }
        }
    }

    pub fn to_diagnostic(&self) -> Option<Diagnostic> {
        let Reading::Error(e) = self else { return None };
        let mut d = Diagnostic::error("read", e.message.clone());
        if let Some(s) = e.span {
            d = d.primary(s, e.label.clone());
        }
        for n in &e.notes {
            d = d.note(n);
        }
        Some(d)
    }
}

impl fmt::Display for Reading {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Reading::Value { value: Value::Sym(p), .. } => write!(f, "{p}"),
            Reading::Value { value: Value::Block(kv), .. } if kv.is_empty() => f.write_str("{}"),
            Reading::Value { value: Value::Block(kv), .. } => {
                let inner: Vec<String> = kv.iter().map(|(k, r)| format!("{k}: {r}")).collect();
                write!(f, "{{ {} }}", inner.join(", "))
            }
            Reading::Gap { .. } => f.write_str("no value"),
            Reading::Undefined { .. } => f.write_str("undefined"),
            Reading::Unknown { .. } => f.write_str("undefined (unknown coverage)"),
            Reading::Error(e) => write!(f, "error: {}", e.message),
            Reading::Unfinished { steps } => write!(f, "unfinished after {steps} steps"),
            Reading::Depends(v) => {
                let names: Vec<String> = v.iter().map(|n| format!("`{n}`")).collect();
                write!(f, "depends on {}", names.join(", "))
            }
            Reading::Cases(cases) => {
                if let Some(text) = point_with_gap_elsewhere(cases) {
                    return f.write_str(&text);
                }
                let parts: Vec<String> = cases
                    .iter()
                    .map(|(conds, r)| {
                        let cs: Vec<String> = conds.iter().map(|c| c.to_string()).collect();
                        format!("{r} if {}", cs.join(" and "))
                    })
                    .collect();
                f.write_str(&parts.join("; "))
            }
        }
    }
}

fn point_with_gap_elsewhere(cases: &[(Vec<Cond>, Reading)]) -> Option<String> {
    let [(lower, Reading::Gap { .. }), (point, value @ Reading::Value { .. }), (upper, Reading::Gap { .. })] = cases else {
        return None;
    };
    let ([lower], [point], [upper]) = (lower.as_slice(), point.as_slice(), upper.as_slice()) else {
        return None;
    };
    let (None, Some((low, false)), Some((high, false)), None) =
        (&lower.range.lo, &lower.range.hi, &upper.range.lo, &upper.range.hi)
    else {
        return None;
    };
    if lower.atom != point.atom || point.atom != upper.atom || low != high || point.range.point() != Some(low) {
        return None;
    }
    Some(format!("{value} when {point}; no value otherwise"))
}

/// A range of values for one atom; each end is `(value, closed)`, and `None` is unbounded.
#[derive(Clone, Debug, PartialEq)]
pub struct Interval {
    pub lo: Option<(Num, bool)>,
    pub hi: Option<(Num, bool)>,
}

impl Interval {
    fn all() -> Interval {
        Interval { lo: None, hi: None }
    }

    fn point(&self) -> Option<&Num> {
        match (&self.lo, &self.hi) {
            (Some((a, true)), Some((b, true))) if a == b => Some(a),
            _ => None,
        }
    }

    /// Splits at `r`, which lies inside: below, the point, above.
    fn split(&self, r: &Num) -> [Interval; 3] {
        [
            Interval { lo: self.lo.clone(), hi: Some((r.clone(), false)) },
            Interval { lo: Some((r.clone(), true)), hi: Some((r.clone(), true)) },
            Interval { lo: Some((r.clone(), false)), hi: self.hi.clone() },
        ]
    }

    /// The union of two intervals that touch at one end with exactly one side closed.
    fn join(&self, o: &Interval) -> Option<Interval> {
        let (Some((a, ac)), Some((b, bc))) = (&self.hi, &o.lo) else { return None };
        (a == b && ac != bc).then(|| Interval { lo: self.lo.clone(), hi: o.hi.clone() })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Cond {
    pub atom: String,
    pub range: Interval,
}

impl fmt::Display for Cond {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let a = &self.atom;
        let op = |closed: bool, less: bool| match (less, closed) {
            (true, true) => "<=",
            (true, false) => "<",
            (false, true) => ">=",
            (false, false) => ">",
        };
        if let Some(p) = self.range.point() {
            return write!(f, "{a} = {p}");
        }
        match (&self.range.lo, &self.range.hi) {
            (None, None) => write!(f, "any {a}"),
            (None, Some((h, c))) => write!(f, "{a} {} {h}", op(*c, true)),
            (Some((l, c)), None) => write!(f, "{a} {} {l}", op(*c, false)),
            (Some((l, lc)), Some((h, hc))) => write!(f, "{l} {} {a} {} {h}", op(*lc, true), op(*hc, true)),
        }
    }
}

enum Abort {
    Split { atom: String, at: Num },
    Depends(Vec<String>),
    Unfinished,
}

type R<T> = Result<T, Abort>;

#[derive(Clone, Debug)]
enum Arg {
    Val(Reading),
    Stream(usize),
    Free(String, Reading),
}

struct Inst {
    stream: usize,
    args: Vec<Arg>,
    key: String,
}

/// The innermost scope covering the entry being read, for the execution trace.
struct ClipNode {
    lo: Poly,
    hi: Poly,
}

type Clip = Option<Rc<ClipNode>>;

/// The coordinate being read; `Err` holds the reason a coordinate has no value.
type Coord = Result<Poly, Reading>;

#[derive(Clone)]
struct Frame {
    inst: Option<Rc<Inst>>,
    c: Coord,
    /// The entry whose value is being evaluated: a read of the same instance at `c` sees only
    /// the entries before it.
    entry: usize,
    clip: Clip,
}

enum Cov {
    No,
    Yes(Clip),
    /// Coverage is unknown, or the scope could not be evaluated: this reading wins.
    Maybe(Reading),
}

enum Layer<'b> {
    Block { idx: usize, body: &'b Body, clip: Clip, span: Span },
    Maybe { body: Option<&'b Body>, reading: Reading },
}

const NATIVES: [&str; 5] = ["exp", "sin", "cos", "sqrt", "floor"];

pub(crate) fn is_native_name(name: &str) -> bool {
    NATIVES.contains(&name)
}

pub(crate) fn is_native_call(name: &str, arity: usize) -> bool {
    is_native_name(name) && arity == 1
}

pub struct Reader<'p> {
    prog: &'p Program,
    budget: Option<u64>,
    steps: u64,
    memo: HashMap<String, Reading>,
    active: HashSet<String>,
    assume: BTreeMap<String, Interval>,
    observation: Option<Observation>,
    execution: Option<ExecutionRecorder>,
    upflow: Option<UpflowRecorder>,
    bound_depth: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum ExecutionArgumentValue {
    Value(Reading),
    Stream(String),
}

#[derive(Clone, Debug)]
pub(crate) struct ExecutionArgument {
    pub parameter: String,
    pub parameter_span: Span,
    pub anchor: bool,
    pub span: Span,
    pub value: ExecutionArgumentValue,
}

#[derive(Clone, Debug)]
pub(crate) struct ExecutionCall {
    pub parent: Option<usize>,
    pub span: Span,
    pub stream: String,
    pub arguments: Vec<ExecutionArgument>,
    pub coordinate: Result<Poly, Reading>,
    pub coverage: bool,
    pub cached: bool,
    pub scope: Option<ExecutionScope>,
    pub direct_result: Option<usize>,
    last_child: Option<usize>,
    key: Option<String>,
    pub reading: Option<Reading>,
}

#[derive(Clone, Debug)]
pub(crate) struct ExecutionScope {
    pub span: Span,
    pub lo: Poly,
    pub hi: Poly,
}

pub(crate) enum Execution {
    Complete(Vec<ExecutionCall>),
    Conditional,
    Depends(Vec<String>),
    Unfinished(u64),
}

struct ExecutionRecorder {
    calls: Vec<ExecutionCall>,
    current: Option<usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct UpflowNode {
    pub stream: String,
    pub span: Span,
    pub at: Result<Poly, Reading>,
    pub kind: DependencyKind,
    pub coverage: Option<CoverageCheck>,
    pub fallback: Option<FallbackCheck>,
    pub cached_from: Option<usize>,
    pub from: Option<Span>,
    pub reading: Reading,
    pub dependencies: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DependencyKind {
    Value,
    Argument,
    Coverage,
    Fallback,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CoverageOutcome {
    Covers,
    DoesNotCover,
    Indeterminate,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct CoverageCheck {
    pub entry: Span,
    pub outcome: CoverageOutcome,
}

#[derive(Clone, Debug)]
pub(crate) struct FallbackCheck {
    pub entry: Span,
    pub key: String,
}

pub(crate) enum Upflow {
    Complete { reading: Reading, roots: Vec<usize>, nodes: Vec<UpflowNode> },
    Conditional,
    Depends(Vec<String>),
    Unfinished(u64),
}

struct UpflowRecorder {
    roots: Vec<usize>,
    nodes: Vec<UpflowNode>,
    stack: Vec<usize>,
    memo: HashMap<String, usize>,
    captures: Vec<UpflowCapture>,
    coverage: Vec<CoverageContext>,
}

struct UpflowCapture {
    stream: usize,
    span: Span,
    depth: usize,
    dependencies: Vec<usize>,
}

struct CoverageContext {
    entry: Span,
    depth: usize,
    dependencies: Vec<usize>,
}

#[derive(Clone, Copy)]
pub(crate) enum Observe {
    Expression(Span),
    Input(Span),
    Child(Span),
}

struct Observation {
    target: Observe,
    value: Option<Reading>,
    ambiguous: bool,
}

impl Observation {
    fn record(&mut self, reading: &Reading) {
        match &self.value {
            Some(first) if first != reading => self.ambiguous = true,
            None => self.value = Some(reading.clone()),
            _ => {}
        }
    }
}

/// Reads `query` at coordinate `at`. The host supplies the step budget; `None` means unbounded.
pub fn read(prog: &Program, query: &Expr, at: &Num, budget: Option<u64>) -> Reading {
    read_with_provenance(prog, query, at, budget, false)
}

pub(crate) fn read_for_editor(prog: &Program, query: &Expr, at: &Num, budget: Option<u64>) -> Reading {
    read_with_provenance(prog, query, at, budget, true)
}

fn read_with_provenance(prog: &Program, query: &Expr, at: &Num, budget: Option<u64>, preserve_provenance: bool) -> Reading {
    read_inner(prog, query, at, budget, preserve_provenance, None).expect("an ordinary read always returns a reading")
}

pub(crate) fn read_observed(prog: &Program, query: &Expr, at: &Num, budget: Option<u64>, target: Observe) -> Option<Reading> {
    read_inner(prog, query, at, budget, true, Some(target))
}

fn read_inner(
    prog: &Program, query: &Expr, at: &Num, budget: Option<u64>, preserve_provenance: bool, target: Option<Observe>,
) -> Option<Reading> {
    let mut work = vec![BTreeMap::new()];
    let mut cases: Vec<(BTreeMap<String, Interval>, Reading)> = Vec::new();
    let mut steps = 0;
    while let Some(assume) = work.pop() {
        let mut r = Reader {
            prog,
            budget,
            steps,
            memo: HashMap::new(),
            active: HashSet::new(),
            assume: assume.clone(),
            observation: target.map(|target| Observation { target, value: None, ambiguous: false }),
            execution: None,
            upflow: None,
            bound_depth: 0,
        };
        let top = Frame { inst: None, c: Ok(Poly::num(at.clone())), entry: 0, clip: None };
        let out = r.eval(query, &top);
        steps = r.steps;
        match out {
            Ok(reading) => {
                let reading = if let Some(observation) = r.observation {
                    // A source occurrence may execute more than once, including recursively.
                    if observation.ambiguous {
                        return None;
                    }
                    observation.value?
                } else {
                    reading
                };
                cases.push((assume, reading));
            }
            Err(Abort::Split { atom, at }) => {
                let current = assume.get(&atom).cloned().unwrap_or_else(Interval::all);
                for part in current.split(&at).into_iter().rev() {
                    let mut next = assume.clone();
                    next.insert(atom.clone(), part);
                    work.push(next);
                }
            }
            Err(Abort::Depends(names)) => {
                if target.is_some() {
                    return None;
                }
                cases.push((assume, Reading::Depends(names)));
            }
            Err(Abort::Unfinished) => return Some(Reading::Unfinished { steps }),
        }
    }
    Some(merge_cases(cases, preserve_provenance))
}

/// Records actual stream reads from a single unconditional execution. Scope checks and cached
/// calls are included; this is an execution record, not a graph of proven value dependencies.
pub(crate) fn execution(prog: &Program, query: &Expr, at: &Num, budget: Option<u64>) -> Execution {
    let mut reader = Reader {
        prog,
        budget,
        steps: 0,
        memo: HashMap::new(),
        active: HashSet::new(),
        assume: BTreeMap::new(),
        observation: None,
        execution: Some(ExecutionRecorder { calls: Vec::new(), current: None }),
        upflow: None,
        bound_depth: 0,
    };
    let top = Frame { inst: None, c: Ok(Poly::num(at.clone())), entry: 0, clip: None };
    match reader.eval(query, &top) {
        Ok(_) => Execution::Complete(reader.execution.expect("execution recorder").calls),
        Err(Abort::Split { .. }) => Execution::Conditional,
        Err(Abort::Depends(names)) => Execution::Depends(names),
        Err(Abort::Unfinished) => Execution::Unfinished(reader.steps),
    }
}

/// Reads `query` and records the stream reads that contribute to that execution.
pub(crate) fn upflow(prog: &Program, query: &Expr, at: &Num, budget: Option<u64>) -> Upflow {
    let mut reader = Reader {
        prog,
        budget,
        steps: 0,
        memo: HashMap::new(),
        active: HashSet::new(),
        assume: BTreeMap::new(),
        observation: None,
        execution: None,
        upflow: Some(UpflowRecorder {
            roots: Vec::new(),
            nodes: Vec::new(),
            stack: Vec::new(),
            memo: HashMap::new(),
            captures: Vec::new(),
            coverage: Vec::new(),
        }),
        bound_depth: 0,
    };
    let top = Frame { inst: None, c: Ok(Poly::num(at.clone())), entry: 0, clip: None };
    match reader.eval(query, &top) {
        Ok(reading) => Upflow::Complete {
            reading,
            roots: reader.upflow.as_ref().expect("upflow recorder").roots.clone(),
            nodes: reader.upflow.expect("upflow recorder").nodes,
        },
        Err(Abort::Split { .. }) => Upflow::Conditional,
        Err(Abort::Depends(names)) => Upflow::Depends(names),
        Err(Abort::Unfinished) => Upflow::Unfinished(reader.steps),
    }
}

fn merge_cases(mut cases: Vec<(BTreeMap<String, Interval>, Reading)>, preserve_provenance: bool) -> Reading {
    let mut merged = true;
    while merged {
        merged = false;
        for i in 0..cases.len().saturating_sub(1) {
            let (a, b) = (&cases[i], &cases[i + 1]);
            if (if preserve_provenance { a.1 != b.1 } else { a.1.key() != b.1.key() }) || a.0.len() != b.0.len() {
                continue;
            }
            let differ: Vec<&String> = a.0.keys().filter(|k| a.0.get(*k) != b.0.get(*k)).collect();
            if differ.len() != 1 || !b.0.contains_key(differ[0]) {
                continue;
            }
            let atom = differ[0].clone();
            if let Some(j) = a.0[&atom].join(&b.0[&atom]) {
                let mut m = a.0.clone();
                if j == Interval::all() {
                    m.remove(&atom);
                } else {
                    m.insert(atom, j);
                }
                let reading = cases[i].1.clone();
                cases.splice(i..i + 2, [(m, reading)]);
                merged = true;
                break;
            }
        }
    }
    if cases.len() == 1 && cases[0].0.is_empty() {
        return cases.pop().unwrap().1;
    }
    Reading::Cases(
        cases
            .into_iter()
            .map(|(m, r)| (m.into_iter().map(|(atom, range)| Cond { atom, range }).collect(), r))
            .collect(),
    )
}

/// The next move of the value reader: a part to read, or a reading and the memo key of the
/// instance it came from.
enum Next<'e> {
    Eval(&'e Expr),
    Value(Reading, Option<String>),
}

/// A value waiting for the reading of one of its parts.
enum Cont<'e> {
    /// The expression a caller asked to observe: records the reading and passes it on.
    Observe,
    /// `-x`, with the span of `x`.
    Neg(Span),
    /// A chain, read left to right: the span of its first operand, its links, the link whose
    /// operand is awaited, and the number so far, none before the first operand.
    Fold { first: Span, links: Links<'e>, i: usize, acc: Option<Poly> },
    /// A call of a name that is not a stream, and the inputs read so far.
    Free { span: Span, n: String, args: &'e [Expr], parts: Vec<String> },
    /// `exp`, `sin`, `cos` or `sqrt`, waiting for its input as a number.
    Native { span: Span, n: String, part: String },
    /// A stream with no inputs, waiting for the coordinate at this span.
    At { span: Span, s: usize, coord: Span },
    /// A call of a stream, and the inputs read so far.
    Inputs { span: Span, s: usize, args: &'e [Expr], vals: Vec<Arg> },
}

/// The links of a chain: those stored flat, or the one of a binary node.
#[derive(Clone, Copy)]
enum Links<'e> {
    Chain(&'e [Link]),
    Bin(BinOp, &'e Expr, Span),
}

impl<'e> Links<'e> {
    /// Link `i`: its operator, its right operand, and the span of the chain up to it.
    fn get(self, i: usize) -> Option<(BinOp, &'e Expr, Span)> {
        match self {
            Links::Chain(links) => links.get(i).map(|l| (l.op, &l.rhs, l.span)),
            Links::Bin(op, rhs, span) => (i == 0).then_some((op, rhs, span)),
        }
    }
}


fn child_name(e: &Entry) -> Option<&str> {
    match e {
        Entry::Keyed { name, .. } | Entry::Call { name, .. } => Some(&name.name),
        Entry::Scoped { .. } => None,
    }
}

fn stamp(r: Reading, span: Span) -> Reading {
    match r {
        Reading::Value { value, .. } => Reading::Value { value, from: Some(span) },
        r => r,
    }
}

fn coord_key(c: &Coord) -> String {
    match c {
        Ok(p) => p.key(),
        Err(_) => "?".into(),
    }
}

pub fn line_of(src: &str, offset: usize) -> usize {
    crate::diag::line_starts(src).partition_point(|&start| start <= offset.min(src.len()))
}

impl<'p> Reader<'p> {
    fn text(&self, s: Span) -> &'p str {
        self.prog.text(s)
    }

    fn line(&self, s: Span) -> usize {
        line_of(&self.prog.src, s.start)
    }

    fn atom(&self, name: &str) -> Poly {
        match self.assume.get(name).and_then(|i| i.point()) {
            Some(v) => Poly::num(v.clone()),
            None => Poly::atom(name),
        }
    }

    /// The sign of `p` under the current assumptions; splits the reading when it is not settled.
    fn sign(&self, p: &Poly) -> R<Ordering> {
        if let Some(n) = p.as_num() {
            return Ok(n.cmp_num(&Num::zero()));
        }
        let Some((alpha, beta, atom)) = p.linear() else {
            return Err(Abort::Depends(p.atoms()));
        };
        let range = self.assume.get(&atom).cloned().unwrap_or_else(Interval::all);
        if let Some(v) = range.point() {
            let at = beta.mul(v).and_then(|bv| alpha.add(&bv)).map_err(|_| Abort::Depends(vec![atom.clone()]))?;
            return Ok(at.cmp_num(&Num::zero()));
        }
        let r = alpha.neg().div(&beta).map_err(|_| Abort::Depends(vec![atom.clone()]))?;
        let left = range.lo.as_ref().is_some_and(|(l, closed)| match r.cmp_num(l) {
            Ordering::Less => true,
            Ordering::Equal => !closed,
            Ordering::Greater => false,
        });
        let right = range.hi.as_ref().is_some_and(|(h, closed)| match r.cmp_num(h) {
            Ordering::Greater => true,
            Ordering::Equal => !closed,
            Ordering::Less => false,
        });
        let up = beta.cmp_num(&Num::zero());
        if left {
            Ok(up)
        } else if right {
            Ok(up.reverse())
        } else {
            Err(Abort::Split { atom, at: r })
        }
    }

    fn cmp(&self, a: &Poly, b: &Poly) -> R<Ordering> {
        if let (Some(x), Some(y)) = (a.as_num(), b.as_num()) {
            return Ok(x.cmp_num(&y));
        }
        for (p, flip) in [(a, false), (b, true)] {
            if let Some(n) = p.as_num().filter(|n| n.is_infinite()) {
                let o = if n.sign() > 0 { Ordering::Greater } else { Ordering::Less };
                return Ok(if flip { o.reverse() } else { o });
            }
        }
        match a.sub(b) {
            Ok(d) => self.sign(&d),
            Err(_) => Err(Abort::Depends(a.atoms().into_iter().chain(b.atoms()).collect())),
        }
    }

    fn param<'f>(&self, f: &'f Frame, name: &str) -> Option<&'f Arg> {
        let inst = f.inst.as_ref()?;
        let i = self.prog.streams[inst.stream].params.iter().position(|p| p.name == name)?;
        inst.args.get(i)
    }

    fn eval(&mut self, e: &Expr, f: &Frame) -> R<Reading> {
        Ok(self.run(Next::Eval(e), f, Vec::new())?.0)
    }

    /// Reads a value from a work list, so that nesting is bounded by memory and not by the stack.
    /// Every part of the value is read in the same frame. Returns the reading, and the memo key of
    /// the instance read when the value is a stream call.
    fn run<'e>(&mut self, mut next: Next<'e>, f: &Frame, mut conts: Vec<Cont<'e>>) -> R<(Reading, Option<String>)> {
        loop {
            next = match next {
                Next::Eval(e) => {
                    if self.observation.as_ref().is_some_and(|o| matches!(o.target, Observe::Expression(span) if span == e.span)) {
                        conts.push(Cont::Observe);
                    }
                    self.step(e, f, &mut conts)?
                }
                Next::Value(r, key) => match conts.pop() {
                    None => return Ok((r, key)),
                    Some(Cont::Observe) => {
                        if let Some(observation) = &mut self.observation {
                            observation.record(&r);
                        }
                        Next::Value(r, key)
                    }
                    Some(k) => self.give(k, r, f, &mut conts)?,
                },
            };
        }
    }

    /// Starts reading `e`: either its reading, or the part to read first.
    fn step<'e>(&mut self, e: &'e Expr, f: &Frame, conts: &mut Vec<Cont<'e>>) -> R<Next<'e>> {
        let r = match &e.kind {
            ExprKind::Num(n) => Reading::value(Poly::num(n.clone())),
            ExprKind::Inf => Reading::value(Poly::num(Num::PosInf)),
            ExprKind::Undefined => Reading::Undefined { from: e.span },
            ExprKind::Error | ExprKind::Path(..) => Reading::error(e.span, "this value did not parse", ""),
            ExprKind::Paren(x) | ExprKind::Tag(x, _) => return Ok(Next::Eval(x)),
            ExprKind::Neg(x) => {
                conts.push(Cont::Neg(x.span));
                return Ok(Next::Eval(x));
            }
            ExprKind::Bin(op, a, b) => {
                conts.push(Cont::Fold { first: a.span, links: Links::Bin(*op, b, e.span), i: 0, acc: None });
                return Ok(Next::Eval(a));
            }
            ExprKind::Chain(first, links) => {
                conts.push(Cont::Fold { first: first.span, links: Links::Chain(links), i: 0, acc: None });
                return Ok(Next::Eval(first));
            }
            ExprKind::Name(n) => return self.name(e, n, f, conts),
            ExprKind::Call(callee, args) => {
                let ExprKind::Name(n) = &callee.kind else {
                    return Ok(Next::Value(Reading::error(callee.span, "only a name can be called", "not a name"), None));
                };
                return self.call_in(e.span, n, callee.span, args, f, conts);
            }
            ExprKind::Block(body) => {
                let layer = Layer::Block { idx: f.entry, body, clip: f.clip.clone(), span: e.span };
                let inst = f.inst.clone();
                crate::deep(|| self.merge(&inst, &f.c, &[layer]))?
            }
        };
        Ok(Next::Value(r, None))
    }

    /// Hands the reading of a part to the value waiting for it.
    fn give<'e>(&mut self, k: Cont<'e>, r: Reading, f: &Frame, conts: &mut Vec<Cont<'e>>) -> R<Next<'e>> {
        match k {
            Cont::Observe => {
                unreachable!("observations preserve the read's memo key in run")
            }
            Cont::Neg(operand) => Ok(Next::Value(
                match self.number(operand, r) {
                    Ok(p) => Reading::value(p.neg()),
                    Err(r) => r,
                },
                None,
            )),
            Cont::Fold { first, links, i, acc } => {
                // Left to right, as the tree `((a op b) op c) op …` the chain stands for.
                let operand = match (&acc, links.get(i)) {
                    (Some(_), Some((_, rhs, _))) => rhs.span,
                    _ => first,
                };
                let p = match self.number(operand, r) {
                    Ok(p) => p,
                    Err(r) => return Ok(Next::Value(r, None)),
                };
                let (acc, i) = match acc {
                    None => (p, 0),
                    Some(acc) => {
                        let (op, _, span) = links.get(i).expect("a fold waits for an operand of its chain");
                        let out = match op {
                            BinOp::Add => acc.add(&p),
                            BinOp::Sub => acc.sub(&p),
                            BinOp::Mul => acc.mul(&p),
                            BinOp::Div => acc.div(&p),
                            BinOp::Pow => acc.pow(&p),
                        };
                        match out {
                            Ok(p) => (p, i + 1),
                            Err(SymError::Num(n)) => {
                                let r = Reading::error(span, format!("`{}` has no meaning", self.text(span)), "no value").with_note(n.to_string());
                                return Ok(Next::Value(r, None));
                            }
                            Err(s) => return Ok(Next::Value(Reading::error(span, s.to_string(), "no value"), None)),
                        }
                    }
                };
                match links.get(i) {
                    Some((_, rhs, _)) => {
                        conts.push(Cont::Fold { first, links, i, acc: Some(acc) });
                        Ok(Next::Eval(rhs))
                    }
                    None => Ok(Next::Value(Reading::value(acc), None)),
                }
            }
            Cont::Free { span, n, args, mut parts } => {
                let a = &args[parts.len()];
                match r {
                    Reading::Value { value: Value::Sym(p), .. } => parts.push(p.to_string()),
                    Reading::Value { .. } => {
                        return Ok(Next::Value(Reading::error(a.span, format!("`{n}` cannot take a block"), "a block"), None));
                    }
                    r => return Ok(Next::Value(r, None)),
                }
                Ok(self.free(span, &n, args, parts, f, conts))
            }
            Cont::Native { span, n, part } => Ok(Next::Value(self.native(span, &n, &part, r), None)),
            Cont::At { span, s, coord } => {
                let c: Coord = match r {
                    Reading::Value { value: Value::Sym(p), .. } => Ok(p),
                    Reading::Value { .. } => {
                        self.discard_failed_upflow_capture(span, s);
                        return Ok(Next::Value(Reading::error(coord, "a coordinate must be a number", "a block"), None));
                    }
                    r if r.is_no_value() => Err(r),
                    r => {
                        self.discard_failed_upflow_capture(span, s);
                        return Ok(Next::Value(r, None));
                    }
                };
                self.read_at(span, s, c, f)
            }
            Cont::Inputs { span, s, args, mut vals } => {
                if matches!(r, Reading::Error(_)) {
                    self.discard_failed_upflow_capture(span, s);
                    return Ok(Next::Value(r, None));
                }
                let free = match (&args[vals.len()].kind, &r) {
                    (ExprKind::Name(name), Reading::Value { value: Value::Sym(p), .. }) if p.is_symbolic() => {
                        match self.prog.resolve_name(name, self.param(f, name).is_some()) {
                            NameResolution::Free => Some(name.clone()),
                            NameResolution::Input => match self.param(f, name) {
                                Some(Arg::Free(original, _)) => Some(original.clone()),
                                _ => None,
                            },
                            _ => None,
                        }
                    }
                    _ => None,
                };
                vals.push(match free {
                    Some(name) => Arg::Free(name, r),
                    None => Arg::Val(r),
                });
                self.inputs(span, s, args, vals, f, conts)
            }
        }
    }

    /// The number inside a reading, or the reading that explains why there is none.
    fn number(&self, operand: Span, r: Reading) -> Result<Poly, Reading> {
        match r {
            Reading::Value { value: Value::Sym(p), .. } => Ok(p),
            Reading::Value { value: Value::Block(_), .. } => Err(Reading::error(
                operand,
                format!("`{}` is a block, and arithmetic needs a number", self.text(operand)),
                "a block",
            )),
            r if r.is_no_value() => {
                let why = self.why(&r);
                Err(Reading::error(operand, format!("`{}` has no value here", self.text(operand)), "no value")
                    .with_note(why)
                    .with_note("arithmetic on no value is an error; a gap is never treated as zero"))
            }
            r => Err(r),
        }
    }

    fn why(&self, r: &Reading) -> String {
        match r {
            Reading::Gap { stream, at, .. } => format!("`{stream}` has no value at {at}: no scope covers it"),
            Reading::Undefined { from } => format!("declared `undefined` on line {}", self.line(*from)),
            Reading::Unknown { endpoint } => format!(
                "the scope end `{}` on line {} has no value, so what its scope covers is unknown",
                self.text(*endpoint),
                self.line(*endpoint)
            ),
            r => r.to_string(),
        }
    }

    fn name<'e>(&mut self, e: &Expr, n: &str, f: &Frame, conts: &mut Vec<Cont<'e>>) -> R<Next<'e>> {
        match self.prog.resolve_name(n, self.param(f, n).is_some()) {
            NameResolution::Input => return match self.param(f, n).expect("resolved input").clone() {
                Arg::Val(r) | Arg::Free(_, r) => Ok(Next::Value(r, None)),
                Arg::Stream(s) => self.stream(e.span, s, &[], f, conts),
            },
            NameResolution::Stream(s) => return self.stream(e.span, s, &[], f, conts),
            NameResolution::Free => {}
            NameResolution::Reserved => unreachable!("reserved names handled above"),
        }
        Ok(Next::Value(Reading::value(self.atom(n)), None))
    }

    /// A call by name. Returns the reading, and the memo key of the instance read when it was one.
    fn call(&mut self, span: Span, n: &str, name_span: Span, args: &[Expr], f: &Frame) -> R<(Reading, Option<String>)> {
        let mut conts = Vec::new();
        if self.observation.as_ref().is_some_and(|o| matches!(o.target, Observe::Expression(target) if target == span)) {
            conts.push(Cont::Observe);
        }
        let next = self.call_in(span, n, name_span, args, f, &mut conts)?;
        self.run(next, f, conts)
    }

    fn call_in<'e>(&mut self, span: Span, n: &'e str, name_span: Span, args: &'e [Expr], f: &Frame, conts: &mut Vec<Cont<'e>>) -> R<Next<'e>> {
        if RESERVED.contains(&n) {
            return Ok(Next::Value(
                Reading::error(name_span, format!("`{n}` cannot be called"), "parentheses after a name always mean a call")
                    .with_note(format!("to multiply, write `{n}*(…)`")),
                None,
            ));
        }
        match self.prog.resolve_name(n, self.param(f, n).is_some()) {
            NameResolution::Input => return match self.param(f, n).expect("resolved input").clone() {
                Arg::Stream(s) => self.stream(span, s, args, f, conts),
                Arg::Free(name, _) => Ok(self.free(span, &name, args, Vec::new(), f, conts)),
                Arg::Val(_) => {
                    let inner: Vec<&str> = args.iter().map(|a| self.text(a.span)).collect();
                    Ok(Next::Value(
                        Reading::error(span, format!("`{n}` is a number and cannot be called"), "parentheses after a name always mean a call")
                            .with_note(format!("to multiply, write `{n}*({})`", inner.join(", "))),
                        None,
                    ))
                }
            },
            NameResolution::Stream(s) => return self.stream(span, s, args, f, conts),
            NameResolution::Free => {}
            NameResolution::Reserved => unreachable!("reserved names handled above"),
        }
        Ok(self.free(span, n, args, Vec::new(), f, conts))
    }

    /// A call of a name that is not a stream: its inputs, read one after another, name an atom.
    fn free<'e>(&mut self, span: Span, n: &str, args: &'e [Expr], mut parts: Vec<String>, f: &Frame, conts: &mut Vec<Cont<'e>>) -> Next<'e> {
        while let Some(a) = args.get(parts.len()) {
            if let ExprKind::Name(m) = &a.kind
                && (self.prog.index.contains_key(m) || matches!(self.param(f, m), Some(Arg::Stream(_))))
            {
                parts.push(m.clone());
                continue;
            }
            conts.push(Cont::Free { span, n: n.to_string(), args, parts });
            return Next::Eval(a);
        }
        if is_native_call(n, parts.len()) {
            let part = parts.pop().expect("one input");
            conts.push(Cont::Native { span, n: n.to_string(), part });
            return Next::Eval(&args[0]);
        }
        Next::Value(Reading::value(self.atom(&format!("{n}({})", parts.join(", ")))), None)
    }

    /// A native function of the reading `r` of its input, unless a stream of the same name is defined.
    fn native(&self, span: Span, n: &str, part: &str, r: Reading) -> Reading {
        let Some(x) = r.as_num() else {
            return Reading::value(self.atom(&format!("{n}({part})")));
        };
        if n == "floor" {
            return match x.floor() {
                Ok(y) => Reading::value(Poly::num(y)),
                Err(e) => Reading::error(span, e.to_string(), "no value"),
            };
        }
        let v = x.to_f64();
        let y = match n {
            "exp" => v.exp(),
            "sin" => v.sin(),
            "cos" => v.cos(),
            _ => {
                if v < 0.0 {
                    return Reading::error(span, "the square root of a negative number has no real value", "no value");
                }
                v.sqrt()
            }
        };
        match Num::from_f64(y) {
            Ok(y) => Reading::value(Poly::num(y)),
            Err(e) => Reading::error(span, e.to_string(), "no value"),
        }
    }

    /// A read of stream `s`, by name or by a call.
    fn stream<'e>(&mut self, span: Span, s: usize, args: &'e [Expr], f: &Frame, conts: &mut Vec<Cont<'e>>) -> R<Next<'e>> {
        let st = &self.prog.streams[s];
        if st.params.is_empty() {
            return match args {
                [] => self.read_at(span, s, f.c.clone(), f),
                [a] => {
                    self.start_upflow_capture(span, s);
                    conts.push(Cont::At { span, s, coord: a.span });
                    Ok(Next::Eval(a))
                }
                _ => Ok(Next::Value(
                    Reading::error(span, format!("`{}` has no inputs, so it is read at one coordinate", st.name), "more than one coordinate")
                        .with_note(format!("read it as `{}(2_t)`", st.name)),
                    None,
                )),
            };
        }
        if args.len() != st.params.len() {
            let msg = if args.is_empty() {
                format!("`{}` has inputs, so it is read by calling it", st.name)
            } else {
                format!("`{}` takes {} inputs, but this call gives {}", st.name, st.params.len(), args.len())
            };
            return Ok(Next::Value(Reading::error(span, msg, "wrong number of inputs"), None));
        }
        self.start_upflow_capture(span, s);
        self.inputs(span, s, args, Vec::new(), f, conts)
    }

    fn start_upflow_capture(&mut self, span: Span, stream: usize) {
        if let Some(upflow) = &mut self.upflow {
            upflow.captures.push(UpflowCapture {
                stream,
                span,
                depth: upflow.stack.len(),
                dependencies: Vec::new(),
            });
        }
    }

    fn discard_failed_upflow_capture(&mut self, span: Span, stream: usize) {
        let Some(upflow) = &mut self.upflow else { return };
        let matches = upflow.captures.last().is_some_and(|capture| capture.span == span && capture.stream == stream);
        if !matches {
            return;
        }
        let capture = upflow.captures.pop().expect("matching upflow capture");
        if let Some(parent_capture) = upflow.captures.last_mut()
            && upflow.stack.len() == parent_capture.depth
        {
            parent_capture.dependencies.extend(capture.dependencies);
        } else if let Some(parent) = upflow.stack.last().copied() {
            upflow.nodes[parent].dependencies.extend(capture.dependencies);
        } else {
            upflow.roots.extend(capture.dependencies);
        }
    }

    fn mark_upflow_fallback(&mut self, start: Option<usize>, span: Span, key: &str) {
        let Some(upflow) = &mut self.upflow else { return };
        let Some(start) = start else { return };
        let Some(id) = (start..upflow.nodes.len()).rev().find(|&id| upflow.nodes[id].span == span) else { return };
        upflow.nodes[id].kind = DependencyKind::Fallback;
        upflow.nodes[id].fallback = Some(FallbackCheck { entry: span, key: key.to_string() });
    }

    /// A stream with no inputs, read at `c`.
    fn read_at<'e>(&mut self, span: Span, s: usize, c: Coord, f: &Frame) -> R<Next<'e>> {
        let inst = Rc::new(Inst { stream: s, args: Vec::new(), key: self.prog.streams[s].name.clone() });
        let (r, key) = self.read_inst(span, &inst, &[], c, None, f)?;
        Ok(Next::Value(r, Some(key)))
    }

    /// The inputs of a call of stream `s`, read one after another, then the instance they name.
    fn inputs<'e>(&mut self, span: Span, s: usize, args: &'e [Expr], mut vals: Vec<Arg>, f: &Frame, conts: &mut Vec<Cont<'e>>) -> R<Next<'e>> {
        let prog = self.prog;
        while let Some(a) = args.get(vals.len()) {
            if let ExprKind::Name(m) = &a.kind {
                match self.param(f, m) {
                    Some(Arg::Stream(t)) => {
                        vals.push(Arg::Stream(*t));
                        continue;
                    }
                    None if !RESERVED.contains(&m.as_str()) => {
                        if let Some(&t) = prog.index.get(m) {
                            vals.push(Arg::Stream(t));
                            continue;
                        }
                    }
                    _ => {}
                }
            }
            conts.push(Cont::Inputs { span, s, args, vals });
            return Ok(Next::Eval(a));
        }
        let st = &prog.streams[s];
        if let Some(observation) = &mut self.observation
            && let Observe::Input(target) = observation.target
                && let Some(i) = st.params.iter().position(|p| p.span == target)
                    && let Arg::Val(reading) | Arg::Free(_, reading) = &vals[i] {
                        observation.record(reading);
                    }
        let key = format!(
            "{}({})",
            st.name,
            vals.iter()
                .map(|v| match v {
                    Arg::Val(r) => r.key(),
                    Arg::Stream(t) => format!("&{}", prog.streams[*t].name),
                    Arg::Free(name, r) => format!("&free:{name}:{}", r.key()),
                })
                .collect::<Vec<_>>()
                .join(",")
        );
        let inst = Rc::new(Inst { stream: s, args: vals, key });
        let (r, key) = self.read_inst(span, &inst, args, f.c.clone(), f.clip.clone(), f)?;
        Ok(Next::Value(r, Some(key)))
    }

    fn read_inst(&mut self, span: Span, inst: &Rc<Inst>, args: &[Expr], c: Coord, clip: Clip, f: &Frame) -> R<(Reading, String)> {
        let upflow_node = self.upflow.as_mut().map(|upflow| {
            let depth = upflow.stack.len();
            let is_target = upflow
                .captures
                .last()
                .is_some_and(|capture| capture.span == span && capture.stream == inst.stream);
            let captured = if is_target {
                upflow.captures.pop().map(|capture| capture.dependencies).unwrap_or_default()
            } else {
                Vec::new()
            };
            let argument = upflow.captures.last().is_some_and(|capture| capture.depth == depth);
            let coverage = !argument && upflow.coverage.last().is_some_and(|context| context.depth == depth);
            let kind = if argument {
                DependencyKind::Argument
            } else if coverage {
                DependencyKind::Coverage
            } else {
                DependencyKind::Value
            };
            let id = upflow.nodes.len();
            upflow.nodes.push(UpflowNode {
                stream: self.prog.streams[inst.stream].name.clone(),
                span,
                at: c.clone(),
                kind,
                coverage: None,
                fallback: None,
                cached_from: None,
                from: None,
                reading: Reading::Unfinished { steps: 0 },
                dependencies: captured,
            });
            if coverage
                && let Some(context) = upflow.coverage.last_mut() {
                    context.dependencies.push(id);
                }
            upflow.stack.push(id);
            id
        });
        let event = self.execution.as_mut().map(|execution| {
            let index = execution.calls.len();
            if let Some(parent) = execution.current {
                execution.calls[parent].last_child = Some(index);
            }
            execution.calls.push(ExecutionCall {
                parent: execution.current,
                span,
                stream: self.prog.streams[inst.stream].name.clone(),
                arguments: inst.args
                    .iter()
                    .enumerate()
                    .map(|(index, arg)| {
                        let expression = &args[index];
                        let parameter = &self.prog.streams[inst.stream].params[index];
                        ExecutionArgument {
                            parameter: parameter.name.clone(),
                            parameter_span: parameter.span,
                            anchor: parameter.anchor,
                            span: expression.span,
                            value: match arg {
                                Arg::Val(reading) | Arg::Free(_, reading) => ExecutionArgumentValue::Value(reading.clone()),
                                Arg::Stream(stream) => ExecutionArgumentValue::Stream(self.prog.streams[*stream].name.clone()),
                            },
                        }
                    })
                    .collect(),
                coordinate: c.clone(),
                coverage: self.bound_depth > 0,
                cached: false,
                scope: None,
                direct_result: None,
                last_child: None,
                key: None,
                reading: None,
            });
            execution.current = Some(index);
            index
        });
        let result = self.read_inst_inner(span, inst, c, clip, f);
        if let Some(index) = event {
            let execution = self.execution.as_mut().expect("execution recorder");
            if let Ok((reading, key)) = &result {
                execution.calls[index].reading = Some(reading.clone());
                execution.calls[index].key = Some(key.clone());
            }
            execution.current = execution.calls[index].parent;
        }
        if let (Some(upflow), Some(id)) = (&mut self.upflow, upflow_node) {
            assert_eq!(upflow.stack.pop(), Some(id), "upflow calls finish in stack order");
            if let Ok((reading, key)) = &result {
                let node = &mut upflow.nodes[id];
                node.reading = reading.clone();
                if node.from.is_none() {
                    node.from = match reading {
                        Reading::Value { value: Value::Sym(_), from } => *from,
                        Reading::Undefined { from } => Some(*from),
                        _ => None,
                    };
                }
                if self.memo.contains_key(key) {
                    upflow.memo.entry(key.clone()).or_insert(id);
                }
                if node.kind == DependencyKind::Argument
                    && upflow.captures.last().is_some_and(|capture| capture.depth == upflow.stack.len())
                {
                    upflow.captures.last_mut().expect("argument capture").dependencies.push(id);
                } else if let Some(parent) = upflow.stack.last().copied() {
                    upflow.nodes[parent].dependencies.push(id);
                } else {
                    upflow.roots.push(id);
                }
            }
        }
        result
    }

    fn read_inst_inner(&mut self, span: Span, inst: &Rc<Inst>, c: Coord, clip: Clip, f: &Frame) -> R<(Reading, String)> {
        let st = &self.prog.streams[inst.stream];
        let same = f.inst.as_ref().is_some_and(|cur| cur.key == inst.key) && coord_key(&c) == coord_key(&f.c) && c.is_ok();
        let upto = if same { f.entry } else { st.entries.len() };
        let (r, key) = self.read_stream(inst, &c, upto, clip)?;
        if same && matches!(&r, Reading::Gap { key: k, .. } if *k == key) {
            let line = self.line(st.entries[f.entry].span);
            let r = Reading::error(span, format!("`{}` reads itself at the coordinate it is defining", st.name), format!("same coordinate, and no entry above line {line}"))
                .with_note("a read at the same coordinate sees only the entries above it");
            return Ok((r, key));
        }
        Ok((r, key))
    }

    fn read_stream(&mut self, inst: &Rc<Inst>, c: &Coord, upto: usize, clip: Clip) -> R<(Reading, String)> {
        let key = format!("{}@{}#{}", inst.key, coord_key(c), upto);
        if let Some(r) = self.memo.get(&key) {
            if let Some(execution) = &mut self.execution
                && let Some(current) = execution.current {
                    execution.calls[current].cached = true;
                }
            if let Some(upflow) = &mut self.upflow {
                let cached = upflow.memo.get(&key).copied();
                if let (Some(current), Some(cached)) = (upflow.stack.last().copied(), cached) {
                    upflow.nodes[current].cached_from = Some(cached);
                }
            }
            return Ok((r.clone(), key));
        }
        let st = &self.prog.streams[inst.stream];
        if self.active.contains(&key) {
            let at = c.as_ref().map(|p| p.to_string()).unwrap_or_else(|_| "a coordinate with no value".into());
            let r = Reading::error(st.name_span, format!("a loop at one coordinate: reading `{}` at {at} needs itself", st.name), "this stream");
            return Ok((r, key));
        }
        self.steps += 1;
        if self.budget.is_some_and(|b| self.steps > b) {
            return Err(Abort::Unfinished);
        }
        self.active.insert(key.clone());
        let out = stacker::maybe_grow(256 * 1024, 8 * 1024 * 1024, || self.winner(inst, c, upto, clip, &key));
        self.active.remove(&key);
        let r = out?;
        self.memo.insert(key.clone(), r.clone());
        Ok((r, key))
    }

    /// README VII.D: the last covering entry wins; blocks after the last covering plain value
    /// are merged per key.
    fn winner(&mut self, inst: &Rc<Inst>, c: &Coord, upto: usize, clip: Clip, key: &str) -> R<Reading> {
        let prog = self.prog;
        let st = &prog.streams[inst.stream];
        let mut layers: Vec<Layer<'p>> = Vec::new();
        for i in (0..upto).rev() {
            let entry = &st.entries[i];
            match self.covers(inst, i, c, &clip)? {
                Cov::No => continue,
                Cov::Yes(eclip) => match entry.block() {
                    Some(body) => layers.push(Layer::Block { idx: i, body, clip: eclip, span: entry.span }),
                    None if layers.is_empty() => {
                        if let Some(upflow) = &mut self.upflow
                            && let Some(node) = upflow.stack.last().copied() {
                                upflow.nodes[node].from = Some(entry.span);
                            }
                        if let (Some(execution), CScope::Range { span, .. }, Some(scope)) =
                            (&mut self.execution, &entry.scope, &eclip)
                            && let Some(current) = execution.current {
                                execution.calls[current].scope = Some(ExecutionScope {
                                    span: *span,
                                    lo: scope.lo.clone(),
                                    hi: scope.hi.clone(),
                                });
                            }
                        let frame = Frame { inst: Some(inst.clone()), c: c.clone(), entry: i, clip: eclip };
                        let (r, direct_key) = self.run(Next::Eval(&entry.value), &frame, Vec::new())?;
                        if let (Some(execution), Some(key)) = (&mut self.execution, direct_key)
                            && let Some(current) = execution.current {
                                // Argument reads precede the direct call in the same frame.
                                let direct = execution.calls[current].last_child.filter(|&child|
                                    execution.calls[child].key.as_deref() == Some(&key)
                                );
                                execution.calls[current].direct_result = direct;
                            }
                        return Ok(stamp(r, entry.span));
                    }
                    None => break,
                },
                Cov::Maybe(r) => {
                    if layers.is_empty() {
                        return Ok(r);
                    }
                    let body = entry.block();
                    layers.push(Layer::Maybe { body, reading: r });
                    if body.is_none() {
                        break;
                    }
                }
            }
        }
        if layers.is_empty() {
            // A coordinate with no value that no catcher took passes its reason through.
            if let Err(r) = c {
                return Ok(r.clone());
            }
            let at = c.as_ref().map(|p| p.to_string()).unwrap_or_else(|_| "a coordinate with no value".into());
            return Ok(Reading::Gap { stream: st.name.clone(), at, key: key.to_string() });
        }
        self.merge(&Some(inst.clone()), c, &layers)
    }

    /// Per key: the last child that covers, among the layers given latest first.
    fn merge<'b>(&mut self, inst: &Option<Rc<Inst>>, c: &Coord, layers: &[Layer<'b>]) -> R<Reading> {
        let mut keys: Vec<&str> = Vec::new();
        for l in layers.iter().rev() {
            let body = match l {
                Layer::Block { body, .. } => Some(*body),
                Layer::Maybe { body, .. } => *body,
            };
            for k in body.into_iter().flat_map(|b| b.entries.iter().filter_map(child_name)) {
                if !keys.contains(&k) {
                    keys.push(k);
                }
            }
        }
        let mut out = Vec::new();
        for k in keys {
            if let Some(r) = self.resolve_key(inst, c, k, layers)? {
                out.push((k.to_string(), r));
            }
        }
        let from = layers.iter().find_map(|l| match l {
            Layer::Block { span, .. } => Some(*span),
            Layer::Maybe { .. } => None,
        });
        Ok(Reading::Value { value: Value::Block(out), from })
    }

    fn resolve_key<'b>(&mut self, inst: &Option<Rc<Inst>>, c: &Coord, k: &str, layers: &[Layer<'b>]) -> R<Option<Reading>> {
        for l in layers {
            match l {
                Layer::Maybe { body: None, reading } => return Ok(Some(reading.clone())),
                Layer::Maybe { body: Some(b), reading } => {
                    if b.entries.iter().any(|ch| child_name(ch) == Some(k)) {
                        return Ok(Some(reading.clone()));
                    }
                }
                Layer::Block { idx, body, clip, .. } => {
                    for ch in body.entries.iter().rev().filter(|ch| child_name(ch) == Some(k)) {
                        let frame = Frame { inst: inst.clone(), c: c.clone(), entry: *idx, clip: clip.clone() };
                        match ch {
                            Entry::Keyed { value, span, .. } => {
                                let r = self.eval(value, &frame)?;
                                let r = stamp(r, *span);
                                if let Some(observation) = &mut self.observation
                                    && matches!(observation.target, Observe::Child(target) if target == *span) {
                                        observation.record(&r);
                                    }
                                return Ok(Some(r));
                            }
                            Entry::Call { name, args, span } => {
                                let start = self.upflow.as_ref().map(|upflow| upflow.nodes.len());
                                let (r, key) = self.call(*span, &name.name, name.span, args, &frame)?;
                                let own_gap = matches!((&r, &key), (Reading::Gap { key: g, .. }, Some(k)) if g == k);
                                if own_gap {
                                    self.mark_upflow_fallback(start, *span, k);
                                    continue;
                                }
                                let r = stamp(r, *span);
                                if let Some(observation) = &mut self.observation
                                    && matches!(observation.target, Observe::Child(target) if target == *span) {
                                        observation.record(&r);
                                    }
                                return Ok(Some(r));
                            }
                            Entry::Scoped { .. } => continue,
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn covers(&mut self, inst: &Rc<Inst>, i: usize, c: &Coord, clip: &Clip) -> R<Cov> {
        let st = &self.prog.streams[inst.stream];
        if let Some(upflow) = &mut self.upflow {
            upflow.coverage.push(CoverageContext { entry: st.entries[i].span, depth: upflow.stack.len(), dependencies: Vec::new() });
        }
        let result = (|| {
            let (lo, hi) = match &st.entries[i].scope {
                CScope::Catcher { .. } => return Ok(if c.is_err() { Cov::Yes(clip.clone()) } else { Cov::No }),
                CScope::Range { lo, hi, .. } => (lo, hi),
            };
            let Ok(cv) = c else { return Ok(Cov::No) };
            let frame = Frame { inst: Some(inst.clone()), c: c.clone(), entry: i, clip: clip.clone() };
            let mut unknown = None;
            let lo_p = match self.bound(lo, &frame)? {
                Ok(Some(p)) => {
                    if self.cmp(cv, &p)? == Ordering::Less {
                        return Ok(Cov::No);
                    }
                    Some(p)
                }
                Ok(None) => {
                    unknown = Some(Reading::Unknown { endpoint: lo.span });
                    None
                }
                Err(r) => return Ok(Cov::Maybe(r)),
            };
            let hi_p = match self.bound(hi, &frame)? {
                Ok(Some(p)) => {
                    if self.cmp(cv, &p)? == Ordering::Greater {
                        return Ok(Cov::No);
                    }
                    Some(p)
                }
                Ok(None) => {
                    unknown.get_or_insert(Reading::Unknown { endpoint: hi.span });
                    None
                }
                Err(r) => return Ok(Cov::Maybe(r)),
            };
            if let Some(r) = unknown {
                return Ok(Cov::Maybe(r));
            }
            let node = ClipNode { lo: lo_p.unwrap(), hi: hi_p.unwrap() };
            Ok(Cov::Yes(Some(Rc::new(node))))
        })();
        if let Some(upflow) = &mut self.upflow {
            let context = upflow.coverage.pop().expect("every coverage check has a context");
            let outcome = match &result {
                Ok(Cov::Yes(_)) => CoverageOutcome::Covers,
                Ok(Cov::No) => CoverageOutcome::DoesNotCover,
                Ok(Cov::Maybe(_)) | Err(_) => CoverageOutcome::Indeterminate,
            };
            for id in context.dependencies {
                upflow.nodes[id].coverage = Some(CoverageCheck { entry: context.entry, outcome });
            }
        }
        result
    }

    /// A scope end: `Ok(Some)` a number, `Ok(None)` no value, `Err` an error that wins.
    fn bound(&mut self, e: &Expr, f: &Frame) -> R<Result<Option<Poly>, Reading>> {
        self.bound_depth += 1;
        let reading = self.eval(e, f);
        self.bound_depth -= 1;
        Ok(match reading? {
            Reading::Value { value: Value::Sym(p), .. } => Ok(Some(p)),
            Reading::Value { .. } => Err(Reading::error(e.span, "a scope end must be a number", "a block")),
            r if r.is_no_value() => Ok(None),
            r => Err(r),
        })
    }
}
