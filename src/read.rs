//! Reading: which entry wins at a coordinate (README VII.D). Values are exact; every value keeps
//! the line that supplied it; a comparison against a free name splits the reading into cases.

use crate::ast::{BinOp, Body, Entry, Expr, ExprKind, Span};
use crate::desugar::{CScope, Program, RESERVED};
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
}

struct Inst {
    stream: usize,
    args: Vec<Arg>,
    key: String,
}

/// The scopes a value is clipped by, innermost first. Only `progress` looks at them.
struct ClipNode {
    lo: Poly,
    hi: Poly,
    parent: Clip,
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

const NATIVES: [&str; 4] = ["exp", "sin", "cos", "sqrt"];

pub struct Reader<'p> {
    prog: &'p Program,
    budget: Option<u64>,
    steps: u64,
    needs_clip: Vec<bool>,
    memo: HashMap<String, Reading>,
    active: HashSet<String>,
    assume: BTreeMap<String, Interval>,
}

/// Reads `query` at coordinate `at`. The host supplies the step budget; `None` means unbounded.
pub fn read(prog: &Program, query: &Expr, at: &Num, budget: Option<u64>) -> Reading {
    let needs_clip = needs_clip(prog);
    let mut work = vec![BTreeMap::new()];
    let mut cases: Vec<(BTreeMap<String, Interval>, Reading)> = Vec::new();
    let mut steps = 0;
    while let Some(assume) = work.pop() {
        let mut r = Reader {
            prog,
            budget,
            steps,
            needs_clip: needs_clip.clone(),
            memo: HashMap::new(),
            active: HashSet::new(),
            assume: assume.clone(),
        };
        let top = Frame { inst: None, c: Ok(Poly::num(at.clone())), entry: 0, clip: None };
        let out = r.eval(query, &top);
        steps = r.steps;
        match out {
            Ok(reading) => cases.push((assume, reading)),
            Err(Abort::Split { atom, at }) => {
                let current = assume.get(&atom).cloned().unwrap_or_else(Interval::all);
                for part in current.split(&at).into_iter().rev() {
                    let mut next = assume.clone();
                    next.insert(atom.clone(), part);
                    work.push(next);
                }
            }
            Err(Abort::Depends(names)) => cases.push((assume, Reading::Depends(names))),
            Err(Abort::Unfinished) => return Reading::Unfinished { steps },
        }
    }
    merge_cases(cases)
}

fn merge_cases(mut cases: Vec<(BTreeMap<String, Interval>, Reading)>) -> Reading {
    let mut merged = true;
    while merged {
        merged = false;
        for i in 0..cases.len().saturating_sub(1) {
            let (a, b) = (&cases[i], &cases[i + 1]);
            if a.1.key() != b.1.key() || a.0.len() != b.0.len() {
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

/// Streams whose readings can depend on the scopes they are clipped by: those that use
/// `progress`, or call a stream with inputs that does, or call one of their own inputs.
fn needs_clip(prog: &Program) -> Vec<bool> {
    let calls: Vec<(bool, Vec<String>)> = prog
        .streams
        .iter()
        .map(|s| {
            let mut uses = false;
            let mut names = Vec::new();
            for e in &s.entries {
                for x in [&e.value].into_iter().chain(match &e.scope {
                    CScope::Range { lo, hi, .. } => vec![lo, hi],
                    CScope::Catcher { .. } => vec![],
                }) {
                    collect(x, &mut uses, &mut names);
                }
            }
            (uses, names)
        })
        .collect();
    let mut needs: Vec<bool> = calls.iter().map(|(u, _)| *u).collect();
    loop {
        let mut changed = false;
        for (i, (_, names)) in calls.iter().enumerate() {
            if needs[i] {
                continue;
            }
            let s = &prog.streams[i];
            let hit = names.iter().any(|n| {
                s.params.iter().any(|p| &p.name == n)
                    || prog.index.get(n).is_some_and(|&j| needs[j] && !prog.streams[j].params.is_empty())
            });
            if hit {
                needs[i] = true;
                changed = true;
            }
        }
        if !changed {
            return needs;
        }
    }
}

fn collect(e: &Expr, uses: &mut bool, names: &mut Vec<String>) {
    e.walk(&mut |x| match &x.kind {
        ExprKind::Name(n) if n == "progress" => *uses = true,
        ExprKind::Call(c, _) => {
            if let ExprKind::Name(n) = &c.kind {
                names.push(n.clone());
            }
        }
        ExprKind::Block(b) => {
            for ch in &b.entries {
                if let Entry::Call { name, .. } = ch {
                    names.push(name.name.clone());
                }
            }
        }
        _ => {}
    });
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
    src[..offset.min(src.len())].bytes().filter(|&b| b == b'\n').count() + 1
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
        match &e.kind {
            ExprKind::Num(n) => Ok(Reading::value(Poly::num(n.clone()))),
            ExprKind::Inf => Ok(Reading::value(Poly::num(Num::PosInf))),
            ExprKind::Undefined => Ok(Reading::Undefined { from: e.span }),
            ExprKind::Error | ExprKind::Path(..) => Ok(Reading::error(e.span, "this value did not parse", "")),
            ExprKind::Paren(x) | ExprKind::Tag(x, _) => self.eval(x, f),
            ExprKind::Neg(x) => {
                let r = self.eval(x, f)?;
                Ok(match self.number(x, r) {
                    Ok(p) => Reading::value(p.neg()),
                    Err(r) => r,
                })
            }
            ExprKind::Bin(op, a, b) => {
                let ra = self.eval(a, f)?;
                let pa = match self.number(a, ra) {
                    Ok(p) => p,
                    Err(r) => return Ok(r),
                };
                let rb = self.eval(b, f)?;
                let pb = match self.number(b, rb) {
                    Ok(p) => p,
                    Err(r) => return Ok(r),
                };
                let out = match op {
                    BinOp::Add => pa.add(&pb),
                    BinOp::Sub => pa.sub(&pb),
                    BinOp::Mul => pa.mul(&pb),
                    BinOp::Div => pa.div(&pb),
                    BinOp::Pow => pa.pow(&pb),
                };
                Ok(match out {
                    Ok(p) => Reading::value(p),
                    Err(SymError::Num(n)) => {
                        Reading::error(e.span, format!("`{}` has no meaning", self.text(e.span)), "no value").with_note(n.to_string())
                    }
                    Err(s) => Reading::error(e.span, s.to_string(), "no value"),
                })
            }
            ExprKind::Name(n) => self.name(e, n, f),
            ExprKind::Call(callee, args) => {
                let ExprKind::Name(n) = &callee.kind else {
                    return Ok(Reading::error(callee.span, "only a name can be called", "not a name"));
                };
                Ok(self.call(e.span, n, callee.span, args, f)?.0)
            }
            ExprKind::Block(body) => {
                let layer = Layer::Block { idx: f.entry, body, clip: f.clip.clone(), span: e.span };
                let inst = f.inst.clone();
                self.merge(&inst, &f.c, &[layer])
            }
        }
    }

    /// The number inside a reading, or the reading that explains why there is none.
    fn number(&self, operand: &Expr, r: Reading) -> Result<Poly, Reading> {
        match r {
            Reading::Value { value: Value::Sym(p), .. } => Ok(p),
            Reading::Value { value: Value::Block(_), .. } => Err(Reading::error(
                operand.span,
                format!("`{}` is a block, and arithmetic needs a number", self.text(operand.span)),
                "a block",
            )),
            r if r.is_no_value() => {
                let why = self.why(&r);
                Err(Reading::error(operand.span, format!("`{}` has no value here", self.text(operand.span)), "no value")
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

    fn name(&mut self, e: &Expr, n: &str, f: &Frame) -> R<Reading> {
        if n == "t" {
            return Ok(match &f.c {
                Ok(p) => Reading::value(p.clone()),
                Err(r) => r.clone(),
            });
        }
        if n == "progress" {
            return self.progress(e, f);
        }
        if let Some(arg) = self.param(f, n) {
            return match arg.clone() {
                Arg::Val(r) => Ok(r),
                Arg::Stream(s) => Ok(self.call_stream(e.span, s, &[], f)?.0),
            };
        }
        if let Some(&s) = self.prog.index.get(n) {
            return Ok(self.call_stream(e.span, s, &[], f)?.0);
        }
        Ok(Reading::value(self.atom(n)))
    }

    fn progress(&mut self, e: &Expr, f: &Frame) -> R<Reading> {
        let c = match &f.c {
            Ok(c) => c.clone(),
            Err(r) => return Ok(r.clone()),
        };
        let (mut lo, mut hi) = (Poly::num(Num::NegInf), Poly::num(Num::PosInf));
        let mut node = f.clip.clone();
        while let Some(n) = node {
            if self.cmp(&n.lo, &lo)? == Ordering::Greater {
                lo = n.lo.clone();
            }
            if self.cmp(&n.hi, &hi)? == Ordering::Less {
                hi = n.hi.clone();
            }
            node = n.parent.clone();
        }
        let infinite = |p: &Poly| p.as_num().is_some_and(|n| n.is_infinite());
        if infinite(&lo) || infinite(&hi) {
            return Ok(Reading::error(e.span, "`progress` needs a finite scope", "the enclosing scope is infinite"));
        }
        if self.cmp(&lo, &hi)? == Ordering::Equal {
            return Ok(Reading::error(e.span, "`progress` has no meaning in a point scope", "the enclosing scope is a point"));
        }
        let out = c.sub(&lo).and_then(|d| hi.sub(&lo).and_then(|w| d.div(&w)));
        Ok(match out {
            Ok(p) => Reading::value(p),
            Err(err) => Reading::error(e.span, err.to_string(), "progress"),
        })
    }

    /// A call by name. Returns the reading, and the memo key of the instance read when it was one.
    fn call(&mut self, span: Span, n: &str, name_span: Span, args: &[Expr], f: &Frame) -> R<(Reading, Option<String>)> {
        if RESERVED.contains(&n) {
            return Ok((
                Reading::error(name_span, format!("`{n}` cannot be called"), "parentheses after a name always mean a call")
                    .with_note(format!("to multiply, write `{n}*(…)`")),
                None,
            ));
        }
        if let Some(arg) = self.param(f, n) {
            return match arg.clone() {
                Arg::Stream(s) => self.call_stream(span, s, args, f),
                Arg::Val(_) => {
                    let inner: Vec<&str> = args.iter().map(|a| self.text(a.span)).collect();
                    Ok((
                        Reading::error(span, format!("`{n}` is a number and cannot be called"), "parentheses after a name always mean a call")
                            .with_note(format!("to multiply, write `{n}*({})`", inner.join(", "))),
                        None,
                    ))
                }
            };
        }
        if let Some(&s) = self.prog.index.get(n) {
            return self.call_stream(span, s, args, f);
        }
        let mut parts = Vec::new();
        for a in args {
            if let ExprKind::Name(m) = &a.kind
                && (self.prog.index.contains_key(m) || matches!(self.param(f, m), Some(Arg::Stream(_))))
            {
                parts.push(m.clone());
                continue;
            }
            let r = self.eval(a, f)?;
            match r {
                Reading::Value { value: Value::Sym(p), .. } => parts.push(p.to_string()),
                Reading::Value { .. } => {
                    return Ok((Reading::error(a.span, format!("`{n}` cannot take a block"), "a block"), None));
                }
                r => return Ok((r, None)),
            }
        }
        if NATIVES.contains(&n) && parts.len() == 1 {
            return Ok((self.native(span, n, &parts, args, f)?, None));
        }
        Ok((Reading::value(self.atom(&format!("{n}({})", parts.join(", ")))), None))
    }

    /// `exp`, `sin`, `cos` and `sqrt`, approximate, unless a stream of the same name is defined.
    fn native(&mut self, span: Span, n: &str, parts: &[String], args: &[Expr], f: &Frame) -> R<Reading> {
        let r = self.eval(&args[0], f)?;
        let Some(x) = r.as_num() else {
            return Ok(Reading::value(self.atom(&format!("{n}({})", parts[0]))));
        };
        let v = x.to_f64();
        let y = match n {
            "exp" => v.exp(),
            "sin" => v.sin(),
            "cos" => v.cos(),
            _ => {
                if v < 0.0 {
                    return Ok(Reading::error(span, "the square root of a negative number has no real value", "no value"));
                }
                v.sqrt()
            }
        };
        Ok(match Num::from_f64(y) {
            Ok(y) => Reading::value(Poly::num(y)),
            Err(e) => Reading::error(span, e.to_string(), "no value"),
        })
    }

    fn call_stream(&mut self, span: Span, s: usize, args: &[Expr], f: &Frame) -> R<(Reading, Option<String>)> {
        let prog = self.prog;
        let st = &prog.streams[s];
        if st.params.is_empty() {
            let c: Coord = match args {
                [] => f.c.clone(),
                [a] => match self.eval(a, f)? {
                    Reading::Value { value: Value::Sym(p), .. } => Ok(p),
                    Reading::Value { .. } => {
                        return Ok((Reading::error(a.span, "a coordinate must be a number", "a block"), None));
                    }
                    r if r.is_no_value() => Err(r),
                    r => return Ok((r, None)),
                },
                _ => {
                    return Ok((
                        Reading::error(span, format!("`{}` has no inputs, so it is read at one coordinate", st.name), "more than one coordinate")
                            .with_note(format!("read it as `{}(2_t)`", st.name)),
                        None,
                    ));
                }
            };
            let inst = Rc::new(Inst { stream: s, args: Vec::new(), key: st.name.clone() });
            let (r, key) = self.read_inst(span, &inst, c, None, f)?;
            return Ok((r, Some(key)));
        }
        if args.len() != st.params.len() {
            let msg = if args.is_empty() {
                format!("`{}` has inputs, so it is read by calling it", st.name)
            } else {
                format!("`{}` takes {} inputs, but this call gives {}", st.name, st.params.len(), args.len())
            };
            return Ok((Reading::error(span, msg, "wrong number of inputs"), None));
        }
        let mut vals = Vec::new();
        for a in args {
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
            let r = self.eval(a, f)?;
            if matches!(r, Reading::Error(_)) {
                return Ok((r, None));
            }
            vals.push(Arg::Val(r));
        }
        let key = format!(
            "{}({})",
            st.name,
            vals.iter()
                .map(|v| match v {
                    Arg::Val(r) => r.key(),
                    Arg::Stream(t) => format!("&{}", prog.streams[*t].name),
                })
                .collect::<Vec<_>>()
                .join(",")
        );
        let inst = Rc::new(Inst { stream: s, args: vals, key });
        let (r, key) = self.read_inst(span, &inst, f.c.clone(), f.clip.clone(), f)?;
        Ok((r, Some(key)))
    }

    fn read_inst(&mut self, span: Span, inst: &Rc<Inst>, c: Coord, clip: Clip, f: &Frame) -> R<(Reading, String)> {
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
        let mut key = format!("{}@{}#{}", inst.key, coord_key(c), upto);
        if self.needs_clip[inst.stream] {
            let mut node = clip.clone();
            while let Some(n) = node {
                key.push_str(&format!("|{}..{}", n.lo.key(), n.hi.key()));
                node = n.parent.clone();
            }
        }
        if let Some(r) = self.memo.get(&key) {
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
                        let frame = Frame { inst: Some(inst.clone()), c: c.clone(), entry: i, clip: eclip };
                        let r = self.eval(&entry.value, &frame)?;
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
                                return Ok(Some(stamp(r, *span)));
                            }
                            Entry::Call { name, args, span } => {
                                let (r, key) = self.call(*span, &name.name, name.span, args, &frame)?;
                                let own_gap = matches!((&r, &key), (Reading::Gap { key: g, .. }, Some(k)) if g == k);
                                if own_gap {
                                    continue;
                                }
                                return Ok(Some(stamp(r, *span)));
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
        let node = ClipNode { lo: lo_p.unwrap(), hi: hi_p.unwrap(), parent: clip.clone() };
        Ok(Cov::Yes(Some(Rc::new(node))))
    }

    /// A scope end: `Ok(Some)` a number, `Ok(None)` no value, `Err` an error that wins.
    fn bound(&mut self, e: &Expr, f: &Frame) -> R<Result<Option<Poly>, Reading>> {
        Ok(match self.eval(e, f)? {
            Reading::Value { value: Value::Sym(p), .. } => Ok(Some(p)),
            Reading::Value { .. } => Err(Reading::error(e.span, "a scope end must be a number", "a block")),
            r if r.is_no_value() => Ok(None),
            r => Err(r),
        })
    }
}
