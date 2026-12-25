//! Symbolic values: polynomials with exact coefficients over atoms. An atom is a free name, a
//! symbolic application such as `alt(5)`, or an expression with no simpler form, such as `(x^2)^0.5`.
//! Exponents may be negative, so units cancel: `(3*m/s)*(2*s)` is `6*m`.

use crate::num::{Num, NumError};
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum SymError {
    Num(NumError),
    /// `inf` times a symbol: its sign decides between `inf` and `-inf`.
    InfSign(String),
}

impl fmt::Display for SymError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SymError::Num(e) => e.fmt(f),
            SymError::InfSign(s) => write!(f, "the sign of `{s}` decides whether this is inf or -inf"),
        }
    }
}

impl From<NumError> for SymError {
    fn from(e: NumError) -> Self {
        SymError::Num(e)
    }
}

/// A product of atoms with integer exponents, sorted by atom, with no zero exponents.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Mono(Vec<(String, i64)>);

impl Mono {
    fn atom(a: &str, n: i64) -> Mono {
        Mono(vec![(a.to_string(), n)])
    }

    fn is_one(&self) -> bool {
        self.0.is_empty()
    }

    fn mul(&self, o: &Mono) -> Mono {
        let mut m: BTreeMap<&str, i64> = BTreeMap::new();
        for (a, n) in self.0.iter().chain(&o.0) {
            *m.entry(a).or_default() += n;
        }
        Mono(m.into_iter().filter(|(_, n)| *n != 0).map(|(a, n)| (a.to_string(), n)).collect())
    }

    fn pow(&self, k: i64) -> Mono {
        Mono(self.0.iter().map(|(a, n)| (a.clone(), n * k)).collect())
    }
}

impl fmt::Display for Mono {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, (a, n)) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str("*")?;
            }
            f.write_str(a)?;
            if *n != 1 {
                write!(f, "^{n}")?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Poly {
    terms: BTreeMap<Mono, Num>,
}

impl Poly {
    pub fn num(n: Num) -> Poly {
        let mut terms = BTreeMap::new();
        if !n.is_zero() {
            terms.insert(Mono::default(), n);
        }
        Poly { terms }
    }

    pub fn atom(a: &str) -> Poly {
        Poly::atom_pow(a, 1)
    }

    fn atom_pow(a: &str, n: i64) -> Poly {
        let mut terms = BTreeMap::new();
        terms.insert(Mono::atom(a, n), Num::one());
        Poly { terms }
    }

    pub fn as_num(&self) -> Option<Num> {
        match self.terms.len() {
            0 => Some(Num::zero()),
            1 => self.terms.get(&Mono::default()).cloned(),
            _ => None,
        }
    }

    pub fn is_symbolic(&self) -> bool {
        self.as_num().is_none()
    }

    fn inf(&self) -> Option<Num> {
        self.as_num().filter(|n| n.is_infinite())
    }

    /// Drops zero terms; a constant infinity absorbs every finite symbol.
    fn normalize(mut self) -> Poly {
        self.terms.retain(|_, c| !c.is_zero());
        if let Some(c) = self.terms.get(&Mono::default()).filter(|c| c.is_infinite()).cloned() {
            return Poly::num(c);
        }
        self
    }

    pub fn add(&self, o: &Poly) -> Result<Poly, SymError> {
        let mut terms = self.terms.clone();
        for (m, c) in &o.terms {
            let sum = match terms.get(m) {
                Some(a) => a.add(c)?,
                None => c.clone(),
            };
            terms.insert(m.clone(), sum);
        }
        Ok(Poly { terms }.normalize())
    }

    pub fn neg(&self) -> Poly {
        Poly { terms: self.terms.iter().map(|(m, c)| (m.clone(), c.neg())).collect() }
    }

    pub fn sub(&self, o: &Poly) -> Result<Poly, SymError> {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &Poly) -> Result<Poly, SymError> {
        if let (Some(a), Some(b)) = (self.as_num(), o.as_num()) {
            return Ok(Poly::num(a.mul(&b)?));
        }
        if self.inf().is_some() {
            return Err(SymError::InfSign(o.to_string()));
        }
        if o.inf().is_some() {
            return Err(SymError::InfSign(self.to_string()));
        }
        let mut out = Poly::default();
        for (ma, ca) in &self.terms {
            for (mb, cb) in &o.terms {
                let mut t = BTreeMap::new();
                t.insert(ma.mul(mb), ca.mul(cb)?);
                out = out.add(&Poly { terms: t })?;
            }
        }
        Ok(out)
    }

    pub fn div(&self, o: &Poly) -> Result<Poly, SymError> {
        if let Some(n) = o.as_num() {
            if let Some(m) = self.as_num() {
                return Ok(Poly::num(m.div(&n)?));
            }
            let mut terms = BTreeMap::new();
            for (m, c) in &self.terms {
                terms.insert(m.clone(), c.div(&n)?);
            }
            return Ok(Poly { terms }.normalize());
        }
        if o.terms.len() == 1 {
            let (m, c) = o.terms.iter().next().unwrap();
            let mut inv = BTreeMap::new();
            inv.insert(m.pow(-1), Num::one().div(c)?);
            return self.mul(&Poly { terms: inv });
        }
        self.mul(&Poly::atom_pow(&format!("({o})"), -1))
    }

    pub fn pow(&self, e: &Poly) -> Result<Poly, SymError> {
        let Some(n) = e.as_num() else {
            return Ok(Poly::atom(&format!("({self})^({e})")));
        };
        if let Some(b) = self.as_num() {
            return Ok(Poly::num(b.pow(&n)?));
        }
        let k = n.as_exact().filter(|r| r.is_integer()).and_then(|r| i64::try_from(r.numer().clone()).ok());
        let Some(k) = k else {
            return Ok(Poly::atom(&format!("({self})^{n}")));
        };
        if self.terms.len() == 1 {
            let (m, c) = self.terms.iter().next().unwrap();
            let mut t = BTreeMap::new();
            t.insert(m.pow(k), c.pow(&n)?);
            return Ok(Poly { terms: t }.normalize());
        }
        if !(0..=64).contains(&k) {
            return Ok(Poly::atom_pow(&format!("({self})"), k));
        }
        let mut out = Poly::num(Num::one());
        for _ in 0..k {
            out = out.mul(self)?;
        }
        Ok(out)
    }

    /// `α + β·a` for a single atom `a`, with finite β ≠ 0.
    pub fn linear(&self) -> Option<(Num, Num, String)> {
        let alpha = self.terms.get(&Mono::default()).cloned().unwrap_or_else(Num::zero);
        let mut rest = self.terms.iter().filter(|(m, _)| !m.is_one());
        let (m, beta) = rest.next()?;
        if rest.next().is_some() || m.0.len() != 1 || m.0[0].1 != 1 || beta.is_infinite() {
            return None;
        }
        Some((alpha, beta.clone(), m.0[0].0.clone()))
    }

    pub fn atoms(&self) -> Vec<String> {
        let mut v: Vec<String> = self.terms.keys().flat_map(|m| m.0.iter().map(|(a, _)| a.clone())).collect();
        v.sort();
        v.dedup();
        v
    }

    /// Canonical text for memo keys: exact coefficients, never rounded.
    pub fn key(&self) -> String {
        self.render(|c| c.key())
    }

    fn render(&self, coef: impl Fn(&Num) -> String) -> String {
        let mut parts: Vec<String> = Vec::new();
        let constant = self.terms.get(&Mono::default());
        for (m, c) in self.terms.iter().filter(|(m, _)| !m.is_one()) {
            let s = if *c == Num::one() {
                m.to_string()
            } else if *c == Num::one().neg() {
                format!("-{m}")
            } else {
                format!("{}*{m}", coef(c))
            };
            parts.push(s);
        }
        if let Some(c) = constant {
            parts.push(coef(c));
        }
        if parts.is_empty() {
            return "0".into();
        }
        let mut out = parts[0].clone();
        for p in &parts[1..] {
            match p.strip_prefix('-') {
                Some(rest) => {
                    out.push_str(" - ");
                    out.push_str(rest);
                }
                None => {
                    out.push_str(" + ");
                    out.push_str(p);
                }
            }
        }
        out
    }
}

impl fmt::Display for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.render(|c| c.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> Poly {
        Poly::num(Num::parse_literal(s).unwrap())
    }

    fn a(s: &str) -> Poly {
        Poly::atom(s)
    }

    #[test]
    fn units_cancel() {
        let speed = n("3").mul(&a("m")).unwrap().div(&a("s")).unwrap();
        let d = speed.mul(&n("2").mul(&a("s")).unwrap()).unwrap();
        assert_eq!(d.to_string(), "6*m");
    }

    #[test]
    fn unlike_units_stay_as_written() {
        let s = n("3").mul(&a("m")).unwrap().add(&n("2").mul(&a("s")).unwrap()).unwrap();
        assert_eq!(s.to_string(), "3*m + 2*s");
    }

    #[test]
    fn a_conversion_combines_like_terms() {
        let lbf = n("4.448222").mul(&a("N")).unwrap();
        let ns = a("N").mul(&a("s")).unwrap();
        let x = n("10").mul(&lbf).unwrap().mul(&a("s")).unwrap().add(&n("5").mul(&ns).unwrap()).unwrap();
        assert_eq!(x.to_string(), "49.48222*N*s");
    }

    #[test]
    fn a_fractional_power_of_a_symbol_stays_opaque() {
        let x2 = a("x").pow(&n("2")).unwrap();
        assert_eq!(x2.pow(&n("0.5")).unwrap().to_string(), "(x^2)^0.5");
        assert_eq!(n("9").pow(&n("0.5")).unwrap().to_string(), "3");
    }

    #[test]
    fn infinity_absorbs_finite_symbols() {
        let x = a("x").add(&Poly::num(Num::PosInf)).unwrap();
        assert_eq!(x.as_num(), Some(Num::PosInf));
        assert!(a("x").mul(&Poly::num(Num::PosInf)).is_err());
    }

    #[test]
    fn linear_forms() {
        let p = n("3").sub(&a("drop")).unwrap();
        let (alpha, beta, atom) = p.linear().unwrap();
        assert_eq!((alpha, beta, atom.as_str()), (Num::int(3), Num::int(-1), "drop"));
        assert!(a("x").mul(&a("x")).unwrap().linear().is_none());
    }
}
