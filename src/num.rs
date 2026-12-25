//! Numbers: exact rationals, ±∞, and approximate values from native functions.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Num {
    Exact(BigRational),
    Approx(f64),
    PosInf,
    NegInf,
}

#[derive(Clone, Debug, PartialEq)]
pub enum NumError {
    InfMinusInf,
    ZeroTimesInf,
    DivByZero,
    InfOverInf,
    NegativeRoot,
    InfPower,
    NotANumber,
}

impl fmt::Display for NumError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            NumError::InfMinusInf => "-∞ + ∞ has no meaning",
            NumError::ZeroTimesInf => "0·∞ has no meaning",
            NumError::DivByZero => "division by zero",
            NumError::InfOverInf => "∞/∞ has no meaning",
            NumError::NegativeRoot => "an even root of a negative number has no real value",
            NumError::InfPower => "this power of ∞ has no meaning",
            NumError::NotANumber => "the result is not a number",
        };
        f.write_str(s)
    }
}

impl Num {
    pub fn int(n: i64) -> Num {
        Num::Exact(BigRational::from_integer(BigInt::from(n)))
    }

    pub fn zero() -> Num {
        Num::int(0)
    }

    pub fn one() -> Num {
        Num::int(1)
    }

    /// Parses a decimal literal (`12`, `0.3`, `1e9`, `2.5e-3`) exactly.
    pub fn parse_literal(text: &str) -> Option<Num> {
        let (mantissa, exp) = match text.find(['e', 'E']) {
            Some(i) => (&text[..i], text[i + 1..].parse::<i64>().ok()?),
            None => (text, 0),
        };
        let (int_part, frac_part) = match mantissa.find('.') {
            Some(i) => (&mantissa[..i], &mantissa[i + 1..]),
            None => (mantissa, ""),
        };
        let digits = format!("{int_part}{frac_part}");
        let numer: BigInt = digits.parse().ok()?;
        let scale = exp - frac_part.len() as i64;
        let ten = BigInt::from(10);
        let r = if scale >= 0 {
            BigRational::from_integer(numer * num_traits::pow(ten, scale as usize))
        } else {
            BigRational::new(numer, num_traits::pow(ten, (-scale) as usize))
        };
        Some(Num::Exact(r))
    }

    pub fn from_f64(x: f64) -> Result<Num, NumError> {
        if x.is_nan() {
            Err(NumError::NotANumber)
        } else if x == f64::INFINITY {
            Ok(Num::PosInf)
        } else if x == f64::NEG_INFINITY {
            Ok(Num::NegInf)
        } else {
            Ok(Num::Approx(x))
        }
    }

    pub fn to_f64(&self) -> f64 {
        match self {
            Num::Exact(r) => ratio_to_f64(r),
            Num::Approx(x) => *x,
            Num::PosInf => f64::INFINITY,
            Num::NegInf => f64::NEG_INFINITY,
        }
    }

    pub fn is_exact(&self) -> bool {
        !matches!(self, Num::Approx(_))
    }

    pub fn is_infinite(&self) -> bool {
        matches!(self, Num::PosInf | Num::NegInf)
    }

    pub fn is_zero(&self) -> bool {
        match self {
            Num::Exact(r) => r.is_zero(),
            Num::Approx(x) => *x == 0.0,
            _ => false,
        }
    }

    pub fn as_exact(&self) -> Option<&BigRational> {
        match self {
            Num::Exact(r) => Some(r),
            _ => None,
        }
    }

    pub fn sign(&self) -> i8 {
        match self {
            Num::Exact(r) => {
                if r.is_zero() {
                    0
                } else if r.is_positive() {
                    1
                } else {
                    -1
                }
            }
            Num::Approx(x) => {
                if *x == 0.0 {
                    0
                } else if *x > 0.0 {
                    1
                } else {
                    -1
                }
            }
            Num::PosInf => 1,
            Num::NegInf => -1,
        }
    }

    fn inf_of_sign(s: i8) -> Num {
        if s >= 0 { Num::PosInf } else { Num::NegInf }
    }

    pub fn neg(&self) -> Num {
        match self {
            Num::Exact(r) => Num::Exact(-r),
            Num::Approx(x) => Num::Approx(-x),
            Num::PosInf => Num::NegInf,
            Num::NegInf => Num::PosInf,
        }
    }

    pub fn add(&self, o: &Num) -> Result<Num, NumError> {
        match (self, o) {
            (Num::PosInf, Num::NegInf) | (Num::NegInf, Num::PosInf) => Err(NumError::InfMinusInf),
            (Num::PosInf, _) | (_, Num::PosInf) => Ok(Num::PosInf),
            (Num::NegInf, _) | (_, Num::NegInf) => Ok(Num::NegInf),
            (Num::Exact(a), Num::Exact(b)) => Ok(Num::Exact(a + b)),
            _ => Num::from_f64(self.to_f64() + o.to_f64()),
        }
    }

    pub fn sub(&self, o: &Num) -> Result<Num, NumError> {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &Num) -> Result<Num, NumError> {
        if self.is_infinite() || o.is_infinite() {
            let s = self.sign() * o.sign();
            if s == 0 {
                return Err(NumError::ZeroTimesInf);
            }
            return Ok(Num::inf_of_sign(s));
        }
        match (self, o) {
            (Num::Exact(a), Num::Exact(b)) => Ok(Num::Exact(a * b)),
            _ => Num::from_f64(self.to_f64() * o.to_f64()),
        }
    }

    pub fn div(&self, o: &Num) -> Result<Num, NumError> {
        if o.is_zero() {
            return Err(NumError::DivByZero);
        }
        match (self.is_infinite(), o.is_infinite()) {
            (true, true) => Err(NumError::InfOverInf),
            (true, false) => Ok(Num::inf_of_sign(self.sign() * o.sign())),
            (false, true) => Ok(Num::zero()),
            (false, false) => match (self, o) {
                (Num::Exact(a), Num::Exact(b)) => Ok(Num::Exact(a / b)),
                _ => Num::from_f64(self.to_f64() / o.to_f64()),
            },
        }
    }

    /// Powers stay exact when the result is rational: integer exponents always,
    /// fractional exponents when the root is exact.
    pub fn pow(&self, e: &Num) -> Result<Num, NumError> {
        if self.is_infinite() || e.is_infinite() {
            return self.pow_inf(e);
        }
        if let (Num::Exact(b), Num::Exact(x)) = (self, e) {
            if x.is_integer() {
                return exact_int_pow(b, x.numer());
            }
            if let Some(q) = x.denom().to_u32() {
                if b.is_negative() && q % 2 == 0 {
                    return Err(NumError::NegativeRoot);
                }
                if let Some(root) = exact_root(b, q) {
                    return exact_int_pow(&root, x.numer());
                }
            }
        }
        let (b, x) = (self.to_f64(), e.to_f64());
        if b < 0.0 && x.fract() != 0.0 {
            return Err(NumError::NegativeRoot);
        }
        if b == 0.0 && x < 0.0 {
            return Err(NumError::DivByZero);
        }
        Num::from_f64(b.powf(x))
    }

    fn pow_inf(&self, e: &Num) -> Result<Num, NumError> {
        match (self, e) {
            (Num::PosInf, _) if e.sign() > 0 => Ok(Num::PosInf),
            (Num::PosInf, _) if e.sign() < 0 => Ok(Num::zero()),
            (Num::NegInf, Num::Exact(x)) if x.is_integer() && x.is_positive() => {
                if x.numer().is_even() { Ok(Num::PosInf) } else { Ok(Num::NegInf) }
            }
            (Num::NegInf, Num::Exact(x)) if x.is_integer() && x.is_negative() => Ok(Num::zero()),
            _ => Err(NumError::InfPower),
        }
    }

    pub fn cmp_num(&self, o: &Num) -> Ordering {
        match (self, o) {
            (Num::Exact(a), Num::Exact(b)) => a.cmp(b),
            (Num::PosInf, Num::PosInf) | (Num::NegInf, Num::NegInf) => Ordering::Equal,
            (Num::PosInf, _) | (_, Num::NegInf) => Ordering::Greater,
            (Num::NegInf, _) | (_, Num::PosInf) => Ordering::Less,
            _ => self.to_f64().partial_cmp(&o.to_f64()).unwrap_or(Ordering::Equal),
        }
    }

    pub fn min(a: &Num, b: &Num) -> Num {
        if a.cmp_num(b) == Ordering::Greater { b.clone() } else { a.clone() }
    }

    pub fn max(a: &Num, b: &Num) -> Num {
        if a.cmp_num(b) == Ordering::Less { b.clone() } else { a.clone() }
    }

    /// Canonical text, used for memo keys and machine output: `3/2`, `-4`, `~0.1`, `inf`.
    pub fn key(&self) -> String {
        match self {
            Num::Exact(r) => r.to_string(),
            Num::Approx(x) => format!("~{x:?}"),
            Num::PosInf => "inf".into(),
            Num::NegInf => "-inf".into(),
        }
    }

    /// A decimal rendering for people: exact when the decimal terminates.
    pub fn decimal(&self) -> String {
        match self {
            Num::Exact(r) => exact_decimal(r).unwrap_or_else(|| format_f64(ratio_to_f64(r))),
            Num::Approx(x) => format_f64(*x),
            Num::PosInf => "∞".into(),
            Num::NegInf => "-∞".into(),
        }
    }
}

impl fmt::Display for Num {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Num::Exact(r) => {
                if r.is_integer() {
                    write!(f, "{}", r.numer())
                } else if let Some(d) = exact_decimal(r).filter(|d| d.len() <= 12) {
                    f.write_str(&d)
                } else {
                    write!(f, "{}/{}", r.numer(), r.denom())
                }
            }
            Num::Approx(x) => write!(f, "≈{}", format_f64(*x)),
            Num::PosInf => f.write_str("∞"),
            Num::NegInf => f.write_str("-∞"),
        }
    }
}

fn format_f64(x: f64) -> String {
    if x.is_finite() && x.fract() == 0.0 && x.abs() < 1e15 {
        format!("{}", x as i64)
    } else {
        let s = format!("{x}");
        if s.len() > 14 { format!("{x:.6e}") } else { s }
    }
}

fn ratio_to_f64(r: &BigRational) -> f64 {
    if let (Some(n), Some(d)) = (r.numer().to_f64(), r.denom().to_f64()) {
        if n.is_finite() && d.is_finite() && d != 0.0 {
            return n / d;
        }
    }
    let shift = r.numer().bits() as i64 - r.denom().bits() as i64;
    let scaled = if shift > 0 {
        r / BigRational::from_integer(BigInt::one() << (shift as usize))
    } else {
        r * BigRational::from_integer(BigInt::one() << ((-shift) as usize))
    };
    let base = scaled.numer().to_f64().unwrap_or(0.0) / scaled.denom().to_f64().unwrap_or(1.0);
    base * 2f64.powi(shift as i32)
}

/// Terminating decimal expansion when the denominator has only factors 2 and 5.
fn exact_decimal(r: &BigRational) -> Option<String> {
    let mut d = r.denom().clone();
    let two = BigInt::from(2);
    let five = BigInt::from(5);
    let (mut twos, mut fives) = (0usize, 0usize);
    while (&d % &two).is_zero() {
        d /= &two;
        twos += 1;
    }
    while (&d % &five).is_zero() {
        d /= &five;
        fives += 1;
    }
    if !d.is_one() {
        return None;
    }
    let places = twos.max(fives);
    let scale = num_traits::pow(BigInt::from(10), places);
    let scaled = (r * BigRational::from_integer(scale)).to_integer();
    let neg = scaled.is_negative();
    let digits = scaled.abs().to_string();
    let sign = if neg { "-" } else { "" };
    if places == 0 {
        return Some(format!("{sign}{digits}"));
    }
    let padded = format!("{digits:0>width$}", width = places + 1);
    let (ip, fp) = padded.split_at(padded.len() - places);
    Some(format!("{sign}{ip}.{fp}"))
}

fn exact_int_pow(b: &BigRational, e: &BigInt) -> Result<Num, NumError> {
    if b.is_zero() && e.is_negative() {
        return Err(NumError::DivByZero);
    }
    let Some(n) = e.abs().to_u32() else {
        let x = ratio_to_f64(b).powf(e.to_f64().unwrap_or(f64::NAN));
        return Num::from_f64(x);
    };
    let p = num_traits::pow(b.clone(), n as usize);
    Ok(Num::Exact(if e.is_negative() { p.recip() } else { p }))
}

fn exact_root(b: &BigRational, q: u32) -> Option<BigRational> {
    let n = int_root(&b.numer().abs(), q)?;
    let d = int_root(b.denom(), q)?;
    let r = BigRational::new(n, d);
    Some(if b.is_negative() { -r } else { r })
}

fn int_root(x: &BigInt, q: u32) -> Option<BigInt> {
    let r = x.nth_root(q);
    if num_traits::pow(r.clone(), q as usize) == *x { Some(r) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> Num {
        Num::parse_literal(s).unwrap()
    }

    #[test]
    fn decimal_literals_are_exact() {
        assert_eq!(n("0.1").add(&n("0.2")).unwrap(), n("0.3"));
        assert_eq!(n("2.5e-3").key(), "1/400");
        assert_eq!(n("1e9").key(), "1000000000");
    }

    #[test]
    fn infinity_rules() {
        assert_eq!(n("5").add(&Num::PosInf).unwrap(), Num::PosInf);
        assert_eq!(Num::NegInf.add(&Num::PosInf), Err(NumError::InfMinusInf));
        assert_eq!(Num::zero().mul(&Num::PosInf), Err(NumError::ZeroTimesInf));
        assert_eq!(n("1").div(&Num::zero()), Err(NumError::DivByZero));
    }

    #[test]
    fn fractional_powers_stay_exact_when_rational() {
        assert_eq!(n("9").pow(&n("0.5")).unwrap(), n("3"));
        assert_eq!(n("2.25").pow(&n("0.5")).unwrap(), n("1.5"));
        assert!(!n("2").pow(&n("0.5")).unwrap().is_exact());
        assert_eq!(n("-4").pow(&n("0.5")), Err(NumError::NegativeRoot));
    }

    #[test]
    fn display() {
        assert_eq!(n("3.675").to_string(), "3.675");
        assert_eq!(Num::Exact(BigRational::new(1.into(), 3.into())).to_string(), "1/3");
        assert_eq!(n("8967").div(&n("81920000000")).unwrap().decimal(), "0.00000010946044921875");
    }
}
