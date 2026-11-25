///|
/// Infinitesimal-extended rational number `real + eps * δ` where `δ > 0`
/// is strictly smaller than every positive rational.
///
/// Used by Dutertre–de Moura Dual Simplex to handle strict inequalities
/// (`x < c` becomes `x <= c - δ`, `x > c` becomes `x >= c + δ`) without
/// loss of soundness or precision.
#derive(Debug)
pub struct DeltaRational {
  real : Rational
  eps : Rational
}

///|
pub fn DeltaRational::new(real : Rational, eps : Rational) -> DeltaRational {
  { real, eps, }
}

///|
pub fn DeltaRational::from_rational(r : Rational) -> DeltaRational {
  { real: r, eps: Rational::zero(), }
}

///|
pub fn DeltaRational::from_int(n : Int32) -> DeltaRational {
  { real: Rational::from_int(n), eps: Rational::zero(), }
}

///|
pub fn DeltaRational::zero() -> DeltaRational {
  { real: Rational::zero(), eps: Rational::zero(), }
}

///|
/// Constructs `r + δ` (strict lower bound `> r`).
pub fn DeltaRational::strict_above(r : Rational) -> DeltaRational {
  { real: r, eps: Rational::one(), }
}

///|
/// Constructs `r - δ` (strict upper bound `< r`).
pub fn DeltaRational::strict_below(r : Rational) -> DeltaRational {
  { real: r, eps: Rational::neg_one(), }
}

///|
pub fn DeltaRational::scale(
  self : DeltaRational,
  factor : Rational,
) -> DeltaRational {
  { real: self.real * factor, eps: self.eps * factor, }
}

///|
pub fn DeltaRational::div_rational(
  self : DeltaRational,
  divisor : Rational,
) -> DeltaRational {
  { real: self.real / divisor, eps: self.eps / divisor, }
}

///|
/// Evaluates `self` by substituting a concrete positive rational `delta_val` for `δ`.
pub fn DeltaRational::evaluate(
  self : DeltaRational,
  delta_val : Rational,
) -> Rational {
  self.real + self.eps * delta_val
}

///|
pub fn DeltaRational::is_zero(self : DeltaRational) -> Bool {
  self.real.is_zero() && self.eps.is_zero()
}

///|
pub impl Neg for DeltaRational with fn neg(self : DeltaRational) -> DeltaRational {
  { real: -self.real, eps: -self.eps, }
}

///|
pub impl Add for DeltaRational with fn add(
  self : DeltaRational,
  other : DeltaRational,
) -> DeltaRational {
  { real: self.real + other.real, eps: self.eps + other.eps, }
}

///|
pub impl Sub for DeltaRational with fn sub(
  self : DeltaRational,
  other : DeltaRational,
) -> DeltaRational {
  { real: self.real - other.real, eps: self.eps - other.eps, }
}

///|
pub impl Eq for DeltaRational with fn equal(
  self : DeltaRational,
  other : DeltaRational,
) -> Bool {
  self.real == other.real && self.eps == other.eps
}

///|
pub impl Compare for DeltaRational with fn compare(
  self : DeltaRational,
  other : DeltaRational,
) -> Int32 {
  let c = Compare::compare(self.real, other.real)
  if c != 0 {
    c
  } else {
    Compare::compare(self.eps, other.eps)
  }
}

///|
pub impl Show for DeltaRational with fn output(
  self : DeltaRational,
  logger : &Logger,
) -> Unit {
  if self.eps.is_zero() {
    Show::output(self.real, logger)
  } else {
    Show::output(self.real, logger)
    if self.eps.is_pos() {
      logger.write_string(" + ")
      Show::output(self.eps, logger)
      logger.write_string("*eps")
    } else {
      logger.write_string(" - ")
      Show::output(-self.eps, logger)
      logger.write_string("*eps")
    }
  }
}

///|
pub fn DeltaRational::to_string(self : DeltaRational) -> String {
  Show::to_string(self)
}

///|
/// Computes a safe concrete positive rational `δ > 0` such that every inequality
/// `lhs <= rhs` among pairs `(lhs, rhs)` with `lhs <= rhs` in `DeltaRational`
/// remains satisfied after substituting `δ`.
pub fn choose_safe_delta(
  pairs : Array[(DeltaRational, DeltaRational)],
) -> Rational {
  let mut best : Rational? = None
  for pair in pairs {
    let (lo, hi) = pair
    // Need lo.real + lo.eps * d <= hi.real + hi.eps * d
    // <=> (lo.eps - hi.eps) * d <= hi.real - lo.real
    let diff_eps = lo.eps - hi.eps
    let diff_real = hi.real - lo.real
    if diff_eps.is_pos() && diff_real.is_pos() {
      // Strictly positive upper bound: pick half of diff_real / diff_eps
      let candidate = diff_real / (diff_eps * Rational::from_int(2))
      match best {
        None => best = Some(candidate)
        Some(prev) => if candidate < prev { best = Some(candidate) }
      }
    }
  }
  match best {
    Some(d) => d
    None => Rational::from_ints(1, 2)
  }
}
