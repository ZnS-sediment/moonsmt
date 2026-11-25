///|
/// Sparse exact linear expression `constant + Σ coeff_i * x_i`.
///
/// Zero coefficients are automatically omitted to maintain canonical form.
pub(all) struct LinearExpr {
  constant : Rational
  terms : Map[Int32, Rational]
}

///|
pub fn LinearExpr::zero() -> LinearExpr {
  { constant: Rational::zero(), terms: Map([]), }
}

///|
pub fn LinearExpr::from_const(c : Rational) -> LinearExpr {
  { constant: c, terms: Map([]), }
}

///|
pub fn LinearExpr::from_var(v : Int32) -> LinearExpr {
  let terms : Map[Int32, Rational] = Map([])
  terms.set(v, Rational::one())
  { constant: Rational::zero(), terms, }
}

///|
pub fn LinearExpr::from_term(v : Int32, coeff : Rational) -> LinearExpr {
  let terms : Map[Int32, Rational] = Map([])
  if !coeff.is_zero() {
    terms.set(v, coeff)
  }
  { constant: Rational::zero(), terms, }
}

///|
pub fn LinearExpr::clone(self : LinearExpr) -> LinearExpr {
  let copy : Map[Int32, Rational] = Map([])
  self.terms.each(fn(k, v) { copy.set(k, v) })
  { constant: self.constant, terms: copy, }
}

///|
pub fn LinearExpr::is_constant(self : LinearExpr) -> Bool {
  self.terms.length() == 0
}

///|
pub fn LinearExpr::coeff_of(self : LinearExpr, v : Int32) -> Rational {
  match self.terms.get(v) {
    Some(c) => c
    None => Rational::zero()
  }
}

///|
pub fn LinearExpr::add_term(
  self : LinearExpr,
  v : Int32,
  coeff : Rational,
) -> LinearExpr {
  if coeff.is_zero() {
    return self
  }
  let res = self.clone()
  let next = res.coeff_of(v) + coeff
  if next.is_zero() {
    res.terms.remove(v)
  } else {
    res.terms.set(v, next)
  }
  res
}

///|
pub fn LinearExpr::add_const(self : LinearExpr, c : Rational) -> LinearExpr {
  let res = self.clone()
  { constant: res.constant + c, terms: res.terms, }
}

///|
pub fn LinearExpr::add(self : LinearExpr, other : LinearExpr) -> LinearExpr {
  let res = self.clone()
  other.terms.each(fn(v, c) {
    let next = res.coeff_of(v) + c
    if next.is_zero() {
      res.terms.remove(v)
    } else {
      res.terms.set(v, next)
    }
  })
  { constant: res.constant + other.constant, terms: res.terms, }
}

///|
pub fn LinearExpr::sub(self : LinearExpr, other : LinearExpr) -> LinearExpr {
  self.add(other.neg())
}

///|
pub fn LinearExpr::neg(self : LinearExpr) -> LinearExpr {
  let copy : Map[Int32, Rational] = Map([])
  self.terms.each(fn(k, v) { copy.set(k, -v) })
  { constant: -self.constant, terms: copy, }
}

///|
pub fn LinearExpr::scale(self : LinearExpr, factor : Rational) -> LinearExpr {
  if factor.is_zero() {
    return LinearExpr::zero()
  }
  let copy : Map[Int32, Rational] = Map([])
  self.terms.each(fn(k, v) { copy.set(k, v * factor) })
  { constant: self.constant * factor, terms: copy, }
}

///|
/// Evaluates `self` under a variable assignment map.
pub fn LinearExpr::eval(
  self : LinearExpr,
  assignment : Map[Int32, Rational],
) -> Rational {
  let mut sum = self.constant
  self.terms.each(fn(v, c) {
    match assignment.get(v) {
      Some(val) => sum = sum + c * val
      None => ()
    }
  })
  sum
}

///|
/// Clears denominators by multiplying the expression by the LCM of all
/// coefficient and constant denominators, returning integer-valued coefficients.
pub fn LinearExpr::clear_denominators(self : LinearExpr) -> LinearExpr {
  let mut l = self.constant.den
  self.terms.each(fn(_v, c) { l = bigint_lcm(l, c.den) })
  if l == 1N {
    return self.clone()
  }
  self.scale(Rational::from_bigint(l))
}

///|
/// Returns the GCD of all variable coefficients after clearing denominators.
/// Returns `0` if the expression has no variables.
pub fn LinearExpr::var_coeff_gcd(self : LinearExpr) -> BigInt {
  let int_expr = self.clear_denominators()
  let mut g = 0N
  int_expr.terms.each(fn(_v, c) { g = bigint_gcd(g, c.num) })
  g
}

///|
/// Checks whether an integer equality `expr == 0` is immediately infeasible by
/// the GCD divisibility test (e.g., `2x + 4y - 3 = 0` has `gcd(2,4)=2 ∤ 3`).
pub fn LinearExpr::is_integer_eq_infeasible(self : LinearExpr) -> Bool {
  let int_expr = self.clear_denominators()
  if int_expr.terms.length() == 0 {
    return !int_expr.constant.is_zero()
  }
  let mut g = 0N
  int_expr.terms.each(fn(_v, c) { g = bigint_gcd(g, c.num) })
  if g == 0N {
    return !int_expr.constant.is_zero()
  }
  int_expr.constant.num % g != 0N
}

///|
/// Returns sorted variable indices present in `self`.
pub fn LinearExpr::sorted_vars(self : LinearExpr) -> Array[Int32] {
  let vars : Array[Int32] = []
  self.terms.each(fn(k, _v) { vars.push(k) })
  vars.sort()
  vars
}

///|
pub impl Show for LinearExpr with fn output(self : LinearExpr, logger : &Logger) -> Unit {
  let vars = self.sorted_vars()
  let mut first = true
  for v in vars {
    let c = self.coeff_of(v)
    if !first {
      logger.write_string(" + ")
    }
    first = false
    Show::output(c, logger)
    logger.write_string("*x")
    logger.write_string(v.to_string())
  }
  if !self.constant.is_zero() || first {
    if !first {
      logger.write_string(" + ")
    }
    Show::output(self.constant, logger)
  }
}

///|
pub fn LinearExpr::to_string(self : LinearExpr) -> String {
  Show::to_string(self)
}
