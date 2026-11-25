///|
/// Exact normalized arbitrary-precision rational number `num / den`.
///
/// Invariants:
/// - `den > 0`
/// - `gcd(|num|, den) == 1`
/// - Zero is uniquely represented as `0 / 1`.
#derive(Debug)
pub struct Rational {
  num : BigInt
  den : BigInt
}

///|
/// Constructs a normalized `Rational` from numerator and denominator.
pub fn Rational::new(num : BigInt, den : BigInt) -> Rational {
  if den == 0N {
    abort("Rational::new: division by zero")
  }
  if num == 0N {
    return { num: 0N, den: 1N, }
  }
  let (n, d) = if den < 0N { (-num, -den) } else { (num, den) }
  let g = bigint_gcd(n, d)
  { num: n / g, den: d / g, }
}

///|
pub fn Rational::from_int(n : Int32) -> Rational {
  { num: BigInt::from_int(n), den: 1N, }
}

///|
pub fn Rational::from_int64(n : Int64) -> Rational {
  { num: BigInt::from_int64(n), den: 1N, }
}

///|
pub fn Rational::from_bigint(n : BigInt) -> Rational {
  { num: n, den: 1N, }
}

///|
pub fn Rational::from_ints(n : Int32, d : Int32) -> Rational {
  Rational::new(BigInt::from_int(n), BigInt::from_int(d))
}

///|
pub fn Rational::zero() -> Rational {
  { num: 0N, den: 1N, }
}

///|
pub fn Rational::one() -> Rational {
  { num: 1N, den: 1N, }
}

///|
pub fn Rational::neg_one() -> Rational {
  { num: -1N, den: 1N, }
}

///|
/// Parses a decimal or integer string such as `"3.14"`, `"-0.5"`, or `"42"`.
pub fn Rational::parse_decimal(s : String) -> Rational? {
  let chars = s.to_array()
  if chars.length() == 0 {
    return None
  }
  let mut idx = 0
  let mut neg = false
  if chars[0] == '-' {
    neg = true
    idx = 1
  } else if chars[0] == '+' {
    idx = 1
  }
  if idx >= chars.length() {
    return None
  }
  let mut int_part = 0N
  let mut saw_digit = false
  while idx < chars.length() && chars[idx] != '.' {
    let c = chars[idx].to_int()
    if c < 48 || c > 57 {
      return None
    }
    saw_digit = true
    int_part = int_part * 10N + BigInt::from_int(c - 48)
    idx += 1
  }
  let mut frac_num = 0N
  let mut frac_digits = 0
  if idx < chars.length() && chars[idx] == '.' {
    idx += 1
    while idx < chars.length() {
      let c = chars[idx].to_int()
      if c < 48 || c > 57 {
        return None
      }
      saw_digit = true
      frac_num = frac_num * 10N + BigInt::from_int(c - 48)
      frac_digits += 1
      idx += 1
    }
  }
  if !saw_digit {
    return None
  }
  let den = bigint_pow_int(10N, frac_digits)
  let total = int_part * den + frac_num
  let signed = if neg { -total } else { total }
  Some(Rational::new(signed, den))
}

///|
pub fn Rational::is_zero(self : Rational) -> Bool {
  self.num == 0N
}

///|
pub fn Rational::is_one(self : Rational) -> Bool {
  self.num == 1N && self.den == 1N
}

///|
pub fn Rational::is_pos(self : Rational) -> Bool {
  self.num > 0N
}

///|
pub fn Rational::is_neg(self : Rational) -> Bool {
  self.num < 0N
}

///|
pub fn Rational::is_int(self : Rational) -> Bool {
  self.den == 1N
}

///|
pub fn Rational::signum(self : Rational) -> Int32 {
  bigint_signum(self.num)
}

///|
pub fn Rational::abs(self : Rational) -> Rational {
  if self.num < 0N {
    { num: -self.num, den: self.den, }
  } else {
    self
  }
}

///|
pub fn Rational::inv(self : Rational) -> Rational {
  if self.num == 0N {
    abort("Rational::inv: division by zero")
  }
  Rational::new(self.den, self.num)
}

///|
/// Largest integer `<= self`.
pub fn Rational::floor(self : Rational) -> BigInt {
  bigint_floor_div(self.num, self.den)
}

///|
/// Smallest integer `>= self`.
pub fn Rational::ceil(self : Rational) -> BigInt {
  bigint_ceil_div(self.num, self.den)
}

///|
/// Fractional part `self - floor(self)`, always in `[0, 1)`.
pub fn Rational::frac(self : Rational) -> Rational {
  let fl = self.floor()
  Rational::new(self.num - fl * self.den, self.den)
}

///|
pub fn Rational::min(self : Rational, other : Rational) -> Rational {
  if self <= other {
    self
  } else {
    other
  }
}

///|
pub fn Rational::max(self : Rational, other : Rational) -> Rational {
  if self >= other {
    self
  } else {
    other
  }
}

///|
pub fn Rational::to_smtlib(self : Rational) -> String {
  if self.den == 1N {
    if self.num < 0N {
      "(- " + (-self.num).to_string() + ".0)"
    } else {
      self.num.to_string() + ".0"
    }
  } else if self.num < 0N {
    "(- (/ " + (-self.num).to_string() + ".0 " + self.den.to_string() + ".0))"
  } else {
    "(/ " + self.num.to_string() + ".0 " + self.den.to_string() + ".0)"
  }
}

///|
pub impl Neg for Rational with fn neg(self : Rational) -> Rational {
  { num: -self.num, den: self.den, }
}

///|
pub impl Add for Rational with fn add(self : Rational, other : Rational) -> Rational {
  if self.num == 0N {
    return other
  }
  if other.num == 0N {
    return self
  }
  if self.den == other.den {
    return Rational::new(self.num + other.num, self.den)
  }
  Rational::new(
    self.num * other.den + other.num * self.den,
    self.den * other.den,
  )
}

///|
pub impl Sub for Rational with fn sub(self : Rational, other : Rational) -> Rational {
  if other.num == 0N {
    return self
  }
  if self.num == 0N {
    return -other
  }
  if self.den == other.den {
    return Rational::new(self.num - other.num, self.den)
  }
  Rational::new(
    self.num * other.den - other.num * self.den,
    self.den * other.den,
  )
}

///|
pub impl Mul for Rational with fn mul(self : Rational, other : Rational) -> Rational {
  if self.num == 0N || other.num == 0N {
    return Rational::zero()
  }
  let g1 = bigint_gcd(self.num, other.den)
  let g2 = bigint_gcd(other.num, self.den)
  let n = self.num / g1 * (other.num / g2)
  let d = self.den / g2 * (other.den / g1)
  { num: n, den: d, }
}

///|
pub impl Div for Rational with fn div(self : Rational, other : Rational) -> Rational {
  if other.num == 0N {
    abort("Rational::div: division by zero")
  }
  self * other.inv()
}

///|
pub impl Eq for Rational with fn equal(self : Rational, other : Rational) -> Bool {
  self.num == other.num && self.den == other.den
}

///|
pub impl Compare for Rational with fn compare(self : Rational, other : Rational) -> Int32 {
  let lhs = self.num * other.den
  let rhs = other.num * self.den
  lhs.compare(rhs)
}

///|
pub impl Hash for Rational with fn hash_combine(
  self : Rational,
  hasher : Hasher,
) -> Unit {
  hasher.combine(self.num)
  hasher.combine(self.den)
}

///|
pub impl Show for Rational with fn output(self : Rational, logger : &Logger) -> Unit {
  if self.den == 1N {
    logger.write_string(self.num.to_string())
  } else {
    logger.write_string(self.num.to_string())
    logger.write_char('/')
    logger.write_string(self.den.to_string())
  }
}

///|
pub fn Rational::to_string(self : Rational) -> String {
  Show::to_string(self)
}
