///|
/// Exact arbitrary-precision integer utilities built on MoonBit's `BigInt`.
pub fn bigint_zero() -> BigInt {
  BigInt::from_int(0)
}

///|
pub fn bigint_one() -> BigInt {
  BigInt::from_int(1)
}

///|
pub fn bigint_neg_one() -> BigInt {
  BigInt::from_int(-1)
}

///|
pub fn bigint_two() -> BigInt {
  BigInt::from_int(2)
}

///|
pub fn bigint_abs(x : BigInt) -> BigInt {
  if x < 0N {
    -x
  } else {
    x
  }
}

///|
pub fn bigint_signum(x : BigInt) -> Int32 {
  if x < 0N {
    -1
  } else if x > 0N {
    1
  } else {
    0
  }
}

///|
/// Euclidean greatest common divisor; always returns a non-negative `BigInt`.
pub fn bigint_gcd(a : BigInt, b : BigInt) -> BigInt {
  let mut x = bigint_abs(a)
  let mut y = bigint_abs(b)
  while y != 0N {
    let r = x % y
    x = y
    y = r
  }
  x
}

///|
/// Least common multiple; returns `0` if either operand is `0`.
pub fn bigint_lcm(a : BigInt, b : BigInt) -> BigInt {
  if a == 0N || b == 0N {
    return 0N
  }
  let g = bigint_gcd(a, b)
  bigint_abs(a / g * b)
}

///|
/// Extended Euclidean algorithm returning `(g, x, y)` such that `a*x + b*y = g >= 0`.
pub fn bigint_ext_gcd(a : BigInt, b : BigInt) -> (BigInt, BigInt, BigInt) {
  let mut old_r = a
  let mut r = b
  let mut old_s = 1N
  let mut s = 0N
  let mut old_t = 0N
  let mut t = 1N
  while r != 0N {
    let q = old_r / r
    let next_r = old_r - q * r
    old_r = r
    r = next_r
    let next_s = old_s - q * s
    old_s = s
    s = next_s
    let next_t = old_t - q * t
    old_t = t
    t = next_t
  }
  if old_r < 0N {
    (-old_r, -old_s, -old_t)
  } else {
    (old_r, old_s, old_t)
  }
}

///|
/// Mathematical floor division `floor(a / b)` for `b != 0`.
pub fn bigint_floor_div(a : BigInt, b : BigInt) -> BigInt {
  if b == 0N {
    abort("bigint_floor_div: division by zero")
  }
  let q = a / b
  let r = a % b
  if r != 0N && (a < 0N) != (b < 0N) {
    q - 1N
  } else {
    q
  }
}

///|
/// Mathematical ceiling division `ceil(a / b)` for `b != 0`.
pub fn bigint_ceil_div(a : BigInt, b : BigInt) -> BigInt {
  if b == 0N {
    abort("bigint_ceil_div: division by zero")
  }
  let q = a / b
  let r = a % b
  if r != 0N && (a < 0N) == (b < 0N) {
    q + 1N
  } else {
    q
  }
}

///|
/// Mathematical Euclidean remainder `a - b * floor(a / b)` (always in `[0, |b|)` when `b > 0`).
pub fn bigint_euclid_mod(a : BigInt, b : BigInt) -> BigInt {
  if b == 0N {
    abort("bigint_euclid_mod: division by zero")
  }
  let r = a % b
  if r < 0N {
    r + bigint_abs(b)
  } else {
    r
  }
}

///|
/// Computes `base ^ exp` for non-negative `exp`.
pub fn bigint_pow_int(base : BigInt, exp : Int32) -> BigInt {
  if exp < 0 {
    abort("bigint_pow_int: negative exponent")
  }
  let mut result = 1N
  let mut b = base
  let mut e = exp
  while e > 0 {
    if (e & 1) == 1 {
      result = result * b
    }
    b = b * b
    e = e >> 1
  }
  result
}

///|
/// Returns `2^width` as a `BigInt`.
pub fn bigint_pow2(width : Int32) -> BigInt {
  if width < 0 {
    abort("bigint_pow2: negative width")
  }
  1N << width
}

///|
/// Masks `x` to an unsigned `width`-bit integer in `[0, 2^width - 1]`.
pub fn bigint_mask_bits(x : BigInt, width : Int32) -> BigInt {
  if width <= 0 {
    return 0N
  }
  let modulus = bigint_pow2(width)
  let r = x % modulus
  if r < 0N {
    r + modulus
  } else {
    r
  }
}

///|
/// Tests bit `i` (0-indexed from LSB) of non-negative `x`.
pub fn bigint_bit_at(x : BigInt, i : Int32) -> Bool {
  if i < 0 {
    return false
  }
  ((x >> i) & 1N) != 0N
}

///|
/// Converts an unsigned `width`-bit integer into signed two's complement value.
pub fn bigint_to_signed(u : BigInt, width : Int32) -> BigInt {
  let masked = bigint_mask_bits(u, width)
  if width <= 0 {
    return 0N
  }
  let sign_bit = bigint_pow2(width - 1)
  if masked >= sign_bit {
    masked - bigint_pow2(width)
  } else {
    masked
  }
}

///|
/// Parses a base-10, base-16, or base-2 unsigned integer string into `BigInt`.
pub fn bigint_parse_radix(s : String, radix : Int32) -> BigInt? {
  if s.length() == 0 || radix < 2 || radix > 36 {
    return None
  }
  let mut acc = 0N
  let r = BigInt::from_int(radix)
  for ch in s {
    let code = ch.to_int()
    let digit = if code >= 48 && code <= 57 {
      code - 48
    } else if code >= 65 && code <= 90 {
      code - 65 + 10
    } else if code >= 97 && code <= 122 {
      code - 97 + 10
    } else {
      return None
    }
    if digit >= radix {
      return None
    }
    acc = acc * r + BigInt::from_int(digit)
  }
  Some(acc)
}

///|
/// Parses a signed decimal string (with optional leading `-` or `+`) into `BigInt`.
pub fn bigint_parse_decimal(s : String) -> BigInt? {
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
  let mut acc = 0N
  while idx < chars.length() {
    let c = chars[idx].to_int()
    if c < 48 || c > 57 {
      return None
    }
    acc = acc * 10N + BigInt::from_int(c - 48)
    idx += 1
  }
  if neg {
    Some(-acc)
  } else {
    Some(acc)
  }
}
