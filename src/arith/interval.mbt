///|
/// Exact rational interval arithmetic (`[lo, hi]`, `(lo, hi)`, unbounded rays)
/// for bound tightening, static range analysis, and LRA/LIA pre-filtering.
#derive(Eq, Debug)
pub(all) struct Bound {
  val : Rational
  strict : Bool
}

///|
pub fn Bound::inclusive(v : Rational) -> Bound {
  { val: v, strict: false, }
}

///|
pub fn Bound::strict(v : Rational) -> Bound {
  { val: v, strict: true, }
}

///|
#derive(Eq, Debug)
pub(all) struct Interval {
  lower : Bound?
  upper : Bound?
}

///|
pub fn Interval::unbounded() -> Interval {
  { lower: None, upper: None, }
}

///|
pub fn Interval::point(v : Rational) -> Interval {
  { lower: Some(Bound::inclusive(v)), upper: Some(Bound::inclusive(v)), }
}

///|
pub fn Interval::closed(lo : Rational, hi : Rational) -> Interval {
  { lower: Some(Bound::inclusive(lo)), upper: Some(Bound::inclusive(hi)), }
}

///|
pub fn Interval::open(lo : Rational, hi : Rational) -> Interval {
  { lower: Some(Bound::strict(lo)), upper: Some(Bound::strict(hi)), }
}

///|
pub fn Interval::is_empty(self : Interval) -> Bool {
  match (self.lower, self.upper) {
    (Some(l), Some(u)) =>
      l.val > u.val || (l.val == u.val && (l.strict || u.strict))
    _ => false
  }
}

///|
pub fn Interval::contains(self : Interval, x : Rational) -> Bool {
  let ok_lo = match self.lower {
    None => true
    Some(l) => if l.strict { x > l.val } else { x >= l.val }
  }
  let ok_hi = match self.upper {
    None => true
    Some(u) => if u.strict { x < u.val } else { x <= u.val }
  }
  ok_lo && ok_hi
}

///|
/// Exact interval intersection (tightest lower and tightest upper bound).
pub fn Interval::intersect(self : Interval, other : Interval) -> Interval {
  let lo = match (self.lower, other.lower) {
    (None, x) | (x, None) => x
    (Some(a), Some(b)) =>
      if a.val > b.val {
        Some(a)
      } else if b.val > a.val {
        Some(b)
      } else {
        Some({ val: a.val, strict: a.strict || b.strict, })
      }
  }
  let hi = match (self.upper, other.upper) {
    (None, x) | (x, None) => x
    (Some(a), Some(b)) =>
      if a.val < b.val {
        Some(a)
      } else if b.val < a.val {
        Some(b)
      } else {
        Some({ val: a.val, strict: a.strict || b.strict, })
      }
  }
  { lower: lo, upper: hi, }
}

///|
/// Tightens an interval for integer-valued variables (strict & fractional bounds
/// snap inward to the nearest integer endpoints).
pub fn Interval::tighten_integer(self : Interval) -> Interval {
  let lo = match self.lower {
    None => None
    Some(l) => {
      let int_lo = if l.val.is_int() {
        if l.strict {
          l.val.floor() + 1N
        } else {
          l.val.floor()
        }
      } else {
        l.val.ceil()
      }
      Some(Bound::inclusive(Rational::from_bigint(int_lo)))
    }
  }
  let hi = match self.upper {
    None => None
    Some(u) => {
      let int_hi = if u.val.is_int() {
        if u.strict {
          u.val.floor() - 1N
        } else {
          u.val.floor()
        }
      } else {
        u.val.floor()
      }
      Some(Bound::inclusive(Rational::from_bigint(int_hi)))
    }
  }
  { lower: lo, upper: hi, }
}

///|
pub fn Interval::neg(self : Interval) -> Interval {
  let lo = match self.upper {
    Some(u) => Some({ val: -u.val, strict: u.strict, })
    None => None
  }
  let hi = match self.lower {
    Some(l) => Some({ val: -l.val, strict: l.strict, })
    None => None
  }
  { lower: lo, upper: hi, }
}

///|
pub fn Interval::add(self : Interval, other : Interval) -> Interval {
  let lo = match (self.lower, other.lower) {
    (Some(a), Some(b)) =>
      Some({ val: a.val + b.val, strict: a.strict || b.strict, })
    _ => None
  }
  let hi = match (self.upper, other.upper) {
    (Some(a), Some(b)) =>
      Some({ val: a.val + b.val, strict: a.strict || b.strict, })
    _ => None
  }
  { lower: lo, upper: hi, }
}

///|
pub fn Interval::scale(self : Interval, k : Rational) -> Interval {
  if k.is_zero() {
    return Interval::point(Rational::zero())
  }
  if k.is_neg() {
    return self.neg().scale(-k)
  }
  let lo = match self.lower {
    Some(l) => Some({ val: l.val * k, strict: l.strict, })
    None => None
  }
  let hi = match self.upper {
    Some(u) => Some({ val: u.val * k, strict: u.strict, })
    None => None
  }
  { lower: lo, upper: hi, }
}
