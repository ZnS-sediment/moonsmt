///|
/// Semantics-preserving algebraic, boolean, bit-vector, and array simplifier.
pub fn simplify(expr : Expr) -> Expr {
  let mapped = expr.map_children(simplify)
  simplify_step(mapped)
}

///|
fn simplify_step(expr : Expr) -> Expr {
  match expr {
    // Boolean simplifications
    Not(BoolConst(b)) => BoolConst(!b)
    Not(Not(inner)) => inner
    Not(Lt(a, b)) => Ge(a, b)
    Not(Le(a, b)) => Gt(a, b)
    Not(Gt(a, b)) => Le(a, b)
    Not(Ge(a, b)) => Lt(a, b)
    And(args) => simplify_and(args)
    Or(args) => simplify_or(args)
    Xor(BoolConst(false), b) => b
    Xor(a, BoolConst(false)) => a
    Xor(BoolConst(true), b) => simplify_step(Not(b))
    Xor(a, BoolConst(true)) => simplify_step(Not(a))
    Xor(a, b) => if a == b { BoolConst(false) } else { Xor(a, b) }
    Implies(BoolConst(false), _) => BoolConst(true)
    Implies(_, BoolConst(true)) => BoolConst(true)
    Implies(BoolConst(true), b) => b
    Implies(a, BoolConst(false)) => simplify_step(Not(a))
    Implies(a, b) => if a == b { BoolConst(true) } else { Implies(a, b) }
    Eq(a, b) => simplify_eq(a, b)
    Distinct(args) => simplify_distinct(args)
    Ite(BoolConst(true), t, _) => t
    Ite(BoolConst(false), _, e) => e
    Ite(c, BoolConst(true), BoolConst(false)) => c
    Ite(c, BoolConst(false), BoolConst(true)) => simplify_step(Not(c))
    Ite(c, t, e) => if t == e { t } else { Ite(c, t, e) }
    // Arithmetic simplifications
    Neg(IntConst(n)) => IntConst(-n)
    Neg(RealConst(r)) => RealConst(-r)
    Neg(Neg(a)) => a
    Abs(IntConst(n)) => IntConst(@arith.bigint_abs(n))
    Abs(RealConst(r)) => RealConst(r.abs())
    ToReal(IntConst(n)) => RealConst(@arith.Rational::from_bigint(n))
    ToInt(RealConst(r)) => IntConst(r.floor())
    Add(args) => simplify_add(args)
    Sub(IntConst(a), IntConst(b)) => IntConst(a - b)
    Sub(RealConst(a), RealConst(b)) => RealConst(a - b)
    Sub(a, IntConst(n)) if n == 0N => a
    Sub(a, RealConst(r)) if r.is_zero() => a
    Sub(a, b) =>
      if a == b {
        if a.sort() == Sort::Real {
          RealConst(@arith.Rational::zero())
        } else {
          IntConst(0N)
        }
      } else {
        Sub(a, b)
      }
    Mul(IntConst(a), IntConst(b)) => IntConst(a * b)
    Mul(RealConst(a), RealConst(b)) => RealConst(a * b)
    Mul(IntConst(n), _) | Mul(_, IntConst(n)) if n == 0N => IntConst(0N)
    Mul(RealConst(r), _) | Mul(_, RealConst(r)) if r.is_zero() =>
      RealConst(@arith.Rational::zero())
    Mul(IntConst(n), b) if n == 1N => b
    Mul(a, IntConst(n)) if n == 1N => a
    Mul(RealConst(r), b) if r.is_one() => b
    Mul(a, RealConst(r)) if r.is_one() => a
    RealDiv(RealConst(a), RealConst(b)) if !b.is_zero() => RealConst(a / b)
    IntDiv(IntConst(a), IntConst(b)) if b != 0N =>
      IntConst(@arith.bigint_floor_div(a, b))
    IntMod(IntConst(a), IntConst(b)) if b != 0N =>
      IntConst(@arith.bigint_euclid_mod(a, b))
    Lt(IntConst(a), IntConst(b)) => BoolConst(a < b)
    Le(IntConst(a), IntConst(b)) => BoolConst(a <= b)
    Gt(IntConst(a), IntConst(b)) => BoolConst(a > b)
    Ge(IntConst(a), IntConst(b)) => BoolConst(a >= b)
    Lt(RealConst(a), RealConst(b)) => BoolConst(a < b)
    Le(RealConst(a), RealConst(b)) => BoolConst(a <= b)
    Gt(RealConst(a), RealConst(b)) => BoolConst(a > b)
    Ge(RealConst(a), RealConst(b)) => BoolConst(a >= b)
    // Bit-vector constant folding
    BvNot(BvConst(v, w)) =>
      BvConst(@arith.bigint_mask_bits(@arith.bigint_pow2(w) - 1N - v, w), w)
    BvNeg(BvConst(v, w)) => BvConst(@arith.bigint_mask_bits(-v, w), w)
    BvAdd(BvConst(a, w), BvConst(b, _)) =>
      BvConst(@arith.bigint_mask_bits(a + b, w), w)
    BvSub(BvConst(a, w), BvConst(b, _)) =>
      BvConst(@arith.bigint_mask_bits(a - b, w), w)
    BvMul(BvConst(a, w), BvConst(b, _)) =>
      BvConst(@arith.bigint_mask_bits(a * b, w), w)
    BvAnd(BvConst(a, w), BvConst(b, _)) => BvConst(a & b, w)
    BvOr(BvConst(a, w), BvConst(b, _)) => BvConst(a | b, w)
    BvXor(BvConst(a, w), BvConst(b, _)) => BvConst(a ^ b, w)
    BvConcat(BvConst(a, wa), BvConst(b, wb)) => BvConst((a << wb) | b, wa + wb)
    BvExtract(BvConst(v, _), hi, lo) => {
      let width = hi - lo + 1
      BvConst(@arith.bigint_mask_bits(v >> lo, width), width)
    }
    BvZeroExtend(BvConst(v, w), extra) => BvConst(v, w + extra)
    BvSignExtend(BvConst(v, w), extra) => {
      let s = @arith.bigint_to_signed(v, w)
      BvConst(@arith.bigint_mask_bits(s, w + extra), w + extra)
    }
    BvULt(BvConst(a, _), BvConst(b, _)) => BoolConst(a < b)
    BvULe(BvConst(a, _), BvConst(b, _)) => BoolConst(a <= b)
    BvUGt(BvConst(a, _), BvConst(b, _)) => BoolConst(a > b)
    BvUGe(BvConst(a, _), BvConst(b, _)) => BoolConst(a >= b)
    BvSLt(BvConst(a, w), BvConst(b, _)) =>
      BoolConst(@arith.bigint_to_signed(a, w) < @arith.bigint_to_signed(b, w))
    BvSLe(BvConst(a, w), BvConst(b, _)) =>
      BoolConst(@arith.bigint_to_signed(a, w) <= @arith.bigint_to_signed(b, w))
    BvSGt(BvConst(a, w), BvConst(b, _)) =>
      BoolConst(@arith.bigint_to_signed(a, w) > @arith.bigint_to_signed(b, w))
    BvSGe(BvConst(a, w), BvConst(b, _)) =>
      BoolConst(@arith.bigint_to_signed(a, w) >= @arith.bigint_to_signed(b, w))
    // Array read-over-write simplifications
    Select(ConstArray(_, val), _) => val
    Select(Store(arr, i, v), j) =>
      if i == j {
        v
      } else {
        match (i, j) {
          (IntConst(a), IntConst(b)) if a != b => simplify_step(Select(arr, j))
          (BvConst(a, _), BvConst(b, _)) if a != b =>
            simplify_step(Select(arr, j))
          _ => Select(Store(arr, i, v), j)
        }
      }
    _ => expr
  }
}

///|
fn simplify_and(args : Array[Expr]) -> Expr {
  let flat : Array[Expr] = []
  let seen : Set[Expr] = Set([])
  for a in args {
    match a {
      BoolConst(false) => return BoolConst(false)
      BoolConst(true) => ()
      And(sub) =>
        for s in sub {
          if !seen.contains(s) {
            seen.insert(s)
            flat.push(s)
          }
        }
      _ =>
        if !seen.contains(a) {
          seen.insert(a)
          flat.push(a)
        }
    }
  }
  // Check direct contradiction p and (not p)
  for f in flat {
    match f {
      Not(inner) => if seen.contains(inner) { return BoolConst(false) }
      _ => ()
    }
  }
  if flat.length() == 0 {
    BoolConst(true)
  } else if flat.length() == 1 {
    flat[0]
  } else {
    And(flat)
  }
}

///|
fn simplify_or(args : Array[Expr]) -> Expr {
  let flat : Array[Expr] = []
  let seen : Set[Expr] = Set([])
  for a in args {
    match a {
      BoolConst(true) => return BoolConst(true)
      BoolConst(false) => ()
      Or(sub) =>
        for s in sub {
          if !seen.contains(s) {
            seen.insert(s)
            flat.push(s)
          }
        }
      _ =>
        if !seen.contains(a) {
          seen.insert(a)
          flat.push(a)
        }
    }
  }
  // Check tautology p or (not p)
  for f in flat {
    match f {
      Not(inner) => if seen.contains(inner) { return BoolConst(true) }
      _ => ()
    }
  }
  if flat.length() == 0 {
    BoolConst(false)
  } else if flat.length() == 1 {
    flat[0]
  } else {
    Or(flat)
  }
}

///|
fn simplify_eq(a : Expr, b : Expr) -> Expr {
  if a == b {
    return BoolConst(true)
  }
  match (a, b) {
    (BoolConst(x), BoolConst(y)) => BoolConst(x == y)
    (IntConst(x), IntConst(y)) => BoolConst(x == y)
    (RealConst(x), RealConst(y)) => BoolConst(x == y)
    (BvConst(x, wx), BvConst(y, wy)) => BoolConst(wx == wy && x == y)
    (BoolConst(true), other) | (other, BoolConst(true)) => other
    (BoolConst(false), other) | (other, BoolConst(false)) =>
      simplify_step(Not(other))
    _ => Eq(a, b)
  }
}

///|
fn simplify_distinct(args : Array[Expr]) -> Expr {
  if args.length() <= 1 {
    return BoolConst(true)
  }
  if args.length() == 2 {
    return simplify_step(Not(simplify_eq(args[0], args[1])))
  }
  let seen : Set[Expr] = Set([])
  for a in args {
    if seen.contains(a) {
      return BoolConst(false)
    }
    seen.insert(a)
  }
  Distinct(args)
}

///|
fn simplify_add(args : Array[Expr]) -> Expr {
  let is_real = args.iter().any(fn(a) { a.sort() == Sort::Real })
  if is_real {
    let mut const_sum = @arith.Rational::zero()
    let rest : Array[Expr] = []
    for a in args {
      match a {
        RealConst(r) => const_sum = const_sum + r
        IntConst(n) => const_sum = const_sum + @arith.Rational::from_bigint(n)
        Add(sub) =>
          for s in sub {
            match s {
              RealConst(r) => const_sum = const_sum + r
              IntConst(n) =>
                const_sum = const_sum + @arith.Rational::from_bigint(n)
              _ => rest.push(s)
            }
          }
        _ => rest.push(a)
      }
    }
    if !const_sum.is_zero() {
      rest.push(RealConst(const_sum))
    }
    if rest.length() == 0 {
      RealConst(@arith.Rational::zero())
    } else if rest.length() == 1 {
      rest[0]
    } else {
      Add(rest)
    }
  } else {
    let mut const_sum = 0N
    let rest : Array[Expr] = []
    for a in args {
      match a {
        IntConst(n) => const_sum = const_sum + n
        Add(sub) =>
          for s in sub {
            match s {
              IntConst(n) => const_sum = const_sum + n
              _ => rest.push(s)
            }
          }
        _ => rest.push(a)
      }
    }
    if const_sum != 0N {
      rest.push(IntConst(const_sum))
    }
    if rest.length() == 0 {
      IntConst(0N)
    } else if rest.length() == 1 {
      rest[0]
    } else {
      Add(rest)
    }
  }
}

///|
/// Expands n-ary `Distinct` into pairwise `Not(Eq(a_i, a_j))` conjunctions.
pub fn expand_distinct(expr : Expr) -> Expr {
  let mapped = expr.map_children(expand_distinct)
  match mapped {
    Distinct(args) => {
      if args.length() <= 1 {
        return BoolConst(true)
      }
      let pairs : Array[Expr] = []
      for i in 0..<args.length() {
        for j in (i + 1)..<args.length() {
          pairs.push(Not(Eq(args[i], args[j])))
        }
      }
      if pairs.length() == 1 {
        pairs[0]
      } else {
        And(pairs)
      }
    }
    _ => mapped
  }
}
