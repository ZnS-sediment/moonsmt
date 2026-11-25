///|
/// Outcome of independently validating a candidate `@ast.Model` against
/// unsimplified original SMT-LIB assertions.
#derive(Eq, Debug)
pub(all) enum ValidationResult {
  Valid
  Invalid(Int32, String) // (assertion index, diagnostic)
}

///|
/// Independently evaluates any `@ast.Expr` under `model` using exact reference
/// semantics across Bool, Int, Real, BitVec, Array, and Uninterpreted Functions.
pub fn eval_expr(expr : @ast.Expr, model : @ast.Model) -> @ast.Value {
  match expr {
    @ast.Expr::BoolConst(b) => @ast.Value::VBool(b)
    @ast.Expr::IntConst(n) => @ast.Value::VInt(n)
    @ast.Expr::RealConst(r) => @ast.Value::VReal(r)
    @ast.Expr::BvConst(v, w) =>
      @ast.Value::VBv(@arith.bigint_mask_bits(v, w), w)
    @ast.Expr::Var(name, s) =>
      match model.get_const(name) {
        Some(v) => v
        None => @ast.Value::default_for_sort(s)
      }
    @ast.Expr::App(name, args, ret_s) => {
      let vals = args.map(fn(a) { eval_expr(a, model) })
      match model.get_func(name) {
        Some(fi) => fi.eval(vals)
        None => @ast.Value::default_for_sort(ret_s)
      }
    }
    @ast.Expr::Not(a) => @ast.Value::VBool(!as_bool(eval_expr(a, model)))
    @ast.Expr::And(args) => {
      for a in args {
        if !as_bool(eval_expr(a, model)) {
          return @ast.Value::VBool(false)
        }
      }
      @ast.Value::VBool(true)
    }
    @ast.Expr::Or(args) => {
      for a in args {
        if as_bool(eval_expr(a, model)) {
          return @ast.Value::VBool(true)
        }
      }
      @ast.Value::VBool(false)
    }
    @ast.Expr::Xor(a, b) =>
      @ast.Value::VBool(
        as_bool(eval_expr(a, model)) != as_bool(eval_expr(b, model)),
      )
    @ast.Expr::Implies(a, b) =>
      @ast.Value::VBool(
        !as_bool(eval_expr(a, model)) || as_bool(eval_expr(b, model)),
      )
    @ast.Expr::Eq(a, b) =>
      @ast.Value::VBool(values_equal(eval_expr(a, model), eval_expr(b, model)))
    @ast.Expr::Distinct(args) => {
      let vals = args.map(fn(a) { eval_expr(a, model) })
      for i in 0..<vals.length() {
        for j in (i + 1)..<vals.length() {
          if values_equal(vals[i], vals[j]) {
            return @ast.Value::VBool(false)
          }
        }
      }
      @ast.Value::VBool(true)
    }
    @ast.Expr::Ite(c, t, e) =>
      if as_bool(eval_expr(c, model)) {
        eval_expr(t, model)
      } else {
        eval_expr(e, model)
      }
    // Arithmetic
    @ast.Expr::Neg(a) =>
      match eval_expr(a, model) {
        @ast.Value::VInt(n) => @ast.Value::VInt(-n)
        @ast.Value::VReal(r) => @ast.Value::VReal(-r)
        other => other
      }
    @ast.Expr::Add(args) =>
      if expr.sort() == @ast.Sort::Real {
        let mut s = @arith.Rational::zero()
        for a in args {
          s = s + as_real(eval_expr(a, model))
        }
        @ast.Value::VReal(s)
      } else {
        let mut s = 0N
        for a in args {
          s = s + as_int(eval_expr(a, model))
        }
        @ast.Value::VInt(s)
      }
    @ast.Expr::Sub(a, b) =>
      if expr.sort() == @ast.Sort::Real {
        @ast.Value::VReal(
          as_real(eval_expr(a, model)) - as_real(eval_expr(b, model)),
        )
      } else {
        @ast.Value::VInt(
          as_int(eval_expr(a, model)) - as_int(eval_expr(b, model)),
        )
      }
    @ast.Expr::Mul(a, b) =>
      if expr.sort() == @ast.Sort::Real {
        @ast.Value::VReal(
          as_real(eval_expr(a, model)) * as_real(eval_expr(b, model)),
        )
      } else {
        @ast.Value::VInt(
          as_int(eval_expr(a, model)) * as_int(eval_expr(b, model)),
        )
      }
    @ast.Expr::RealDiv(a, b) => {
      let va = as_real(eval_expr(a, model))
      let vb = as_real(eval_expr(b, model))
      if vb.is_zero() {
        @ast.Value::VReal(@arith.Rational::zero())
      } else {
        @ast.Value::VReal(va / vb)
      }
    }
    @ast.Expr::IntDiv(a, b) => {
      let va = as_int(eval_expr(a, model))
      let vb = as_int(eval_expr(b, model))
      if vb == 0N {
        @ast.Value::VInt(0N)
      } else {
        @ast.Value::VInt(@arith.bigint_floor_div(va, vb))
      }
    }
    @ast.Expr::IntMod(a, b) => {
      let va = as_int(eval_expr(a, model))
      let vb = as_int(eval_expr(b, model))
      if vb == 0N {
        @ast.Value::VInt(0N)
      } else {
        @ast.Value::VInt(@arith.bigint_euclid_mod(va, vb))
      }
    }
    @ast.Expr::Abs(a) =>
      match eval_expr(a, model) {
        @ast.Value::VInt(n) => @ast.Value::VInt(@arith.bigint_abs(n))
        @ast.Value::VReal(r) => @ast.Value::VReal(r.abs())
        other => other
      }
    @ast.Expr::ToReal(a) => @ast.Value::VReal(as_real(eval_expr(a, model)))
    @ast.Expr::ToInt(a) =>
      @ast.Value::VInt(as_real(eval_expr(a, model)).floor())
    @ast.Expr::Lt(a, b) =>
      @ast.Value::VBool(
        as_real(eval_expr(a, model)) < as_real(eval_expr(b, model)),
      )
    @ast.Expr::Le(a, b) =>
      @ast.Value::VBool(
        as_real(eval_expr(a, model)) <= as_real(eval_expr(b, model)),
      )
    @ast.Expr::Gt(a, b) =>
      @ast.Value::VBool(
        as_real(eval_expr(a, model)) > as_real(eval_expr(b, model)),
      )
    @ast.Expr::Ge(a, b) =>
      @ast.Value::VBool(
        as_real(eval_expr(a, model)) >= as_real(eval_expr(b, model)),
      )
    // Bit-vectors
    @ast.Expr::BvNot(a) => {
      let (v, w) = as_bv(eval_expr(a, model))
      @ast.Value::VBv(@arith.bigint_pow2(w) - 1N - v, w)
    }
    @ast.Expr::BvNeg(a) => {
      let (v, w) = as_bv(eval_expr(a, model))
      @ast.Value::VBv(@arith.bigint_mask_bits(-v, w), w)
    }
    @ast.Expr::BvAnd(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBv(va & vb, w)
    }
    @ast.Expr::BvOr(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBv(va | vb, w)
    }
    @ast.Expr::BvXor(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBv(va ^ vb, w)
    }
    @ast.Expr::BvAdd(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBv(@arith.bigint_mask_bits(va + vb, w), w)
    }
    @ast.Expr::BvSub(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBv(@arith.bigint_mask_bits(va - vb, w), w)
    }
    @ast.Expr::BvMul(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBv(@arith.bigint_mask_bits(va * vb, w), w)
    }
    @ast.Expr::BvUDiv(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      if vb == 0N {
        @ast.Value::VBv(@arith.bigint_pow2(w) - 1N, w)
      } else {
        @ast.Value::VBv(va / vb, w)
      }
    }
    @ast.Expr::BvURem(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      if vb == 0N {
        @ast.Value::VBv(va, w)
      } else {
        @ast.Value::VBv(va % vb, w)
      }
    }
    @ast.Expr::BvSDiv(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      let sa = @arith.bigint_to_signed(va, w)
      let sb = @arith.bigint_to_signed(vb, w)
      if sb == 0N {
        if sa < 0N {
          @ast.Value::VBv(1N, w)
        } else {
          @ast.Value::VBv(@arith.bigint_pow2(w) - 1N, w)
        }
      } else {
        @ast.Value::VBv(@arith.bigint_mask_bits(sa / sb, w), w)
      }
    }
    @ast.Expr::BvSRem(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      let sa = @arith.bigint_to_signed(va, w)
      let sb = @arith.bigint_to_signed(vb, w)
      if sb == 0N {
        @ast.Value::VBv(va, w)
      } else {
        @ast.Value::VBv(@arith.bigint_mask_bits(sa % sb, w), w)
      }
    }
    @ast.Expr::BvShl(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      if vb >= BigInt::from_int(w) {
        @ast.Value::VBv(0N, w)
      } else {
        @ast.Value::VBv(@arith.bigint_mask_bits(va << vb.to_int(), w), w)
      }
    }
    @ast.Expr::BvLShr(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      if vb >= BigInt::from_int(w) {
        @ast.Value::VBv(0N, w)
      } else {
        @ast.Value::VBv(va >> vb.to_int(), w)
      }
    }
    @ast.Expr::BvAShr(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      let sa = @arith.bigint_to_signed(va, w)
      if vb >= BigInt::from_int(w) {
        if sa < 0N {
          @ast.Value::VBv(@arith.bigint_pow2(w) - 1N, w)
        } else {
          @ast.Value::VBv(0N, w)
        }
      } else {
        let shift = vb.to_int()
        let q = @arith.bigint_floor_div(sa, @arith.bigint_pow2(shift))
        @ast.Value::VBv(@arith.bigint_mask_bits(q, w), w)
      }
    }
    @ast.Expr::BvConcat(a, b) => {
      let (va, wa) = as_bv(eval_expr(a, model))
      let (vb, wb) = as_bv(eval_expr(b, model))
      @ast.Value::VBv((va << wb) | vb, wa + wb)
    }
    @ast.Expr::BvExtract(a, hi, lo) => {
      let (va, _) = as_bv(eval_expr(a, model))
      let width = hi - lo + 1
      @ast.Value::VBv(@arith.bigint_mask_bits(va >> lo, width), width)
    }
    @ast.Expr::BvZeroExtend(a, extra) => {
      let (va, w) = as_bv(eval_expr(a, model))
      @ast.Value::VBv(va, w + extra)
    }
    @ast.Expr::BvSignExtend(a, extra) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let sa = @arith.bigint_to_signed(va, w)
      @ast.Value::VBv(@arith.bigint_mask_bits(sa, w + extra), w + extra)
    }
    @ast.Expr::BvULt(a, b) => {
      let (va, _) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(va < vb)
    }
    @ast.Expr::BvULe(a, b) => {
      let (va, _) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(va <= vb)
    }
    @ast.Expr::BvUGt(a, b) => {
      let (va, _) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(va > vb)
    }
    @ast.Expr::BvUGe(a, b) => {
      let (va, _) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(va >= vb)
    }
    @ast.Expr::BvSLt(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(
        @arith.bigint_to_signed(va, w) < @arith.bigint_to_signed(vb, w),
      )
    }
    @ast.Expr::BvSLe(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(
        @arith.bigint_to_signed(va, w) <= @arith.bigint_to_signed(vb, w),
      )
    }
    @ast.Expr::BvSGt(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(
        @arith.bigint_to_signed(va, w) > @arith.bigint_to_signed(vb, w),
      )
    }
    @ast.Expr::BvSGe(a, b) => {
      let (va, w) = as_bv(eval_expr(a, model))
      let (vb, _) = as_bv(eval_expr(b, model))
      @ast.Value::VBool(
        @arith.bigint_to_signed(va, w) >= @arith.bigint_to_signed(vb, w),
      )
    }
    // Arrays
    @ast.Expr::ConstArray(idx_s, v) => {
      let ev = eval_expr(v, model)
      @ast.Value::VArray(idx_s, ev.sort(), [], ev)
    }
    @ast.Expr::Select(arr, idx) => {
      let av = eval_expr(arr, model)
      let iv = eval_expr(idx, model)
      select_array(av, iv)
    }
    @ast.Expr::Store(arr, idx, val) => {
      let av = eval_expr(arr, model)
      let iv = eval_expr(idx, model)
      let vv = eval_expr(val, model)
      match av {
        @ast.Value::VArray(isrt, esrt, entries, def_v) => {
          let next : Array[(@ast.Value, @ast.Value)] = []
          for pair in entries {
            if !values_equal(pair.0, iv) {
              next.push(pair)
            }
          }
          next.push((iv, vv))
          @ast.Value::VArray(isrt, esrt, next, def_v)
        }
        _ => @ast.Value::VArray(iv.sort(), vv.sort(), [(iv, vv)], vv)
      }
    }
  }
}

///|
fn as_bool(v : @ast.Value) -> Bool {
  match v {
    @ast.Value::VBool(b) => b
    _ => false
  }
}

///|
fn as_int(v : @ast.Value) -> BigInt {
  match v {
    @ast.Value::VInt(n) => n
    @ast.Value::VReal(r) => r.floor()
    _ => 0N
  }
}

///|
fn as_real(v : @ast.Value) -> @arith.Rational {
  match v {
    @ast.Value::VReal(r) => r
    @ast.Value::VInt(n) => @arith.Rational::from_bigint(n)
    _ => @arith.Rational::zero()
  }
}

///|
fn as_bv(v : @ast.Value) -> (BigInt, Int32) {
  match v {
    @ast.Value::VBv(n, w) => (n, w)
    _ => (0N, 0)
  }
}

///|
fn select_array(arr : @ast.Value, idx : @ast.Value) -> @ast.Value {
  match arr {
    @ast.Value::VArray(_, _, entries, def_v) => {
      let mut i = entries.length()
      while i > 0 {
        i -= 1
        if values_equal(entries[i].0, idx) {
          return entries[i].1
        }
      }
      def_v
    }
    _ => @ast.Value::VInt(0N)
  }
}

///|
/// Extensional value equality (compares Arrays by extensional map semantics).
pub fn values_equal(a : @ast.Value, b : @ast.Value) -> Bool {
  match (a, b) {
    (@ast.Value::VReal(r1), @ast.Value::VInt(n2)) =>
      r1 == @arith.Rational::from_bigint(n2)
    (@ast.Value::VInt(n1), @ast.Value::VReal(r2)) =>
      @arith.Rational::from_bigint(n1) == r2
    (@ast.Value::VArray(_, _, e1, d1), @ast.Value::VArray(_, _, e2, d2)) => {
      if !values_equal(d1, d2) {
        return false
      }
      for p in e1 {
        if !values_equal(select_array(a, p.0), select_array(b, p.0)) {
          return false
        }
      }
      for p in e2 {
        if !values_equal(select_array(a, p.0), select_array(b, p.0)) {
          return false
        }
      }
      true
    }
    _ => a == b
  }
}

///|
/// Validates that every assertion evaluates to `true` under `model`.
pub fn validate_model(
  assertions : Array[@ast.Expr],
  model : @ast.Model,
) -> ValidationResult {
  for i in 0..<assertions.length() {
    let val = eval_expr(assertions[i], model)
    match val {
      @ast.Value::VBool(true) => ()
      _ =>
        return ValidationResult::Invalid(
          i,
          "assertion #" +
          i.to_string() +
          " (" +
          assertions[i].to_smtlib() +
          ") evaluated to " +
          val.to_smtlib(),
        )
    }
  }
  ValidationResult::Valid
}
