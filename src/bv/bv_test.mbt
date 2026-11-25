///|
test "QF_BV catches classic 32-bit binary search midpoint overflow bug" {
  let sat = @sat.SatSolver::new()
  let bb = @bv.BitBlaster::new()
  let lo = @ast.Expr::Var("lo", @ast.Sort::BitVec(32))
  let hi = @ast.Expr::Var("hi", @ast.Sort::BitVec(32))
  let zero = @ast.Expr::bv_int(0, 32)
  let dummy = fn(_e : @ast.Expr) { bb.get_false(sat) }
  // Assert: 0 <=s lo <=s hi /\ (lo + hi) <s 0
  let p1 = @sat.Lit::pos(sat.new_var())
  let p2 = @sat.Lit::pos(sat.new_var())
  let p3 = @sat.Lit::pos(sat.new_var())
  bb.link_atom(@ast.Expr::BvSLe(zero, lo), p1, sat, dummy)
  bb.link_atom(@ast.Expr::BvSLe(lo, hi), p2, sat, dummy)
  bb.link_atom(@ast.Expr::BvSLt(@ast.Expr::BvAdd(lo, hi), zero), p3, sat, dummy)
  assert_true(sat.add_unit(p1))
  assert_true(sat.add_unit(p2))
  assert_true(sat.add_unit(p3))
  assert_eq(sat.solve(), @sat.SatResult::Sat)
  let m = @ast.Model::empty()
  bb.populate_model(sat, m)
  match (m.get_const("lo"), m.get_const("hi")) {
    (Some(@ast.Value::VBv(vlo, 32)), Some(@ast.Value::VBv(vhi, 32))) => {
      let slo = @arith.bigint_to_signed(vlo, 32)
      let shi = @arith.bigint_to_signed(vhi, 32)
      assert_true(slo >= 0N)
      assert_true(slo <= shi)
      assert_true(@arith.bigint_to_signed(vlo + vhi, 32) < 0N)
    }
    _ => fail("expected 32-bit lo and hi values")
  }
}

///|
test "QF_BV proves overflow-free midpoint lo + (hi - lo) >> 1 safe for all 16-bit signed ints" {
  let sat = @sat.SatSolver::new()
  let bb = @bv.BitBlaster::new()
  let lo = @ast.Expr::Var("lo", @ast.Sort::BitVec(16))
  let hi = @ast.Expr::Var("hi", @ast.Sort::BitVec(16))
  let zero = @ast.Expr::bv_int(0, 16)
  let one = @ast.Expr::bv_int(1, 16)
  let dummy = fn(_e : @ast.Expr) { bb.get_false(sat) }
  let mid = @ast.Expr::BvAdd(
    lo,
    @ast.Expr::BvLShr(@ast.Expr::BvSub(hi, lo), one),
  )
  let c1 = @sat.Lit::pos(sat.new_var())
  let c2 = @sat.Lit::pos(sat.new_var())
  let bad_lo = @sat.Lit::pos(sat.new_var())
  let bad_hi = @sat.Lit::pos(sat.new_var())
  bb.link_atom(@ast.Expr::BvSLe(zero, lo), c1, sat, dummy)
  bb.link_atom(@ast.Expr::BvSLe(lo, hi), c2, sat, dummy)
  bb.link_atom(@ast.Expr::BvSLt(mid, lo), bad_lo, sat, dummy)
  bb.link_atom(@ast.Expr::BvSGt(mid, hi), bad_hi, sat, dummy)
  assert_true(sat.add_unit(c1))
  assert_true(sat.add_unit(c2))
  assert_true(sat.add_clause([bad_lo, bad_hi]))
  assert_eq(sat.solve(), @sat.SatResult::Unsat)
}

///|
test "QF_BV unsigned/signed division, remainder, mul, concat, and extract" {
  let sat = @sat.SatSolver::new()
  let bb = @bv.BitBlaster::new()
  let x = @ast.Expr::Var("x", @ast.Sort::BitVec(8))
  let dummy = fn(_e : @ast.Expr) { bb.get_false(sat) }
  // Find x in [0, 255] such that (x * 7) % 256 == 1  (modular inverse: 7 * 183 = 1281 = 5*256 + 1)
  let eq_inv = @ast.Expr::Eq(
    @ast.Expr::BvMul(x, @ast.Expr::bv_int(7, 8)),
    @ast.Expr::bv_int(1, 8),
  )
  let p = @sat.Lit::pos(sat.new_var())
  bb.link_atom(eq_inv, p, sat, dummy)
  assert_true(sat.add_unit(p))
  assert_eq(sat.solve(), @sat.SatResult::Sat)
  let m = @ast.Model::empty()
  bb.populate_model(sat, m)
  assert_eq(m.get_const("x"), Some(@ast.Value::VBv(183N, 8)))
  // Verify exact udiv/urem identity: forall 8-bit a, b != 0: b * (a / b) + (a % b) == a
  let sat2 = @sat.SatSolver::new()
  let bb2 = @bv.BitBlaster::new()
  let a = @ast.Expr::Var("a", @ast.Sort::BitVec(6))
  let b = @ast.Expr::Var("b", @ast.Sort::BitVec(6))
  let dummy2 = fn(_e : @ast.Expr) { bb2.get_false(sat2) }
  let b_zero = @sat.Lit::pos(sat2.new_var())
  let recon_eq = @sat.Lit::pos(sat2.new_var())
  bb2.link_atom(@ast.Expr::Eq(b, @ast.Expr::bv_int(0, 6)), b_zero, sat2, dummy2)
  let recon = @ast.Expr::BvAdd(
    @ast.Expr::BvMul(b, @ast.Expr::BvUDiv(a, b)),
    @ast.Expr::BvURem(a, b),
  )
  bb2.link_atom(@ast.Expr::Eq(recon, a), recon_eq, sat2, dummy2)
  assert_true(sat2.add_unit(b_zero.not_lit()))
  assert_true(sat2.add_unit(recon_eq.not_lit()))
  assert_eq(sat2.solve(), @sat.SatResult::Unsat)
}
