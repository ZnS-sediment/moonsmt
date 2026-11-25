///|
test "LIA rejects GCD-infeasible Diophantine equation 2x + 4y = 5" {
  let s = @lia.LiaSolver::new()
  let x = s.new_var(true)
  let y = s.new_var(true)
  let e = @arith.LinearExpr::from_term(x, @arith.Rational::from_int(2))
    .add(@arith.LinearExpr::from_term(y, @arith.Rational::from_int(4)))
    .add_const(@arith.Rational::from_int(-5))
  s.assert_constraint(e, @lra.BoundKind::Eq, 7)
  assert_eq(s.check(), @lia.LiaResult::Infeasible([7]))
}

///|
test "LIA branch-and-bound finds integer solution inside tight triangle" {
  // 2x + 2y >= 3, 2x + 2y <= 5, x >= 0, y >= 0, x - y >= 1
  // Unique integer solutions: (2, 0) has 2x+2y=4, x-y=2; (1, 0) has 2x+2y=2 (too small)
  let s = @lia.LiaSolver::new()
  let x = s.new_var(true)
  let y = s.new_var(true)
  let ex = @arith.LinearExpr::from_var(x)
  let ey = @arith.LinearExpr::from_var(y)
  let sum2 = ex
    .scale(@arith.Rational::from_int(2))
    .add(ey.scale(@arith.Rational::from_int(2)))
  s.assert_constraint(
    sum2.add_const(@arith.Rational::from_int(-3)),
    @lra.BoundKind::Ge,
    1,
  )
  s.assert_constraint(
    sum2.add_const(@arith.Rational::from_int(-5)),
    @lra.BoundKind::Le,
    2,
  )
  s.assert_constraint(ex, @lra.BoundKind::Ge, 3)
  s.assert_constraint(ey, @lra.BoundKind::Ge, 4)
  s.assert_constraint(
    ex.sub(ey).add_const(@arith.Rational::from_int(-1)),
    @lra.BoundKind::Ge,
    5,
  )
  match s.check() {
    @lia.LiaResult::Feasible(m) => {
      assert_true(m[x].is_int())
      assert_true(m[y].is_int())
      assert_eq(m[x], @arith.Rational::from_int(2))
      assert_eq(m[y], @arith.Rational::from_int(0))
    }
    _ => fail("expected integer feasible solution (2, 0)")
  }
}

///|
test "LIA proves empty integer diamond infeasible despite feasible LRA relaxation" {
  // Continuous solution exists at (1/2, 1/2), but no integer point satisfies:
  // x + y >= 1, x + y <= 1, x - y <= 0, y - x <= 0  => x = y = 1/2
  let s = @lia.LiaSolver::new()
  let x = s.new_var(true)
  let y = s.new_var(true)
  let ex = @arith.LinearExpr::from_var(x)
  let ey = @arith.LinearExpr::from_var(y)
  s.assert_constraint(
    ex.add(ey).add_const(@arith.Rational::from_int(-1)),
    @lra.BoundKind::Eq,
    1,
  )
  s.assert_constraint(ex.sub(ey), @lra.BoundKind::Eq, 2)
  match s.check() {
    @lia.LiaResult::Infeasible(_) => ()
    _ => fail("expected integer infeasibility")
  }
}

///|
test "LIA mixed integer/real constraints (QF_LIRA)" {
  // x is Int, r is Real: x < r < x + 1, 2r = 5  => r = 5/2, x = 2
  let s = @lia.LiaSolver::new()
  let x = s.new_var(true)
  let r = s.new_var(false)
  let ex = @arith.LinearExpr::from_var(x)
  let er = @arith.LinearExpr::from_var(r)
  s.assert_constraint(ex.sub(er), @lra.BoundKind::Lt, 1)
  s.assert_constraint(
    er.sub(ex).add_const(@arith.Rational::from_int(-1)),
    @lra.BoundKind::Lt,
    2,
  )
  s.assert_constraint(
    er
    .scale(@arith.Rational::from_int(2))
    .add_const(@arith.Rational::from_int(-5)),
    @lra.BoundKind::Eq,
    3,
  )
  match s.check() {
    @lia.LiaResult::Feasible(m) => {
      assert_eq(m[x], @arith.Rational::from_int(2))
      assert_eq(m[r], @arith.Rational::from_ints(5, 2))
    }
    _ => fail("expected mixed LIRA solution x=2, r=5/2")
  }
}
