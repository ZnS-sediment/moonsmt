///|
test "dual simplex solves exact linear equations and inequalities" {
  // 2x + 3y = 7, 5x - y = 9  =>  x = 2, y = 1
  let s = @lra.Simplex::new()
  let x = s.new_var()
  let y = s.new_var()
  let e1 = @arith.LinearExpr::from_term(x, @arith.Rational::from_int(2))
    .add(@arith.LinearExpr::from_term(y, @arith.Rational::from_int(3)))
    .add_const(@arith.Rational::from_int(-7))
  let e2 = @arith.LinearExpr::from_term(x, @arith.Rational::from_int(5))
    .add(@arith.LinearExpr::from_term(y, @arith.Rational::from_int(-1)))
    .add_const(@arith.Rational::from_int(-9))
  s.assert_constraint(e1, @lra.BoundKind::Eq, 1)
  s.assert_constraint(e2, @lra.BoundKind::Eq, 2)
  assert_eq(s.check(), @lra.SimplexResult::Feasible)
  let vals = s.extract_model()
  assert_eq(vals[x], @arith.Rational::from_int(2))
  assert_eq(vals[y], @arith.Rational::from_int(1))
}

///|
test "dual simplex handles strict inequalities with DeltaRational" {
  // 0 < x < 1/100 and x + y > 1 and y < 1 => feasible with 0 < x < 1/100, y close to 1
  let s = @lra.Simplex::new()
  let x = s.new_var()
  let y = s.new_var()
  let ex = @arith.LinearExpr::from_var(x)
  let ey = @arith.LinearExpr::from_var(y)
  s.assert_constraint(ex, @lra.BoundKind::Gt, 1)
  s.assert_constraint(
    ex.add_const(@arith.Rational::from_ints(-1, 100)),
    @lra.BoundKind::Lt,
    2,
  )
  s.assert_constraint(
    ex.add(ey).add_const(@arith.Rational::from_int(-1)),
    @lra.BoundKind::Gt,
    3,
  )
  s.assert_constraint(
    ey.add_const(@arith.Rational::from_int(-1)),
    @lra.BoundKind::Lt,
    4,
  )
  assert_eq(s.check(), @lra.SimplexResult::Feasible)
  let m = s.extract_model()
  assert_true(m[x] > @arith.Rational::zero())
  assert_true(m[x] < @arith.Rational::from_ints(1, 100))
  assert_true(m[x] + m[y] > @arith.Rational::one())
  assert_true(m[y] < @arith.Rational::one())
}

///|
test "dual simplex detects infeasible system and produces minimal conflict" {
  // x + y >= 5 (tag 1), x <= 2 (tag 2), y <= 2 (tag 3), z >= 0 (tag 99 irrelevant)
  let s = @lra.Simplex::new()
  let x = s.new_var()
  let y = s.new_var()
  let z = s.new_var()
  let ex = @arith.LinearExpr::from_var(x)
  let ey = @arith.LinearExpr::from_var(y)
  let ez = @arith.LinearExpr::from_var(z)
  s.assert_constraint(
    ex.add(ey).add_const(@arith.Rational::from_int(-5)),
    @lra.BoundKind::Ge,
    1,
  )
  s.assert_constraint(
    ex.add_const(@arith.Rational::from_int(-2)),
    @lra.BoundKind::Le,
    2,
  )
  s.assert_constraint(
    ey.add_const(@arith.Rational::from_int(-2)),
    @lra.BoundKind::Le,
    3,
  )
  s.assert_constraint(ez, @lra.BoundKind::Ge, 99)
  match s.check() {
    @lra.SimplexResult::Infeasible(tags) => {
      assert_eq(tags, [1, 2, 3])
      assert_false(tags.contains(99))
    }
    @lra.SimplexResult::Feasible => fail("expected infeasible")
  }
}

///|
test "dual simplex detects strict boundary contradiction x < 3 and x >= 3" {
  let s = @lra.Simplex::new()
  let x = s.new_var()
  let ex = @arith.LinearExpr::from_var(x).add_const(
    @arith.Rational::from_int(-3),
  )
  s.assert_constraint(ex, @lra.BoundKind::Lt, 10)
  s.assert_constraint(ex, @lra.BoundKind::Ge, 20)
  assert_eq(s.check(), @lra.SimplexResult::Infeasible([10, 20]))
}
