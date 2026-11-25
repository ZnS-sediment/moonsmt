///|
test "exact rational interval arithmetic, intersection, and integer tightening" {
  let a = @arith.Interval::open(
    @arith.Rational::from_ints(1, 2),
    @arith.Rational::from_ints(7, 2),
  )
  assert_false(a.is_empty())
  assert_true(a.contains(@arith.Rational::from_int(1)))
  assert_false(a.contains(@arith.Rational::from_ints(1, 2)))
  let tight = a.tighten_integer()
  assert_eq(
    tight,
    @arith.Interval::closed(
      @arith.Rational::from_int(1),
      @arith.Rational::from_int(3),
    ),
  )
  // Open interval (1, 2) contains NO integers!
  let empty_int = @arith.Interval::open(
    @arith.Rational::from_int(1),
    @arith.Rational::from_int(2),
  ).tighten_integer()
  assert_true(empty_int.is_empty())
  let b = @arith.Interval::closed(
    @arith.Rational::from_int(2),
    @arith.Rational::from_int(5),
  )
  let inter = a.intersect(b)
  assert_true(inter.contains(@arith.Rational::from_int(2)))
  assert_false(inter.contains(@arith.Rational::from_ints(7, 2)))
  let sum = tight.add(b)
  assert_eq(
    sum,
    @arith.Interval::closed(
      @arith.Rational::from_int(3),
      @arith.Rational::from_int(8),
    ),
  )
  let neg_b = b.scale(@arith.Rational::from_int(-2))
  assert_eq(
    neg_b,
    @arith.Interval::closed(
      @arith.Rational::from_int(-10),
      @arith.Rational::from_int(-4),
    ),
  )
}
