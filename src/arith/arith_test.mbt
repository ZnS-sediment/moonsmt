///|
test "bigint gcd, lcm, and extended gcd identities" {
  assert_eq(@arith.bigint_gcd(48N, 18N), 6N)
  assert_eq(@arith.bigint_gcd(-48N, 18N), 6N)
  assert_eq(@arith.bigint_gcd(0N, 17N), 17N)
  assert_eq(@arith.bigint_lcm(12N, 18N), 36N)
  assert_eq(@arith.bigint_lcm(0N, 18N), 0N)
  let (g, x, y) = @arith.bigint_ext_gcd(240N, 46N)
  assert_eq(g, 2N)
  assert_eq(240N * x + 46N * y, g)
  let (g2, x2, y2) = @arith.bigint_ext_gcd(-35N, 15N)
  assert_eq(g2, 5N)
  assert_eq(-35N * x2 + 15N * y2, g2)
}

///|
test "bigint floor_div, ceil_div, and bitvector masking" {
  assert_eq(@arith.bigint_floor_div(7N, 3N), 2N)
  assert_eq(@arith.bigint_floor_div(-7N, 3N), -3N)
  assert_eq(@arith.bigint_floor_div(7N, -3N), -3N)
  assert_eq(@arith.bigint_floor_div(-7N, -3N), 2N)
  assert_eq(@arith.bigint_ceil_div(7N, 3N), 3N)
  assert_eq(@arith.bigint_ceil_div(-7N, 3N), -2N)
  assert_eq(@arith.bigint_ceil_div(6N, 3N), 2N)
  assert_eq(@arith.bigint_ceil_div(-6N, 3N), -2N)
  assert_eq(@arith.bigint_mask_bits(-1N, 8), 255N)
  assert_eq(@arith.bigint_to_signed(255N, 8), -1N)
  assert_eq(@arith.bigint_to_signed(128N, 8), -128N)
  assert_eq(@arith.bigint_to_signed(127N, 8), 127N)
  assert_true(@arith.bigint_bit_at(0b1010N, 1))
  assert_false(@arith.bigint_bit_at(0b1010N, 2))
}

///|
test "rational field laws and exact normalization" {
  let a = @arith.Rational::from_ints(2, 4)
  let b = @arith.Rational::from_ints(-3, -6)
  assert_eq(a, b)
  assert_eq(a.to_string(), "1/2")
  let c = @arith.Rational::from_ints(1, 3)
  let sum = a + c
  assert_eq(sum, @arith.Rational::from_ints(5, 6))
  assert_eq(sum - c, a)
  assert_eq(a * c, @arith.Rational::from_ints(1, 6))
  assert_eq(a / c, @arith.Rational::from_ints(3, 2))
  assert_eq((-a).abs(), a)
  assert_eq(@arith.Rational::from_ints(-7, 2).floor(), -4N)
  assert_eq(@arith.Rational::from_ints(-7, 2).ceil(), -3N)
  assert_eq(
    @arith.Rational::from_ints(-7, 2).frac(),
    @arith.Rational::from_ints(1, 2),
  )
  assert_eq(
    @arith.Rational::parse_decimal("-12.375"),
    Some(@arith.Rational::from_ints(-99, 8)),
  )
}

///|
test "rational arbitrary precision 256-bit arithmetic" {
  let big = @arith.bigint_pow2(200)
  let r1 = @arith.Rational::new(big + 1N, big)
  let r2 = @arith.Rational::new(big - 1N, big)
  assert_eq(r1 + r2, @arith.Rational::from_int(2))
  assert_eq(r1 - r2, @arith.Rational::new(2N, big))
}

///|
test "delta rational strict ordering and concrete delta instantiation" {
  let lo = @arith.DeltaRational::strict_above(@arith.Rational::from_int(2))
  let hi = @arith.DeltaRational::strict_below(@arith.Rational::from_int(3))
  assert_true(lo < hi)
  assert_true(lo > @arith.DeltaRational::from_int(2))
  assert_true(hi < @arith.DeltaRational::from_int(3))
  let d = @arith.choose_safe_delta([(lo, hi)])
  let lo_val = lo.evaluate(d)
  let hi_val = hi.evaluate(d)
  assert_true(lo_val > @arith.Rational::from_int(2))
  assert_true(hi_val < @arith.Rational::from_int(3))
  assert_true(lo_val <= hi_val)
}

///|
test "linear expression algebra and integer gcd infeasibility" {
  let x = @arith.LinearExpr::from_var(0)
  let y = @arith.LinearExpr::from_var(1)
  let e1 = x
    .scale(@arith.Rational::from_int(2))
    .add(y.scale(@arith.Rational::from_int(4)))
    .add_const(@arith.Rational::from_int(-3))
  assert_true(e1.is_integer_eq_infeasible())
  let e2 = x
    .scale(@arith.Rational::from_int(2))
    .add(y.scale(@arith.Rational::from_int(4)))
    .add_const(@arith.Rational::from_int(-6))
  assert_false(e2.is_integer_eq_infeasible())
  let vals : Map[Int32, @arith.Rational] = Map([])
  vals.set(0, @arith.Rational::from_int(1))
  vals.set(1, @arith.Rational::from_int(1))
  assert_eq(e2.eval(vals), @arith.Rational::zero())
}
