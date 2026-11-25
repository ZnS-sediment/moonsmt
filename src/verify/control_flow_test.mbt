///|
test "early return inside conditional branches is verified accurately" {
  let early_abs =
    #|fn abs_early(x: int) -> int
    #|  ensures result >= 0
    #|  ensures result == x || result == -x
    #|{
    #|  if x < 0 {
    #|    return -x;
    #|  }
    #|  return x;
    #|}
  match @verify.verify_source(early_abs) {
    @verify.VerifyResult::Verified(name, n) => {
      assert_eq(name, "abs_early")
      assert_eq(n, 2)
    }
    other =>
      fail("expected early return abs verified, got: " + other.format_report())
  }
  let clamp_early =
    #|fn clamp_early(x: int, lo: int, hi: int) -> int
    #|  requires lo <= hi
    #|  ensures result >= lo && result <= hi
    #|{
    #|  if x < lo {
    #|    return lo;
    #|  }
    #|  if x > hi {
    #|    return hi;
    #|  }
    #|  return x;
    #|}
  match @verify.verify_source(clamp_early) {
    @verify.VerifyResult::Verified(_, 1) => ()
    other =>
      fail("expected clamp_early verified, got: " + other.format_report())
  }
}

///|
test "bounded while loop unrolling and inline assert verification" {
  let loop_prog =
    #|fn count_up(n: int) -> int
    #|  requires n >= 0 && n <= 4
    #|  ensures result == n
    #|{
    #|  let mut i: int = 0;
    #|  while i < n {
    #|    assert i >= 0;
    #|    i = i + 1;
    #|  }
    #|  return i;
    #|}
  match @verify.verify_source(loop_prog, unroll_bound=5) {
    @verify.VerifyResult::Verified(name, n) => {
      assert_eq(name, "count_up")
      assert_true(n >= 2)
    }
    other =>
      fail("expected bounded loop verified, got: " + other.format_report())
  }
  let bad_assert =
    #|fn bad_check(x: int) -> int
    #|  requires x >= 0
    #|  ensures result >= 0
    #|{
    #|  assert x > 0;
    #|  return x;
    #|}
  match @verify.verify_source(bad_assert) {
    @verify.VerifyResult::Counterexample(_, desc, inputs, _) => {
      assert_true(desc.contains("assertion"))
      assert_eq(inputs[0].1, "0")
    }
    other =>
      fail("expected assert counterexample x=0, got: " + other.format_report())
  }
}
