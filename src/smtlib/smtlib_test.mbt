///|
test "lexer handles comments, strings, quoted symbols, hex/bin, and decimals" {
  let src =
    #|; SMT-LIB 2.6 comment
    #|(assert (= |my var| #xdeadbeef #b1010 3.14 "hello ""world"""))
  let toks = @smtlib.tokenize(src)
  assert_eq(toks.length(), 11)
  assert_eq(toks[4].kind, @smtlib.TokenKind::Symbol("my var"))
  assert_eq(toks[5].kind, @smtlib.TokenKind::Hex("deadbeef"))
  assert_eq(toks[6].kind, @smtlib.TokenKind::Binary("1010"))
  assert_eq(toks[7].kind, @smtlib.TokenKind::Decimal("3.14"))
  assert_eq(toks[8].kind, @smtlib.TokenKind::Str("hello \"world\""))
}

///|
test "parse and elaborate full SMT-LIB script with let, define-fun, BV, and arrays" {
  let script =
    #|(set-logic QF_AUFBV)
    #|(declare-const x (_ BitVec 8))
    #|(declare-const a (Array (_ BitVec 8) Int))
    #|(define-fun inc ((v (_ BitVec 8))) (_ BitVec 8) (bvadd v (_ bv1 8)))
    #|(assert (! (let ((y (inc x)))
    #|             (and (= ((_ extract 3 0) y) #x0)
    #|                  (> (select (store a x 10) x) 5)))
    #|           :named main_prop))
    #|(check-sat)
    #|(get-model)
  let cmds = @smtlib.parse_script(script)
  assert_eq(cmds.length(), 7)
  assert_eq(cmds[0], @smtlib.Command::SetLogic("QF_AUFBV"))
  match cmds[4] {
    @smtlib.Command::Assert(expr, named) => {
      assert_eq(named, Some("main_prop"))
      assert_eq(expr.sort(), @ast.Sort::Bool)
    }
    _ => fail("expected Assert command")
  }
}

///|
test "elaborator chains comparisons and coerces int to real" {
  let script =
    #|(declare-const x Real)
    #|(declare-const y Real)
    #|(assert (< 0 x y 10))
  let cmds = @smtlib.parse_script(script)
  match cmds[2] {
    @smtlib.Command::Assert(expr, None) =>
      assert_eq(
        expr.to_smtlib(),
        "(and (< (to_real 0) x) (< x y) (< y (to_real 10)))",
      )
    _ => fail("expected Assert command")
  }
}

///|
test "elaborator scope push and pop restores declarations" {
  let script =
    #|(declare-const x Int)
    #|(push 1)
    #|(declare-const y Int)
    #|(assert (= (+ x y) 5))
    #|(pop 1)
    #|(assert (> x 0))
  let cmds = @smtlib.parse_script(script)
  assert_eq(cmds.length(), 6)
}
