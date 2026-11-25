///|
test "sort formatting and predicates" {
  assert_eq(@ast.Sort::Bool.to_smtlib(), "Bool")
  assert_eq(@ast.Sort::BitVec(32).to_smtlib(), "(_ BitVec 32)")
  assert_eq(
    @ast.Sort::Array(@ast.Sort::Int, @ast.Sort::BitVec(8)).to_smtlib(),
    "(Array Int (_ BitVec 8))",
  )
  assert_true(@ast.Sort::Int.is_numeric())
  assert_true(@ast.Sort::Real.is_numeric())
  assert_false(@ast.Sort::Bool.is_numeric())
  assert_eq(@ast.Sort::BitVec(16).bv_width(), Some(16))
}

///|
test "expr sort inference, formatting, substitution, and free vars" {
  let x = @ast.Expr::Var("x", @ast.Sort::Int)
  let y = @ast.Expr::Var("y", @ast.Sort::Int)
  let e = @ast.Expr::Lt(@ast.Expr::Add([x, y]), @ast.Expr::int_val(10))
  assert_eq(e.sort(), @ast.Sort::Bool)
  assert_eq(e.to_smtlib(), "(< (+ x y) 10)")
  let fv = e.free_vars()
  assert_eq(fv.length(), 2)
  assert_eq(fv.get("x"), Some(@ast.Sort::Int))
  let env : Map[String, @ast.Expr] = Map([])
  env.set("x", @ast.Expr::int_val(3))
  let sub = e.substitute(env)
  assert_eq(sub.to_smtlib(), "(< (+ 3 y) 10)")
}

///|
test "simplifier folds boolean, arithmetic, bitvector, and array expressions" {
  let p = @ast.Expr::Var("p", @ast.Sort::Bool)
  let contra = @ast.Expr::And([p, @ast.Expr::Not(p)])
  assert_eq(@ast.simplify(contra), @ast.Expr::BoolConst(false))
  let taut = @ast.Expr::Or([p, @ast.Expr::Not(p)])
  assert_eq(@ast.simplify(taut), @ast.Expr::BoolConst(true))
  let x = @ast.Expr::Var("x", @ast.Sort::Int)
  let sum = @ast.Expr::Add([@ast.Expr::int_val(2), x, @ast.Expr::int_val(3)])
  assert_eq(@ast.simplify(sum), @ast.Expr::Add([x, @ast.Expr::int_val(5)]))
  // Bit-vector 8-bit wraparound folding: 250 + 10 = 4 (mod 256)
  let bv_sum = @ast.Expr::BvAdd(
    @ast.Expr::bv_int(250, 8),
    @ast.Expr::bv_int(10, 8),
  )
  assert_eq(@ast.simplify(bv_sum), @ast.Expr::bv_int(4, 8))
  assert_eq(@ast.format_bv_literal(255N, 8), "#xff")
  assert_eq(@ast.format_bv_literal(5N, 3), "#b101")
  // Array read-over-write same & different index
  let arr = @ast.Expr::Var(
    "a",
    @ast.Sort::Array(@ast.Sort::Int, @ast.Sort::Int),
  )
  let st = @ast.Expr::Store(arr, @ast.Expr::int_val(1), @ast.Expr::int_val(99))
  assert_eq(
    @ast.simplify(@ast.Expr::Select(st, @ast.Expr::int_val(1))),
    @ast.Expr::int_val(99),
  )
  assert_eq(
    @ast.simplify(@ast.Expr::Select(st, @ast.Expr::int_val(2))),
    @ast.Expr::Select(arr, @ast.Expr::int_val(2)),
  )
}

///|
test "model formatting and function interpretation evaluation" {
  let m = @ast.Model::empty()
  m.set_const("x", @ast.Value::VInt(-7N))
  m.set_const("flag", @ast.Value::VBool(true))
  let fi = @ast.FuncInterp::new(
    [@ast.Sort::Int],
    @ast.Sort::Int,
    [([@ast.Value::VInt(1N)], @ast.Value::VInt(42N))],
    @ast.Value::VInt(0N),
  )
  assert_eq(fi.eval([@ast.Value::VInt(1N)]), @ast.Value::VInt(42N))
  assert_eq(fi.eval([@ast.Value::VInt(2N)]), @ast.Value::VInt(0N))
  m.set_func("f", fi)
  let smt = m.to_smtlib()
  assert_true(smt.contains("(define-fun x () Int (- 7))"))
  assert_true(smt.contains("(define-fun flag () Bool true)"))
  assert_true(smt.contains("(define-fun f ((x!0 Int)) Int"))
}
