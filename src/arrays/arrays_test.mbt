///|
test "array theory generates McCarthy ROW-same and ROW-diff lemmas" {
  let at = @arrays.ArrayTheory::new()
  let arr = @ast.Expr::Var(
    "a",
    @ast.Sort::Array(@ast.Sort::Int, @ast.Sort::Int),
  )
  let i = @ast.Expr::Var("i", @ast.Sort::Int)
  let j = @ast.Expr::Var("j", @ast.Sort::Int)
  let v = @ast.Expr::Var("v", @ast.Sort::Int)
  let st = @ast.Expr::Store(arr, i, v)
  let sel = @ast.Expr::Select(st, j)
  let atom = @ast.Expr::Eq(sel, @ast.Expr::int_val(42))
  let lemmas = at.generate_lemmas([(atom, true)])
  // Simplifier automatically reduces ROW-same on identical index to true,
  // leaving the two conditional McCarthy axioms for distinct symbolic indices (i, j):
  assert_eq(lemmas.length(), 2)
  // Second call on identical atoms emits no duplicate lemmas
  let lemmas2 = at.generate_lemmas([(atom, true)])
  assert_eq(lemmas2.length(), 0)
}

///|
test "array theory generates extensionality witness for disequality" {
  let at = @arrays.ArrayTheory::new()
  let a = @ast.Expr::Var("a", @ast.Sort::Array(@ast.Sort::Int, @ast.Sort::Int))
  let b = @ast.Expr::Var("b", @ast.Sort::Array(@ast.Sort::Int, @ast.Sort::Int))
  let lemmas = at.generate_lemmas([(@ast.Expr::Eq(a, b), false)])
  assert_eq(lemmas.length(), 1)
  assert_true(lemmas[0].to_smtlib().contains("__arr_ext_k_0"))
}
