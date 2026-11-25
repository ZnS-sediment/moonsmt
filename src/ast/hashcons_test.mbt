///|
test "hash-consed TermArena deduplicates exponentially shared DAG terms" {
  let x = @ast.Expr::Var("x", @ast.Sort::Int)
  let mut t = x
  // Build binary tree of depth 8 where left == right: 2^9 - 1 = 511 tree nodes, only 9 DAG nodes!
  for _ in 0..<8 {
    t = @ast.Expr::Add([t, t])
  }
  let (tree_sz, dag_sz) = @ast.dag_sharing_stats(t)
  assert_eq(tree_sz, 511)
  assert_eq(dag_sz, 9)
  let arena = @ast.TermArena::new()
  let id1 = arena.intern(t)
  let id2 = arena.intern(t)
  assert_eq(id1, id2)
  assert_eq(arena.get(id1), t)
}
