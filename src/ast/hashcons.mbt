///|
/// Hash-Consed Term DAG Arena (`TermArena`) for O(1) structural sharing,
/// deduplication, and DAG-size metrics over multi-sorted `@ast.Expr` trees.
#derive(Eq, Hash, Debug)
pub struct TermId {
  id : Int32
}

///|
pub struct TermArena {
  priv exprs : Array[Expr]
  priv table : Map[Expr, TermId]
}

///|
pub fn TermArena::new() -> TermArena {
  { exprs: [], table: Map([]), }
}

///|
/// Interns `expr` bottom-up, returning its canonical `TermId`.
/// Structurally identical subterms share the exact same `TermId`.
pub fn TermArena::intern(self : TermArena, expr : Expr) -> TermId {
  match self.table.get(expr) {
    Some(tid) => return tid
    None => ()
  }
  // Intern children first so DAG count captures full subterm sharing
  for c in expr.children() {
    let _ = self.intern(c)
  }
  let tid : TermId = { id: self.exprs.length(), }
  self.exprs.push(expr)
  self.table.set(expr, tid)
  tid
}

///|
pub fn TermArena::get(self : TermArena, tid : TermId) -> Expr {
  self.exprs[tid.id]
}

///|
/// Total number of distinct shared subterms stored in the DAG arena.
pub fn TermArena::dag_size(self : TermArena) -> Int32 {
  self.exprs.length()
}

///|
/// Computes the DAG compression ratio `tree_nodes / dag_nodes` for `expr`.
pub fn dag_sharing_stats(expr : Expr) -> (Int32, Int32) {
  let arena = TermArena::new()
  let _ = arena.intern(expr)
  (expr.node_count(), arena.dag_size())
}
