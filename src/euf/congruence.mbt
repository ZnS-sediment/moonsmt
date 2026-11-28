///|
/// Outcome of an EUF consistency check.
#derive(Eq, Debug)
pub(all) enum EufResult {
  Consistent
  Conflict(Array[Int32])
}

///|
priv enum ProofEdge {
  Direct(Int32) // assertion tag justifying u = v
  Congruence(Int32, Int32) // two congruent App node IDs (n1, n2)
}

///|
priv struct EufNode {
  expr : @ast.Expr
  symbol : String
  args : Array[Int32]
}

///|
priv struct Diseq {
  lhs : Int32
  rhs : Int32
  tag : Int32
}

///|
/// Proof-producing Congruence Closure engine (Nieuwenhuis–Oliveras algorithm).
///
/// Supports arbitrary uninterpreted functions, constants, nested terms,
/// congruence propagation, minimal conflict explanation via an explicit
/// proof forest, and finite model extraction.
pub struct EufSolver {
  priv nodes : Array[EufNode]
  priv expr_to_id : Map[@ast.Expr, Int32]
  priv uf_parent : Array[Int32]
  priv class_members : Array[Array[Int32]]
  priv use_list : Array[Array[Int32]] // rep -> app nodes using a member of this class
  priv lookup : Map[String, Int32] // canonical signature "sym(r1,r2,...)" -> app node id
  // Proof forest: proof_parent[v] = -1 if root, else parent node id + edge reason
  priv proof_parent : Array[Int32]
  priv proof_reason : Array[ProofEdge?]
  priv pending : Array[(Int32, Int32, ProofEdge)]
  priv diseqs : Array[Diseq]
}

///|
pub fn EufSolver::new() -> EufSolver {
  {
    nodes: [],
    expr_to_id: Map([]),
    uf_parent: [],
    class_members: [],
    use_list: [],
    lookup: Map([]),
    proof_parent: [],
    proof_reason: [],
    pending: [],
    diseqs: [],
  }
}

///|
/// Interns an `@ast.Expr` recursively into the congruence closure E-graph.
pub fn EufSolver::intern(self : EufSolver, expr : @ast.Expr) -> Int32 {
  match self.expr_to_id.get(expr) {
    Some(id) => return id
    None => ()
  }
  let (symbol, args, is_app) = match expr {
    @ast.Expr::App(name, arg_exprs, _) => {
      let ids = arg_exprs.map(fn(a) { self.intern(a) })
      (name, ids, true)
    }
    @ast.Expr::Select(arr, idx) => {
      let a_id = self.intern(arr)
      let i_id = self.intern(idx)
      ("__select", [a_id, i_id], true)
    }
    @ast.Expr::Store(arr, idx, val) => {
      let a_id = self.intern(arr)
      let i_id = self.intern(idx)
      let v_id = self.intern(val)
      ("__store", [a_id, i_id, v_id], true)
    }
    _ => (expr.to_smtlib(), [], false)
  }
  let id = self.nodes.length()
  self.nodes.push({ expr, symbol, args, })
  self.expr_to_id.set(expr, id)
  self.uf_parent.push(id)
  self.class_members.push([id])
  self.use_list.push([])
  self.proof_parent.push(-1)
  self.proof_reason.push(None)
  if is_app {
    for arg_id in args {
      let r = self.find(arg_id)
      self.use_list[r].push(id)
    }
    let sig = self.signature_of(id)
    match self.lookup.get(sig) {
      Some(existing) =>
        self.pending.push((id, existing, ProofEdge::Congruence(id, existing)))
      None => self.lookup.set(sig, id)
    }
  }
  id
}

///|
pub fn EufSolver::find(self : EufSolver, x : Int32) -> Int32 {
  let mut r = x
  while self.uf_parent[r] != r {
    r = self.uf_parent[r]
  }
  let mut cur = x
  while self.uf_parent[cur] != r {
    let next = self.uf_parent[cur]
    self.uf_parent[cur] = r
    cur = next
  }
  r
}

///|
pub fn EufSolver::are_equal(self : EufSolver, a : Int32, b : Int32) -> Bool {
  self.find(a) == self.find(b)
}

///|
pub fn EufSolver::expr_of(self : EufSolver, id : Int32) -> @ast.Expr {
  self.nodes[id].expr
}

///|
pub fn EufSolver::num_terms(self : EufSolver) -> Int32 {
  self.nodes.length()
}

///|
fn EufSolver::signature_of(self : EufSolver, id : Int32) -> String {
  let node = self.nodes[id]
  let sb = StringBuilder()
  sb.write_string(node.symbol)
  sb.write_char('(')
  for i in 0..<node.args.length() {
    if i > 0 {
      sb.write_char(',')
    }
    sb.write_string(self.find(node.args[i]).to_string())
  }
  sb.write_char(')')
  sb.to_string()
}

///|
/// Re-roots the proof forest tree containing `u` so that `u` becomes its root,
/// preserving exact edge justifications in reversed orientation.
fn EufSolver::make_proof_root(self : EufSolver, u : Int32) -> Unit {
  let path : Array[Int32] = []
  let reasons : Array[ProofEdge?] = []
  let mut cur = u
  while cur != -1 {
    path.push(cur)
    reasons.push(self.proof_reason[cur])
    cur = self.proof_parent[cur]
  }
  // Reverse parent links along path[0..k-1]
  let mut i = path.length() - 1
  while i > 0 {
    let parent_node = path[i]
    let child_node = path[i - 1]
    self.proof_parent[parent_node] = child_node
    self.proof_reason[parent_node] = reasons[i - 1]
    i -= 1
  }
  self.proof_parent[u] = -1
  self.proof_reason[u] = None
}

///|
fn EufSolver::add_proof_edge(
  self : EufSolver,
  u : Int32,
  v : Int32,
  edge : ProofEdge,
) -> Unit {
  self.make_proof_root(u)
  self.proof_parent[u] = v
  self.proof_reason[u] = Some(edge)
}

///|
/// Asserts `lhs = rhs` justified by assertion `tag`, propagating congruences.
pub fn EufSolver::assert_eq(
  self : EufSolver,
  lhs : @ast.Expr,
  rhs : @ast.Expr,
  tag : Int32,
) -> Unit {
  let u = self.intern(lhs)
  let v = self.intern(rhs)
  self.pending.push((u, v, ProofEdge::Direct(tag)))
  self.propagate()
}

///|
/// Asserts `lhs != rhs` justified by assertion `tag`.
pub fn EufSolver::assert_neq(
  self : EufSolver,
  lhs : @ast.Expr,
  rhs : @ast.Expr,
  tag : Int32,
) -> Unit {
  let u = self.intern(lhs)
  let v = self.intern(rhs)
  self.diseqs.push({ lhs: u, rhs: v, tag, })
}

///|
fn EufSolver::propagate(self : EufSolver) -> Unit {
  while self.pending.length() > 0 {
    let (a, b, edge) = self.pending.pop().unwrap()
    let ra = self.find(a)
    let rb = self.find(b)
    if ra == rb {
      continue
    }
    // Always merge smaller equivalence class into larger for O(n log n) updates
    let (small, large) = if self.class_members[ra].length() <=
      self.class_members[rb].length() {
      (ra, rb)
    } else {
      (rb, ra)
    }
    // Record exact proof edge between the actual terms (a, b)
    self.add_proof_edge(a, b, edge)
    // Merge equivalence class `small` into `large`
    self.uf_parent[small] = large
    for m in self.class_members[small] {
      self.class_members[large].push(m)
    }
    self.class_members[small].clear()
    // Re-index all applications in `use_list[small]`
    let uses = self.use_list[small].copy()
    self.use_list[small].clear()
    for app_id in uses {
      let sig = self.signature_of(app_id)
      match self.lookup.get(sig) {
        Some(existing) =>
          if self.find(app_id) != self.find(existing) {
            self.pending.push(
              (app_id, existing, ProofEdge::Congruence(app_id, existing)),
            )
          }
        None => self.lookup.set(sig, app_id)
      }
      self.use_list[large].push(app_id)
    }
  }
}

///|
/// Explains why `a` and `b` are in the same equivalence class by walking the
/// proof forest to their Lowest Common Ancestor and recursively expanding
/// congruence edges. Returns the minimal set of `Direct(tag)` assertion tags.
pub fn EufSolver::explain(
  self : EufSolver,
  a : Int32,
  b : Int32,
) -> Array[Int32] {
  let tags : Set[Int32] = Set([])
  let visited_pairs : Set[(Int32, Int32)] = Set([])
  self.explain_rec(a, b, tags, visited_pairs)
  let out : Array[Int32] = []
  tags.each(fn(t) { out.push(t) })
  out.sort()
  out
}

///|
fn EufSolver::explain_rec(
  self : EufSolver,
  a : Int32,
  b : Int32,
  tags : Set[Int32],
  visited : Set[(Int32, Int32)],
) -> Unit {
  if a == b {
    return
  }
  let pair = if a < b { (a, b) } else { (b, a) }
  if visited.contains(pair) {
    return
  }
  visited.insert(pair)
  // Collect ancestors of `a` in the proof forest
  let anc_a : Set[Int32] = Set([])
  let mut cur = a
  while cur != -1 {
    anc_a.insert(cur)
    cur = self.proof_parent[cur]
  }
  // Walk up from `b` to find Lowest Common Ancestor (LCA)
  let mut lca = b
  while lca != -1 && !anc_a.contains(lca) {
    lca = self.proof_parent[lca]
  }
  // Collect edges along `a -> lca` and `b -> lca`
  let pending_cong : Array[(Int32, Int32)] = []
  let walk = fn(start : Int32) -> Unit {
    let mut node = start
    while node != lca && node != -1 {
      match self.proof_reason[node] {
        Some(Direct(t)) => tags.insert(t)
        Some(Congruence(n1, n2)) => pending_cong.push((n1, n2))
        None => ()
      }
      node = self.proof_parent[node]
    }
  }
  walk(a)
  walk(b)
  for cp in pending_cong {
    let (n1, n2) = cp
    let args1 = self.nodes[n1].args
    let args2 = self.nodes[n2].args
    for i in 0..<args1.length() {
      self.explain_rec(args1[i], args2[i], tags, visited)
    }
  }
}

///|
/// Checks all asserted disequalities against the congruence closure.
/// Returns `Conflict(tags)` with minimal conflict explanation if any disequality
/// is violated, or `Consistent` otherwise.
pub fn EufSolver::check(self : EufSolver) -> EufResult {
  self.propagate()
  for d in self.diseqs {
    if self.find(d.lhs) == self.find(d.rhs) {
      let reasons = self.explain(d.lhs, d.rhs)
      if !reasons.contains(d.tag) {
        reasons.push(d.tag)
      }
      reasons.sort()
      return EufResult::Conflict(reasons)
    }
  }
  EufResult::Consistent
}

///|
/// Extracts concrete uninterpreted values and finite function interpretations
/// consistent with all equivalence classes, optionally respecting external
/// assignments (e.g., from LRA/LIA/BV) for shared terms.
pub fn EufSolver::populate_model(
  self : EufSolver,
  model : @ast.Model,
  external_vals : Map[@ast.Expr, @ast.Value],
) -> Unit {
  // First assign each equivalence class representative a concrete value
  let rep_val : Map[Int32, @ast.Value] = Map([])
  let next_domain_id : Map[String, Int32] = Map([])
  // Priority 1: constants or externally solved values in the class
  for id in 0..<self.nodes.length() {
    let r = self.find(id)
    if rep_val.contains(r) {
      continue
    }
    let e = self.nodes[id].expr
    match external_vals.get(e) {
      Some(v) => rep_val.set(r, v)
      None =>
        match e {
          @ast.Expr::BoolConst(b) => rep_val.set(r, @ast.Value::VBool(b))
          @ast.Expr::IntConst(n) => rep_val.set(r, @ast.Value::VInt(n))
          @ast.Expr::RealConst(q) => rep_val.set(r, @ast.Value::VReal(q))
          @ast.Expr::BvConst(v, w) => rep_val.set(r, @ast.Value::VBv(v, w))
          _ => ()
        }
    }
  }
  // Priority 2: fresh distinct domain values for remaining classes
  for id in 0..<self.nodes.length() {
    let r = self.find(id)
    if rep_val.contains(r) {
      continue
    }
    let s = self.nodes[id].expr.sort()
    match s {
      @ast.Sort::Uninterpreted(sname) => {
        let did = match next_domain_id.get(sname) {
          Some(k) => k
          None => 0
        }
        next_domain_id.set(sname, did + 1)
        rep_val.set(r, @ast.Value::VUninterp(sname, did))
      }
      _ => rep_val.set(r, @ast.Value::default_for_sort(s))
    }
  }
  // Emit constants and build function tables
  let fn_entries : Map[
    String,
    (Array[@ast.Sort], @ast.Sort, Array[(Array[@ast.Value], @ast.Value)]),
  ] = Map([])
  for id in 0..<self.nodes.length() {
    let node = self.nodes[id]
    let r = self.find(id)
    let val = rep_val.get(r).unwrap()
    match node.expr {
      @ast.Expr::Var(name, _) =>
        if !model.consts.contains(name) {
          model.set_const(name, val)
        }
      @ast.Expr::App(fname, arg_exprs, ret_s) => {
        let arg_vals = node.args.map(fn(aid) {
          rep_val.get(self.find(aid)).unwrap()
        })
        match fn_entries.get(fname) {
          Some((_, _, table)) => {
            let mut exists = false
            for row in table {
              if row.0 == arg_vals {
                exists = true
                break
              }
            }
            if !exists {
              table.push((arg_vals, val))
            }
          }
          None => {
            let param_sorts = arg_exprs.map(fn(ae) { ae.sort() })
            fn_entries.set(fname, (param_sorts, ret_s, [(arg_vals, val)]))
          }
        }
      }
      _ => ()
    }
  }
  fn_entries.each(fn(fname, info) {
    let (psorts, rsort, entries) = info
    let def_v = if entries.length() > 0 {
      entries[0].1
    } else {
      @ast.Value::default_for_sort(rsort)
    }
    model.set_func(fname, @ast.FuncInterp::new(psorts, rsort, entries, def_v))
  })
}
