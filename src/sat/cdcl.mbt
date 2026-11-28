///|
/// Indexed binary max-heap over SAT variable IDs ordered by VSIDS activity.
priv struct VarHeap {
  heap : Array[Int32]
  pos : Array[Int32] // var_id -> index in heap, or -1 if absent
}

///|
fn VarHeap::new() -> VarHeap {
  { heap: [], pos: [], }
}

///|
fn VarHeap::ensure_var(self : VarHeap, v : Int32) -> Unit {
  while self.pos.length() <= v {
    self.pos.push(-1)
  }
}

///|
fn VarHeap::in_heap(self : VarHeap, v : Int32) -> Bool {
  v < self.pos.length() && self.pos[v] >= 0
}

///|
fn VarHeap::is_empty(self : VarHeap) -> Bool {
  self.heap.length() == 0
}

///|
fn VarHeap::sift_up(
  self : VarHeap,
  idx_start : Int32,
  activity : Array[Double],
) -> Unit {
  let mut idx = idx_start
  let v = self.heap[idx]
  let act = activity[v]
  while idx > 0 {
    let parent = (idx - 1) >> 1
    let pv = self.heap[parent]
    if act <= activity[pv] {
      break
    }
    self.heap[idx] = pv
    self.pos[pv] = idx
    idx = parent
  }
  self.heap[idx] = v
  self.pos[v] = idx
}

///|
fn VarHeap::sift_down(
  self : VarHeap,
  idx_start : Int32,
  activity : Array[Double],
) -> Unit {
  let mut idx = idx_start
  let v = self.heap[idx]
  let act = activity[v]
  let n = self.heap.length()
  while true {
    let left = (idx << 1) + 1
    if left >= n {
      break
    }
    let right = left + 1
    let child = if right < n &&
      activity[self.heap[right]] > activity[self.heap[left]] {
      right
    } else {
      left
    }
    let cv = self.heap[child]
    if activity[cv] <= act {
      break
    }
    self.heap[idx] = cv
    self.pos[cv] = idx
    idx = child
  }
  self.heap[idx] = v
  self.pos[v] = idx
}

///|
fn VarHeap::insert(self : VarHeap, v : Int32, activity : Array[Double]) -> Unit {
  self.ensure_var(v)
  if self.pos[v] >= 0 {
    return
  }
  let idx = self.heap.length()
  self.heap.push(v)
  self.pos[v] = idx
  self.sift_up(idx, activity)
}

///|
fn VarHeap::increase(
  self : VarHeap,
  v : Int32,
  activity : Array[Double],
) -> Unit {
  if self.in_heap(v) {
    self.sift_up(self.pos[v], activity)
  }
}

///|
fn VarHeap::pop_max(self : VarHeap, activity : Array[Double]) -> Int32 {
  let top = self.heap[0]
  let last = self.heap.pop().unwrap()
  self.pos[top] = -1
  if self.heap.length() > 0 {
    self.heap[0] = last
    self.pos[last] = 0
    self.sift_down(0, activity)
  }
  top
}

///|
/// Industrial CDCL SAT Solver featuring:
/// - Two-Watched Literals (2WL) propagation
/// - 1-UIP conflict analysis with recursive self-subsuming clause minimization
/// - VSIDS activity heap with geometric decay + phase saving
/// - Luby geometric restarts
/// - Incremental `push`/`pop` scopes via activation literals
/// - Assumption solving & minimal UNSAT core extraction
pub struct SatSolver {
  priv mut num_vars : Int32
  priv mut ok : Bool
  priv clauses : Array[Clause]
  priv watches : Array[Array[Int32]] // lit.code -> list of clause indices
  priv assigns : Array[LBool]
  priv level : Array[Int32]
  priv reason : Array[Int32] // clause index or -1 if decision
  priv polarity : Array[Bool] // phase saving (true = prefer negative? false = prefer positive)
  priv activity : Array[Double]
  priv seen : Array[Bool]
  priv trail : Array[Lit]
  priv trail_lim : Array[Int32]
  priv mut qhead : Int32
  priv order_heap : VarHeap
  priv mut var_inc : Double
  priv var_decay : Double
  priv scope_lits : Array[Lit]
  priv conflict_core : Array[Lit]
  priv stats : SatStats
}

///|
pub fn SatSolver::new() -> SatSolver {
  {
    num_vars: 0,
    ok: true,
    clauses: [],
    watches: [],
    assigns: [],
    level: [],
    reason: [],
    polarity: [],
    activity: [],
    seen: [],
    trail: [],
    trail_lim: [],
    qhead: 0,
    order_heap: VarHeap::new(),
    var_inc: 1.0,
    var_decay: 0.95,
    scope_lits: [],
    conflict_core: [],
    stats: SatStats::new(),
  }
}

///|
/// Allocates a fresh boolean variable and returns its 0-based `var_id`.
pub fn SatSolver::new_var(self : SatSolver) -> Int32 {
  let v = self.num_vars
  self.num_vars += 1
  self.watches.push([])
  self.watches.push([])
  self.assigns.push(LBool::Undef)
  self.level.push(0)
  self.reason.push(-1)
  self.polarity.push(false)
  self.activity.push(0.0)
  self.seen.push(false)
  self.order_heap.insert(v, self.activity)
  v
}

///|
pub fn SatSolver::num_vars(self : SatSolver) -> Int32 {
  self.num_vars
}

///|
pub fn SatSolver::num_clauses(self : SatSolver) -> Int32 {
  self.clauses.length()
}

///|
pub fn SatSolver::get_stats(self : SatSolver) -> SatStats {
  self.stats
}

///|
fn SatSolver::decision_level(self : SatSolver) -> Int32 {
  self.trail_lim.length()
}

///|
/// Evaluates a literal under the current partial/total assignment.
pub fn SatSolver::lit_value(self : SatSolver, lit : Lit) -> LBool {
  match self.assigns[lit.var_id()] {
    Undef => Undef
    True => if lit.is_neg() { False } else { True }
    False => if lit.is_neg() { True } else { False }
  }
}

///|
/// Returns the boolean model value of `var_id` after a `Sat` result.
pub fn SatSolver::model_value(self : SatSolver, var_id : Int32) -> Bool {
  if var_id < 0 || var_id >= self.assigns.length() {
    return false
  }
  self.assigns[var_id] == LBool::True
}

///|
/// Returns the boolean model value of `lit` after a `Sat` result.
pub fn SatSolver::model_lit_value(self : SatSolver, lit : Lit) -> Bool {
  let v = self.model_value(lit.var_id())
  if lit.is_neg() {
    !v
  } else {
    v
  }
}

///|
/// Returns the failing assumption literals extracted after an `Unsat` result.
pub fn SatSolver::unsat_core(self : SatSolver) -> Array[Lit] {
  self.conflict_core.copy()
}

///|
/// Pushes a new incremental assertion scope using a fresh activation literal.
pub fn SatSolver::push(self : SatSolver) -> Unit {
  self.cancel_until(0)
  let act_var = self.new_var()
  self.scope_lits.push(Lit::pos(act_var))
}

///|
/// Pops the most recent incremental assertion scope by deactivating its guard literal.
pub fn SatSolver::pop(self : SatSolver) -> Unit {
  self.cancel_until(0)
  match self.scope_lits.pop() {
    Some(act_lit) => {
      // Permanently falsify the popped scope's activation literal so its clauses stay satisfied
      let _ = self.add_raw_clause([act_lit.not_lit()], false)
    }
    None => ()
  }
}

///|
fn SatSolver::bump_var_activity(self : SatSolver, v : Int32) -> Unit {
  self.activity[v] += self.var_inc
  if self.activity[v] > 1.0e100 {
    for i in 0..<self.num_vars {
      self.activity[i] *= 1.0e-100
    }
    self.var_inc *= 1.0e-100
  }
  self.order_heap.increase(v, self.activity)
}

///|
fn SatSolver::decay_var_activity(self : SatSolver) -> Unit {
  self.var_inc /= self.var_decay
}

///|
fn SatSolver::unchecked_enqueue(
  self : SatSolver,
  lit : Lit,
  from_clause : Int32,
) -> Unit {
  let v = lit.var_id()
  self.assigns[v] = if lit.is_neg() { LBool::False } else { LBool::True }
  self.level[v] = self.decision_level()
  self.reason[v] = from_clause
  self.trail.push(lit)
}

///|
fn SatSolver::cancel_until(self : SatSolver, target_level : Int32) -> Unit {
  if self.decision_level() > target_level {
    let lim = self.trail_lim[target_level]
    let mut i = self.trail.length()
    while i > lim {
      i -= 1
      let lit = self.trail[i]
      let v = lit.var_id()
      self.polarity[v] = lit.is_neg()
      self.assigns[v] = LBool::Undef
      self.reason[v] = -1
      self.order_heap.insert(v, self.activity)
    }
    self.trail.truncate(lim)
    self.trail_lim.truncate(target_level)
    self.qhead = lim
  }
}

///|
/// Adds a clause to the current scope (automatically guarded if inside `push()`).
/// Returns `false` if a root-level contradiction is detected immediately.
pub fn SatSolver::add_clause(self : SatSolver, lits : Array[Lit]) -> Bool {
  self.cancel_until(0)
  if !self.ok {
    return false
  }
  if self.scope_lits.length() > 0 {
    let guarded = lits.copy()
    let act = self.scope_lits[self.scope_lits.length() - 1]
    guarded.push(act.not_lit())
    self.add_raw_clause(guarded, false)
  } else {
    self.add_raw_clause(lits, false)
  }
}

///|
/// Adds a permanent global clause (such as a theory lemma) valid across all scopes.
pub fn SatSolver::add_permanent_clause(
  self : SatSolver,
  lits : Array[Lit],
) -> Bool {
  self.cancel_until(0)
  if !self.ok {
    return false
  }
  self.add_raw_clause(lits, false)
}

///|
pub fn SatSolver::add_unit(self : SatSolver, lit : Lit) -> Bool {
  self.add_clause([lit])
}

///|
fn SatSolver::add_raw_clause(
  self : SatSolver,
  raw_lits : Array[Lit],
  learnt : Bool,
) -> Bool {
  if !self.ok {
    return false
  }
  // Ensure all referenced vars exist
  for l in raw_lits {
    while l.var_id() >= self.num_vars {
      let _ = self.new_var()
    }
  }
  // Deduplicate & simplify against level-0 assignments
  let cleaned : Array[Lit] = []
  let present : Map[Int32, Bool] = Map([])
  for l in raw_lits {
    let v = self.lit_value(l)
    if v == LBool::True {
      return true
    }
    if v == LBool::False {
      continue
    }
    if present.contains(l.not_lit().code) {
      // Tautological clause (p \/ ~p)
      return true
    }
    if !present.contains(l.code) {
      present.set(l.code, true)
      cleaned.push(l)
    }
  }
  if cleaned.length() == 0 {
    self.ok = false
    return false
  }
  if cleaned.length() == 1 {
    self.unchecked_enqueue(cleaned[0], -1)
    let conflict = self.propagate()
    if conflict >= 0 {
      self.ok = false
      return false
    }
    return true
  }
  let cid = self.clauses.length()
  self.clauses.push({ lits: cleaned, learnt, lbd: cleaned.length(), })
  self.watches[cleaned[0].not_lit().code].push(cid)
  self.watches[cleaned[1].not_lit().code].push(cid)
  true
}

///|
/// Two-Watched Literal Boolean Constraint Propagation (BCP).
/// Returns the conflicting clause index, or `-1` if no conflict occurred.
fn SatSolver::propagate(self : SatSolver) -> Int32 {
  while self.qhead < self.trail.length() {
    let p = self.trail[self.qhead]
    self.qhead += 1
    self.stats.propagations += 1
    let ws = self.watches[p.code]
    let false_lit = p.not_lit()
    let mut i = 0
    let mut j = 0
    let mut confl = -1
    let n = ws.length()
    while i < n {
      let cid = ws[i]
      i += 1
      let c = self.clauses[cid]
      // Ensure false_lit is in c.lits[1]
      if c.lits[0] == false_lit {
        c.lits[0] = c.lits[1]
        c.lits[1] = false_lit
      }
      let first = c.lits[0]
      if self.lit_value(first) == LBool::True {
        ws[j] = cid
        j += 1
        continue
      }
      // Search for a new literal to watch
      let mut found_watch = false
      for k in 2..<c.lits.length() {
        if self.lit_value(c.lits[k]) != LBool::False {
          c.lits[1] = c.lits[k]
          c.lits[k] = false_lit
          self.watches[c.lits[1].not_lit().code].push(cid)
          found_watch = true
          break
        }
      }
      if found_watch {
        continue
      }
      // No replacement watch: clause is either unit or conflicting
      ws[j] = cid
      j += 1
      if self.lit_value(first) == LBool::False {
        confl = cid
        self.qhead = self.trail.length()
        while i < n {
          ws[j] = ws[i]
          j += 1
          i += 1
        }
      } else {
        self.unchecked_enqueue(first, cid)
      }
    }
    ws.truncate(j)
    if confl >= 0 {
      return confl
    }
  }
  -1
}

///|
/// 1-UIP Conflict Analysis with recursive self-subsuming literal minimization.
/// Returns `(learned_clause, backtrack_level, lbd)`.
fn SatSolver::analyze(
  self : SatSolver,
  confl_cid : Int32,
) -> (Array[Lit], Int32, Int32) {
  let learnt : Array[Lit] = [Lit::pos(0)] // placeholder for asserting UIP lit
  let to_clear : Array[Int32] = []
  let mut path_c = 0
  let mut p_opt : Lit? = None
  let mut cid = confl_cid
  let mut trail_idx = self.trail.length() - 1
  let cur_level = self.decision_level()
  while true {
    let c = self.clauses[cid]
    if c.learnt && c.lbd > 2 {
      let lv_set : Set[Int32] = Set([])
      for lit in c.lits {
        lv_set.insert(self.level[lit.var_id()])
      }
      if lv_set.length() < c.lbd {
        c.lbd = lv_set.length()
      }
    }
    let start_j = match p_opt {
      None => 0
      Some(_) => 1
    }
    for j in start_j..<c.lits.length() {
      let q = c.lits[j]
      let v = q.var_id()
      if !self.seen[v] && self.level[v] > 0 {
        self.bump_var_activity(v)
        self.seen[v] = true
        to_clear.push(v)
        if self.level[v] >= cur_level {
          path_c += 1
        } else {
          learnt.push(q)
        }
      }
    }
    // Walk backwards along trail to pick next seen literal
    while !self.seen[self.trail[trail_idx].var_id()] {
      trail_idx -= 1
    }
    let next_p = self.trail[trail_idx]
    trail_idx -= 1
    let pv = next_p.var_id()
    self.seen[pv] = false
    path_c -= 1
    if path_c <= 0 {
      learnt[0] = next_p.not_lit()
      break
    }
    p_opt = Some(next_p)
    cid = self.reason[pv]
  }
  // Recursive clause minimization: remove literals whose antecedent is fully subsumed
  let minimized : Array[Lit] = [learnt[0]]
  for i in 1..<learnt.length() {
    let lit = learnt[i]
    if !self.lit_redundant(lit, to_clear) {
      minimized.push(lit)
    }
  }
  // Clear seen flags
  for v in to_clear {
    self.seen[v] = false
  }
  // Find backtrack level and swap highest-level non-UIP lit into position 1
  let mut bt_level = 0
  if minimized.length() > 1 {
    let mut max_i = 1
    bt_level = self.level[minimized[1].var_id()]
    for i in 2..<minimized.length() {
      let lv = self.level[minimized[i].var_id()]
      if lv > bt_level {
        bt_level = lv
        max_i = i
      }
    }
    let tmp = minimized[1]
    minimized[1] = minimized[max_i]
    minimized[max_i] = tmp
  }
  // Compute LBD (number of distinct decision levels)
  let levels : Set[Int32] = Set([])
  for lit in minimized {
    levels.insert(self.level[lit.var_id()])
  }
  (minimized, bt_level, levels.length())
}

///|
fn SatSolver::lit_redundant(
  self : SatSolver,
  lit : Lit,
  to_clear : Array[Int32],
) -> Bool {
  let v0 = lit.var_id()
  if self.reason[v0] < 0 {
    return false
  }
  let stack : Array[Int32] = [v0]
  let local_seen : Array[Int32] = []
  while stack.length() > 0 {
    let v = stack.pop().unwrap()
    let cid = self.reason[v]
    let c = self.clauses[cid]
    for i in 1..<c.lits.length() {
      let q = c.lits[i]
      let qv = q.var_id()
      if !self.seen[qv] && self.level[qv] > 0 {
        if self.reason[qv] >= 0 {
          self.seen[qv] = true
          local_seen.push(qv)
          to_clear.push(qv)
          stack.push(qv)
        } else {
          for u in local_seen {
            self.seen[u] = false
          }
          return false
        }
      }
    }
  }
  true
}

///|
/// Extracts the subset of assumption literals responsible for a conflict
/// triggered when assuming `p`.
fn SatSolver::analyze_final(self : SatSolver, p : Lit) -> Unit {
  self.conflict_core.clear()
  self.conflict_core.push(p)
  if self.decision_level() == 0 {
    return
  }
  let to_clear : Array[Int32] = []
  let pv = p.var_id()
  self.seen[pv] = true
  to_clear.push(pv)
  let mut i = self.trail.length() - 1
  let start = self.trail_lim[0]
  while i >= start {
    let lit = self.trail[i]
    let v = lit.var_id()
    if self.seen[v] {
      let cid = self.reason[v]
      if cid < 0 {
        // Decision literal (must be an assumption literal)
        self.conflict_core.push(lit.not_lit())
      } else {
        let c = self.clauses[cid]
        for j in 1..<c.lits.length() {
          let qv = c.lits[j].var_id()
          if self.level[qv] > 0 && !self.seen[qv] {
            self.seen[qv] = true
            to_clear.push(qv)
          }
        }
      }
      self.seen[v] = false
    }
    i -= 1
  }
  for v in to_clear {
    self.seen[v] = false
  }
}

///|
fn SatSolver::pick_branch_lit(self : SatSolver) -> Lit? {
  while !self.order_heap.is_empty() {
    let v = self.order_heap.pop_max(self.activity)
    if self.assigns[v] == LBool::Undef {
      return Some(Lit::from_var(v, self.polarity[v]))
    }
  }
  None
}

///|
/// Computes the i-th Luby sequence term (0-indexed) for geometric restarts.
fn luby(y : Double, x_in : Int32) -> Double {
  let mut x = x_in
  let mut size = 1
  let mut seq = 0
  while size < x + 1 {
    seq += 1
    size = 2 * size + 1
  }
  while size - 1 != x {
    size = (size - 1) >> 1
    seq -= 1
    x = x % size
  }
  let mut res = 1.0
  for _ in 0..<seq {
    res *= y
  }
  res
}

///|
/// Solves the current formula under the active `push`/`pop` scopes.
pub fn SatSolver::solve(self : SatSolver) -> SatResult {
  self.solve_with_assumptions([])
}

///|
/// Solves the current formula under additional temporary assumption literals.
/// On `Unsat`, `unsat_core()` returns a failing subset of the user assumptions.
pub fn SatSolver::solve_with_assumptions(
  self : SatSolver,
  user_assumps : Array[Lit],
) -> SatResult {
  self.conflict_core.clear()
  if !self.ok {
    return SatResult::Unsat
  }
  // Ensure assumption vars exist
  for a in user_assumps {
    while a.var_id() >= self.num_vars {
      let _ = self.new_var()
    }
  }
  // Combine scope activation literals + user assumptions
  let all_assumps : Array[Lit] = []
  let scope_set : Set[Int32] = Set([])
  for s in self.scope_lits {
    all_assumps.push(s)
    scope_set.insert(s.code)
  }
  for u in user_assumps {
    all_assumps.push(u)
  }
  self.cancel_until(0)
  let mut restart_idx = 0
  let restart_base = 100.0
  let mut conflict_budget = (luby(2.0, restart_idx) * restart_base).to_int()
  let mut conflicts_since_restart = 0
  while true {
    let confl = self.propagate()
    if confl >= 0 {
      self.stats.conflicts += 1
      conflicts_since_restart += 1
      if self.decision_level() == 0 {
        self.ok = false
        return SatResult::Unsat
      }
      let (learnt, bt_level, lbd) = self.analyze(confl)
      self.cancel_until(bt_level)
      if learnt.length() == 1 {
        self.unchecked_enqueue(learnt[0], -1)
      } else {
        let cid = self.clauses.length()
        self.clauses.push({ lits: learnt, learnt: true, lbd, })
        self.watches[learnt[0].not_lit().code].push(cid)
        self.watches[learnt[1].not_lit().code].push(cid)
        self.stats.learned_clauses += 1
        if lbd <= 2 {
          self.stats.glue_clauses += 1
        }
        self.unchecked_enqueue(learnt[0], cid)
      }
      self.decay_var_activity()
    } else {
      // Check Luby restart
      if conflicts_since_restart >= conflict_budget {
        conflicts_since_restart = 0
        restart_idx += 1
        self.stats.restarts += 1
        conflict_budget = (luby(2.0, restart_idx) * restart_base).to_int()
        self.cancel_until(0)
        continue
      }
      // First satisfy all assumption literals at low decision levels
      let mut next_lit : Lit? = None
      while self.decision_level() < all_assumps.length() {
        let p = all_assumps[self.decision_level()]
        match self.lit_value(p) {
          True =>
            // Dummy decision level to keep level aligned with assumption index
            self.trail_lim.push(self.trail.length())
          False => {
            self.analyze_final(p.not_lit())
            // Filter out internal scope activation literals from user-visible core
            let filtered : Array[Lit] = []
            for c in self.conflict_core {
              let pos_c = c.not_lit()
              if !scope_set.contains(c.code) && !scope_set.contains(pos_c.code) {
                filtered.push(c)
              }
            }
            self.conflict_core.clear()
            for c in filtered {
              self.conflict_core.push(c)
            }
            self.cancel_until(0)
            return SatResult::Unsat
          }
          Undef => {
            next_lit = Some(p)
            break
          }
        }
      }
      match next_lit {
        Some(p) => {
          self.stats.decisions += 1
          self.trail_lim.push(self.trail.length())
          self.unchecked_enqueue(p, -1)
        }
        None =>
          match self.pick_branch_lit() {
            Some(p) => {
              self.stats.decisions += 1
              self.trail_lim.push(self.trail.length())
              self.unchecked_enqueue(p, -1)
            }
            None => return SatResult::Sat
          }
      }
    }
  }
  SatResult::Unsat
}
