///|
/// Lazy Extensional Array Theory (`QF_AX` / `QF_ALIA` / `QF_ABV`) lemma generator.
///
/// Generates McCarthy read-over-write axioms and extensionality witness lemmas
/// lazily on demand whenever an array term violates array semantics in the
/// current candidate model, avoiding eager quadratic blowup.
pub struct ArrayTheory {
  priv emitted_lemmas : Set[@ast.Expr]
  priv ext_witnesses : Map[(@ast.Expr, @ast.Expr), @ast.Expr]
  priv mut witness_counter : Int32
}

///|
pub fn ArrayTheory::new() -> ArrayTheory {
  { emitted_lemmas: Set([]), ext_witnesses: Map([]), witness_counter: 0, }
}

///|
fn ArrayTheory::push_unique(
  self : ArrayTheory,
  lemma : @ast.Expr,
  out : Array[@ast.Expr],
) -> Unit {
  let norm = @ast.simplify(lemma)
  if norm == @ast.Expr::BoolConst(true) {
    return
  }
  if !self.emitted_lemmas.contains(norm) {
    self.emitted_lemmas.insert(norm)
    out.push(norm)
  }
}

///|
fn ArrayTheory::get_ext_witness(
  self : ArrayTheory,
  a : @ast.Expr,
  b : @ast.Expr,
  idx_sort : @ast.Sort,
) -> @ast.Expr {
  let key = if a.to_smtlib() <= b.to_smtlib() { (a, b) } else { (b, a) }
  match self.ext_witnesses.get(key) {
    Some(w) => w
    None => {
      let name = "__arr_ext_k_" + self.witness_counter.to_string()
      self.witness_counter += 1
      let w = @ast.Expr::Var(name, idx_sort)
      self.ext_witnesses.set(key, w)
      w
    }
  }
}

///|
/// Collects all subterms of `expr` into `seen`.
fn collect_terms(expr : @ast.Expr, seen : Set[@ast.Expr]) -> Unit {
  if seen.contains(expr) {
    return
  }
  seen.insert(expr)
  for c in expr.children() {
    collect_terms(c, seen)
  }
}

///|
/// Checks all array terms and asserted array equalities/disequalities,
/// returning any newly required McCarthy read-over-write or extensionality
/// lemmas to add to the CDCL(T) SAT core.
pub fn ArrayTheory::generate_lemmas(
  self : ArrayTheory,
  active_atoms : Array[(@ast.Expr, Bool)],
) -> Array[@ast.Expr] {
  let lemmas : Array[@ast.Expr] = []
  let terms : Set[@ast.Expr] = Set([])
  let array_eqs : Array[(@ast.Expr, @ast.Expr)] = []
  let array_diseqs : Array[(@ast.Expr, @ast.Expr)] = []
  for pair in active_atoms {
    let (atom, truth) = pair
    collect_terms(atom, terms)
    match atom {
      @ast.Expr::Eq(a, b) =>
        match a.sort() {
          @ast.Sort::Array(_, _) =>
            if truth {
              array_eqs.push((a, b))
            } else {
              array_diseqs.push((a, b))
            }
          _ => ()
        }
      _ => ()
    }
  }
  // Collect all selects, stores, and const-arrays
  let selects : Array[(@ast.Expr, @ast.Expr, @ast.Expr)] = [] // (select_expr, arr, idx)
  let stores : Array[(@ast.Expr, @ast.Expr, @ast.Expr, @ast.Expr)] = [] // (store_expr, base, idx, val)
  let const_arrs : Array[(@ast.Expr, @ast.Expr)] = [] // (const_expr, default_val)
  let all_indices : Map[@ast.Sort, Array[@ast.Expr]] = Map([])
  let add_index = fn(idx : @ast.Expr) -> Unit {
    let s = idx.sort()
    match all_indices.get(s) {
      Some(xs) => if !xs.contains(idx) { xs.push(idx) }
      None => all_indices.set(s, [idx])
    }
  }
  terms.each(fn(t) {
    match t {
      @ast.Expr::Select(arr, idx) => {
        selects.push((t, arr, idx))
        add_index(idx)
      }
      @ast.Expr::Store(base, idx, val) => {
        stores.push((t, base, idx, val))
        add_index(idx)
      }
      @ast.Expr::ConstArray(_, val) => const_arrs.push((t, val))
      _ => ()
    }
  })
  // 1. ROW-Same for every Store(base, i, v): select(store(base, i, v), i) = v
  for st in stores {
    let (st_expr, base, i, v) = st
    self.push_unique(@ast.Expr::Eq(@ast.Expr::Select(st_expr, i), v), lemmas)
    // 2. ROW-Diff / ROW-Same for every Select(st_expr, j) or relevant index j
    let idx_sort = i.sort()
    match all_indices.get(idx_sort) {
      Some(idxs) =>
        for j in idxs {
          if j == i {
            continue
          }
          // (i = j) => select(store(base, i, v), j) = v
          self.push_unique(
            @ast.Expr::Implies(
              @ast.Expr::Eq(i, j),
              @ast.Expr::Eq(@ast.Expr::Select(st_expr, j), v),
            ),
            lemmas,
          )
          // (i != j) => select(store(base, i, v), j) = select(base, j)
          self.push_unique(
            @ast.Expr::Implies(
              @ast.Expr::Not(@ast.Expr::Eq(i, j)),
              @ast.Expr::Eq(
                @ast.Expr::Select(st_expr, j),
                @ast.Expr::Select(base, j),
              ),
            ),
            lemmas,
          )
        }
      None => ()
    }
  }
  // 3. Direct Select(Store(...), j) and Select(ConstArray, j)
  for sel in selects {
    let (sel_expr, arr, j) = sel
    match arr {
      @ast.Expr::Store(base, i, v) => {
        self.push_unique(
          @ast.Expr::Implies(@ast.Expr::Eq(i, j), @ast.Expr::Eq(sel_expr, v)),
          lemmas,
        )
        self.push_unique(
          @ast.Expr::Implies(
            @ast.Expr::Not(@ast.Expr::Eq(i, j)),
            @ast.Expr::Eq(sel_expr, @ast.Expr::Select(base, j)),
          ),
          lemmas,
        )
      }
      @ast.Expr::ConstArray(_, v) =>
        self.push_unique(@ast.Expr::Eq(sel_expr, v), lemmas)
      _ => ()
    }
  }
  // Also emit Select(const_arr, j) = v for all known indices of matching sort
  for ca in const_arrs {
    let (ca_expr, v) = ca
    match ca_expr.sort() {
      @ast.Sort::Array(idx_s, _) =>
        match all_indices.get(idx_s) {
          Some(idxs) =>
            for j in idxs {
              self.push_unique(
                @ast.Expr::Eq(@ast.Expr::Select(ca_expr, j), v),
                lemmas,
              )
            }
          None => ()
        }
      _ => ()
    }
  }
  // 4. Array equality congruence: (a = b) => (select(a, j) = select(b, j))
  for pair in array_eqs {
    let (a, b) = pair
    match a.sort() {
      @ast.Sort::Array(idx_s, _) =>
        match all_indices.get(idx_s) {
          Some(idxs) =>
            for j in idxs {
              self.push_unique(
                @ast.Expr::Implies(
                  @ast.Expr::Eq(a, b),
                  @ast.Expr::Eq(
                    @ast.Expr::Select(a, j),
                    @ast.Expr::Select(b, j),
                  ),
                ),
                lemmas,
              )
            }
          None => ()
        }
      _ => ()
    }
  }
  // 5. Extensionality: (a != b) => select(a, k) != select(b, k) for Skolem witness k
  for pair in array_diseqs {
    let (a, b) = pair
    match a.sort() {
      @ast.Sort::Array(idx_s, _) => {
        let k = self.get_ext_witness(a, b, idx_s)
        self.push_unique(
          @ast.Expr::Implies(
            @ast.Expr::Not(@ast.Expr::Eq(a, b)),
            @ast.Expr::Not(
              @ast.Expr::Eq(@ast.Expr::Select(a, k), @ast.Expr::Select(b, k)),
            ),
          ),
          lemmas,
        )
      }
      _ => ()
    }
  }
  lemmas
}

///|
/// Builds concrete `Value::VArray` entries in `model` from solved `Select` term values.
pub fn populate_array_models(
  model : @ast.Model,
  term_vals : Map[@ast.Expr, @ast.Value],
) -> Unit {
  let array_entries : Map[
    String,
    (@ast.Sort, @ast.Sort, Array[(@ast.Value, @ast.Value)]),
  ] = Map([])
  term_vals.each(fn(expr, val) {
    match expr {
      @ast.Expr::Select(
        @ast.Expr::Var(aname, @ast.Sort::Array(isrt, esrt)),
        idx,
      ) =>
        match term_vals.get(idx) {
          Some(ival) =>
            match array_entries.get(aname) {
              Some((_, _, entries)) => {
                let mut exists = false
                for e in entries {
                  if e.0 == ival {
                    exists = true
                    break
                  }
                }
                if !exists {
                  entries.push((ival, val))
                }
              }
              None => array_entries.set(aname, (isrt, esrt, [(ival, val)]))
            }
          None => ()
        }
      _ => ()
    }
  })
  array_entries.each(fn(aname, info) {
    let (isrt, esrt, entries) = info
    let def_v = @ast.Value::default_for_sort(esrt)
    model.set_const(aname, @ast.Value::VArray(isrt, esrt, entries, def_v))
  })
}
