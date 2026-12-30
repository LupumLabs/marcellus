import Navier.ExactSumCapture.Insert

/-! Schedules of finite insertions and binary merges, with no disjointness or
ordering hypothesis on the grouping. The absolute budget bounds every subtree. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result NavierExactSumCapture
open Navier.SourceProofs.Word (exponent)
open Navier.UnitSignCapture (radix limbs_repeat)

set_option autoImplicit false
set_option exponentiation.threshold 16384

def zeroWords : Storage := Array.repeat 136#usize 0#u64

theorem initial : Valid zeroWords empty := by
  have all : ∀ i, zeroWords.val[i]! = 0#u64 := limbs_repeat _
  exact ⟨⟨by decide, Or.inl rfl, fun i _ => all i, fun i _ _ => all i, Or.inl rfl⟩, by decide⟩

/-- A partial may also come from a product ledger. Its own stored integer
enters the budget, independently of how the partial was constructed. -/
inductive Plan where
  | zero
  | partialSum (w : Window) (xs : Storage)
  | add (prior : Plan) (bits : U64)
  | product (prior : Plan) (term : Contribution)
  | merge (left right : Plan)

namespace Plan

def admitted : Plan → Prop
  | zero => True
  | partialSum w xs => Valid xs w
  | add p bits => admitted p ∧ exponent bits < 2047
  | product p t => admitted p ∧ t.finite
  | merge a b => admitted a ∧ admitted b

def terms : Plan → List ℤ
  | zero => []
  | partialSum w xs => [stored xs w]
  | add p bits => terms p ++ [units bits]
  | product p t => terms p ++ [t.integer]
  | merge a b => terms a ++ terms b

def run : Plan → Result (Window × Storage)
  | zero => ok (empty, zeroWords)
  | partialSum w xs => ok (w, xs)
  | add p bits => do
    let (w, xs) ← run p
    kulisch.add_bits xs w bits
  | product p t => do
    let (w, xs) ← run p
    t.add xs w
  | merge a b => do
    let (w, xs) ← run a
    let (v, ys) ← run b
    kulisch.merge xs w ys v false

private theorem sum_bound (xs : List ℤ) :
    xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem result_valid (p : Plan) (w : Window) (xs : Storage)
    (h : Canonical xs w) (eq : stored xs w = p.terms.sum)
    (room : WithinCapacity p.terms) : Valid xs w := by
  refine ⟨h, (guard_iff xs w h).mpr ?_⟩
  rw [eq]
  exact lt_of_le_of_lt (sum_bound _) room

/-- Every intermediate call succeeds below the guard. -/
theorem exact_sum (p : Plan) (inputs : p.admitted) (room : WithinCapacity p.terms) :
    ∃ w xs, p.run = ok (w, xs) ∧ Valid xs w ∧ stored xs w = p.terms.sum := by
  induction p with
  | zero => exact ⟨empty, zeroWords, rfl, initial, empty_value initial.1⟩
  | partialSum w xs => exact ⟨w, xs, rfl, inputs, by simp [terms]⟩
  | add p bits ih =>
    rw [admitted] at inputs
    have fit : WithinCapacity p.terms := by
      simp only [terms, WithinCapacity, List.map_append, List.sum_append] at room
      exact lt_of_le_of_lt (Nat.le_add_right _ _) room
    obtain ⟨w, xs, call, valid, eq⟩ := ih inputs.1 fit
    obtain ⟨⟨v, ys⟩, insert, canonical, added⟩ :=
      WP.spec_imp_exists (add_bits_spec xs w bits valid inputs.2)
    have total : stored ys v = (p.add bits).terms.sum := by
      rw [terms, List.sum_append, List.sum_singleton, ← eq]
      exact added
    exact ⟨v, ys, by rw [run, call, bind_tc_ok]; exact insert,
      result_valid _ _ _ canonical total room, total⟩
  | product p t ih =>
    rw [admitted] at inputs
    have fit : WithinCapacity p.terms := by
      simp only [terms, WithinCapacity, List.map_append, List.sum_append] at room
      exact lt_of_le_of_lt (Nat.le_add_right _ _) room
    obtain ⟨w, xs, call, valid, eq⟩ := ih inputs.1 fit
    obtain ⟨⟨v, ys⟩, insert, canonical, added, _⟩ :=
      WP.spec_imp_exists (t.add_spec xs w valid inputs.2)
    have total : stored ys v = (p.product t).terms.sum := by
      rw [terms, List.sum_append, List.sum_singleton, ← eq]
      exact added
    exact ⟨v, ys, by rw [run, call, bind_tc_ok]; exact insert,
      result_valid _ _ _ canonical total room, total⟩
  | merge a b iha ihb =>
    rw [admitted] at inputs
    have fit : WithinCapacity a.terms ∧ WithinCapacity b.terms := by
      simp only [terms, WithinCapacity, List.map_append, List.sum_append] at room
      exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) room, lt_of_le_of_lt (Nat.le_add_left _ _) room⟩
    obtain ⟨w, xs, left, hv, leq⟩ := iha inputs.1 fit.1
    obtain ⟨v, ys, right, hw, req⟩ := ihb inputs.2 fit.2
    obtain ⟨⟨u, zs⟩, join, canonical, merged⟩ :=
      WP.spec_imp_exists (merge_spec xs ys w v false hv hw)
    have total : stored zs u = (a.merge b).terms.sum := by
      simpa [terms, leq, req, direction] using merged
    exact ⟨u, zs, by simp! only [run, left, right, bind_tc_ok, join],
      result_valid _ _ _ canonical total room, total⟩

/-- Equality is of the entire result of executing the Rust kernels. -/
theorem same_result (p q : Plan) (hp : p.admitted) (hq : q.admitted)
    (pf : WithinCapacity p.terms) (qf : WithinCapacity q.terms)
    (same : p.terms.sum = q.terms.sum) : p.run = q.run := by
  obtain ⟨w, xs, left, lw, lx⟩ := p.exact_sum hp pf
  obtain ⟨v, ys, right, rv, ry⟩ := q.exact_sum hq qf
  obtain ⟨rfl, rfl⟩ := canonical_unique lw.1 rv.1 (lx.trans (same.trans ry.symm))
  rw [left, right]

theorem permuted (p q : Plan) (hp : p.admitted) (hq : q.admitted)
    (room : WithinCapacity p.terms) (perm : p.terms.Perm q.terms) : p.run = q.run := by
  exact same_result p q hp hq room (by
    unfold WithinCapacity
    rw [← (perm.map Int.natAbs).sum_eq]
    exact room) perm.sum_eq

end Plan

def FiniteInputs (xs : List U64) : Prop := ∀ x ∈ xs, exponent x < 2047

def serial (xs : List U64) : Plan := xs.foldl Plan.add .zero

def batched (blocks : List (List U64)) : Plan :=
  blocks.foldl (fun p block => p.merge (serial block)) .zero

private theorem serial_spec (xs : List U64) (finite : FiniteInputs xs) (p : Plan)
    (ok : p.admitted) :
    (xs.foldl Plan.add p).admitted ∧
      (xs.foldl Plan.add p).terms = p.terms ++ xs.map units := by
  induction xs generalizing p with
  | nil => simpa
  | cons x xs ih =>
    obtain ⟨valid, eq⟩ := ih (fun y hy => finite y (by simp [hy])) (p.add x)
      ⟨ok, finite x (by simp)⟩
    rw [List.foldl_cons]
    exact ⟨valid, by simp [eq, Plan.terms]⟩

private theorem batched_spec (blocks : List (List U64)) (finite : FiniteInputs blocks.flatten)
    (p : Plan) (ok : p.admitted) :
    let result := blocks.foldl (fun q block => q.merge (serial block)) p
    result.admitted ∧ result.terms = p.terms ++ blocks.flatten.map units := by
  induction blocks generalizing p with
  | nil => simpa
  | cons b blocks ih =>
    rw [List.flatten_cons] at finite
    obtain ⟨live, words⟩ := serial_spec b (fun x hx => finite x (List.mem_append_left _ hx))
      .zero trivial
    obtain ⟨valid, eq⟩ := ih (fun x hx => finite x (List.mem_append_right _ hx))
      (p.merge (serial b)) ⟨ok, live⟩
    change (serial b).terms = _ at words
    dsimp only [List.foldl_cons]
    exact ⟨valid, by rw [eq]; simp [Plan.terms, words]⟩

theorem finite_capacity (xs : List U64) (finite : FiniteInputs xs)
    (count : xs.length < 2 ^ 192) : WithinCapacity (xs.map units) := by
  have fit := fits_products (xs.map (fun x => [x])) (by simpa using count) (by
    intro row h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    simpa using finite x hx)
  simpa [List.map_map, Function.comp_def, product_singleton] using fit

private theorem real_sum (xs : List U64) :
    ((xs.map units).sum : ℤ) / (2 : ℝ) ^ 4352 = (xs.map realValue).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add, add_div, units_real, ih, List.map_cons,
      List.sum_cons]

/-- Any serial list in the absolute budget is summed exactly. No bound on
the number of zeros or on cancellation is needed. -/
theorem serial_exact (xs : List U64) (finite : FiniteInputs xs)
    (room : WithinCapacity (xs.map units)) :
    ∃ w a, (serial xs).run = ok (w, a) ∧ Valid a w ∧
      (stored a w : ℝ) / 2 ^ 4352 = (xs.map realValue).sum := by
  have spec : (serial xs).admitted ∧ (serial xs).terms = xs.map units := by
    simpa only [serial, Plan.terms, List.nil_append] using serial_spec xs finite .zero trivial
  obtain ⟨w, a, run, valid, eq⟩ := (serial xs).exact_sum spec.1 (by rwa [spec.2])
  exact ⟨w, a, run, valid, by rw [eq, spec.2, real_sum]⟩

/-- Arbitrary block sizes, empty workers and permutations give bitwise equal
operands for the one final rounding. The count covers every addressable slice. -/
theorem partition_invariant (xs : List U64) (blocks : List (List U64))
    (finite : FiniteInputs xs) (count : xs.length < 2 ^ 192) (perm : xs.Perm blocks.flatten) :
    ∃ w a, (serial xs).run = ok (w, a) ∧ (batched blocks).run = ok (w, a) ∧
      Valid a w ∧ (stored a w : ℝ) / 2 ^ 4352 = (xs.map realValue).sum := by
  have room := finite_capacity xs finite count
  obtain ⟨w, a, run, valid, exactEq⟩ := serial_exact xs finite room
  have left : (serial xs).admitted ∧ (serial xs).terms = xs.map units := by
    simpa only [serial, Plan.terms, List.nil_append] using serial_spec xs finite .zero trivial
  have right : (batched blocks).admitted ∧ (batched blocks).terms = blocks.flatten.map units := by
    simpa only [batched, Plan.terms, List.nil_append] using
      batched_spec blocks (fun x hx => finite x (perm.mem_iff.mpr hx)) .zero trivial
  have eq := Plan.permuted _ _ left.1 right.1 (by rwa [left.2])
    (by rw [left.2, right.2]; exact perm.map units)
  exact ⟨w, a, run, eq.symm.trans run, valid, exactEq⟩

/-- info: 'Navier.ExactSumCapture.Plan.same_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.same_result

/-- info: 'Navier.ExactSumCapture.partition_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partition_invariant

end Navier.ExactSumCapture
