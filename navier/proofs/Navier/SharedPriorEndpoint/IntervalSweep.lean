import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Fin.Basic

/-! An intrinsic interval row has atoms `Fin n` and cuts `Fin (n + 1)`.
Its coordinate definition uses half-open membership. Its executable checker
sorts the two signed endpoints of every term, combines changes at coincident
cuts, and checks each nonempty interval between successive cuts. -/

namespace Navier.SharedPriorEndpoint.IntervalSweep

structure Term (n : ℕ) where
  lo : Fin (n + 1)
  hi : Fin (n + 1)
  ordered : lo ≤ hi
  weight : ℚ
  deriving DecidableEq

variable {n : ℕ}

/-- Admission of external natural endpoints preserves their original values. -/
def Term.ofBounds? (n lo hi : ℕ) (weight : ℚ) : Option (Term n) :=
  if h : lo ≤ hi ∧ hi ≤ n then
    some ⟨⟨lo, Nat.lt_succ_of_le (h.1.trans h.2)⟩, ⟨hi, Nat.lt_succ_of_le h.2⟩, h.1, weight⟩
  else none

theorem Term.ofBounds?_isSome (n lo hi : ℕ) (weight : ℚ) :
    (Term.ofBounds? n lo hi weight).isSome = true ↔ lo ≤ hi ∧ hi ≤ n := by
  by_cases h : lo ≤ hi ∧ hi ≤ n <;> simp [Term.ofBounds?, h]

theorem Term.ofBounds?_spec {lo hi : ℕ} {weight : ℚ} {t : Term n}
    (accepted : Term.ofBounds? n lo hi weight = some t) :
    t.lo.val = lo ∧ t.hi.val = hi ∧ t.weight = weight := by
  unfold Term.ofBounds? at accepted
  split at accepted
  · cases accepted
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- Extending the row by zero to a natural index also describes the terminal cut. -/
def Term.coeff (t : Term n) (k : ℕ) : ℚ :=
  if t.lo.val ≤ k ∧ k < t.hi.val then t.weight else 0

def rowAt (terms : List (Term n)) (a : Fin n) : ℚ :=
  (terms.map (fun t => t.coeff a.val)).sum

/-- A signed price multiplies every coefficient of its source row. -/
def Term.scale (q : ℚ) (t : Term n) : Term n := { t with weight := q * t.weight }

/-- A constant coefficient, including the normalization price, covers the whole inventory. -/
def Term.uniform (n : ℕ) (q : ℚ) : Term n := ⟨0, Fin.last n, Fin.zero_le _, q⟩

@[simp] theorem Term.coeff_scale (q : ℚ) (t : Term n) (k : ℕ) :
    (Term.scale q t).coeff k = q * t.coeff k := by
  by_cases live : t.lo.val ≤ k ∧ k < t.hi.val <;> simp [Term.scale, Term.coeff, live]

@[simp] theorem Term.coeff_uniform (n : ℕ) (q : ℚ) (a : Fin n) :
    (Term.uniform n q).coeff a.val = q := by simp [Term.coeff, Term.uniform, a.isLt]

@[simp] theorem rowAt_nil (a : Fin n) : rowAt [] a = 0 := rfl

@[simp] theorem rowAt_cons (t : Term n) (ts : List (Term n)) (a : Fin n) :
    rowAt (t :: ts) a = t.coeff a.val + rowAt ts a := by simp [rowAt]

@[simp] theorem rowAt_append (xs ys : List (Term n)) (a : Fin n) :
    rowAt (xs ++ ys) a = rowAt xs a + rowAt ys a := by simp [rowAt]

@[simp] theorem rowAt_scale (q : ℚ) (xs : List (Term n)) (a : Fin n) :
    rowAt (xs.map (Term.scale q)) a = q * rowAt xs a := by
  induction xs with
  | nil => simp
  | cons t ts ih => simp [ih, mul_add]

structure Event (n : ℕ) where
  cut : Fin (n + 1)
  change : ℚ
  deriving DecidableEq

/-- Each term contributes both events, including when the interval is empty. -/
def sourceEvents : List (Term n) → List (Event n)
  | [] => []
  | t :: ts => ⟨t.lo, t.weight⟩ :: ⟨t.hi, -t.weight⟩ :: sourceEvents ts

theorem sourceEvents_length (terms : List (Term n)) : (sourceEvents terms).length = 2 * terms.length := by
  induction terms with
  | nil => rfl
  | cons t ts ih => simp [sourceEvents, ih, Nat.mul_add]

private def eventAt (k : ℕ) (e : Event n) : ℚ := if e.cut.val ≤ k then e.change else 0

private def prefixSum (events : List (Event n)) (k : ℕ) : ℚ := (events.map (eventAt k)).sum

private theorem prefixSum_cons (e : Event n) (es : List (Event n)) (k : ℕ) :
    prefixSum (e :: es) k = eventAt k e + prefixSum es k := by simp [prefixSum]

private theorem source_prefix (terms : List (Term n)) (k : ℕ) :
    prefixSum (sourceEvents terms) k = (terms.map (fun t => t.coeff k)).sum := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [sourceEvents, prefixSum_cons, List.map_cons, List.sum_cons, ih]
    by_cases right : t.hi.val ≤ k
    · have left : t.lo.val ≤ k := le_trans t.ordered right
      simp [eventAt, Term.coeff, right, left, Nat.not_lt_of_ge right]
    · simp [eventAt, Term.coeff, right, Nat.lt_of_not_ge right]

private def cutLE (a b : Event n) : Bool := decide (a.cut ≤ b.cut)

/-- `pending` accumulates every remaining event at its cut before emission. -/
private def groupFrom (pending : Event n) : List (Event n) → List (Event n)
  | [] => [pending]
  | e :: es =>
    if pending.cut = e.cut then groupFrom ⟨e.cut, pending.change + e.change⟩ es
    else pending :: groupFrom e es

private def group : List (Event n) → List (Event n)
  | [] => []
  | e :: es => groupFrom e es

/-- Complete groups in increasing cut order. Zero net changes retain their cuts. -/
def groupsFor (terms : List (Term n)) : List (Event n) :=
  group ((sourceEvents terms).mergeSort cutLE)

private theorem groupFrom_length (e : Event n) (es : List (Event n)) :
    (groupFrom e es).length ≤ es.length + 1 := by
  induction es generalizing e with
  | nil => rfl
  | cons f es ih =>
    by_cases eq : e.cut = f.cut
    · rw [groupFrom, if_pos eq, List.length_cons]
      exact (ih ⟨f.cut, e.change + f.change⟩).step
    · simpa only [groupFrom, if_neg eq, List.length_cons] using Nat.succ_le_succ (ih f)

/-- Each group accounts for at least one of the two endpoints per source term. -/
theorem groupsFor_length_le (terms : List (Term n)) : (groupsFor terms).length ≤ 2 * terms.length := by
  rw [← sourceEvents_length, ← List.length_mergeSort (le := cutLE) (sourceEvents terms)]
  unfold groupsFor
  cases (sourceEvents terms).mergeSort cutLE with
  | nil => rfl
  | cons e es => exact groupFrom_length e es

private theorem groupFrom_prefix (pending : Event n) (es : List (Event n)) (k : ℕ) :
    prefixSum (groupFrom pending es) k = eventAt k pending + prefixSum es k := by
  induction es generalizing pending with
  | nil => simp [groupFrom, prefixSum]
  | cons e es ih =>
    by_cases eq : pending.cut = e.cut
    · rw [groupFrom, if_pos eq, ih, prefixSum_cons]
      by_cases live : e.cut.val ≤ k <;> simp [eventAt, eq, live, add_assoc]
    · rw [groupFrom, if_neg eq, prefixSum_cons, ih, prefixSum_cons]

private theorem group_prefix (es : List (Event n)) (k : ℕ) :
    prefixSum (group es) k = prefixSum es k := by
  cases es with
  | nil => rfl
  | cons e es => exact groupFrom_prefix e es k

private theorem groups_prefix (terms : List (Term n)) (k : ℕ) :
    prefixSum (groupsFor terms) k = (terms.map (fun t => t.coeff k)).sum := by
  rw [groupsFor, group_prefix, ← source_prefix]
  exact ((List.mergeSort_perm (sourceEvents terms) cutLE).map (eventAt k)).sum_eq

/-- Summing source-derived changes through an atom recovers its exact signed coefficient. -/
theorem groupsFor_coordinate (terms : List (Term n)) (a : Fin n) :
    ((groupsFor terms).map (fun e => if e.cut.val ≤ a.val then e.change else 0)).sum =
      rowAt terms a := groups_prefix terms a.val

private theorem ordered_sort (es : List (Event n)) :
    (es.mergeSort cutLE).Pairwise (fun a b => a.cut ≤ b.cut) := by
  have trans (a b c : Event n) (ab : cutLE a b) (bc : cutLE b c) : cutLE a c := by
    simp only [cutLE, decide_eq_true_eq] at *
    exact ab.trans bc
  have total (a b : Event n) : cutLE a b || cutLE b a := by
    simp only [cutLE, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  simpa only [cutLE, decide_eq_true_eq] using List.pairwise_mergeSort trans total es

private theorem groupFrom_order (pending : Event n) (es : List (Event n))
    (ordered : (pending :: es).Pairwise (fun a b => a.cut ≤ b.cut)) :
    (groupFrom pending es).Pairwise (fun a b => a.cut < b.cut) ∧
      ∀ e ∈ groupFrom pending es, pending.cut ≤ e.cut := by
  induction es generalizing pending with
  | nil => simp [groupFrom]
  | cons e es ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    have le := head e List.mem_cons_self
    by_cases eq : pending.cut = e.cut
    · rw [groupFrom, if_pos eq, eq]
      exact ih ⟨e.cut, pending.change + e.change⟩ (List.pairwise_cons.mpr (List.pairwise_cons.mp tail))
    · obtain ⟨strict, lower⟩ := ih e tail
      rw [groupFrom, if_neg eq, List.pairwise_cons]
      refine ⟨⟨fun f mem => (lt_of_le_of_ne le eq).trans_le (lower f mem), strict⟩, ?_⟩
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact le.trans (lower f mem)

theorem groupsFor_order (terms : List (Term n)) :
    (groupsFor terms).Pairwise (fun a b => a.cut < b.cut) := by
  have ordered := ordered_sort (sourceEvents terms)
  unfold groupsFor
  cases eq : (sourceEvents terms).mergeSort cutLE with
  | nil => exact .nil
  | cons e es => exact (groupFrom_order e es (eq ▸ ordered)).1

/-- The old running value covers `[cursor, e.cut)`. The last iteration checks
the right exterior cell and closure of the signed events. -/
private def scanFrom (cursor : ℕ) (running : ℚ) : List (Event n) → Bool
  | [] => decide ((cursor < n → 0 ≤ running) ∧ running = 0)
  | e :: es =>
    decide (cursor < e.cut.val → 0 ≤ running) && scanFrom e.cut.val (running + e.change) es

/-- Arithmetic scan of a group stream. `check` binds its stream to the source row. -/
def scan (groups : List (Event n)) : Bool := scanFrom 0 0 groups

def check (terms : List (Term n)) : Bool := scan (groupsFor terms)

private theorem prefixSum_before (es : List (Event n)) (k : ℕ)
    (before : ∀ e ∈ es, k < e.cut.val) : prefixSum es k = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have head := before e List.mem_cons_self
    have tail := ih (fun f mem => before f (List.mem_cons_of_mem _ mem))
    simp only [prefixSum_cons, eventAt, if_neg (Nat.not_le_of_gt head), tail, zero_add]

private theorem scanFrom_iff (es : List (Event n)) (cursor : ℕ) (running : ℚ)
    (ordered : es.Pairwise (fun a b => a.cut ≤ b.cut))
    (afterCursor : ∀ e ∈ es, cursor ≤ e.cut.val) :
    scanFrom cursor running es = true ↔
      (∀ a : Fin n, cursor ≤ a.val → 0 ≤ running + prefixSum es a.val) ∧
        running + prefixSum es n = 0 := by
  induction es generalizing cursor running with
  | nil =>
    simp only [scanFrom, decide_eq_true_eq, prefixSum, List.map_nil, List.sum_nil, add_zero]
    constructor
    · rintro ⟨sign, closed⟩
      exact ⟨fun a h => sign (h.trans_lt a.isLt), closed⟩
    · rintro ⟨sign, closed⟩
      exact ⟨fun h => sign ⟨cursor, h⟩ le_rfl, closed⟩
  | cons e es ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    have pos := afterCursor e List.mem_cons_self
    have bound : e.cut.val ≤ n := Nat.le_of_lt_succ e.cut.isLt
    have before (k : ℕ) (hlt : k < e.cut.val) : prefixSum (e :: es) k = 0 := by
      apply prefixSum_before
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact hlt
      · exact hlt.trans_le (head f mem)
    have live (k : ℕ) (hle : e.cut.val ≤ k) :
        running + prefixSum (e :: es) k = running + e.change + prefixSum es k := by
      simp only [prefixSum_cons, eventAt, if_pos hle, add_assoc]
    rw [scanFrom, Bool.and_eq_true, decide_eq_true_eq,
      ih e.cut.val (running + e.change) tail (fun f mem => head f mem), live n bound]
    constructor
    · rintro ⟨gap, sign, closed⟩
      refine ⟨?_, closed⟩
      intro a start
      by_cases hle : e.cut.val ≤ a.val
      · rw [live _ hle]
        exact sign a hle
      · have hlt := Nat.lt_of_not_ge hle
        rw [before _ hlt, add_zero]
        exact gap (start.trans_lt hlt)
    · rintro ⟨sign, closed⟩
      refine ⟨?_, ?_, closed⟩
      · intro gap
        have h := sign ⟨cursor, gap.trans_le bound⟩ le_rfl
        change 0 ≤ running + prefixSum (e :: es) cursor at h
        simpa only [before _ gap, add_zero] using h
      · intro a start
        rw [← live _ start]
        exact sign a (pos.trans start)

private theorem groups_closed (terms : List (Term n)) : prefixSum (groupsFor terms) n = 0 := by
  rw [groups_prefix]
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    have bound : t.hi.val ≤ n := Nat.le_of_lt_succ t.hi.isLt
    simp only [List.map_cons, List.sum_cons, ih, add_zero]
    simp [Term.coeff, Nat.not_lt_of_ge bound]

/-- Acceptance is equivalent to nonnegativity of the original coordinate row,
including interior gaps and both exterior cells. The checker never visits atoms. -/
theorem check_iff (terms : List (Term n)) :
    check terms = true ↔ ∀ a : Fin n, 0 ≤ rowAt terms a := by
  unfold check scan
  rw [scanFrom_iff _ _ _ ((groupsFor_order terms).imp (fun h => h.le)) (fun _ _ => Nat.zero_le _),
    groups_closed]
  simp [groups_prefix, rowAt]

/-- A producer may submit groups. Exact equality binds their cuts and aggregate
changes to the complete source, including all coincidences and zero net groups. -/
def checkSubmitted (terms : List (Term n)) (submitted : List (Event n)) : Bool :=
  decide (submitted = groupsFor terms) && scan submitted

theorem checkSubmitted_iff (terms : List (Term n)) (submitted : List (Event n)) :
    checkSubmitted terms submitted = true ↔
      submitted = groupsFor terms ∧ ∀ a : Fin n, 0 ≤ rowAt terms a := by
  simp only [checkSubmitted, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨rfl, h⟩
  · exact ⟨rfl, (check_iff terms).mp h⟩
  · exact ⟨rfl, (check_iff terms).mpr h⟩

section Controls

/-- The first source change at cut 1 is negative. Its simultaneous positive
change restores zero before either atom in `[1, 3)` observes a coefficient. -/
theorem coincident_changes :
    let ts : List (Term 4) := [⟨1, 3, by decide, -1⟩, ⟨1, 3, by decide, 1⟩]
    groupsFor ts = [⟨1, 0⟩, ⟨3, 0⟩] ∧ check ts = true := by decide_cbv

/-- Omitting a priced interval makes the submitted arithmetic scan pass. Binding
those groups to the complete list rejects them, and atom 4 exhibits the deficit. -/
theorem omitted_term_refused :
    let pos : Term 6 := ⟨1, 3, by decide, 1⟩
    let ts : List (Term 6) := [pos, ⟨4, 5, by decide, -1⟩]
    scan (groupsFor [pos]) = true ∧ checkSubmitted ts (groupsFor [pos]) = false ∧
      rowAt ts 4 = -1 ∧ check ts = false := by decide_cbv

/-- A compensating interval can leave just the first or just the last atom negative. -/
theorem exterior_deficits_refused :
    let left : List (Term 6) := [Term.uniform 6 (-1), ⟨1, 6, by decide, 1⟩]
    let right : List (Term 6) := [Term.uniform 6 (-1), ⟨0, 5, by decide, 1⟩]
    rowAt left 0 = -1 ∧ rowAt left 5 = 0 ∧ check left = false ∧
      rowAt right 0 = 0 ∧ rowAt right 5 = -1 ∧ check right = false := by decide_cbv

/-- Only a middle atom is uncovered by the positive terms. -/
theorem interior_gap_refused :
    let ts : List (Term 5) := [Term.uniform 5 (-1), ⟨0, 2, by decide, 1⟩, ⟨3, 5, by decide, 1⟩]
    rowAt ts 1 = 0 ∧ rowAt ts 2 = -1 ∧ rowAt ts 3 = 0 ∧ check ts = false := by decide_cbv

/-- The empty universe permits an empty interval at its only cut. An out-of-range
or reversed external interval fails admission before it can become a term. -/
theorem boundary_admission :
    check [(⟨0, 0, by decide, -7⟩ : Term 0)] = true ∧
      Term.ofBounds? 4 1 5 1 = none ∧ Term.ofBounds? 4 3 2 1 = none := by decide_cbv

end Controls

end Navier.SharedPriorEndpoint.IntervalSweep
