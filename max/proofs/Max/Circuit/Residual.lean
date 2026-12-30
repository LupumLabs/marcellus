import Max.Generated.CircuitResidualSource
import Max.Arithmetic.Accumulator

/-! Exact row screening and the full residual fold at a candidate potential. -/

namespace Max.Circuit.Residual

open Aeneas Aeneas.Std Result
open Max.CompactBinary64 Max.Accumulator
open MaxCircuitResidualSource.solve.decision MaxCircuitResidualSource.circuit

set_option autoImplicit false

/-- A single signed current in the direction from tail to head. -/
structure Contribution where
  tail : Node
  head : Node
  distinct : tail ≠ head
  current : U64
  finite : FiniteWord current

private def reverseSign : MaxCircuitResidualSource.core.ops.arith.Neg U64 U64 :=
  ⟨fun w => ok (opposite w)⟩

def fullTerm (cell : Usize) (x : Contribution) : List U64 :=
  let atCell (node : Node) (word : U64) := match node with
    | .Cell c => if c = cell then [word] else []
    | .Electrode _ => []
  atCell x.tail (opposite x.current) ++ atCell x.head x.current

def probeTerm (cell : Usize) (x : Contribution) : Result (List U64) := do
  let ends ← cell_ends x.tail x.head
  let word ← inflow reverseSign x.head cell x.current
  ok (ends.val.filterMap fun entry => do
    let (c, _) ← entry
    if c = cell then some word else none)

/-- The row builder selects exactly the endpoint used by the full face pass.
An electrode with the same numerical index contributes no cell entry. -/
theorem incident (cell : Usize) (x : Contribution) :
    probeTerm cell x = ok (fullTerm cell x) := by
  obtain ⟨tail, head, distinct, current, finite⟩ := x
  cases tail <;> cases head <;>
    simp [probeTerm, fullTerm, cell_ends, cell_end, inflow, reverseSign, Array.make] at *
  all_goals split_ifs <;> simp_all

def probeWords (cell : Usize) (port : U64) : List Contribution → Result (List U64)
  | [] => ok [port]
  | x :: xs => do
    let front ← probeTerm cell x
    let rest ← probeWords cell port xs
    ok (front ++ rest)

theorem words (cell : Usize) (port : U64) (xs : List Contribution) :
    probeWords cell port xs = ok (xs.flatMap (fullTerm cell) ++ [port]) := by
  induction xs <;> simp_all [probeWords, incident]

/-- A completed face and port sum, in minimum subnormal units. -/
structure Row where
  pinned : Bool
  state : MaxAccumulatorSource.sum.ExactSum
  total : Int
  valid : Represents total state

structure Tolerance where
  bits : U64
  finite : FiniteWord bits
  nonnegative : 0 ≤ valueUnits bits

def Within (t : Tolerance) (r : Row) : Prop := |r.total| ≤ valueUnits t.bits

def compare (t : Tolerance) (r : Row) := r.state.exceeds t.bits

private theorem compare_exact (t : Tolerance) (r : Row) :
    compare t r = ok (decide (valueUnits t.bits < |r.total|)) :=
  exceeds_execution r.state r.valid t.bits t.finite t.nonnegative

theorem probe_allowed (i budget : Usize) (failed high : Bool) :
    may_probe i budget failed high = ok true ↔
      i.val < budget.val ∧ failed = false ∧ high = true := by
  change _ ↔ i < budget ∧ failed = false ∧ high = true
  cases failed <;> cases high <;> by_cases h : i < budget <;> simp [may_probe, h]

private theorem record (s : Excess) (pin high : Bool) :
    ∃ out, s.include pin high = ok out ∧
      (out = .None ↔ s = .None ∧ high = false) ∧
      (out = .Free ↔ s = .Free ∨ high = true ∧ pin = false) := by
  cases s <;> cases pin <;> cases high <;> simp [Excess.include]

def measure (t : Tolerance) : List Row → Excess → Result Excess
  | [], s => ok s
  | r :: rs, s => do
    let high ← compare t r
    let next ← s.include r.pinned high
    measure t rs next

/-- Gauge excess blocks acceptance but does not on its own supply a free direction. -/
theorem measure_exact (t : Tolerance) (rs : List Row) (s : Excess) :
    ∃ out, measure t rs s = ok out ∧
      (out = .None ↔ s = .None ∧ ∀ r ∈ rs, Within t r) ∧
      (out = .Free ↔ s = .Free ∨ ∃ r ∈ rs, ¬ Within t r ∧ r.pinned = false) := by
  induction rs generalizing s with
  | nil => exact ⟨s, rfl, by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨next, run, none, free⟩ := record s r.pinned (decide (valueUnits t.bits < |r.total|))
    obtain ⟨out, tail, allFit, someFree⟩ := ih next
    refine ⟨out, ?_, ?_, ?_⟩
    · simp only [measure, compare_exact, bind_tc_ok, run, tail]
    · simp [allFit, none, Within, and_assoc]
    · simp [someFree, free, Within, or_assoc]

/-- Passing the residual check permits the full accounting attempt. -/
def mayAccount (t : Tolerance) (rs : List Row) : Result Bool := do
  let excess ← measure t rs .None
  excess.within_tolerance

open scoped Classical in
theorem mayAccount_exact (t : Tolerance) (rs : List Row) :
    mayAccount t rs = ok (decide (∀ r ∈ rs, Within t r)) := by
  obtain ⟨out, run, none, _⟩ := measure_exact t rs .None
  simp only [mayAccount, run, bind_tc_ok]
  by_cases all : ∀ r ∈ rs, Within t r
  · rw [none.mpr ⟨rfl, all⟩, decide_eq_true all]
    rfl
  · rw [decide_eq_false all]
    have ne : out ≠ .None := fun eq => all (none.mp eq).2
    cases out <;> first | rfl | contradiction

private theorem accumulated (allocate : Bool) (terms : List (U64 × Usize))
    {state next : MaxAccumulatorSource.sum.ExactSum} {total : Int}
    (valid : Represents total state)
    (run : deferredSequence allocate state terms = ok (.Ok (), next)) :
    Represents (total + (terms.map fun term => valueUnits term.1).sum) next := by
  induction terms generalizing state total with
  | nil =>
    simp [deferredSequence] at run
    subst next
    simpa using valid
  | cons term rest ih =>
    obtain ⟨result, after, added, report⟩ := add_for_total_execution allocate state valid term.1 term.2
    cases result with
    | Err err => simp [deferredSequence, added] at run
    | Ok u =>
      cases u
      have afterValid := report.success valid rfl
      simp [deferredSequence, added] at run
      simpa [add_assoc] using ih afterValid run

/-- Starting from zero, a completed probe and full row agree on excess even
when one accumulator is wide and the other compact. Error indices may differ. -/
theorem same_terms (t : Tolerance) (a b : List (U64 × Usize))
    (same : (a.map Prod.fst).Perm (b.map Prod.fst))
    {x y sx sy : MaxAccumulatorSource.sum.ExactSum}
    {ax ay : Bool} (hx : Represents 0 x) (hy : Represents 0 y)
    (rx : deferredSequence ax x a = ok (.Ok (), sx))
    (ry : deferredSequence ay y b = ok (.Ok (), sy)) :
    sx.exceeds t.bits = sy.exceeds t.bits := by
  have lhs := accumulated ax a hx rx
  have rhs := accumulated ay b hy ry
  have equal := (same.map valueUnits).sum_eq
  simp only [List.map_map, Function.comp_def] at equal
  rw [exceeds_execution sx lhs t.bits t.finite t.nonnegative,
    exceeds_execution sy rhs t.bits t.finite t.nonnegative, equal]

/-- A missing or non-finite probe requests the full measurement. -/
def screened (t : Tolerance) (rs : List Row) (probe : Option Row) : Result Bool :=
  match probe with
  | none => mayAccount t rs
  | some row => do
    let total ← row.state.total
    if total.isSome then do
      let exceeds ← compare t row
      if exceeds then ok false else mayAccount t rs
    else mayAccount t rs

/-- At the overflow midpoint the probe cannot refuse a trial. The full
measurement gets to distinguish face overflow from a port overflow. -/
theorem unroundable (t : Tolerance) (rs : List Row) (probe : Row)
    (high : Max.WideNearest.overflowMidpoint ≤ probe.total.natAbs) :
    screened t rs (some probe) = mayAccount t rs := by
  have refused := (total_none_iff_overflow probe.state probe.valid).mpr high
  simp [screened, refused]

theorem screening_agrees (t : Tolerance) (rs : List Row) (probe : Option Row)
    (member : ∀ r, probe = some r → ∃ full ∈ rs, compare t r = compare t full) :
    screened t rs probe = mayAccount t rs := by
  cases probe with
  | none => rfl
  | some row =>
    obtain ⟨full, mem, agrees⟩ := member row rfl
    obtain ⟨out, run, _⟩ := total_execution row.state row.valid
    cases out
    · simp [screened, run]
    simp only [screened, run, Option.isSome_some, ↓reduceIte, agrees,
        compare_exact, bind_tc_ok]
    by_cases high : valueUnits t.bits < |full.total|
    · have refuses : ¬∀ r ∈ rs, Within t r :=
        fun all => not_lt_of_ge (all full mem) high
      simp [high, mayAccount_exact, refuses]
    · simp [high]

/-- Both passes see the same circuit at the same trial potentials. Given
the per-face words and a completed scan of each list, a probe cannot change
the decision to attempt accounting. The accumulator buffer may be reused. -/
theorem screening_from_faces (t : Tolerance) (rs : List Row) (probe full : Row)
    (mem : full ∈ rs) (cell : Usize) (port : U64) (faces : List Contribution)
    (a b : List (U64 × Usize))
    (selected : probeWords cell port faces = ok (a.map Prod.fst))
    (gathered : (b.map Prod.fst).Perm (faces.flatMap (fullTerm cell) ++ [port]))
    {x y : MaxAccumulatorSource.sum.ExactSum} {ax ay : Bool}
    (hx : Represents 0 x) (hy : Represents 0 y)
    (rx : deferredSequence ax x a = ok (.Ok (), probe.state))
    (ry : deferredSequence ay y b = ok (.Ok (), full.state)) :
    screened t rs (some probe) = mayAccount t rs := by
  rw [words] at selected
  have same : (a.map Prod.fst).Perm (b.map Prod.fst) := by
    rw [← Result.ok.inj selected]
    exact gathered.symm
  apply screening_agrees
  intro row hit
  obtain rfl := Option.some.inj hit
  exact ⟨full, mem, same_terms t a b same hx hy rx ry⟩

/-- Exact signed current entering one cell, in minimum subnormal units. -/
def entering (cell : Usize) (x : Contribution) :=
  let here (n : Node) := match n with
    | .Cell c => if c = cell then valueUnits x.current else 0
    | .Electrode _ => 0
  here x.head - here x.tail

private theorem face_terms (cell : Usize) (x : Contribution) :
    (fullTerm cell x).length ≤ 1 ∧ (∀ w ∈ fullTerm cell x, FiniteWord w) ∧
      ((fullTerm cell x).map valueUnits).sum = entering cell x := by
  obtain ⟨tail, head, distinct, current, finite⟩ := x
  cases tail <;> cases head <;>
    simp [fullTerm, entering] at *
  all_goals split_ifs <;> simp_all [finite_opposite, valueUnits_opposite, sub_eq_add_neg, add_comm]

def net (cell : Usize) (port : U64) (faces : List Contribution) :=
  (faces.map (entering cell)).sum + valueUnits port

private theorem row_terms (cell : Usize) (port : U64) (hp : FiniteWord port)
    (faces : List Contribution) :
    let ws := faces.flatMap (fullTerm cell) ++ [port]
    ws.length ≤ faces.length + 1 ∧ (∀ w ∈ ws, FiniteWord w) ∧
      (ws.map valueUnits).sum = net cell port faces := by
  induction faces with
  | nil => simp [net, hp]
  | cons f fs ih =>
    obtain ⟨len, finite, sum⟩ := face_terms cell f
    obtain ⟨size, valid, total⟩ := ih
    dsimp only
    rw [List.flatMap_cons, List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      omega
    · intro w mem
      exact (List.mem_append.mp mem).elim (finite w) (valid w)
    · rw [List.map_append, List.sum_append, sum, total]
      simp [net, add_assoc]

set_option exponentiation.threshold 2200

/-- One finite contribution per face plus the ideal port. Every prefix
fits 34 limbs even when an intermediate total would overflow binary64. -/
private theorem storage (ts : List (U64 × Usize)) (count : ts.length ≤ 2^64)
    (finite : ∀ t ∈ ts, FiniteWord t.1) :
    (ts.map (fun t => (valueUnits t.1).natAbs)).sum < Max.SignedUpdate.capacity := by
  have bound : (ts.map (fun t => (valueUnits t.1).natAbs)).sum ≤ ts.length * 2^2098 := by
    clear count
    induction ts with
    | nil => simp
    | cons t rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ (2^2098)]
      exact Nat.add_le_add (Max.SignedUpdate.finite_word_bound _ (finite t (by simp))).le
        (ih (fun v hv => finite v (List.mem_cons_of_mem _ hv)))
  exact bound.trans_lt ((Nat.mul_le_mul_right _ count).trans_lt (by decide))

private theorem addressable (faces : List Contribution) (size : faces.length ≤ Usize.max) :
    faces.length + 1 ≤ 2^64 := by
  have limit : Usize.max < 2^64 := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]
      decide
    · rw [h, U64.max_eq]
      decide
  omega

private theorem row_execution (cell : Usize) (port : U64) (hp : FiniteWord port)
    (faces : List Contribution) (size : faces.length ≤ Usize.max)
    (ts : List (U64 × Usize))
    (order : (ts.map Prod.fst).Perm (faces.flatMap (fullTerm cell) ++ [port]))
    (initial : MaxAccumulatorSource.sum.ExactSum) (zero : Represents 0 initial) :
    ∃ next, deferredSequence true initial ts = ok (.Ok (), next) ∧
      Represents (net cell port faces) next := by
  obtain ⟨count, finite, sum⟩ := row_terms cell port hp faces
  have len : ts.length ≤ 2^64 := by
    rw [← List.length_map (f := Prod.fst), order.length_eq]
    exact count.trans (addressable faces size)
  have wordsFinite (t) (ht : t ∈ ts) : FiniteWord t.1 :=
    finite _ (order.mem_iff.mp (List.mem_map.mpr ⟨t, ht, rfl⟩))
  have budget := storage ts len wordsFinite
  obtain ⟨next, run, valid⟩ :=
    deferred_sequence_execution initial zero ts wordsFinite (by simpa using budget)
  have total := (order.map valueUnits).sum_eq.trans sum
  simp only [List.map_map, Function.comp_def] at total
  exact ⟨next, run, by simpa only [zero_add, total] using valid⟩

/-- With storage available, the two scans finish on any addressable list
of finite face currents. The full scan clears a previously used buffer.
Either scan may temporarily exceed the binary64 range. -/
theorem fresh_and_reused (t : Tolerance) (pinned : Bool) (cell : Usize)
    (port : U64) (hp : FiniteWord port)
    (faces : List Contribution) (size : faces.length ≤ Usize.max)
    (a b : List (U64 × Usize))
    (selected : probeWords cell port faces = ok (a.map Prod.fst))
    (gathered : (b.map Prod.fst).Perm (faces.flatMap (fullTerm cell) ++ [port]))
    (prior : MaxAccumulatorSource.sum.ExactSum) {previous : Int}
    (valid : Represents previous prior) :
    ∃ x y, ∃ probe full : Row,
      MaxAccumulatorSource.sum.ExactSum.Insts.CoreDefaultDefault.default = ok x ∧
      prior.clear = ok y ∧
      deferredSequence true x a = ok (.Ok (), probe.state) ∧
      deferredSequence true y b = ok (.Ok (), full.state) ∧
      full.pinned = pinned ∧ probe.total = full.total ∧ full.total = net cell port faces ∧
      ∀ rs, full ∈ rs → screened t rs (some probe) = mayAccount t rs := by
  obtain ⟨fresh, hx⟩ := default_execution
  obtain ⟨y, reset, hy, _⟩ := clear_execution prior valid
  have order : (a.map Prod.fst).Perm (faces.flatMap (fullTerm cell) ++ [port]) := by
    rw [← Result.ok.inj ((words cell port faces).symm.trans selected)]
  obtain ⟨sx, rx, vx⟩ := row_execution cell port hp faces size a order _ hx
  obtain ⟨sy, ry, vy⟩ := row_execution cell port hp faces size b gathered _ hy
  let probe : Row := ⟨pinned, sx, _, vx⟩
  let full : Row := ⟨pinned, sy, _, vy⟩
  refine ⟨_, y, probe, full, fresh, reset, rx, ry, rfl, rfl, rfl, ?_⟩
  exact fun rs mem => screening_from_faces t rs probe full mem cell port faces a b
    selected gathered hx hy rx ry

end Max.Circuit.Residual

/-- info: 'Max.Circuit.Residual.probe_allowed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Residual.probe_allowed

/-- info: 'Max.Circuit.Residual.measure_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Residual.measure_exact

/-- info: 'Max.Circuit.Residual.screening_from_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Residual.screening_from_faces

/-- info: 'Max.Circuit.Residual.fresh_and_reused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Residual.fresh_and_reused

/-- info: 'Max.Circuit.Residual.unroundable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Residual.unroundable
