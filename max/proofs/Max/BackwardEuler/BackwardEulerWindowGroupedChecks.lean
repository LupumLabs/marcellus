import Max.BackwardEuler.BackwardEulerWindowArithmetic
import Max.BackwardEuler.GuardFaceEulerWordCaptureNative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Successful native checks on the submitted grouped certificate slices -/

namespace Max.BackwardEulerWindowGrouped

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.GuardFaceEulerWordCapture (passed_guard)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff index_of_ok loop_post)
open scoped BigOperators

set_option autoImplicit false

/-- The lengths of the submitted degree and node slices fix the finite indices. -/
abbrev degreeCount (cert : grouped.GroupedCertificate) : ℕ := cert.degrees.val.length

abbrev nodeCount (cert : grouped.GroupedCertificate) : ℕ := cert.nodes.val.length

/-- The degree at the specified position in the submitted slice. -/
def degree (cert : grouped.GroupedCertificate) (i : Fin (degreeCount cert)) : ℕ :=
  (cert.degrees.val[i.val]).val

private def degreeAt (s : Slice U64) (i : ℕ) : ℕ :=
  ((s.val[i]?.getD 0#u64) : U64).val

/-- Decode an input slot. The successful loops identify the occupied slot; the
out-of-bounds default only makes the prefix sums total. -/
def ratioAt (s : Slice Ratio) (i : ℕ) : ℚ := (s.val[i]?.map ratioValue).getD 0

theorem ratioAt_read {s : Slice Ratio} {i : Usize} {r : Ratio}
    (run : s.index_usize i = ok r) : ratioAt s i.val = ratioValue r := by
  simp [ratioAt, index_of_ok run]

private theorem degreeAt_read {s : Slice U64} {i : Usize} {d : U64}
    (run : s.index_usize i = ok d) : degreeAt s i.val = d.val := by
  simp [degreeAt, index_of_ok run]

private theorem degreeAt_fin (cert : grouped.GroupedCertificate) (i : Fin (degreeCount cert)) :
    degreeAt cert.degrees i.val = degree cert i := by
  simp [degreeAt, degree]

theorem scalar_add_value {ty : UScalarTy} {a b c : UScalar ty} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  have spec := UScalar.add_equiv a b
  rw [h] at spec
  exact spec.2.1

theorem scalar_mul_value {ty : UScalarTy} {a b c : UScalar ty} (h : a * b = ok c) :
    c.val = a.val * b.val := by
  have spec := UScalar.mul_equiv a b
  change UScalar.mul a b = _ at h
  rw [h] at spec
  exact spec.2.1

theorem next_value {i j : Usize} (run : i + 1#usize = ok j) : j.val = i.val + 1 := by
  simpa using scalar_add_value run

theorem below_slice {α : Type} (s : Slice α) (j : Usize) :
    j < s.len ↔ j.val < s.val.length := by
  change j.val < s.len.val ↔ _
  rw [Slice.len_val]

/-- The Rust result embedded in Aeneas's result type. -/
abbrev Checked (α : Type) := core.result.Result α MaxBackwardEulerWindowSource.euler_word.window.Error

/-- A loop postcondition restricted to the Rust success return. -/
def checkedPost {α : Type} (P : α → Prop) : Checked α → Prop
  | .Ok x => P x
  | .Err _ => True

/-- A failed native Boolean test cannot continue the loop. -/
theorem passed_test {α : Type} {b : Bool} {err good : Result α} {out : α}
    (reject : err ≠ ok out) (run : (if b then good else err) = ok out) :
    b = true ∧ good = ok out := by
  cases b <;> simp_all

/-- A bounded scan establishes its invariant at the next index before it continues. -/
theorem indexed_loop_post {S T : Type} (body : S → Result (ControlFlow S T)) (index : S → ℕ)
    (n : ℕ) (I : S → Prop) (P : T → Prop)
    (next : ∀ s q, index s ≤ n → I s → body s = ok (cont q) →
      index s < n ∧ index q = index s + 1 ∧ I q)
    (finish : ∀ s y, index s ≤ n → I s → body s = ok (done y) → P y)
    {s : S} (hbound : index s ≤ n) (hs : I s) {y : T} (run : loop body s = ok y) : P y := by
  apply loop_post body (fun q => n - index q) (fun q => index q ≤ n ∧ I q) P ?_ ?_ s
    ⟨hbound, hs⟩ y run
  · intro s q h step
    obtain ⟨inside, advance, invariant⟩ := next s q h.1 h.2 step
    exact ⟨⟨by omega, invariant⟩, by omega⟩
  · intro s y h step
    exact finish s y h.1 h.2 step

/-- A step of a successful scan either continues or returns a successful result. -/
def accepted {S T : Type} (success : T → Prop) : ControlFlow S T → Prop
  | .cont _ => True
  | .done y => success y

def succeeded {α : Type} : Checked α → Prop
  | .Ok _ => True
  | .Err _ => False

/-- Given the meaning of each executed step, a successful scan returns the
invariant at the end of its range. -/
theorem loop_scan {S T : Type} (body : S → Result (ControlFlow S T)) (index : S → ℕ)
    (n : ℕ) (I : S → Prop) (success P : T → Prop) (output : S → T)
    (advance : ∀ s flow, index s < n → I s → body s = ok flow → accepted success flow →
      ∃ q, flow = cont q ∧ index q = index s + 1 ∧ I q)
    (stop : ∀ s, n ≤ index s → body s = ok (done (output s)))
    (complete : ∀ s, index s = n → I s → P (output s))
    {s : S} (bound : index s ≤ n) (initial : I s) {out : T}
    (run : loop body s = ok out) (passed : success out) : P out := by
  refine indexed_loop_post body index n I (fun y => success y → P y) ?_ ?_ bound initial run passed
  · intro s q hb ih step
    by_cases inside : index s < n
    · obtain ⟨next, eq, inc, invariant⟩ := advance s (.cont q) inside ih step trivial
      cases eq
      exact ⟨inside, inc, invariant⟩
    · rw [stop s (Nat.le_of_not_gt inside)] at step
      cases step
  · intro s y hb ih step hs
    by_cases inside : index s < n
    · obtain ⟨next, eq, _, _⟩ := advance s (.done y) inside ih step hs
      cases eq
    · rw [stop s (Nat.le_of_not_gt inside)] at step
      cases step
      exact complete s (by omega) ih

/-- Shape establishes the profile, the exact lengths of both weight slices,
and the positive increasing sequence of submitted degrees. -/
structure GroupShape (cert : grouped.GroupedCertificate) : Prop where
  degree_pos : 0 < degreeCount cert
  node_pos : 0 < nodeCount cert
  degree_bound : degreeCount cert ≤ 32
  node_bound : nodeCount cert ≤ 64
  taylor_bound : cert.taylor_order ≤ MAX_TAYLOR_ORDER
  local_length : cert.local_weights.val.length = (degreeCount cert + 1) * nodeCount cert
  corrected_length : cert.corrected_weights.val.length = degreeCount cert + 1
  positive : ∀ i, 0 < degree cert i
  strictMono : StrictMono (degree cert)

private theorem shape_loop_spec {s : Slice U64} {n : Usize}
    (run : grouped.check_group_shape_loop s n 0#usize 0#u64 = ok (.Ok ())) :
    (∀ i < n.val, 0 < degreeAt s i) ∧
      (∀ j < n.val, ∀ i < j, degreeAt s i < degreeAt s j) := by
  unfold grouped.check_group_shape_loop at run
  let inv := fun q : Usize × U64 =>
    (∀ i < q.1.val, 0 < degreeAt s i ∧ degreeAt s i ≤ q.2.val) ∧
      (∀ j < q.1.val, ∀ i < j, degreeAt s i < degreeAt s j)
  let post := checkedPost (fun _ : Unit =>
    (∀ i < n.val, 0 < degreeAt s i) ∧ (∀ j < n.val, ∀ i < j, degreeAt s i < degreeAt s j))
  change post (.Ok ())
  refine indexed_loop_post _ (fun q => q.1.val) n.val inv post ?_ ?_ (by simp) ?_ run
  · rintro ⟨k, previous⟩ q _ ih step
    by_cases inside : k < n
    · simp only [grouped.check_group_shape_loop.body, if_pos inside] at step
      obtain ⟨d, read, step⟩ := bind_ok_iff.mp step
      by_cases order : d ≤ previous
      · simp [order] at step
      · simp only [if_neg order] at step
        obtain ⟨next, add, step⟩ := bind_ok_iff.mp step
        cases step
        have atDegree := degreeAt_read read
        have advance := next_value add
        have greater := Nat.lt_of_not_ge (show ¬ d.val ≤ previous.val from order)
        refine ⟨inside, advance, ?_⟩
        constructor
        · intro i hi
          change i < next.val at hi
          by_cases prior : i < k.val
          · exact ⟨(ih.1 i prior).1, (ih.1 i prior).2.trans greater.le⟩
          · have equal : i = k.val := by omega
            simpa only [equal, atDegree] using And.intro (Nat.zero_lt_of_lt greater) (Nat.le_refl d.val)
        · intro j hj i hi
          change j < next.val at hj
          by_cases prior : j < k.val
          · exact ih.2 j prior i hi
          · have equal : j = k.val := by omega
            rw [equal, atDegree]
            exact ((ih.1 i (equal ▸ hi)).2).trans_lt greater
    · simp [grouped.check_group_shape_loop.body, inside] at step
  · rintro ⟨k, previous⟩ (_ | _) _ ih step
    · by_cases inside : k < n
      · simp only [grouped.check_group_shape_loop.body, if_pos inside] at step
        obtain ⟨d, read, step⟩ := bind_ok_iff.mp step
        by_cases order : d ≤ previous
        · simp [order] at step
        · simp only [if_neg order] at step
          obtain ⟨next, add, step⟩ := bind_ok_iff.mp step
          cases step
      · have last : n.val ≤ k.val := Nat.le_of_not_gt inside
        exact ⟨fun i hi => (ih.1 i (hi.trans_le last)).1,
          fun j hj i hi => ih.2 j (hj.trans_le last) i hi⟩
    · trivial
  · simp [inv]

/-- The native increasing-degree scan gives a positive, strictly ordered table. -/
theorem checked_degree_table {s : Slice U64}
    (run : grouped.check_group_shape_loop s s.len 0#usize 0#u64 = ok (.Ok ())) :
    (∀ i : Fin s.val.length, 0 < (s.val[i.val]).val) ∧
      StrictMono (fun i : Fin s.val.length => (s.val[i.val]).val) := by
  obtain ⟨positive, ordered⟩ := shape_loop_spec run
  constructor
  · intro i
    simpa [degreeAt, Slice.len_val] using positive i.val (by simpa only [Slice.len_val] using i.isLt)
  · intro i j lt
    simpa [degreeAt, Slice.len_val] using ordered j.val (by simpa only [Slice.len_val] using j.isLt) i.val lt

theorem check_group_shape_spec {cert : grouped.GroupedCertificate}
    (run : grouped.check_group_shape cert = ok (.Ok ())) : GroupShape cert := by
  unfold grouped.check_group_shape at run
  obtain ⟨degrees, run⟩ := passed_guard run
  obtain ⟨nodes, run⟩ := passed_guard run
  obtain ⟨taylor, run⟩ := passed_guard run
  obtain ⟨degreePos, run⟩ := passed_guard run
  obtain ⟨nodePos, run⟩ := passed_guard run
  obtain ⟨groups, add, run⟩ := bind_ok_iff.mp run
  obtain ⟨locals, mul, run⟩ := bind_ok_iff.mp run
  obtain ⟨localLength, run⟩ := passed_guard run
  obtain ⟨correctedLength, run⟩ := passed_guard run
  have groupValue := next_value add
  have localValue := scalar_mul_value mul
  have localLen : cert.local_weights.val.length = locals.val := by simpa using localLength
  have correctedLen : cert.corrected_weights.val.length = groups.val := by simpa using correctedLength
  have degreeCap : (MAX_GROUPED_DEGREES : Usize).val = 32 := by
    simp [MAX_GROUPED_DEGREES, MaxBackwardEulerWindowSource.euler_word.MAX_DIMENSION]
  have nodeCap : (MAX_GROUPED_NODES : Usize).val = 64 := by simp [MAX_GROUPED_NODES]
  have ⟨positive, order⟩ := shape_loop_spec run
  refine ⟨?_, ?_, ?_, ?_, le_of_not_gt taylor, ?_, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero (fun h => degreePos (UScalar.eq_of_val_eq h))
  · exact Nat.pos_of_ne_zero (fun h => nodePos (UScalar.eq_of_val_eq h))
  · simpa only [degreeCap, Slice.len_val] using
      (show (cert.degrees.len : Usize).val ≤ MAX_GROUPED_DEGREES.val from le_of_not_gt degrees)
  · simpa only [nodeCap, Slice.len_val] using
      (show (cert.nodes.len : Usize).val ≤ MAX_GROUPED_NODES.val from le_of_not_gt nodes)
  · simpa only [Slice.len_val, groupValue] using localLen.trans localValue
  · simpa only [Slice.len_val] using correctedLen.trans groupValue
  · intro i
    simpa only [degreeAt_fin] using positive i.val (by simpa only [Slice.len_val] using i.isLt)
  · intro i j hij
    simpa only [degreeAt_fin] using order j.val (by simpa only [Slice.len_val] using j.isLt) i.val hij

/-- Group-major decoding of the submitted local weight table. -/
def localAt (cert : grouped.GroupedCertificate) (k j : ℕ) : ℚ :=
  ratioAt cert.local_weights (k * nodeCount cert + j)

private theorem row_value {cert : grouped.GroupedCertificate} {group j offset slot : Usize} {r : Ratio}
    (mul : group * cert.nodes.len = ok offset) (add : offset + j = ok slot)
    (read : cert.local_weights.index_usize slot = ok r) :
    localAt cert group.val j.val = ratioValue r := by
  have index : slot.val = group.val * nodeCount cert + j.val := by
    rw [scalar_add_value add, scalar_mul_value mul, Slice.len_val]
  simpa only [localAt, ← index] using ratioAt_read read

theorem ratioAt_nonneg (s : Slice Ratio) (i : ℕ) : 0 ≤ ratioAt s i := by
  cases read : s.val[i]? <;> simp [ratioAt, read, ratioValue, div_nonneg, Nat.cast_nonneg]

private abbrev Used := Std.Array Bool 64#usize

private def usedAt (used : Used) (j : ℕ) : Prop := used.val[j]? = some true

private theorem array_read {α : Type} {n : Usize} {a : Std.Array α n} {j : Usize} {v : α}
    (run : a.index_usize j = ok v) : a.val[j.val]? = some v := by
  change (match a.val[j.val]? with | none => Result.fail .arrayOutOfBounds | some x => ok x) = _ at run
  cases slot : a.val[j.val]? <;> simp_all

private theorem array_updated {α : Type} {n : Usize} {a a' : Std.Array α n} {j : Usize} {v : α}
    (run : a.update j v = ok a') : a' = a.set j v ∧ j.val < a.val.length := by
  change (match a.val[j.val]? with | none => Result.fail .arrayOutOfBounds | some _ => ok (a.set j v)) = _ at run
  cases slot : a.val[j.val]? with
  | none => simp [slot] at run
  | some x =>
    simp only [slot, Result.ok.injEq] at run
    exact ⟨run.symm, List.getElem?_eq_some_iff.mp slot |>.choose⟩

private theorem local_used {cert : grouped.GroupedCertificate} {group j : Usize}
    {initial current next : Used} {b : Bool} {w : Fraction}
    (valid : fractionValid w) (zero : Fraction.is_zero w = ok b)
    (value : fractionValue w = localAt cert group.val j.val)
    (run : (if b then ok current else current.update j true) = ok next)
    (prev : ∀ l, usedAt current l → usedAt initial l ∨ l < j.val ∧ 0 < localAt cert group.val l) :
    ∀ l, usedAt next l → usedAt initial l ∨ l < j.val + 1 ∧ 0 < localAt cert group.val l := by
  intro l present
  have carry (h : usedAt current l) : usedAt initial l ∨ l < j.val + 1 ∧ 0 < localAt cert group.val l :=
    (prev l h).imp id (fun ⟨lt, pos⟩ => ⟨by omega, pos⟩)
  cases b
  · simp only [Bool.false_eq_true, if_false] at run
    obtain ⟨rfl, _⟩ := array_updated run
    by_cases same : l = j.val
    · right
      exact ⟨by omega, same ▸ (value ▸ fractionValue_pos_of_is_zero_false valid zero)⟩
    · apply carry
      simpa only [usedAt, Std.Array.set_val_eq, List.getElem?_set_ne (Ne.symm same)] using present
  · simp only [if_true, Result.ok.injEq] at run
    exact carry (run.symm ▸ present)

private theorem sum_local_mass_spec {cert : grouped.GroupedCertificate} {group : Usize}
    {used out : Used} {mass : Fraction}
    (run : grouped.sum_local_mass cert group used = ok (.Ok mass, out)) :
    fractionValid mass ∧ (fractionValue mass = ∑ j ∈ Finset.range (nodeCount cert), localAt cert group.val j) ∧
      ∀ j, usedAt out j → usedAt used j ∨ j < nodeCount cert ∧ 0 < localAt cert group.val j := by
  unfold grouped.sum_local_mass at run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  unfold grouped.sum_local_mass_loop at run
  let inv := fun q : Used × Fraction × Usize =>
    fractionValid q.2.1 ∧ (fractionValue q.2.1 = ∑ j ∈ Finset.range q.2.2.val, localAt cert group.val j) ∧
      ∀ j, usedAt q.1 j → usedAt used j ∨ j < q.2.2.val ∧ 0 < localAt cert group.val j
  let post := fun y : Checked Fraction × Used => checkedPost (fun f =>
    fractionValid f ∧ (fractionValue f = ∑ j ∈ Finset.range (nodeCount cert), localAt cert group.val j) ∧
      ∀ j, usedAt y.2 j → usedAt used j ∨ j < nodeCount cert ∧ 0 < localAt cert group.val j) y.1
  change post (.Ok mass, out)
  refine loop_scan _ (fun q => q.2.2.val) (nodeCount cert) inv (fun y : Checked Fraction × Used => succeeded y.1) post
    (fun q => (.Ok q.2.1, q.1)) ?_ ?_ ?_ (by simp) ?_ run trivial
  · rintro ⟨current, total, j⟩ flow inside ih step passes
    have hloop : j < cert.nodes.len := (below_slice cert.nodes j).mpr inside
    simp only [grouped.sum_local_mass_loop.body, if_pos hloop] at step
    obtain ⟨offset, mul, step⟩ := bind_ok_iff.mp step
    obtain ⟨slot, add, step⟩ := bind_ok_iff.mp step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | w, newRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨_ | sum, sumRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨isZero, zeroRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨updated, updateRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨next, nextRun, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨weightValid, value⟩ := new_spec newRun
    obtain ⟨sumValid, sumValue⟩ := add_spec ih.1 weightValid sumRun
    have increment := next_value nextRun
    have atSlot := value.trans (row_value mul add read).symm
    refine ⟨_, rfl, increment, sumValid, ?_, ?_⟩
    · change fractionValue sum = ∑ l ∈ Finset.range next.val, localAt cert group.val l
      rw [increment, Finset.sum_range_succ, sumValue, ih.2.1, atSlot]
    · simpa only [increment] using local_used weightValid zeroRun atSlot updateRun ih.2.2
  · rintro ⟨current, total, j⟩ last
    have outside : ¬ j < cert.nodes.len := (below_slice cert.nodes j).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.sum_local_mass_loop.body, if_neg outside]
  · rintro ⟨current, total, j⟩ last ih
    simpa only [post, checkedPost, inv, last] using ih
  · obtain ⟨valid, value⟩ := whole_spec zeroRun
    refine ⟨valid, ?_, fun j hj => Or.inl hj⟩
    simpa using value

private def massesInvariant (cert : grouped.GroupedCertificate) (initial : Used)
    (used : Used) (total : Fraction) (groups : ℕ) : Prop :=
  fractionValid total ∧
    (fractionValue total = ∑ k ∈ Finset.range groups, ratioAt cert.corrected_weights k) ∧
    (∀ k < groups, 0 < ratioAt cert.corrected_weights k) ∧
    (∀ k < groups, (∑ j ∈ Finset.range (nodeCount cert), localAt cert k j) = 1) ∧
    (∀ j, usedAt used j → usedAt initial j ∨ ∃ k < groups, 0 < localAt cert k j)

private theorem sum_group_mass_spec {cert : grouped.GroupedCertificate}
    {used out : Used} {mass : Fraction}
    (run : grouped.sum_group_mass cert used = ok (.Ok mass, out)) :
    massesInvariant cert used out mass cert.corrected_weights.val.length := by
  unfold grouped.sum_group_mass at run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  unfold grouped.sum_group_mass_loop at run
  have oneValue : fractionValue one = 1 := by simpa using (whole_spec oneRun).2
  let inv := fun q : Used × Fraction × Usize => massesInvariant cert used q.1 q.2.1 q.2.2.val
  let post := fun y : Checked Fraction × Used => checkedPost (fun f =>
    massesInvariant cert used y.2 f cert.corrected_weights.val.length) y.1
  change post (.Ok mass, out)
  refine loop_scan _ (fun q => q.2.2.val) cert.corrected_weights.val.length inv
    (fun y : Checked Fraction × Used => succeeded y.1) post (fun q => (.Ok q.2.1, q.1))
    ?_ ?_ ?_ (by simp) ?_ run trivial
  · rintro ⟨current, total, group⟩ flow inside ih step passes
    have hloop := (below_slice cert.corrected_weights group).mpr inside
    simp only [grouped.sum_group_mass_loop.body, if_pos hloop] at step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | w, newRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨isZero, zeroRun, step⟩ := bind_ok_iff.mp step
    cases isZero
    case true =>
      simp only [if_true] at step
      cases step
      exact passes.elim
    simp only [Bool.false_eq_true, if_false] at step
    obtain ⟨_ | sum, sumRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨⟨localMass | error, updated⟩, localRun, step⟩ := bind_ok_iff.mp step
    swap
    · cases step
      exact passes.elim
    obtain ⟨normalized, normalizedRun, step⟩ := bind_ok_iff.mp step
    cases normalized
    case false =>
      simp only [Bool.false_eq_true, if_false] at step
      cases step
      exact passes.elim
    simp only [if_true] at step
    obtain ⟨next, nextRun, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨valid, value⟩ := new_spec newRun
    obtain ⟨sumValid, sumValue⟩ := add_spec ih.1 valid sumRun
    obtain ⟨_, localValue, localUsed⟩ := sum_local_mass_spec localRun
    have atSlot := value.trans (ratioAt_read read).symm
    have positive := fractionValue_pos_of_is_zero_false valid zeroRun
    have localOne := localValue.symm.trans ((same_spec normalizedRun).trans oneValue)
    have advance := next_value nextRun
    refine ⟨_, rfl, advance, sumValid, ?_, ?_, ?_, ?_⟩
    · change fractionValue sum = ∑ k ∈ Finset.range next.val, ratioAt cert.corrected_weights k
      rw [advance, Finset.sum_range_succ, sumValue, ih.2.1, atSlot]
    · intro k hk
      change k < next.val at hk
      by_cases prior : k < group.val
      · exact ih.2.2.1 k prior
      · have eq : k = group.val := by omega
        simpa only [eq, atSlot] using positive
    · intro k hk
      change k < next.val at hk
      by_cases prior : k < group.val
      · exact ih.2.2.2.1 k prior
      · have eq : k = group.val := by omega
        simpa only [eq] using localOne
    · intro j hj
      rcases localUsed j hj with earlier | ⟨_, h⟩
      · refine (ih.2.2.2.2 j earlier).imp id (fun ⟨k, hk, pos⟩ => ⟨k, ?_, pos⟩)
        change k < group.val at hk
        change k < next.val
        omega
      · exact Or.inr ⟨group.val, by change group.val < next.val; omega, h⟩
  · rintro ⟨current, total, group⟩ last
    have outside := (below_slice cert.corrected_weights group).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.sum_group_mass_loop.body, if_neg outside]
  · rintro ⟨current, total, group⟩ last ih
    simpa only [post, checkedPost, inv, last] using ih
  · obtain ⟨valid, value⟩ := whole_spec zeroRun
    simp [inv, massesInvariant, valid, value]

private theorem check_used {s : Slice Ratio} {used : Used}
    (run : grouped.check_masses_loop s used 0#usize = ok (.Ok ())) :
    ∀ j < s.val.length, usedAt used j := by
  unfold grouped.check_masses_loop at run
  let inv := fun k : Usize => ∀ j < k.val, usedAt used j
  let post := fun _ : Checked Unit => ∀ j < s.val.length, usedAt used j
  change post (.Ok ())
  refine loop_scan _ UScalar.val s.val.length inv succeeded post (fun _ => .Ok ()) ?_ ?_ ?_
    (by simp) (by simp [inv]) run trivial
  · intro k flow inside ih step passes
    have hloop := (below_slice s k).mpr inside
    simp only [grouped.check_masses_loop.body, if_pos hloop] at step
    obtain ⟨mark, read, step⟩ := bind_ok_iff.mp step
    cases mark
    case false =>
      simp only [Bool.false_eq_true, if_false] at step
      cases step
      exact passes.elim
    simp only [if_true] at step
    obtain ⟨next, nextRun, step⟩ := bind_ok_iff.mp step
    cases step
    have inc := next_value nextRun
    refine ⟨_, rfl, inc, ?_⟩
    intro j hj
    by_cases prior : j < k.val
    · exact ih j prior
    · have atIndex : j = k.val := by omega
      simpa only [usedAt, atIndex] using array_read read
  · intro k last
    have outside := (below_slice s k).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.check_masses_loop.body, if_neg outside]
  · intro k last ih
    simpa only [post, inv, last] using ih

/-- The exact local and corrected masses are normalized, and each node is used. -/
structure CheckedMasses (cert : grouped.GroupedCertificate) : Prop where
  corrected_pos : ∀ k < degreeCount cert + 1, 0 < ratioAt cert.corrected_weights k
  local_sum : ∀ k < degreeCount cert + 1, (∑ j ∈ Finset.range (nodeCount cert), localAt cert k j) = 1
  corrected_sum : (∑ k ∈ Finset.range (degreeCount cert + 1), ratioAt cert.corrected_weights k) = 1
  used : ∀ j < nodeCount cert, ∃ k < degreeCount cert + 1, 0 < localAt cert k j

theorem check_masses_spec {cert : grouped.GroupedCertificate} (shape : GroupShape cert)
    (run : grouped.check_masses cert = ok (.Ok ())) : CheckedMasses cert := by
  unfold grouped.check_masses at run
  obtain ⟨⟨mass | error, used⟩, sumRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨normalized, sameRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨passed, usedRun⟩ := passed_test (by intro impossible; cases impossible) run
  cases passed
  have oneValue : fractionValue one = 1 := by simpa using (whole_spec oneRun).2
  obtain ⟨_, sum, positive, localSum, usage⟩ := sum_group_mass_spec sumRun
  have massSum := sum.symm.trans ((same_spec sameRun).trans oneValue)
  rw [shape.corrected_length] at positive localSum usage massSum
  refine ⟨positive, localSum, massSum, fun j hj => ?_⟩
  rcases usage j (check_used usedRun j hj) with initial | found
  · simp only [usedAt, Std.Array.repeat_val, List.getElem?_replicate] at initial
    split at initial <;> cases initial
  · exact found

private abbrev Powers := Std.Array Fraction 64#usize

private def powersPrefix (nodes : Slice Ratio) (d : ℕ) (powers : Powers) (n : ℕ) : Prop :=
  ∀ j < n, ∃ f, powers.val[j]? = some f ∧ fractionValid f ∧ fractionValue f = ratioAt nodes j ^ d

private theorem node_powers_spec {nodes : Slice Ratio} {d : U64} {powers : Powers}
    (run : grouped.node_powers nodes d = ok (.Ok powers)) : powersPrefix nodes d.val powers nodes.val.length := by
  unfold grouped.node_powers at run
  obtain ⟨zero, _, run⟩ := bind_ok_iff.mp run
  unfold grouped.node_powers_loop at run
  let inv := fun q : Powers × Usize => powersPrefix nodes d.val q.1 q.2.val
  let post := checkedPost (fun powers : Powers => powersPrefix nodes d.val powers nodes.val.length)
  change post (.Ok powers)
  refine loop_scan _ (fun q => q.2.val) nodes.val.length inv succeeded post (fun q => .Ok q.1)
    ?_ ?_ ?_ (by simp) ?_ run trivial
  · rintro ⟨previous, j⟩ flow inside ih step passes
    have hloop := (below_slice nodes j).mpr inside
    simp only [grouped.node_powers_loop.body, if_pos hloop] at step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | node, newRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨_ | power, powRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨updated, updateRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨next, nextRun, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨nodeValid, nodeValue⟩ := new_spec newRun
    obtain ⟨powerValid, powerValue⟩ := pow_spec nodeValid powRun
    obtain ⟨rfl, updateBound⟩ := array_updated updateRun
    have advance := next_value nextRun
    refine ⟨_, rfl, advance, ?_⟩
    intro k hk
    change k < next.val at hk
    by_cases prior : k < j.val
    · obtain ⟨f, slot, valid, value⟩ := ih k prior
      refine ⟨f, ?_, valid, value⟩
      simpa only [Std.Array.set_val_eq, List.getElem?_set_ne (Nat.ne_of_gt prior)] using slot
    · have eq : k = j.val := by omega
      refine ⟨power, ?_, powerValid, ?_⟩
      · simpa only [eq, Std.Array.set_val_eq] using List.getElem?_set_self (a := power) updateBound
      · simpa only [eq, nodeValue, ratioAt_read read] using powerValue
  · rintro ⟨previous, j⟩ last
    have outside := (below_slice nodes j).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.node_powers_loop.body, if_neg outside]
  · rintro ⟨previous, j⟩ last ih
    simpa only [inv, post, checkedPost, last] using ih
  · simp [inv, powersPrefix]

/-- Moment at degree `d` of a submitted group, before corrected reweighting. -/
def pilotAt (cert : grouped.GroupedCertificate) (k d : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (nodeCount cert), localAt cert k j * ratioAt cert.nodes j ^ d

private theorem pilot_mean_spec {cert : grouped.GroupedCertificate} {group : Usize}
    {powers : Powers} {d : ℕ} {mean : Fraction} (good : powersPrefix cert.nodes d powers (nodeCount cert))
    (run : grouped.pilot_mean cert group powers = ok (.Ok mean)) :
    fractionValid mean ∧ fractionValue mean = pilotAt cert group.val d := by
  unfold grouped.pilot_mean at run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  unfold grouped.pilot_mean_loop at run
  let inv := fun q : Fraction × Usize => fractionValid q.1 ∧ fractionValue q.1 =
    ∑ j ∈ Finset.range q.2.val, localAt cert group.val j * ratioAt cert.nodes j ^ d
  let post := checkedPost (fun mean : Fraction => fractionValid mean ∧ fractionValue mean = pilotAt cert group.val d)
  change post (.Ok mean)
  refine loop_scan _ (fun q => q.2.val) (nodeCount cert) inv succeeded post (fun q => .Ok q.1)
    ?_ ?_ ?_ (by simp) ?_ run trivial
  · rintro ⟨total, j⟩ flow inside ih step passes
    have hloop := (below_slice cert.nodes j).mpr inside
    simp only [grouped.pilot_mean_loop.body, if_pos hloop] at step
    obtain ⟨offset, mul, step⟩ := bind_ok_iff.mp step
    obtain ⟨slot, add, step⟩ := bind_ok_iff.mp step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | w, newRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨power, powerRead, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | term, termRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨_ | sum, sumRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨next, nextRun, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨wValid, wValue⟩ := new_spec newRun
    have atSlot := wValue.trans (row_value mul add read).symm
    obtain ⟨f, saved, fValid, fValue⟩ := good j.val inside
    have readSame := Option.some.inj ((array_read powerRead).symm.trans saved)
    subst f
    obtain ⟨termValid, termValue⟩ := mul_spec wValid fValid termRun
    obtain ⟨sumValid, sumValue⟩ := add_spec ih.1 termValid sumRun
    have advance := next_value nextRun
    refine ⟨_, rfl, advance, sumValid, ?_⟩
    change fractionValue sum = ∑ l ∈ Finset.range next.val, localAt cert group.val l * ratioAt cert.nodes l ^ d
    rw [advance, Finset.sum_range_succ, sumValue, ih.2, termValue, atSlot, fValue]
  · rintro ⟨total, j⟩ last
    have outside := (below_slice cert.nodes j).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.pilot_mean_loop.body, if_neg outside]
  · rintro ⟨total, j⟩ last ih
    simpa only [post, checkedPost, pilotAt, inv, last] using ih
  · obtain ⟨valid, value⟩ := whole_spec zeroRun
    exact ⟨valid, by simpa using value⟩

/-- The nominal coordinate of an anchor or displaced group. -/
def centerAt (target scale : ℚ) (k i : ℕ) : ℚ :=
  if k = 0 then target - scale else if k = i + 1 then target + scale else target

private def momentInvariant (cert : grouped.GroupedCertificate) (coordinate d : ℕ)
    (target scale tolerance : Fraction) (total : Fraction) (groups : ℕ) : Prop :=
  fractionValid total ∧
    (fractionValue total = ∑ k ∈ Finset.range groups, ratioAt cert.corrected_weights k * pilotAt cert k d) ∧
    ∀ k < groups,
      |pilotAt cert k d - centerAt (fractionValue target) (fractionValue scale) k coordinate| ≤ fractionValue tolerance

private theorem corrected_moment_spec {cert : grouped.GroupedCertificate}
    {coordinate : Usize} {target scale tolerance moment : Fraction} {powers : Powers} {d : ℕ}
    (targetValid : fractionValid target) (scaleValid : fractionValid scale) (tolValid : fractionValid tolerance)
    (good : powersPrefix cert.nodes d powers (nodeCount cert))
    (run : grouped.corrected_moment cert coordinate target scale tolerance powers = ok (.Ok moment)) :
    momentInvariant cert coordinate.val d target scale tolerance moment cert.corrected_weights.val.length := by
  unfold grouped.corrected_moment at run
  obtain ⟨_ | displaced, displacedRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  unfold grouped.corrected_moment_loop at run
  obtain ⟨displacedValid, displacedValue⟩ := add_spec targetValid scaleValid displacedRun
  let inv := fun q : Fraction × Usize => momentInvariant cert coordinate.val d target scale tolerance q.1 q.2.val
  let post := checkedPost (fun f =>
    momentInvariant cert coordinate.val d target scale tolerance f cert.corrected_weights.val.length)
  change post (.Ok moment)
  refine loop_scan _ (fun q => q.2.val) cert.corrected_weights.val.length inv succeeded post
    (fun q => .Ok q.1) ?_ ?_ ?_ (by simp) ?_ run trivial
  · rintro ⟨total, group⟩ flow inside ih step passes
    have hloop := (below_slice cert.corrected_weights group).mpr inside
    simp only [grouped.corrected_moment_loop.body, if_pos hloop] at step
    obtain ⟨mean | error, meanRun, step⟩ := bind_ok_iff.mp step
    swap
    · cases step
      exact passes.elim
    obtain ⟨meanValid, meanValue⟩ := pilot_mean_spec good meanRun
    let addWeight : Result (ControlFlow (Fraction × Usize) (Checked Fraction)) := do
      let r ← Slice.index_usize cert.corrected_weights group
      let weight ← Fraction.new r
      match weight with
      | none => ok (done (.Err .InvalidCertificate))
      | some weight =>
        let term ← Fraction.mul weight mean
        match term with
        | none => ok (done (.Err .ArithmeticLimit))
        | some term =>
          let sum ← Fraction.add total term
          match sum with
          | none => ok (done (.Err .ArithmeticLimit))
          | some sum =>
            let next ← group + 1#usize
            ok (cont (sum, next))
    have compare (actual center : Fraction) (ha : fractionValid actual) (hc : fractionValid center)
        (compareRun : (do
          let gap ← Fraction.abs_diff actual center
          match gap with
          | none => ok (done (.Err .ArithmeticLimit))
          | some gap =>
            let b ← Fraction.le gap tolerance
            if b then addWeight else ok (done (.Err .InvalidCertificate))) = ok flow) :
        |fractionValue actual - fractionValue center| ≤ fractionValue tolerance ∧ addWeight = ok flow := by
      obtain ⟨_ | gap, gapRun, compareRun⟩ := bind_ok_iff.mp compareRun
      · cases compareRun
        exact passes.elim
      obtain ⟨b, leRun, compareRun⟩ := bind_ok_iff.mp compareRun
      cases b
      case false =>
        simp only [Bool.false_eq_true, if_false] at compareRun
        cases compareRun
        exact passes.elim
      obtain ⟨gapValid, gapValue⟩ := abs_diff_spec ha hc gapRun
      exact ⟨gapValue ▸ (le_spec gapValid tolValid leRun).mp rfl, compareRun⟩
    have ⟨close, step⟩ :
        |pilotAt cert group.val d - centerAt (fractionValue target) (fractionValue scale) group.val coordinate.val|
          ≤ fractionValue tolerance ∧ addWeight = ok flow := by
      by_cases anchor : group = 0#usize
      · simp only [if_pos anchor] at step
        obtain ⟨_ | shifted, shiftRun, step⟩ := bind_ok_iff.mp step
        · cases step
          exact passes.elim
        obtain ⟨shiftValid, shiftValue⟩ := add_spec meanValid scaleValid shiftRun
        obtain ⟨bound, rest⟩ := compare shifted target shiftValid targetValid step
        have zeroGroup : group.val = 0 := by simp [anchor]
        have diff : fractionValue shifted - fractionValue target =
            pilotAt cert group.val d - centerAt (fractionValue target) (fractionValue scale) group.val coordinate.val := by
          rw [shiftValue, meanValue, centerAt, if_pos zeroGroup]
          ring
        exact ⟨diff ▸ bound, rest⟩
      · simp only [if_neg anchor] at step
        obtain ⟨coordinateSucc, addRun, step⟩ := bind_ok_iff.mp step
        have nextCoordinate := next_value addRun
        have nonzero : group.val ≠ 0 := fun h => anchor (UScalar.eq_of_val_eq h)
        by_cases displacedGroup : group = coordinateSucc
        · simp only [if_pos displacedGroup, bind_tc_ok] at step
          obtain ⟨bound, rest⟩ := compare mean displaced meanValid displacedValid step
          have groupValue : group.val = coordinate.val + 1 :=
            (congrArg UScalar.val displacedGroup).trans nextCoordinate
          exact ⟨by simpa only [centerAt, if_neg nonzero, if_pos groupValue, ← displacedValue, ← meanValue] using bound, rest⟩
        · simp only [if_neg displacedGroup, bind_tc_ok] at step
          obtain ⟨bound, rest⟩ := compare mean target meanValid targetValid step
          have groupValue : group.val ≠ coordinate.val + 1 := fun h =>
            displacedGroup (UScalar.eq_of_val_eq (h.trans nextCoordinate.symm))
          exact ⟨by simpa only [centerAt, if_neg nonzero, if_neg groupValue, ← meanValue] using bound, rest⟩
    unfold addWeight at step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | w, newRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨_ | term, termRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨_ | sum, sumRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨wValid, wValue⟩ := new_spec newRun
    obtain ⟨termValid, termValue⟩ := mul_spec wValid meanValid termRun
    obtain ⟨sumValid, sumValue⟩ := add_spec ih.1 termValid sumRun
    have atSlot := wValue.trans (ratioAt_read read).symm
    have advance := next_value inc
    refine ⟨_, rfl, advance, sumValid, ?_, ?_⟩
    · change fractionValue sum = ∑ k ∈ Finset.range next.val, ratioAt cert.corrected_weights k * pilotAt cert k d
      rw [advance, Finset.sum_range_succ, sumValue, ih.2.1, termValue, atSlot, meanValue]
    · intro k hk
      change k < next.val at hk
      by_cases prior : k < group.val
      · exact ih.2.2 k prior
      · have eq : k = group.val := by omega
        simpa only [eq] using close
  · rintro ⟨total, group⟩ last
    have outside := (below_slice cert.corrected_weights group).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.corrected_moment_loop.body, if_neg outside]
  · rintro ⟨total, group⟩ last ih
    simpa only [post, checkedPost, inv, last] using ih
  · obtain ⟨valid, value⟩ := whole_spec zeroRun
    simp [inv, momentInvariant, valid, value]

/-- The implicit Euler moment at the native dimensionless rate. -/
def targetAt (gamma : Fraction) (d : ℕ) : ℚ := (1 + fractionValue gamma * (d : ℚ))⁻¹

def coordinatePassed (cert : grouped.GroupedCertificate) (gamma scale tolerance : Fraction)
    (i d : ℕ) : Prop :=
  (∑ k ∈ Finset.range (degreeCount cert + 1), ratioAt cert.corrected_weights k * pilotAt cert k d) =
    targetAt gamma d ∧
    ∀ k < degreeCount cert + 1,
      |pilotAt cert k d - centerAt (targetAt gamma d) (fractionValue scale) k i| ≤ fractionValue tolerance

/-- A successful check enforces the target and the pilot boxes at each submitted degree. -/
theorem check_moments_spec {cert : grouped.GroupedCertificate} {gamma scale tolerance : Fraction}
    (shape : GroupShape cert) (gammaValid : fractionValid gamma) (scaleValid : fractionValid scale)
    (tolValid : fractionValid tolerance) (run : grouped.check_moments gamma scale tolerance cert = ok (.Ok ())) :
    ∀ i : Fin (degreeCount cert), coordinatePassed cert gamma scale tolerance i.val (degree cert i) := by
  unfold grouped.check_moments at run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  unfold grouped.check_moments_loop at run
  obtain ⟨oneValid, oneValue'⟩ := whole_spec oneRun
  have oneValue : fractionValue one = 1 := by simpa using oneValue'
  let inv := fun q : Usize => ∀ i < q.val, coordinatePassed cert gamma scale tolerance i (degreeAt cert.degrees i)
  let post := fun _ : Checked Unit => ∀ i : Fin (degreeCount cert),
    coordinatePassed cert gamma scale tolerance i.val (degree cert i)
  change post (.Ok ())
  refine loop_scan _ UScalar.val (degreeCount cert) inv succeeded post (fun _ => .Ok ())
    ?_ ?_ ?_ (by simp) (by simp [inv]) run trivial
  · intro coordinate flow inside ih step passes
    have hloop := (below_slice cert.degrees coordinate).mpr inside
    simp only [grouped.check_moments_loop.body, if_pos hloop] at step
    obtain ⟨d, degreeRead, step⟩ := bind_ok_iff.mp step
    simp only [lift, bind_tc_ok] at step
    obtain ⟨widened, wholeRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | gammaDegree, scaledRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨_ | denominator, denomRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨_ | target, targetRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨powers | error, powersRun, step⟩ := bind_ok_iff.mp step
    swap
    · cases step
      exact passes.elim
    obtain ⟨moment | error, momentRun, step⟩ := bind_ok_iff.mp step
    swap
    · cases step
      exact passes.elim
    obtain ⟨same, sameRun, step⟩ := bind_ok_iff.mp step
    cases same
    case false =>
      simp only [Bool.false_eq_true, if_false] at step
      cases step
      exact passes.elim
    simp only [if_true] at step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨widenedValid, widenedValue⟩ := whole_spec wholeRun
    obtain ⟨gammaDegreeValid, gammaDegreeValue⟩ := mul_spec gammaValid widenedValid scaledRun
    obtain ⟨denomValid, denomValue⟩ := add_spec oneValid gammaDegreeValid denomRun
    obtain ⟨targetValid, targetValue'⟩ := div_spec oneValid denomValid targetRun
    have targetValue : fractionValue target = targetAt gamma d.val := by
      rw [targetValue', denomValue, oneValue, gammaDegreeValue, widenedValue,
        U64.cast_U128_val_eq, targetAt, one_div]
    have powersSpec := node_powers_spec powersRun
    obtain ⟨_, momentValue, close⟩ := corrected_moment_spec targetValid scaleValid tolValid powersSpec momentRun
    have corrected := momentValue.symm.trans ((same_spec sameRun).trans targetValue)
    rw [shape.corrected_length] at corrected close
    have advance := next_value inc
    refine ⟨_, rfl, advance, ?_⟩
    intro i hi
    change i < next.val at hi
    by_cases prior : i < coordinate.val
    · exact ih i prior
    · have eq : i = coordinate.val := by omega
      rw [eq, degreeAt_read degreeRead]
      exact ⟨corrected, by simpa only [targetValue] using close⟩
  · intro coordinate last
    have outside := (below_slice cert.degrees coordinate).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.check_moments_loop.body, if_neg outside]
  · intro coordinate last ih i
    have inside : i.val < coordinate.val := by rw [last]; exact i.isLt
    simpa only [degreeAt_fin] using ih i.val inside

end Max.BackwardEulerWindowGrouped
