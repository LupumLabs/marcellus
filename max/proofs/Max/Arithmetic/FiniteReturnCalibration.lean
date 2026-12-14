import Max.Arithmetic.FiniteReturnLumping
import Mathlib.Data.Fintype.EquivFin

/-! Reusable indexed calibration for a finite rational hidden chain. -/

namespace Max.FiniteReturnLumping

open Finset
open scoped BigOperators

/-- Calibrated rows in the registered hidden and block orders. -/
structure IndexedCalibration (h b : ℕ) where
  blockIndex : Vector (Fin b) h
  hiddenToBlock : Vector (Vector ℚ b) h
  coarse : Vector (Vector ℚ b) b

private theorem get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get]

/-- Route each input to its bucket and update that bucket in the fold accumulator. -/
@[inline] private def groupFold {α β : Type*} {h b : ℕ}
    (add : α → β → α) (index : Fin h → Fin b) (value : Fin h → β)
    (initial : Vector α b) : Vector α b :=
  Fin.foldl h (fun buckets i =>
    let j := index i
    let entry := add (buckets.get j) (value i)
    buckets.set j.val entry j.isLt) initial

private theorem foldl_project {α : Type*} {h : ℕ} (step : α → Fin h → α) (read : α → ℚ)
    (term : Fin h → ℚ) (hstep : ∀ acc i, read (step acc i) = read acc + term i) (initial : α) :
    read (Fin.foldl h step initial) = read initial + ∑ i, term i := by
  induction h generalizing initial with
  | zero => simp
  | succ h ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ, ih]
    · rw [hstep, add_assoc]
    · exact fun acc i => hstep acc i.succ

@[inline] private def sumFold {n : ℕ} (term : Fin n → ℚ) : ℚ :=
  Fin.foldl n (fun acc i => acc + term i) 0

private theorem sumFold_eq {n : ℕ} (term : Fin n → ℚ) : sumFold term = ∑ i, term i := by
  simpa [sumFold] using foldl_project (fun acc i => acc + term i) id term (fun _ _ => rfl) 0

private theorem groupFold_get {α β : Type*} {h b : ℕ}
    (add : α → β → α) (index : Fin h → Fin b) (value : Fin h → β)
    (initial : Vector α b) (target : Fin b) (read : α → ℚ) (weight : β → ℚ)
    (hadd : ∀ a v, read (add a v) = read a + weight v) :
    read ((groupFold add index value initial).get target) =
      read (initial.get target) + ∑ i : Fin h with index i = target, weight (value i) := by
  rw [sum_filter]
  unfold groupFold
  refine foldl_project _ (fun buckets => read (buckets.get target)) _ ?_ initial
  intro buckets i
  by_cases hi : index i = target
  · simp [hi, Vector.get, hadd]
  · have hval : (index i).val ≠ target.val := fun he => hi (Fin.ext he)
    simp [hi, hval, Vector.get]

private def addWeightedRow {b : ℕ} (old row : ℚ × Vector ℚ b) : ℚ × Vector ℚ b :=
  (old.1 + row.1, Vector.ofFn fun j => old.2.get j + row.1 * row.2.get j)

/-- Accumulate block masses and block-to-block weighted rows in the same pass. -/
private def aggregateRows {h b : ℕ} (index : Vector (Fin b) h) (mass : Fin h → ℚ)
    (q : Vector (Vector ℚ b) h) : Vector (ℚ × Vector ℚ b) b :=
  groupFold addWeightedRow index.get (fun i => (mass i, q.get i))
    (Vector.replicate b (0, Vector.replicate b 0))

private theorem aggregateRows_mass {h b : ℕ} (index : Vector (Fin b) h) (mass : Fin h → ℚ)
    (q : Vector (Vector ℚ b) h) (A : Fin b) :
    ((aggregateRows index mass q).get A).1 = ∑ i : Fin h with index.get i = A, mass i := by
  simpa [aggregateRows, Vector.get] using
    groupFold_get addWeightedRow index.get (fun i => (mass i, q.get i))
      (Vector.replicate b (0, Vector.replicate b 0)) A Prod.fst Prod.fst (fun _ _ => rfl)

private theorem aggregateRows_flow {h b : ℕ} (index : Vector (Fin b) h) (mass : Fin h → ℚ)
    (q : Vector (Vector ℚ b) h) (A C : Fin b) :
    ((aggregateRows index mass q).get A).2.get C =
      ∑ i : Fin h with index.get i = A, mass i * (q.get i).get C := by
  simpa [aggregateRows, Vector.get] using
    groupFold_get addWeightedRow index.get (fun i => (mass i, q.get i))
      (Vector.replicate b (0, Vector.replicate b 0)) A (fun row => row.2.get C)
      (fun row => row.1 * row.2.get C) (by intro a row; simp [addWeightedRow, get_ofFn])

private theorem sum_indexedBlock {S B : Type*} [Fintype S] [DecidableEq B] {h b : ℕ}
    (states : {f : Fin h → S // Function.Bijective f}) (labels : B ≃ Fin b)
    (block : S → B) (weight : S → ℚ) (A : Fin b) :
    (∑ i : Fin h with labels (block (states.val i)) = A, weight (states.val i)) =
      ∑ i : S with block i = labels.symm A, weight i := by
  rw [sum_filter, sum_filter]
  apply Fintype.sum_bijective states.val states.property
  intro i
  simp [Equiv.apply_eq_iff_eq_symm_apply]

namespace Model

variable {S B : Type*} [Fintype S] {h b : ℕ} (M : Model S B)
variable (states : {f : Fin h → S // Function.Bijective f}) (labels : B ≃ Fin b)

/-- Scan each hidden transition row once, then aggregate the completed indexed rows
to form the coarse matrix. Each division uses the already accumulated block mass. -/
def indexedCalibration : IndexedCalibration h b :=
  let stateTable := Vector.ofFn states.val
  let blockIndex := Vector.ofFn fun i => labels (M.block (stateTable.get i))
  let hiddenToBlock := Vector.ofFn fun i =>
    let source := stateTable.get i
    groupFold (· + ·) blockIndex.get (fun j => M.P source (stateTable.get j)) (Vector.replicate b 0)
  let totals := aggregateRows blockIndex (fun i => M.pi (stateTable.get i)) hiddenToBlock
  let coarse := Vector.ofFn fun i =>
    let row := totals.get i
    Vector.ofFn fun j => row.2.get j / row.1
  ⟨blockIndex, hiddenToBlock, coarse⟩

@[simp] theorem indexedCalibration_blockIndex_get (i : Fin h) :
    (M.indexedCalibration states labels).blockIndex.get i = labels (M.block (states.val i)) := by
  simp only [indexedCalibration, get_ofFn]

variable [DecidableEq B]

@[simp] theorem indexedCalibration_hiddenToBlock_get (i : Fin h) (j : Fin b) :
    ((M.indexedCalibration states labels).hiddenToBlock.get i).get j =
      M.q (states.val i) (labels.symm j) := by
  unfold indexedCalibration
  simp only [get_ofFn]
  have hindex : (Vector.ofFn fun k : Fin h => labels (M.block (states.val k))).get =
      fun k => labels (M.block (states.val k)) := funext (get_ofFn _)
  rw [hindex]
  have hsum := groupFold_get (α := ℚ) (· + ·) (fun k => labels (M.block (states.val k)))
    (fun k => M.P (states.val i) (states.val k)) (Vector.replicate b 0) j id id (fun _ _ => rfl)
  simpa [Vector.get, q, sum_indexedBlock states labels] using hsum

@[simp] theorem indexedCalibration_coarse_get (i j : Fin b) :
    ((M.indexedCalibration states labels).coarse.get i).get j = M.K (labels.symm i) (labels.symm j) := by
  let tables := M.indexedCalibration states labels
  let totals := aggregateRows tables.blockIndex (fun a => M.pi ((Vector.ofFn states.val).get a))
    tables.hiddenToBlock
  change ((Vector.ofFn fun A => Vector.ofFn fun C =>
    ((totals.get A).2.get C) / (totals.get A).1).get i).get j = _
  simp only [get_ofFn, totals, aggregateRows_mass, aggregateRows_flow, tables,
    indexedCalibration_blockIndex_get, indexedCalibration_hiddenToBlock_get,
    sum_indexedBlock states labels M.block M.pi i,
    sum_indexedBlock states labels M.block (fun a => M.pi a * M.q a (labels.symm j)) i, K, flow, m]

/-- Read the squared row defect once from the indexed hidden and coarse rows. -/
def indexedRowDefect : ℚ :=
  let tables := M.indexedCalibration states labels
  sumFold fun i =>
    let hiddenRow := tables.hiddenToBlock.get i
    let coarseRow := tables.coarse.get (tables.blockIndex.get i)
    M.pi (states.val i) * sumFold (fun j => (hiddenRow.get j - coarseRow.get j)^2)

theorem indexedRowDefect_eq_rowDefect [Fintype B] :
    M.indexedRowDefect states labels = M.rowDefect := by
  simp only [indexedRowDefect, sumFold_eq, M.indexedCalibration_hiddenToBlock_get,
    M.indexedCalibration_coarse_get, M.indexedCalibration_blockIndex_get, Equiv.symm_apply_apply,
    rowDefect]
  apply Fintype.sum_bijective states.val states.property
  intro i
  exact congrArg (M.pi (states.val i) * ·) (labels.symm.sum_comp (fun j => (M.e (states.val i) j)^2))

variable [Fintype B]

/-- Enumerate the finite model for the executable row calculation. The result is
independent of both enumeration orders. -/
def cachedRowDefect : ℚ :=
  (Fintype.truncFinBijection S).lift
    (fun source => (Fintype.truncEquivFin B).lift (M.indexedRowDefect source)
      (fun e f => (M.indexedRowDefect_eq_rowDefect source e).trans
        (M.indexedRowDefect_eq_rowDefect source f).symm))
    (by
      intro source source'
      induction Fintype.truncEquivFin B using Trunc.induction_on with
      | _ visible =>
        exact (M.indexedRowDefect_eq_rowDefect source visible).trans
          (M.indexedRowDefect_eq_rowDefect source' visible).symm)

theorem cachedRowDefect_eq : M.cachedRowDefect = M.rowDefect := by
  unfold cachedRowDefect
  induction Fintype.truncFinBijection S using Trunc.induction_on with
  | _ source =>
    rw [Trunc.lift_mk]
    induction Fintype.truncEquivFin B using Trunc.induction_on with
    | _ visible => exact M.indexedRowDefect_eq_rowDefect source visible

theorem cachedRowDefect_eq_returnGap (h : M.DetailedBalance) : M.cachedRowDefect = M.returnGap :=
  M.cachedRowDefect_eq.trans (M.returnGap_eq_rowDefect h).symm

end Model

/-- Verdicts for the exact reversible zero-return certificate. -/
inductive ReturnVerdict
  | invalidEvidence
  | certifiedLumpable
  | unresolved
  deriving DecidableEq, Repr

section Validation

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]

/-- After the reversible admission check, the cached row defect equals the observed
return gap and supplies the same exact zero test. -/
def checkReturn (P : S → S → ℚ) (pi : S → ℚ) (block : S → B) : ReturnVerdict :=
  match Model.ofData? P pi block with
  | none => .invalidEvidence
  | some M =>
    if M.DetailedBalance then
      if M.cachedRowDefect = 0 then .certifiedLumpable else .unresolved
    else .invalidEvidence

theorem checkReturn_model_iff (M : Model S B) :
    checkReturn M.P M.pi M.block = .certifiedLumpable ↔ M.DetailedBalance ∧ M.Lumpable := by
  by_cases h : M.DetailedBalance
  · simp [checkReturn, h, M.cachedRowDefect_eq_returnGap h, M.returnGap_eq_zero_iff_lumpable h]
  · simp [checkReturn, h]

/-- Certification on raw inputs binds the reversible lumpable model to those exact data. -/
theorem checkReturn_certified_iff (P : S → S → ℚ) (pi : S → ℚ) (block : S → B) :
    checkReturn P pi block = .certifiedLumpable ↔
      ∃ M : Model S B, M.P = P ∧ M.pi = pi ∧ M.block = block ∧ M.DetailedBalance ∧ M.Lumpable := by
  constructor
  · intro h
    cases he : Model.ofData? P pi block with
    | none => simp [checkReturn, he] at h
    | some M =>
      obtain ⟨hP, hpi, hblock⟩ := Model.ofData?_inputs he
      have hm : checkReturn M.P M.pi M.block = .certifiedLumpable := by rwa [hP, hpi, hblock]
      exact ⟨M, hP, hpi, hblock, (checkReturn_model_iff M).mp hm⟩
  · rintro ⟨M, rfl, rfl, rfl, h, hl⟩
    exact (checkReturn_model_iff M).mpr ⟨h, hl⟩

end Validation

end Max.FiniteReturnLumping
