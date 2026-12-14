import Max.Frontiers.MixedPairingNative
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! Native Gram certificates for the unit-cube mixed-pairing fixture. -/

namespace Max.MixedPairingFixtureGram

open Aeneas Aeneas.Std Result MaxMixedGramSource Matrix
open Max.MixedPairing Max.MixedPairingNative
open scoped BigOperators

set_option autoImplicit false

/-- The fixture's stored-minus-reference entry, in face and edge count coordinates. -/
noncomputable def residual : Matrix (Fin 6) (Fin 12) ℝ :=
  fun i e => if i = 1 ∧ e = 2 then -(1 / 8) else 0

private noncomputable def singletonCharge {n : Nat} (selected : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = selected ∧ j = selected then 1 / 8 else 0

noncomputable def pieces : Fin 1 → Piece (Fin 6) (Fin 12) ℝ :=
  fun _ => ⟨residual, 0, singletonCharge 1, singletonCharge 2⟩

noncomputable def actual : Fin 1 → Matrix (Fin 6) (Fin 12) ℝ :=
  fun _ => residual

theorem enclosed (p : Fin 1) : Enclosed (pieces p) (actual p) := by
  intro i e
  simp [pieces, actual]

theorem actual_sum : (∑ p, actual p) = residual := by
  simp [actual]

private def sliceOfFn {α : Type} (count : Usize) (f : Fin count.val → α) : Slice α :=
  ⟨List.ofFn f, by rw [List.length_ofFn]; scalar_tac⟩

private def unitWeights (rows : Usize) : Slice U16 :=
  sliceOfFn rows fun _ => 1#u16

private def factorSlice (rows : Usize) {C : Usize} (samples : Fin rows.val → Fin C.val → I16) :
    Slice (Std.Array I16 C) :=
  sliceOfFn rows fun row => Std.Array.make C (List.ofFn (samples row))

private theorem entrySum_tabulated {rows C : Usize} (samples : Fin rows.val → Fin C.val → I16)
    (i j : Fin C.val) :
    entrySum (unitWeights rows) (factorSlice rows samples) i.val j.val =
      ∑ row, (samples row i).val * (samples row j).val := by
  change (∑ row ∈ Finset.range (unitWeights rows).length,
      (((unitWeights rows).val[row]?.getD 0#u16).val : Int) *
      (((factorSlice rows samples).val[row]?.bind fun line => line.val[i.val]?).getD 0#i16).val *
      (((factorSlice rows samples).val[row]?.bind fun line => line.val[j.val]?).getD 0#i16).val) =
    _
  have length : (unitWeights rows).length = rows.val := List.length_ofFn
  rw [length, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro row _
  simp [unitWeights, factorSlice, sliceOfFn, Std.Array.make, row.isLt, i.isLt, j.isLt]

private theorem tabulated_entries_equal {rows C : Usize}
    (samples : Fin rows.val → Fin C.val → I16) (entries : Matrix (Fin C.val) (Fin C.val) I64)
    (rowCap : rows.val ≤ 64) (columnCap : C.val ≤ 32)
    (exactEntry : ∀ i j, (∑ row, (samples row i).val * (samples row j).val) = (entries i j).val) :
    ∀ i j : Fin C.val, check_entry (unitWeights rows) (factorSlice rows samples) (columnWord i)
      (columnWord j) (entries i j) = ok .Equal := by
  intro i j
  apply (check_entry_equal_iff _ _ _ _ _).mpr
  refine ⟨⟨?_, by simpa only [columnWord_val] using i.isLt,
    by simpa only [columnWord_val] using j.isLt⟩, ⟨?_, columnCap⟩, ?_⟩
  · simp [Slice.length, unitWeights, factorSlice, sliceOfFn]
  · simpa [Slice.length, unitWeights, sliceOfFn] using rowCap
  · simpa only [columnWord_val, entrySum_tabulated] using exactEntry i j

/-- The face and edge columns occupy positions 1 and 8 in the shared row. -/
private def centerSample (_ : Fin 1) (column : Fin 18) : I16 :=
  if column = 1 then 1#i16 else if column = 8 then (-1)#i16 else 0#i16

def centerWeights : Slice U16 :=
  unitWeights 1#usize

def centerFactors : Slice (Std.Array I16 18#usize) :=
  factorSlice 1#usize centerSample

private def centerEntries (i j : Fin 18) : I64 :=
  if (i = 1 ∧ j = 1) ∨ (i = 8 ∧ j = 8) then 1#i64
  else if (i = 1 ∧ j = 8) ∨ (j = 1 ∧ i = 8) then (-1)#i64
  else 0#i64

private theorem center_entry_sum (left right : Fin 18) :
    (∑ row : Fin 1, (centerSample row left).val * (centerSample row right).val) =
      (centerEntries left right).val := by
  rw [Fin.sum_univ_one]
  have different : (8 : Fin 18) ≠ 1 := by decide
  by_cases leftFace : left = 1
  · subst left
    by_cases rightFace : right = 1 <;> by_cases rightEdge : right = 8 <;>
      norm_num [centerSample, centerEntries, rightFace, rightEdge, different, Ne.symm different]
  · by_cases leftEdge : left = 8
    · subst left
      by_cases rightFace : right = 1 <;> by_cases rightEdge : right = 8 <;>
        norm_num [centerSample, centerEntries, rightFace, rightEdge, different, Ne.symm different]
    · simp [centerSample, centerEntries, leftFace, leftEdge]

private theorem center_entries_equal (i j : Fin 18) :
    check_entry centerWeights centerFactors (columnWord (C := 18#usize) i)
      (columnWord (C := 18#usize) j) (centerEntries i j) = ok .Equal :=
  tabulated_entries_equal (rows := 1#usize) (C := 18#usize) centerSample centerEntries
    (by decide) (by decide) center_entry_sum i j

/-- Flipping the supported mixed entry to positive fails with the same shared factor. -/
theorem sign_rejected :
    check_entry centerWeights centerFactors 1#usize 8#usize 1#i64 = ok .Unequal := by
  change check_entry centerWeights centerFactors (columnWord (C := 18#usize) (1 : Fin 18))
    (columnWord (C := 18#usize) (8 : Fin 18)) 1#i64 = _
  obtain ⟨shape, caps, exactEntry⟩ := (check_entry_equal_iff _ _ _ _ _).mp
    (center_entries_equal 1 8)
  rw [check_entry_execution]
  have changed : (centerEntries 1 8).val ≠ (1#i64 : I64).val := by decide
  have mismatch := fun equal => changed (exactEntry.symm.trans equal)
  simp only [entryVerdict, if_pos shape, if_pos caps, if_neg mismatch]

private def centerLabels : (Fin 6 ⊕ Fin 12) ≃ Fin 18 :=
  finSumFinEquiv

@[simp] private theorem face_column (i : Fin 6 ⊕ Fin 12) :
    centerLabels i = 1 ↔ i = .inl 1 := by
  change centerLabels i = centerLabels (.inl 1) ↔ _
  exact centerLabels.apply_eq_iff_eq

@[simp] private theorem edge_column (i : Fin 6 ⊕ Fin 12) :
    centerLabels i = 8 ↔ i = .inr 2 := by
  change centerLabels i = centerLabels (.inr 2) ↔ _
  exact centerLabels.apply_eq_iff_eq

private theorem checked_center (p : Fin 1) : QuadraticNonnegative (centerBlock (pieces p)) := by
  have checked : QuadraticNonnegative
      (fun i j : Fin 18 => (1 / 8 : ℝ) * ((centerEntries i j).val : ℝ)) :=
    checked_gram_nonnegative centerWeights centerFactors centerEntries
      (1 / 8 : ℝ) (by norm_num) center_entries_equal
  convert reindex_nonnegative _ centerLabels checked using 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [centerBlock, pieces, singletonCharge, residual, centerEntries] <;>
    split_ifs <;> norm_num

/-- A diagonal factor with the charged coordinate removed. -/
private def slackSample {C : Usize} (removed : Fin C.val) (row col : Fin C.val) : I16 :=
  if row = col ∧ col ≠ removed then 1#i16 else 0#i16

private def slackEntries {C : Usize} (removed : Fin C.val) (i j : Fin C.val) : I64 :=
  if i = j ∧ i ≠ removed then 1#i64 else 0#i64

private theorem slack_entries_equal {C : Usize} (removed : Fin C.val) (cap : C.val ≤ 32) :
    ∀ i j : Fin C.val, check_entry (unitWeights C) (factorSlice C (slackSample removed))
      (columnWord i) (columnWord j) (slackEntries removed i j) = ok .Equal := by
  apply tabulated_entries_equal (slackSample removed) (slackEntries removed)
    (cap.trans (by decide)) cap
  intro i j
  by_cases same : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · by_cases deleted : i = removed <;> norm_num [slackSample, slackEntries, deleted]
    · intro row _ different
      simp [slackSample, different]
    · simp
  · calc
      (∑ row, (slackSample removed row i).val * (slackSample removed row j).val) =
          (0 : Int) := by
        apply Finset.sum_eq_zero
        intro row _
        by_cases left : row = i
        · subst row
          simp [slackSample, same]
        · simp [slackSample, left]
      _ = _ := by simp [slackEntries, same]

private theorem checked_slack {C : Usize} (removed : Fin C.val) (cap : C.val ≤ 32) :
    QuadraticNonnegative ((1 / 8 : ℝ) • (1 : Matrix (Fin C.val) (Fin C.val) ℝ) -
      singletonCharge removed) := by
  have checked := checked_gram_nonnegative (unitWeights C) (factorSlice C (slackSample removed))
    (slackEntries removed) (1 / 8 : ℝ) (by norm_num) (slack_entries_equal removed cap)
  convert checked using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    singletonCharge, slackEntries]
  by_cases same : i = j
  · subst j
    by_cases deleted : i = removed <;> norm_num [deleted]
  · have missing : ¬(i = removed ∧ j = removed) := fun h => same (h.1.trans h.2.symm)
    norm_num [same, missing]

/-- The center and both global budget slacks pass the native checker entrywise. -/
theorem certificate : Certificate pieces 1 1 (1 / 8 : ℝ) (1 / 8 : ℝ) where
  localCenter := checked_center
  currentBudget := by
    have checked : QuadraticNonnegative
        ((1 / 8 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - singletonCharge 1) :=
      checked_slack (C := 6#usize) (1 : Fin 6) (by decide)
    simpa [currentCharge, pieces] using checked
  fieldBudget := by
    have checked : QuadraticNonnegative
        ((1 / 8 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) - singletonCharge 2) :=
      checked_slack (C := 12#usize) (2 : Fin 12) (by decide)
    simpa [fieldCharge, pieces] using checked
  currentScale_nonnegative := by norm_num
  fieldScale_nonnegative := by norm_num

end Max.MixedPairingFixtureGram

/-- info: 'Max.MixedPairingFixtureGram.sign_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingFixtureGram.sign_rejected

/-- info: 'Max.MixedPairingFixtureGram.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingFixtureGram.certificate
