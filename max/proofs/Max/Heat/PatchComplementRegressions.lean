import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Max.Heat.PatchComplement
import Max.Heat.PatchMixedCongruenceRegressions

/-! Four oriented unit intervals with zero exterior scalar trace. The middle
two intervals form a patch with two artificial scalar endpoints. -/

namespace Max.PatchComplementRegressions

open Matrix MeasureTheory Max.MixedPairing Max.MaskedPairing Max.PatchComplement

set_option autoImplicit false

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

private abbrev Patch := Fin 2
private abbrev Edges := Fin 4
private abbrev Nodes := Fin 3
private abbrev Test := Fin 1

private def gradient : Matrix Edges Nodes ℝ :=
  !![1, 0, 0; -1, 1, 0; 0, -1, 1; 0, 0, -1]

private def patchGradient : Matrix Patch Nodes ℝ := !![-1, 1, 0; 0, -1, 1]

private def restriction : Matrix Patch Edges ℝ := !![0, 1, 0, 0; 0, 0, 1, 0]

private def rows : Matrix Test Patch ℝ := !![1, -1]

private def supportedRows : Matrix Test Edges ℝ := fun _ edge => gradient edge 1

private def cut : Matrix Patch Patch ℝ := !![1, 0; 0, 0]

private noncomputable def multiplier : Matrix Test Patch ℝ := !![1 / 4, 1 / 4]

private noncomputable def complement : Matrix Edges Edges ℝ := fun _ _ => 1 / 4

private def remote : Edges → ℝ := ![2, 0, 0, 2]

private def potential : Nodes → ℝ := ![1, 0, -1]

private def cover : Set ℝ := Set.Ioc 1 2

private def patch : Set ℝ := Set.Ioc 1 3

private noncomputable def field (v : Edges → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then v 0 else if x ≤ 2 then v 1
  else if x ≤ 3 then v 2 else if x ≤ 4 then v 3 else 0

private noncomputable def patchField (q : Patch → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 2 then q 0 else q 1

private theorem restricted_coordinates (v : Edges → ℝ) :
    restriction *ᵥ v = ![v 1, v 2] := by
  funext i
  fin_cases i <;> norm_num [restriction, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem row_binding : rows * restriction = supportedRows := by
  ext i j
  fin_cases i
  fin_cases j <;>
    norm_num [rows, restriction, supportedRows, gradient, Matrix.mul_apply, Fin.sum_univ_two]

private theorem rows_annihilated : supportedRows * complement = 0 := by
  ext i j
  fin_cases i
  fin_cases j <;>
    norm_num [supportedRows, gradient, complement, Matrix.mul_apply, Fin.sum_univ_four]

private theorem patch_energy_control :
    EnergyLe (restrictionᵀ * (1 : Matrix Patch Patch ℝ) * restriction)
      (1 : Matrix Edges Edges ℝ) := by
  have pulled : restrictionᵀ * (1 : Matrix Patch Patch ℝ) * restriction =
      !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [restriction, Matrix.mul_apply, Fin.sum_univ_two]
  intro v
  rw [pulled]
  simp only [energy, mixed]
  rw [Matrix.one_mulVec]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  linarith [mul_self_nonneg (v 0), mul_self_nonneg (v 3)]

private theorem slack_zero :
    (1 / 2 : ℝ) • (1 : Matrix Patch Patch ℝ) - cut +
      rowsᵀ * multiplier + multiplierᵀ * rows = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rows, multiplier, cut, Matrix.mul_apply, Matrix.one_apply]

private theorem zero_factor :
    (0 : Matrix Patch Patch ℝ) = (0 : Matrix Test Patch ℝ)ᵀ *
      diagonal (0 : Test → ℝ) * (0 : Matrix Test Patch ℝ) := by simp

/-- The one-half patch bound is certified by a singular slack. -/
theorem unit_edge_patch_certificate (q : Patch → ℝ) (h : rows *ᵥ q = 0) :
    energy cut q ≤ (1 / 2) * energy (1 : Matrix Patch Patch ℝ) q := by
  refine energy_le_on_kernel_of_factor 1 cut rows multiplier (1 / 2) 0
    (0 : Matrix Test Patch ℝ) 0 (fun _ => le_rfl) zero_factor ?_ h
  rw [slack_zero]
  exact fun _ => le_rfl

/-- The free-interface mode attains the one-half patch fraction. -/
theorem unit_edge_patch_certificate_sharp (fraction : ℝ)
    (bound : ∀ q, rows *ᵥ q = 0 →
      energy cut q ≤ fraction * energy (1 : Matrix Patch Patch ℝ) q) :
    1 / 2 ≤ fraction := by
  have kernel : rows *ᵥ ![1, 1] = 0 := by
    funext i
    fin_cases i
    norm_num [rows, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have upper := bound ![1, 1] kernel
  norm_num [mixed, cut, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at upper
  linarith

private theorem patch_field_agrees (v : Edges → ℝ) :
    patchField (restriction *ᵥ v) =ᵐ[volume.restrict patch] field v := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet patch)] with x hx
  have left : 1 < x := hx.1
  have right : x ≤ 3 := hx.2
  have positive : 0 < x := lt_trans zero_lt_one left
  rw [restricted_coordinates]
  by_cases middle : x ≤ 2 <;>
    simp [patchField, field, not_le.mpr positive, not_le.mpr left, middle, right]

private theorem cover_subset : cover ⊆ patch := by
  intro x hx
  exact ⟨hx.1, hx.2.trans (by norm_num)⟩

private theorem cut_energy (q : Patch → ℝ) :
    volumeEnergy (volume.restrict cover) (patchField q) = energy cut q := by
  have constant : ∀ᵐ x ∂volume.restrict cover, ‖patchField q x‖ ^ 2 = (q 0) ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet cover)] with x hx
    have right : x ≤ 2 := hx.2
    simp [patchField, right, Real.norm_eq_abs, sq_abs]
  rw [volumeEnergy, integral_congr_ae constant]
  norm_num [integral_const, cover, Measure.real, Real.volume_Ioc, cut,
    mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two]

/-- The signed congruence bounds the actual volume on the left patch interval. -/
theorem unit_edge_patch_physical_bound (v : Edges → ℝ) :
    volumeEnergy (volume.restrict cover) (field (complement *ᵥ v)) ≤
      (1 / 2) * energy (1 : Matrix Edges Edges ℝ) (complement *ᵥ v) := by
  exact restrictedEnergy_le_of_kernel field patchField restriction complement
    1 1 cut rows supportedRows (by norm_num) cover_subset patch_field_agrees
    (fun q => le_of_eq (cut_energy q)) row_binding rows_annihilated patch_energy_control
    Max.PatchMixedCongruenceRegressions.trace_real_kernel_bound v

private theorem field_on_cover (v : Edges → ℝ) :
    field v =ᵐ[volume.restrict cover] (fun _ => v 1) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet cover)] with x hx
  have left : 1 < x := hx.1
  have right : x ≤ 2 := hx.2
  simp [field, not_le.mpr (zero_lt_one.trans left), not_le.mpr left, right]

/-- Omitting the left patch interval gives signed excess against a unit current. -/
theorem unit_edge_patch_omission_work_bound (v : Edges → ℝ) :
    (∫ x in cover, -field (complement *ᵥ v) x) ^ 2 ≤
      (1 / 2) * energy (1 : Matrix Edges Edges ℝ) (complement *ᵥ v) := by
  have constant := field_on_cover (complement *ᵥ v)
  have work_energy : (∫ x in cover, -field (complement *ᵥ v) x) ^ 2 =
      volumeEnergy (volume.restrict cover) (field (complement *ᵥ v)) := by
    have signed : (fun x => -field (complement *ᵥ v) x) =ᵐ[volume.restrict cover]
        (fun _ => -(complement *ᵥ v) 1) := constant.fun_comp Neg.neg
    have squared : (fun x => ‖field (complement *ᵥ v) x‖ ^ 2) =ᵐ[volume.restrict cover]
        (fun _ => ‖(complement *ᵥ v) 1‖ ^ 2) := constant.fun_comp (fun y => ‖y‖ ^ 2)
    rw [volumeEnergy, integral_congr_ae signed, integral_congr_ae squared]
    norm_num [integral_const, Measure.real, cover, Real.volume_Ioc, Real.norm_eq_abs, sq_abs]
  rw [work_energy]
  exact unit_edge_patch_physical_bound v

/-- The remote load gives a negative signed work error on the omitted interval. -/
theorem remote_patch_omission_work :
    (∫ x in cover, -field (complement *ᵥ remote) x) = -1 := by
  have signed : (fun x => -field (complement *ᵥ remote) x) =ᵐ[volume.restrict cover]
      (fun _ => -(complement *ᵥ remote) 1) :=
    (field_on_cover (complement *ᵥ remote)).fun_comp Neg.neg
  rw [integral_congr_ae signed]
  norm_num [integral_const, Measure.real, cover, Real.volume_Ioc, complement, remote,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem pins_force_zero (v : Nodes → ℝ) (left : v 0 = 0) (right : v 2 = 0)
    (equation : rows *ᵥ (patchGradient *ᵥ v) = 0) : patchGradient *ᵥ v = 0 := by
  have equation := congrFun equation 0
  norm_num [rows, patchGradient, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_three, left, right] at equation
  have center : v 1 = 0 := by linarith
  funext i
  fin_cases i <;> norm_num [patchGradient, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    left, center, right]

/-- A remote input with zero patch restriction induces a nonzero harmonic
gradient and nonzero mask energy. Pinning the artificial endpoints loses it. -/
theorem remote_projection_retains_free_traces :
    field remote =ᵐ[volume.restrict patch] 0 ∧ gradientᵀ *ᵥ remote = ![2, 0, -2] ∧
    (1 - complement) *ᵥ remote = gradient *ᵥ potential ∧
    gradientᵀ *ᵥ (complement *ᵥ remote) = 0 ∧
    restriction *ᵥ (complement *ᵥ remote) = ![1, 1] ∧
    patchGradient *ᵥ potential = ![-1, -1] ∧
    rows *ᵥ (patchGradient *ᵥ potential) = 0 ∧
    energy (1 : Matrix Patch Patch ℝ) ![1, 1] = 2 ∧
    volumeEnergy (volume.restrict cover) (field (complement *ᵥ remote)) = 1 ∧
    ∀ v : Nodes → ℝ, v 0 = 0 → v 2 = 0 →
      rows *ᵥ (patchGradient *ᵥ v) = 0 → patchGradient *ᵥ v = 0 := by
  have complementary : complement *ᵥ remote = ![1, 1, 1, 1] := by
    funext i
    fin_cases i <;> norm_num [complement, remote, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have slopes : patchGradient *ᵥ potential = ![-1, -1] := by
    funext i
    fin_cases i <;> norm_num [patchGradient, potential, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have restricted : restriction *ᵥ (complement *ᵥ remote) = ![1, 1] := by
    rw [complementary, restricted_coordinates]
    rfl
  have remoteZero : restriction *ᵥ remote = 0 := by
    rw [restricted_coordinates]
    funext i
    fin_cases i <;> norm_num [remote]
  refine ⟨?_, ?_, ?_, ?_, restricted, slopes, ?_, ?_, ?_, pins_force_zero⟩
  · have agreement := (patch_field_agrees remote).symm
    rw [remoteZero] at agreement
    have zeroField : patchField 0 = 0 := by
      funext x
      simp [patchField]
    rwa [zeroField] at agreement
  · funext i
    fin_cases i <;> norm_num [gradient, remote, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [sub_mulVec, one_mulVec, complementary]
    funext i
    fin_cases i <;> norm_num [remote, gradient, potential, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.sub_apply]
  · rw [complementary]
    funext i
    fin_cases i <;> norm_num [gradient, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [slopes]
    funext i
    fin_cases i
    norm_num [rows, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [mixed, dotProduct, Fin.sum_univ_two]
  · have agrees := (patch_field_agrees (complement *ᵥ remote)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume cover_subset))
    calc
      _ = volumeEnergy (volume.restrict cover) (patchField ![1, 1]) := by
        rw [← restricted]
        exact integral_congr_ae (agrees.symm.fun_comp (fun x => ‖x‖ ^ 2))
      _ = 1 := by rw [cut_energy]; norm_num [mixed, cut, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Max.PatchComplementRegressions

/-- info: 'Max.PatchComplementRegressions.unit_edge_patch_certificate_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplementRegressions.unit_edge_patch_certificate_sharp

/-- info: 'Max.PatchComplementRegressions.unit_edge_patch_physical_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplementRegressions.unit_edge_patch_physical_bound

/-- info: 'Max.PatchComplementRegressions.unit_edge_patch_omission_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplementRegressions.unit_edge_patch_omission_work_bound

/-- info: 'Max.PatchComplementRegressions.remote_patch_omission_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplementRegressions.remote_patch_omission_work

/-- info: 'Max.PatchComplementRegressions.remote_projection_retains_free_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplementRegressions.remote_projection_retains_free_traces
