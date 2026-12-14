import Max.Arithmetic.HeightDependentSlabCertificate

/-! The inverse-only substitution changes the retained integral and cancels
across the two owners when both contributions are summed. -/

namespace Max.HeightDependentSlabRegressions

open Aeneas Aeneas.Std Result MaxIndependentSlabSource
open Max.IndependentSlabCertificate (ownerIntersection decodeRow actualCount)
open Max.IndependentSlabGeometry (Point current currentChart fieldChart referenceCell
  intersection intersectionLeft fiberCell currentHeight fieldHeight currentChart_symm_apply
  fieldChart_symm_apply integral_intersection_partition)
open Max.HeightDependentSlabGeometry (field fieldUsingCurrentInverse pairing_density
  pairing_using_current_inverse_density left_action left_inverse_error right_inverse_error
  pairing_using_current_inverse_integrable)
open Max.HeightDependentSlabCertificate
open Max.IndependentSlabNative (selected)
open Max.MixedPairing Matrix MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def inverseProbe : Point := (-1 / 2, 1 / 2, 1 / 2)

/-- The probe lies in the retained owner and both inverse images are admitted.
The field uses the same derivative in the two density evaluations. -/
theorem inverse_evaluation_probe :
    inverseProbe ∈ ownerIntersection .left ∧
    fieldChart.symm inverseProbe = (-1 / 2, 1 / 2, 5 / 16) ∧
    currentChart.symm inverseProbe = (-1 / 2, 1 / 2, 1 / 4) ∧
    fieldChart.symm inverseProbe ∈ referenceCell ∧ currentChart.symm inverseProbe ∈ referenceCell ∧
    let correct := ⟪current ![1] inverseProbe, field ![0, 1] inverseProbe⟫_ℝ
    let substituted := ⟪current ![1] inverseProbe, fieldUsingCurrentInverse ![0, 1] inverseProbe⟫_ℝ
    correct = -15 / 128 ∧ substituted = -3 / 32 ∧ substituted - correct = 3 / 128 := by
  have field_inverse : fieldChart.symm inverseProbe = (-1 / 2, 1 / 2, 5 / 16) := by
    norm_num [fieldChart_symm_apply, inverseProbe, fieldHeight]
  have current_inverse : currentChart.symm inverseProbe = (-1 / 2, 1 / 2, 1 / 4) := by
    norm_num [currentChart_symm_apply, inverseProbe, currentHeight]
  have correct : ⟪current ![1] inverseProbe, field ![0, 1] inverseProbe⟫_ℝ = -15 / 128 := by
    rw [pairing_density]
    norm_num [inverseProbe, fieldHeight]
  have substituted : ⟪current ![1] inverseProbe, fieldUsingCurrentInverse ![0, 1] inverseProbe⟫_ℝ = -3 / 32 := by
    rw [pairing_using_current_inverse_density]
    norm_num [inverseProbe, currentHeight]
  refine ⟨?_, field_inverse, current_inverse, ?_, ?_, correct, substituted, ?_⟩
  · norm_num [ownerIntersection, intersectionLeft, fiberCell, inverseProbe, currentHeight, fieldHeight, mem_Ioc]
  · rw [field_inverse]
    norm_num [referenceCell, mem_prod, mem_Ioc]
  · rw [current_inverse]
    norm_num [referenceCell, mem_prod, mem_Ioc]
  · rw [correct, substituted]
    norm_num

/-- The emitted left action detects the inverse substitution on the same
physical owner and the same field derivative. -/
theorem inverse_only_rejected :
    ∃ (a b : I32), emit_height_dependent_row true false = ok (48#i32, a, b) ∧
      let decoded := decodeRow 48#i32 a b
      let correct := physicalPairing intersectionLeft ![1] ![0, 1]
      let substituted := ∫ p in intersectionLeft, ⟪current ![1] p, fieldUsingCurrentInverse ![0, 1] p⟫_ℝ
      mixed decoded ![1] ![0, 1] = correct ∧ correct = -11 / 48 ∧ substituted = -7 / 48 ∧
        substituted - mixed decoded ![1] ![0, 1] = 1 / 12 := by
  obtain ⟨a, b, execution, actions, _⟩ := retained_left_certificate
  have decoded := (actions ![1] ![0, 1]).1
  have correct : physicalPairing intersectionLeft ![1] ![0, 1] = -11 / 48 := by
    rw [physicalPairing, left_action]
    norm_num
  have error := left_inverse_error ![1] ![0, 1]
  change (∫ p in intersectionLeft, ⟪current ![1] p, fieldUsingCurrentInverse ![0, 1] p⟫_ℝ) -
    physicalPairing intersectionLeft ![1] ![0, 1] = _ at error
  rw [correct] at error
  norm_num at error
  have substituted : (∫ p in intersectionLeft, ⟪current ![1] p, fieldUsingCurrentInverse ![0, 1] p⟫_ℝ) = -7 / 48 := by
    linarith only [error]
  refine ⟨a, b, execution, decoded, correct, substituted, ?_⟩
  rw [decoded, correct, substituted]
  norm_num

/-- The inverse-only errors on the two owners cancel for every coefficient
pair, so the fully retained emitted row also agrees with the substituted integral. -/
theorem full_emission_agrees_with_wrong_inverse :
    ∃ (a b : I32), emit_height_dependent_row true true = ok (48#i32, a, b) ∧
      ∀ i e, mixed (decodeRow 48#i32 a b) i e =
        ∫ p in intersection, ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ := by
  obtain ⟨a, b, execution, _, actions⟩ := emit_height_dependent_row_physical true true
  refine ⟨a, b, execution, ?_⟩
  intro i e
  have substituted_partition := integral_intersection_partition (pairing_using_current_inverse_integrable i e)
  calc
    _ = ownedAction true true i e := (actions i e).1
    _ = physicalPairing intersection i e := by
      rw [physical_pairing_partition]
      simp [ownedAction, actualCount, selected]
    _ = _ := by
      rw [physical_pairing_partition, substituted_partition]
      simp only [physicalPairing, ownerIntersection]
      linarith only [left_inverse_error i e, right_inverse_error i e]

end

end Max.HeightDependentSlabRegressions

/-- info: 'Max.HeightDependentSlabRegressions.inverse_evaluation_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabRegressions.inverse_evaluation_probe

/-- info: 'Max.HeightDependentSlabRegressions.inverse_only_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabRegressions.inverse_only_rejected

/-- info: 'Max.HeightDependentSlabRegressions.full_emission_agrees_with_wrong_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabRegressions.full_emission_agrees_with_wrong_inverse
