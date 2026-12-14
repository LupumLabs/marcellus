import Max.Whitney.ReciprocalGradientBipyramidPhysical
import Max.Whitney.ReciprocalGradientCertificate

/-! Both physical bipyramid controls replay through the extracted verdict. -/

namespace Max.ReciprocalGradientBipyramid

open Aeneas Aeneas.Std Result
open MaxReciprocalGradientSource.reciprocal_gradient
open Max.ReciprocalGradientBipyramidData Max.ReciprocalGradientBipyramidPhysical
open Max.ReciprocalGradientCertificate Max.ReciprocalGradientNormal Max.ReciprocalGradientWeights

set_option autoImplicit false
set_option maxRecDepth 2048

private theorem fixture_block (rows : GradientDefectRows) (res : GradientDefectResidual)
    (valid : rows.rhs.length ≤ 64 ∧ rows.coefficients.length = rows.rhs.length * columns.val ∧
      rows.weights.length = rows.rhs.length ∧ res.numerators.length = rows.rhs.length ∧
      res.weighted_numerators.length = rows.rhs.length ∧ ∀ i : Fin rows.rhs.length,
        0 < (weightAt rows.weights i.val).numerator.val ∧
        0 < (weightAt rows.weights i.val).denominator.val) : BlockValid columns rows res := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := valid
  exact ⟨h1, h2, h3, h4, h5, fun i hi => h6 ⟨i, hi⟩⟩

private theorem positive_valid : InputsValid columns positiveForward positiveReverse positiveWitness :=
  ⟨by decide, by decide, by decide, by decide,
    fixture_block _ _ (by decide +kernel), fixture_block _ _ (by decide +kernel)⟩

private theorem reflected_valid : InputsValid columns reflectedForward reflectedReverse reflectedWitness :=
  ⟨by decide, by decide, by decide, by decide,
    fixture_block _ _ (by decide +kernel), fixture_block _ _ (by decide +kernel)⟩

private theorem positive_certificate : NormalCertificate columns positiveForward positiveReverse
    positiveWitness := by
  constructor <;> (try unfold Rows.primal) <;> (try unfold Rows.weighted) <;> decide +kernel

private theorem reflected_certificate : NormalCertificate columns reflectedForward reflectedReverse
    reflectedWitness := by
  constructor <;> (try unfold Rows.primal) <;> (try unfold Rows.weighted) <;> decide +kernel

private theorem replays {forward reverse : GradientDefectRows} {witness : kernel.Candidate}
    (valid : InputsValid columns forward reverse witness)
    (cert : NormalCertificate columns forward reverse witness) (num den : U128)
    (hNum : numeratorValue forward reverse witness = (num.val : ℤ))
    (hDen : denominatorValue witness = den.val) :
    kernel.verify columns forward reverse witness = ok (.Minimum num den) := by
  obtain ⟨n, d, ran, nVal, dVal⟩ := replay_minimum valid cert
  have ne : n = num := UScalar.eq_of_val_eq (by exact_mod_cast nVal.trans hNum)
  have de : d = den := UScalar.eq_of_val_eq (dVal.trans hDen)
  simpa only [ne, de] using ran

theorem positive_replays :
    kernel.verify columns positiveForward positiveReverse positiveWitness =
      ok (.Minimum 899300#u128 2663424#u128) :=
  replays positive_valid positive_certificate _ _ (by decide +kernel) (by decide)

theorem reflected_replays :
    kernel.verify columns reflectedForward reflectedReverse reflectedWitness =
      ok (.Minimum 0#u128 4096#u128) :=
  replays reflected_valid reflected_certificate _ _ (by decide +kernel) (by decide)

private def rowOrder (rows : GradientDefectRows) (count : rows.rhs.length = 5) :
    DefectRow ≃ Fin rows.rhs.length :=
  (Equiv.prodUnique Edge Hat).trans (finCongr count.symm)

private def columnOrder : WorkColumn ≃ Fin columns.val := finProdFinEquiv

private theorem row_order (rows : GradientDefectRows) (count : rows.rhs.length = 5)
    (i : DefectRow) : (rowOrder rows count i).val = rowIndex i := rfl

private theorem column_order (i : WorkColumn) :
    (columnOrder i).val = columnIndex i := by
  change i.2.val + 5 * i.1.val = 5 * i.1.val + i.2.val
  exact Nat.add_comm _ _

private def physicalX (witness : kernel.Candidate) (j : WorkColumn) : ℤ :=
  x columns witness (columnOrder j)

private def physicalR (rows : GradientDefectRows) (count : rows.rhs.length = 5)
    (res : GradientDefectResidual) (i : DefectRow) : ℤ :=
  r rows res (rowOrder rows count i)

private def physicalZ (rows : GradientDefectRows) (count : rows.rhs.length = 5)
    (res : GradientDefectResidual) (i : DefectRow) : ℤ :=
  z rows res (rowOrder rows count i)

private theorem reindex_primal (rows : GradientDefectRows) (count : rows.rhs.length = 5)
    (witness : kernel.Candidate) (res : GradientDefectResidual)
    (primal : (representedRows columns rows).primal (x columns witness)
      witness.edge_denominator.val (r rows res)) :
    (physicalRows rows).primal (physicalX witness) witness.edge_denominator.val
      (physicalR rows count res) := by
  intro i
  have h := primal (rowOrder rows count i)
  rw [← Equiv.sum_comp columnOrder (fun j =>
    (representedRows columns rows).coeff (rowOrder rows count i) j * x columns witness j)] at h
  simpa only [physicalR, Rows.coeff, physicalRows, representedRows, row_order, column_order,
    physicalX] using h

private theorem reindex_weight (rows : GradientDefectRows) (count : rows.rhs.length = 5)
    (witness : kernel.Candidate) (res : GradientDefectResidual)
    (weighted : (representedRows columns rows).weighted witness.weight_denominator.val
      (r rows res) (z rows res)) :
    (physicalRows rows).weighted witness.weight_denominator.val
      (physicalR rows count res) (physicalZ rows count res) := by
  intro i
  exact weighted (rowOrder rows count i)

private theorem reindex_transpose (rows : GradientDefectRows) (count : rows.rhs.length = 5)
    (res : GradientDefectResidual) (j : WorkColumn) :
    (physicalRows rows).transpose (physicalZ rows count res) j =
      (representedRows columns rows).transpose (z rows res) (columnOrder j) := by
  unfold Rows.transpose
  rw [← Equiv.sum_comp (rowOrder rows count) (fun i =>
    (representedRows columns rows).coeff i (columnOrder j) * z rows res i)]
  simp only [physicalRows, representedRows, physicalZ, row_order, column_order]

private theorem physical_minimum {forward reverse : GradientDefectRows} {witness : kernel.Candidate}
    (countF : forward.rhs.length = 5) (countR : reverse.rhs.length = 5)
    (valid : InputsValid columns forward reverse witness)
    (cert : NormalCertificate columns forward reverse witness)
    (geometry : GradientData Hat Hat Edge Edge) {clearF clearR : DefectRow → ℚ}
    (assemblyF : (physicalRows forward).Assembled clearF geometry.forwardKernel
      geometry.forwardLoad geometry.forwardWeight)
    (assemblyR : (physicalRows reverse).Assembled clearR geometry.reverseKernel
      geometry.reverseLoad geometry.reverseWeight) :
    IsLeast (Set.range geometry.physicalLoss) (minimumValue forward reverse witness : ℝ) := by
  have stationary (j : WorkColumn) :
      (physicalRows forward).transpose (physicalZ forward countF witness.forward) j +
        (physicalRows reverse).transpose (physicalZ reverse countR witness.reverse) j = 0 := by
    rw [reindex_transpose, reindex_transpose]
    exact cert.stationary (columnOrder j)
  obtain ⟨_, attained, lower⟩ := geometry.certificate_physical_sharp _ _ assemblyF assemblyR
    (physicalX witness)
    (physicalR forward countF witness.forward) (physicalZ forward countF witness.forward)
    (physicalR reverse countR witness.reverse) (physicalZ reverse countR witness.reverse)
    witness.edge_denominator.val witness.weight_denominator.val
    (by exact_mod_cast valid.edgeDenominator) (by exact_mod_cast valid.weightDenominator)
    (reindex_primal _ countF _ _ cert.forwardPrimal) (reindex_primal _ countR _ _ cert.reversePrimal)
    (reindex_weight _ countF _ _ cert.forwardWeight) (reindex_weight _ countR _ _ cert.reverseWeight)
    stationary
  have exact_value :
      value
        (physicalR forward countF witness.forward) (physicalZ forward countF witness.forward)
        (physicalR reverse countR witness.reverse) (physicalZ reverse countR witness.reverse)
        witness.edge_denominator.val witness.weight_denominator.val =
      minimumValue forward reverse witness := by
    simp only [minimumValue, value, physicalR, physicalZ]
    rw [Equiv.sum_comp (rowOrder forward countF) (fun i => r forward witness.forward i *
          z forward witness.forward i),
      Equiv.sum_comp (rowOrder reverse countR) (fun i => r reverse witness.reverse i *
          z reverse witness.reverse i)]
  rw [exact_value] at attained lower
  exact ⟨⟨_, attained⟩, by rintro _ ⟨F, rfl⟩; exact lower F⟩

theorem positive_physical_minimum :
    IsLeast (Set.range positiveGeometry.physicalLoss) (13225 / 39168 : ℝ) := by
  have physical := physical_minimum (by decide) (by decide) positive_valid
    (accepted_minimum positive_valid positive_replays).1 positiveGeometry
    positiveForward_assembled positiveReverse_assembled
  have cost : minimumValue positiveForward positiveReverse positiveWitness = 13225 / 39168 := by
    decide +kernel
  simpa only [cost, Rat.cast_div, Rat.cast_ofNat] using physical

theorem reflected_physical_minimum :
    IsLeast (Set.range reflectedGeometry.physicalLoss) (0 : ℝ) := by
  have physical := physical_minimum (by decide) (by decide) reflected_valid
    (accepted_minimum reflected_valid reflected_replays).1 reflectedGeometry
    reflectedForward_assembled reflectedReverse_assembled
  have cost : minimumValue reflectedForward reflectedReverse reflectedWitness = 0 := by decide +kernel
  simpa only [cost, Rat.cast_zero] using physical

end Max.ReciprocalGradientBipyramid
