import Mathlib.Analysis.InnerProductSpace.ProdL2
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport

/-! Bubble elimination on a real Hilbert space of bubble and edge coefficients.
The same bordered solve applies to a scalar load and to a recomputed transport residual. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (B : X ≃ₗ[ℝ] X) (S : Y ≃ₗ[ℝ] Y) (C : Y →L[ℝ] X)

/-- The registered edge block recovered from its Schur complement. -/
def edgeBlock : Y →ₗ[ℝ] Y :=
  S.toLinearMap + C.adjoint.toLinearMap ∘ₗ B.symm.toLinearMap ∘ₗ C.toLinearMap

theorem edgeBlock_apply (ze : Y) :
    edgeBlock B S C ze = S ze + C.adjoint (B.symm (C ze)) := rfl

/-- An independently specified edge Gram agrees with the reconstructed block when its
Schur complement is the submitted `S`. -/
theorem edgeBlock_eq_of_schur (E : Y →ₗ[ℝ] Y)
    (hS : S.toLinearMap = E - C.adjoint.toLinearMap ∘ₗ B.symm.toLinearMap ∘ₗ C.toLinearMap) :
    edgeBlock B S C = E := by
  rw [edgeBlock, hS, sub_add_cancel]

/-- The load on the edge Schur complement after eliminating the bubble block. -/
def effectiveEdgeResidual (rb : X) (re : Y) : Y := re - C.adjoint (B.symm rb)

/-- The bubble load after inserting the solved edge response into the first row. -/
def effectiveBubbleResidual (rb : X) (ze : Y) : X := rb - C ze

/-- Solve the edge Schur equation, then solve the bubble equation on its induced load. -/
def backSubstitute (r : X × Y) : X × Y :=
  let ze := S.symm (effectiveEdgeResidual B C r.1 r.2)
  (B.symm (effectiveBubbleResidual C r.1 ze), ze)

/-- Back substitution satisfies both original block rows, including the registered edge block. -/
theorem backSubstitute_solves (r : X × Y) :
    let z := backSubstitute B S C r
    B z.1 + C z.2 = r.1 ∧ C.adjoint z.1 + edgeBlock B S C z.2 = r.2 := by
  let ze := S.symm (effectiveEdgeResidual B C r.1 r.2)
  have hS : S ze = r.2 - C.adjoint (B.symm r.1) := S.apply_symm_apply _
  change B (B.symm (r.1 - C ze)) + C ze = r.1 ∧
    C.adjoint (B.symm (r.1 - C ze)) + edgeBlock B S C ze = r.2
  constructor
  · rw [B.apply_symm_apply, sub_add_cancel]
  · rw [edgeBlock_apply, hS, map_sub, map_sub]
    abel

private theorem backSubstitute_rows (b : X) (e : Y) :
    backSubstitute B S C (B b + C e, C.adjoint b + edgeBlock B S C e) = (b, e) := by
  have he : effectiveEdgeResidual B C (B b + C e) (C.adjoint b + edgeBlock B S C e) =
      S e := by
    rw [effectiveEdgeResidual, edgeBlock_apply, map_add, B.symm_apply_apply, map_add]
    abel
  simp only [backSubstitute, he, S.symm_apply_apply, effectiveBubbleResidual,
    add_sub_cancel_right, B.symm_apply_apply]

/-- The full bordered operator as an equivalence. Its inverse is the explicit
two-block solve on every load. -/
def borderedGram : (X × Y) ≃ₗ[ℝ] (X × Y) :=
  { (B.toLinearMap.coprod C.toLinearMap).prod (C.adjoint.toLinearMap.coprod (edgeBlock B S C)) with
    invFun := backSubstitute B S C
    left_inv := fun z ↦ backSubstitute_rows B S C z.1 z.2
    right_inv := fun r ↦ Prod.ext (backSubstitute_solves B S C r).1
      (backSubstitute_solves B S C r).2 }

theorem borderedGram_apply (z : X × Y) :
    borderedGram B S C z = (B z.1 + C z.2, C.adjoint z.1 + edgeBlock B S C z.2) := rfl

theorem borderedGram_symm_apply (r : X × Y) :
    (borderedGram B S C).symm r = backSubstitute B S C r := rfl

/-- The scalar load pairing on the two coefficient blocks. -/
def blockPairing (r z : X × Y) : ℝ := ⟪r.1, z.1⟫_ℝ + ⟪r.2, z.2⟫_ℝ

/-- In the full inverse pairing the cross term from the bubble solve is exactly the
adjoint contribution in the effective edge residual. -/
theorem inverse_pairing_eq (symmetric : B.toLinearMap.IsSymmetric) (r t : X × Y) :
    blockPairing r ((borderedGram B S C).symm t) =
      ⟪r.1, B.symm t.1⟫_ℝ +
        ⟪effectiveEdgeResidual B C r.1 r.2, S.symm (effectiveEdgeResidual B C t.1 t.2)⟫_ℝ := by
  let ze := S.symm (effectiveEdgeResidual B C t.1 t.2)
  change ⟪r.1, B.symm (t.1 - C ze)⟫_ℝ + ⟪r.2, ze⟫_ℝ =
    ⟪r.1, B.symm t.1⟫_ℝ + ⟪r.2 - C.adjoint (B.symm r.1), ze⟫_ℝ
  have cross : ⟪r.1, B.symm (C ze)⟫_ℝ = ⟪B.symm r.1, C ze⟫_ℝ :=
    (symmetric.toLinearMap_symm r.1 (C ze)).symm
  rw [map_sub, inner_sub_right, cross, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  abel

/-- The inverse energy of the full residual splits into the raw bubble inverse energy
and the edge Schur inverse energy on the induced load. -/
theorem inverse_energy_eq (symmetric : B.toLinearMap.IsSymmetric) (r : X × Y) :
    blockPairing r ((borderedGram B S C).symm r) =
      ⟪r.1, B.symm r.1⟫_ℝ +
        ⟪effectiveEdgeResidual B C r.1 r.2, S.symm (effectiveEdgeResidual B C r.1 r.2)⟫_ℝ :=
  inverse_pairing_eq B S C symmetric r r

/-- On the Hilbert direct sum this is the ordinary inner product against the full inverse.
This form accepts an arbitrary residual in the scalar Hilbert space of a transport. -/
theorem hilbert_inverse_energy_eq (symmetric : B.toLinearMap.IsSymmetric) (r : WithLp 2 (X × Y)) :
    ⟪r, (LinearEquiv.withLpCongr 2 (borderedGram B S C)).symm r⟫_ℝ =
      ⟪r.fst, B.symm r.fst⟫_ℝ +
        ⟪effectiveEdgeResidual B C r.fst r.snd, S.symm (effectiveEdgeResidual B C r.fst r.snd)⟫_ℝ :=
  inverse_energy_eq B S C symmetric r.ofLp

/-- Positive bubble and Schur blocks give a nonnegative contribution from each solve. -/
theorem inverse_energy_terms_nonnegative (bubble : B.toLinearMap.IsPositive)
    (schur : S.toLinearMap.IsPositive) (r : X × Y) :
    0 ≤ ⟪r.1, B.symm r.1⟫_ℝ ∧
      0 ≤ ⟪effectiveEdgeResidual B C r.1 r.2, S.symm (effectiveEdgeResidual B C r.1 r.2)⟫_ℝ :=
  ⟨VariationalTransport.inverse_energy_nonnegative B bubble r.1,
    VariationalTransport.inverse_energy_nonnegative S schur (effectiveEdgeResidual B C r.1 r.2)⟩

/-- Bounds on both terms give an upper bound on the inverse energy of the full residual. -/
theorem inverse_energy_le (symmetric : B.toLinearMap.IsSymmetric) (r : X × Y)
    {β η : ℝ} (bubble : ⟪r.1, B.symm r.1⟫_ℝ ≤ β)
    (edge : ⟪effectiveEdgeResidual B C r.1 r.2, S.symm (effectiveEdgeResidual B C r.1 r.2)⟫_ℝ ≤ η) :
    blockPairing r ((borderedGram B S C).symm r) ≤ β + η := by
  rw [inverse_energy_eq B S C symmetric]
  exact add_le_add bubble edge

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.edgeBlock_eq_of_schur' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeBlock_eq_of_schur

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.backSubstitute_solves' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms backSubstitute_solves

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.borderedGram' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms borderedGram

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.inverse_pairing_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_pairing_eq

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.inverse_energy_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_energy_eq

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.hilbert_inverse_energy_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hilbert_inverse_energy_eq

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.inverse_energy_terms_nonnegative' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_energy_terms_nonnegative

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse.inverse_energy_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_energy_le

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.BorderedResponse
