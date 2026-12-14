import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Residual propagation for the two coupled actions. The equations apply to a single
retained direction or to a space of blocks with the operators acting on their columns.
In the raw coordinates `Du` is the coupling and `DuTranspose` is its transpose.
The norm estimate can use the physical mass norm after the mass identification. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur

section Exact

variable {R P E : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup E] [Module R E]

/-- The first scalar residual and the residual of the mass solve determine the
error in the first output, which supplies the load for the second scalar solve. -/
theorem first_action_error (G : P →ₗ[R] P) (T : E →ₗ[R] E) (DuTranspose : P →ₗ[R] E)
    {H0 Z0 Z0hat : P} {X Xhat : E} (hZ0 : G Z0 = H0) (hX : T X = DuTranspose Z0) :
    G (Z0 - Z0hat) = H0 - G Z0hat ∧
      T (X - Xhat) =
        DuTranspose (Z0 - Z0hat) + (DuTranspose Z0hat - T Xhat) := by
  constructor
  · rw [map_sub, hZ0]
  · rw [map_sub, map_sub, hX]
    abel

/-- The error on the registered second load includes the induced load error
from the first output. The second mass equation uses the same first output
in its shift. -/
theorem second_action_error (G : P →ₗ[R] P) (T : E →ₗ[R] E)
    (Du : E →ₗ[R] P) (DuTranspose : P →ₗ[R] E) (θ : R)
    {Z1 Z1hat : P} {X Xhat V Vhat : E}
    (hZ1 : G Z1 = Du X) (hV : T (V + θ • X) = DuTranspose Z1) :
    G (Z1 - Z1hat) = Du (X - Xhat) + (Du Xhat - G Z1hat) ∧
      T (V - Vhat + θ • (X - Xhat)) =
        DuTranspose (Z1 - Z1hat) + (DuTranspose Z1hat - T (Vhat + θ • Xhat)) := by
  constructor
  · rw [map_sub, map_sub, hZ1]
    abel
  · rw [smul_sub, show V - Vhat + (θ • X - θ • Xhat) =
        (V + θ • X) - (Vhat + θ • Xhat) by abel, map_sub, map_sub, hV]
    abel

/-- The first output error reconstructed from the two observed first-action
residuals through the common inverses. -/
theorem first_output_error_of_residuals (G : P ≃ₗ[R] P) (T : E ≃ₗ[R] E)
    (DuTranspose : P →ₗ[R] E) {H0 Z0 Z0hat : P} {X Xhat : E}
    (hZ0 : G Z0 = H0) (hX : T X = DuTranspose Z0) :
    X - Xhat = T.symm
      (DuTranspose (G.symm (H0 - G Z0hat)) + (DuTranspose Z0hat - T Xhat)) := by
  obtain ⟨hScalar, hMass⟩ := first_action_error G.toLinearMap T.toLinearMap DuTranspose hZ0 hX
  change G (Z0 - Z0hat) = H0 - G Z0hat at hScalar
  change T (X - Xhat) = DuTranspose (Z0 - Z0hat) + (DuTranspose Z0hat - T Xhat) at hMass
  rw [← hScalar, G.symm_apply_apply, ← hMass, T.symm_apply_apply]

/-- Defect of the submitted second output relative to the exact second action
on `Xhat`. The minus sign comes from the convention `Vhat = K Xhat + defect`. -/
theorem submitted_second_defect_of_residuals (G : P ≃ₗ[R] P) (T : E ≃ₗ[R] E)
    (Du : E →ₗ[R] P) (DuTranspose : P →ₗ[R] E) (θ : R)
    (Xhat Vhat : E) (Z1hat : P) :
    Vhat - (T.symm (DuTranspose (G.symm (Du Xhat))) - θ • Xhat) =
      -T.symm (DuTranspose (G.symm (Du Xhat - G Z1hat)) +
        (DuTranspose Z1hat - T (Vhat + θ • Xhat))) := by
  rw [map_sub, G.symm_apply_apply, map_sub]
  rw [show DuTranspose (G.symm (Du Xhat)) - DuTranspose Z1hat +
      (DuTranspose Z1hat - T (Vhat + θ • Xhat)) =
        DuTranspose (G.symm (Du Xhat)) - T (Vhat + θ • Xhat) by abel]
  rw [map_sub, T.symm_apply_apply]
  abel

/-- A bound on the defect on the submitted load leaves the propagated error
in the first output in the second action. -/
theorem second_action_error_eq (K : E →ₗ[R] E) {B Bhat Vhat defect : E}
    (hVhat : Vhat = K Bhat + defect) :
    K B - Vhat = K (B - Bhat) - defect := by
  rw [hVhat, map_sub]
  abel

/-- The signed Schur residual splits into the observed residual, the error in
the first output acted on by `I - c K`, and the submitted second-action defect. -/
theorem schur_residual_eq (K : E →ₗ[R] E) (c : R) {B Bhat Vhat defect : E}
    (hVhat : Vhat = K Bhat + defect) :
    B - c • K B =
      (Bhat - c • Vhat) + (LinearMap.id - c • K : E →ₗ[R] E) (B - Bhat) + c • defect := by
  rw [hVhat]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub, smul_add]
  abel

end Exact

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compositional bound for the signed Schur residual. A bound on the
second-action defect on `Bhat` is spent alongside the error in `Bhat`. -/
theorem norm_schur_residual_le (K : E →L[ℝ] E) (c : ℝ) {B Bhat Vhat defect : E}
    (hVhat : Vhat = K Bhat + defect) :
    ‖B - c • K B‖ ≤ ‖Bhat - c • Vhat‖ +
      ‖ContinuousLinearMap.id ℝ E - c • K‖ * ‖B - Bhat‖ + |c| * ‖defect‖ := by
  let A := ContinuousLinearMap.id ℝ E - c • K
  have h : B - c • K B = (Bhat - c • Vhat) + A (B - Bhat) + c • defect :=
    schur_residual_eq K.toLinearMap c hVhat
  rw [h]
  calc
    ‖(Bhat - c • Vhat) + A (B - Bhat) + c • defect‖ ≤
        (‖Bhat - c • Vhat‖ + ‖A (B - Bhat)‖) + ‖c • defect‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖Bhat - c • Vhat‖ + ‖A‖ * ‖B - Bhat‖ + |c| * ‖defect‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (add_le_add le_rfl (A.le_opNorm _)) le_rfl

end Norm

namespace CoupledResidualControl

/-- Two scalar potential coordinates with `G = I`, and one eliminated and one
retained coordinate with mass `I`. The columns of the projection coupling are
`(3/5, 0)` and `(1/2, 3/5)`. -/
private def Du (x : ℚ) : ℚ × ℚ := (3/5 * x, 0)
private def DuTranspose (z : ℚ × ℚ) : ℚ := 3/5 * z.1
private def H0 : ℚ × ℚ := (1/2, 3/5)
private def Z0hat : ℚ × ℚ := (1/100, 121/120)
private def X : ℚ := DuTranspose H0
private def Xhat : ℚ := DuTranspose Z0hat
private def Z1hat : ℚ × ℚ := Du Xhat
private def θ : ℚ := 27/100
private def c : ℚ := 7/4
private def K : ℚ := (3/5)^2 - θ
private def Vhat : ℚ := DuTranspose Z1hat - θ * Xhat

private def retained (z : ℚ × ℚ) : ℚ := H0.1 * z.1 + H0.2 * z.2 - θ
private def lower (d x v : ℚ) : ℚ := d - 2 * c * x^2 + c^2 * x * v - 200 * (x - c * v)^2

/-- The eliminated block meets the stated floor and the full two-column
projection Gram is a positive contraction as a quadratic form. -/
theorem admissible_projection_bounds :
    (11/40 : ℚ) ≤ (3/5)^2 ∧ (1/200 : ℚ) ≤ K ∧ K ≤ 73/100 ∧
      ∀ a b : ℚ, 0 ≤ ((3/5) * a + H0.1 * b)^2 + (H0.2 * b)^2 ∧
        ((3/5) * a + H0.1 * b)^2 + (H0.2 * b)^2 ≤ a^2 + b^2 := by
  refine ⟨by norm_num, by norm_num [K, θ], by norm_num [K, θ], ?_⟩
  intro a b
  constructor
  · positivity
  · dsimp [H0]
    nlinarith [sq_nonneg (a / 2 - 3/5 * b), sq_nonneg a, sq_nonneg b]

/-- Both mass equations and the second scalar solve on the submitted load are
exact. The first scalar residual persists in the scalar residual on the
registered load and in the shifted second-action error. The submitted
retained entry is exact. -/
theorem zero_submitted_residual_control :
    H0 - Z0hat = (49/100, -(49/120)) ∧ DuTranspose Z0hat - Xhat = 0 ∧
      Du Xhat - Z1hat = 0 ∧ DuTranspose Z1hat - (Vhat + θ * Xhat) = 0 ∧
      Du X - Z1hat = (441/2500, 0) ∧ K * Xhat = Vhat ∧ K * X - Vhat = 1323/50000 ∧
      retained Z0hat = retained H0 := by
  norm_num [Du, DuTranspose, H0, Z0hat, X, Xhat, Z1hat, θ, K, Vhat, retained,
    Prod.sub_def, Prod.zero_eq_mk]

/-- Skipping first-load provenance accepts the fixed trial even though the
exact fixed-trial lower value and the exact Schur value fail the shifted sign. -/
theorem skipped_first_load_false_acceptance :
    0 ≤ lower (retained Z0hat) Xhat Vhat + 1/100 ∧
      lower (retained H0) X (K * X) + 1/100 < 0 ∧
      retained H0 - X^2 / K + 1/100 < 0 := by
  norm_num [lower, retained, Du, DuTranspose, H0, Z0hat, X, Xhat, Z1hat, θ, c, K, Vhat]

end CoupledResidualControl

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.second_action_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_action_error

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.norm_schur_residual_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_schur_residual_le

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.CoupledResidualControl.skipped_first_load_false_acceptance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CoupledResidualControl.skipped_first_load_false_acceptance


end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
