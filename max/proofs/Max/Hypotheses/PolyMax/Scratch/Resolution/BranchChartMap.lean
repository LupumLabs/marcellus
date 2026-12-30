import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartPlane
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! # Straightening the transverse field at a controlled scale

The coordinates are axial displacement and the preconditioned transverse
field. Their difference from translation has Lipschitz constant at most
one half on the comparison ball, even if the central derivative vanishes
on the axis. The target contains the closed ball of quarter radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartMap

open Electrostatics Conditioned SplitScale BranchCone BranchChart BranchChartPlane Set Metric
open scoped RealInnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y z e : Space} {B : Space →L[ℝ] Space}

/-- Coordinates whose first component is the signed height. -/
def coord (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (B : Space →L[ℝ] Space)
    (z : Space) := height x e z • e + B (field p q z)

theorem zero (root : Equilibrium p q x) (e : Space) (B : Space →L[ℝ] Space) :
    coord p q x e B x = 0 := by simp [coord,height,root.2]

theorem centered (inv : Inverse p q x e L B) (y z : Space) :
    coord p q x e B z - coord p q x e B y - (z-y) =
      B (field p q z - field p q y - fderiv ℝ (field p q) x (z-y)) := by
  rw [map_sub,map_sub,inv.left,perp,coord,coord,height,height,inner_sub_right,
    inner_sub_right,inner_sub_right,sub_smul,sub_smul,sub_smul]
  abel

variable [NeZero n]

/-- Taylor remainder for any two nearby points, using the derivative at the centre. -/
theorem error (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (hy : dist x y ≤ reach p x M) (hz : dist x z ≤ reach p x M) :
    (2:ℝ)^M * ‖field p q z - field p q y - fderiv ℝ (field p q) x (z-y)‖ ≤
      slope p q x * ‖z-y‖ / 2 := by
  have rp := reach_pos off M
  have err := SplitScale.error live off (show dist x y ≤ 2 * reach p x M by linarith)
    (show dist x z ≤ 2 * reach p x M by linarith)
  have diff := BranchShift.change live off hy (z-y)
  have tri := norm_sub_le (field p q z - field p q y - fderiv ℝ (field p q) y (z-y))
    (fderiv ℝ (field p q) x (z-y) - fderiv ℝ (field p q) y (z-y))
  rw [sub_sub_sub_cancel_right] at tri
  rw [dist_comm,dist_eq_norm] at err
  linarith only [mul_le_mul_of_nonneg_left tri (by positivity : (0:ℝ) ≤ 2^M),diff,err,
    mul_nonneg (slope_pos live off).le (norm_nonneg (z-y))]

theorem near (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (inv : Inverse p q x e L B)
    (le : L ≤ M) (hy : dist x y ≤ reach p x M) (hz : dist x z ≤ reach p x M) :
    ‖coord p q x e B z - coord p q x e B y - (z-y)‖ ≤ ‖z-y‖ / 2 := by
  rw [centered inv]
  apply le_of_mul_le_mul_left _ (slope_pos live off)
  refine (inv.bound _).trans ?_
  rw [← mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le)
    (norm_nonneg _)).trans (error live off hy hz)

theorem lower (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (inv : Inverse p q x e L B)
    (le : L ≤ M) (hy : dist x y ≤ reach p x M) (hz : dist x z ≤ reach p x M) :
    dist y z ≤ 2 * ‖coord p q x e B z - coord p q x e B y‖ := by
  have b := near live off inv le hy hz
  rw [norm_sub_rev] at b
  rw [dist_comm,dist_eq_norm]
  linarith only [b,norm_le_norm_sub_add (z-y) (coord p q x e B z - coord p q x e B y)]

/-- An inverse defined on a full open target, containing a controlled closed ball. -/
theorem chart (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (inv : Inverse p q x e L B) (le : L ≤ M) :
    ∃ P : OpenPartialHomeomorph Space Space, (P : Space → Space) = coord p q x e B ∧
      P.source = ball x (reach p x M) ∧ closedBall 0 (reach p x M / 4) ⊆ P.target := by
  let A := ContinuousLinearEquiv.refl ℝ Space
  let r := reach p x M
  have rp : 0 < r := reach_pos root.1 M
  have norm : ‖(A.symm : Space →L[ℝ] Space)‖₊ = 1 := by
    change ‖ContinuousLinearMap.id ℝ Space‖₊ = 1
    simp
  have small : Subsingleton Space ∨ (1/2:ℝ≥0) < ‖(A.symm : Space →L[ℝ] Space)‖₊⁻¹ := by
    right
    rw [norm]
    norm_num
  have app : ApproximatesLinearOn (coord p q x e B) (A : Space →L[ℝ] Space)
      (ball x r) (1/2:ℝ≥0) := by
    intro z hz y hy
    have h := near live root.1 inv le (y := y) (z := z)
      (by rw [dist_comm]; exact (mem_ball.mp hy).le) (by rw [dist_comm]; exact (mem_ball.mp hz).le)
    change _ ≤ (↑(1/2:ℝ≥0) : ℝ) * ‖z-y‖
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,one_div,inv_mul_eq_div]
    exact h
  refine ⟨app.toOpenPartialHomeomorph _ _ small isOpen_ball,rfl,rfl,?_⟩
  have hit := app.closedBall_subset_target small isOpen_ball
    (show 0 ≤ r/2 by positivity) (closedBall_subset_ball (by linarith : r/2 < r))
  rw [zero root,norm] at hit
  norm_num at hit
  convert! hit using 2
  change r / 4 = _
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartMap
