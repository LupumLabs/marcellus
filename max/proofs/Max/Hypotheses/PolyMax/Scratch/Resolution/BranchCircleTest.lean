import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleChart
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetQuiet

/-! # Turning on the hidden charge

At zero the inverse path is a genuine arc with identically zero
reduced field. At any strictly positive perturbation in the chart
range there is just one physical root in a ball of unchanged radius.
The absolute size of the reduced signal can still approach zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTest

open Electrostatics BranchCircleChart BranchCircleData BranchChartLine BranchJetDisk
open BranchCircleFrame

set_option autoImplicit false
noncomputable section

variable {ε t : ℝ} {y : Space}

theorem balanced (C : Chart 0) (near : |t| ≤ width) :
    path C t = point 0 e u t ∧ residual C t = 0 := by
  rw [← width_eq] at near
  have zero : BranchCircleField.value p (q 0) 0 = 0 := by rw [value,mul_zero]
  exact ⟨BranchCircleRigidity.path_eq frame C zero near,
    (BranchCircleRigidity.zero_iff frame C near).mpr (.inl zero)⟩

theorem bent (C : Chart 0) (near : |t| ≤ width) (nz : t ≠ 0) :
    path C t ≠ t • e := by
  rw [(balanced C near).1,point,zero_add]
  intro eq
  have zero : bump t = 0 :=
    (smul_eq_zero.mp (add_right_cancel (eq.trans (zero_add _).symm))).resolve_right
    (norm_ne_zero_iff.mp (by rw [frame.horiz]; norm_num))
  have rel := (arc (show |t| ≤ 1/8 by norm_num [width] at near; linarith)).2
  rw [zero] at rel
  nlinarith [sq_pos_of_ne_zero nz]

theorem refusal {ρ A : ℝ} {f : ℂ → ℂ} {C : Chart 0} (h : Disk C f ρ A) (k J : ℕ) :
    ¬ Signal f ρ A k J :=
  BranchJetQuiet.refusal h fun _ near => (balanced C (near.trans_eq width_eq)).2

theorem small (C : Chart ε) (lo : 0 ≤ ε) (near : |t| ≤ width) :
    3*ε*|t| ≤ |residual C t| ∧ |residual C t| ≤ 72*ε*|t| := by
  rw [← width_eq] at near
  have h := BranchCircleRigidity.bounds frame C near
  rw [value,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*ε)] at h
  constructor <;> linarith [h.1,h.2]

theorem unique (C : Chart ε) (lo : 0 < ε) (near : dist 0 y ≤ width)
    (h : Equilibrium p (q ε) y) : y = 0 := by
  rw [← width_eq] at near
  exact BranchCircleRigidity.unique frame C (by rw [value]; positivity) near h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTest
