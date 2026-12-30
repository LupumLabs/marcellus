import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendChange

/-! # The first transverse correction and its extra factor of height

Write U for the transverse field evaluated on the straight axis.
Applying the central inverse gives the first correction −B U to
the position. Its error has one additional factor of the height,
uniformly on the entire guaranteed interval.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendNewton

open Electrostatics SplitScale BranchCone BranchChartLine BranchBendForce
open BranchBendCompare BranchBendChange HeightAdaptiveAxial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {t : ℝ} (C : Param p q x e L M)

theorem length (near : |t| ≤ radius p x M) : ‖offset C t‖ ≤ 3*|t| := by
  have mem := axis_mem C (abs_le.mp near)
  have le := BranchChartMap.lower C.live C.root.1 C.inv C.le
    (show dist x x ≤ reach p x M by rw [dist_self]; exact (reach_pos C.root.1 M).le)
    (inside C mem).le
  rw [project C mem,BranchChartMap.zero C.root,sub_zero,norm_smul,Real.norm_eq_abs,
    C.axis.1,mul_one,dist_comm,dist_eq_norm] at le
  rw [offset,← sub_sub]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,C.axis.1,mul_one]
  linarith

theorem predict (near : |t| ≤ radius p x M) :
    ‖offset C t + C.B (transverse p q x e t)‖ ≤
      9*‖C.B‖*rate p q x*|t| * ‖offset C t‖ := by
  let y := x+t • e
  let z := path C t
  let v := offset C t
  let F := field p q
  let J := fderiv ℝ F
  have ds : dist x y = |t| := by
    rw [show y = _ from rfl,dist_self_add_right,norm_smul,Real.norm_eq_abs,C.axis.1,mul_one]
  have small : 2*dist x y ≤ reach p x M := by
    rw [ds]
    unfold radius at near
    linarith [reach_pos C.root.1 M]
  have mem := axis_mem C (abs_le.mp near)
  have bp := nonneg C.root.1 q
  have le : ‖F z - F y - J x v‖ ≤ 9*rate p q x*|t| * ‖v‖ := by
    have a : ‖F z - F y - J y v‖ ≤ rate p q x * ‖v‖^2 :=
      quadratic C.root.1 q (distance C near) (inside C mem).le
    have b : ‖J x v - J y v‖ ≤ 6*rate p q x*|t| * ‖v‖ := by
      rw [← ds]
      exact change C.root.1 q small v
    have tri := norm_sub_le (F z - F y - J y v) (J x v - J y v)
    rw [sub_sub_sub_cancel_right] at tri
    have h : ‖v‖ ≤ 3*|t| := length C near
    linarith only [a,b,tri,mul_le_mul_of_nonneg_right h (mul_nonneg bp (norm_nonneg v))]
  have eq : C.B (F z - F y - J x v) = -(v + C.B (transverse p q x e t)) := by
    have fz : F z = residual C t • e := lifted C mem
    have jv : C.B (J x v) = v := by
      change C.B (fderiv ℝ (field p q) x v) = v
      rw [C.inv.left,perp,show ⟪e,v⟫ = 0 from orthogonal C near,zero_smul,sub_zero]
    change _ = -(v + C.B (perp e (F y)))
    rw [map_sub,map_sub,fz,map_smul,C.inv.zero,smul_zero,jv,perp,map_sub,map_smul,
      C.inv.zero,smul_zero]
    abel
  have b := (C.B.le_opNorm (F z - F y - J x v)).trans
    (mul_le_mul_of_nonneg_left le (norm_nonneg _))
  rw [eq,norm_neg] at b
  exact b.trans_eq (by unfold v; ring)

/-- A corrected scalar observation computed entirely on the straight line. -/
def corrected (t : ℝ) := curve p q x e t -
  ⟪deriv (transverse p q x e) t,C.B (transverse p q x e t)⟫

theorem error (near : |t| ≤ radius p x M) :
    |residual C t - corrected C t| ≤ rate p q x * ‖offset C t‖ *
      (‖offset C t‖ + 9*‖C.B‖*|t| * ‖deriv (transverse p q x e) t‖) := by
  let w := deriv (transverse p q x e) t
  have c := (abs_real_inner_le_norm w _).trans
    (mul_le_mul_of_nonneg_left (predict C near) (norm_nonneg w))
  rw [inner_add_right] at c
  have tri := abs_add_le (residual C t - curve p q x e t - ⟪w,offset C t⟫)
    (⟪w,offset C t⟫ + ⟪w,C.B (transverse p q x e t)⟫)
  rw [← add_assoc,sub_add_cancel] at tri
  rw [corrected,show residual C t - (curve p q x e t - ⟪w,C.B (transverse p q x e t)⟫) =
    residual C t - curve p q x e t + ⟪w,C.B (transverse p q x e t)⟫ by ring]
  apply tri.trans
  exact (add_le_add (BranchBendCompare.error C near) c).trans_eq (by unfold w; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendNewton
