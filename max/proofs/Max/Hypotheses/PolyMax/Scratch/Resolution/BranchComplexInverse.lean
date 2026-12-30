import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexVector
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! # A holomorphic inverse for a perturbation of the identity

A half-Lipschitz error on the open box of radius r gives an inverse
defined and holomorphic on the closed box of radius r/4. The inverse
displacement costs at most twice the size of the target.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexInverse

open BranchComplexVector Metric
open scoped NNReal

set_option autoImplicit false
noncomputable section

structure Near (f : V → V) (r : ℝ) : Prop where
  pos : 0 < r
  zero : f 0 = 0
  lip : ∀ z w, ‖z‖ < r → ‖w‖ < r → ‖f z - f w - (z-w)‖ ≤ ‖z-w‖ / 2
  smooth : ∀ z, ‖z‖ < r → DifferentiableAt ℂ f z

structure Chart (f : V → V) (r : ℝ) where
  P : OpenPartialHomeomorph V V
  near : Near f r
  coe : (P : V → V) = f
  source : P.source = ball 0 r
  target : closedBall 0 (r/4) ⊆ P.target

variable {r : ℝ} {f : V → V} {z w : V}

theorem exists_chart (h : Near f r) : Nonempty (Chart f r) := by
  let A := ContinuousLinearEquiv.refl ℂ V
  have norm : ‖(A.symm : V →L[ℂ] V)‖₊ = 1 := by
    change ‖ContinuousLinearMap.id ℂ V‖₊ = 1
    simp
  have small : Subsingleton V ∨ (1/2:ℝ≥0) < ‖(A.symm : V →L[ℂ] V)‖₊⁻¹ := by
    right
    rw [norm]
    norm_num
  have app : ApproximatesLinearOn f (A : V →L[ℂ] V) (ball 0 r) (1/2:ℝ≥0) := by
    intro y hy x hx
    have l := h.lip y x (by simpa using hy) (by simpa using hx)
    change _ ≤ (↑(1/2:ℝ≥0) : ℝ) * ‖y-x‖
    rwa [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,one_div,inv_mul_eq_div]
  refine ⟨app.toOpenPartialHomeomorph _ _ small isOpen_ball,h,rfl,rfl,?_⟩
  have rp := h.pos
  have hit := app.closedBall_subset_target small isOpen_ball (show 0 ≤ r/2 by positivity)
    (closedBall_subset_ball (by linarith : r/2 < r))
  rw [h.zero,norm] at hit
  norm_num at hit
  convert! hit using 2
  ring

theorem regular (h : Near f r) (hz : ‖z‖ < r) :
    ∃ T : V ≃L[ℂ] V, HasFDerivAt f (T : V →L[ℂ] V) z := by
  let D := fderiv ℂ f z
  have d : HasFDerivAt f D z := (h.smooth z hz).hasFDerivAt
  have le : ‖D - ContinuousLinearMap.id ℂ V‖ ≤ 1/2 := by
    apply (d.sub (hasFDerivAt_id (𝕜 := ℂ) z)).le_of_lip' (by norm_num)
    filter_upwards [isOpen_ball.mem_nhds (by simpa using hz : z ∈ ball 0 r)] with y hy
    rw [Pi.sub_apply,Pi.sub_apply,id_eq,id_eq,sub_sub_sub_comm,one_div,inv_mul_eq_div]
    exact h.lip y z (by simpa using hy) hz
  have ker : D.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have eq : D u = 0 := hu
    have low := (D - ContinuousLinearMap.id ℂ V).le_opNorm u
    rw [_root_.sub_apply,eq,ContinuousLinearMap.id_apply,zero_sub,norm_neg] at low
    exact norm_le_zero_iff.mp (by linarith [mul_le_mul_of_nonneg_right le (norm_nonneg u)])
  exact ⟨ContinuousLinearEquiv.ofBijective D ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))),d⟩

variable (C : Chart f r)

theorem inside (hz : ‖z‖ ≤ r/4) : ‖C.P.symm z‖ < r := by
  have mem := C.P.map_target (C.target (by simpa using hz : z ∈ closedBall 0 (r/4)))
  rwa [C.source,mem_ball,dist_zero_right] at mem

theorem right (hz : ‖z‖ ≤ r/4) : f (C.P.symm z) = z := by
  rw [← congrFun C.coe (C.P.symm z)]
  exact C.P.right_inv (C.target (by simpa using hz))

theorem bound (hz : ‖z‖ ≤ r/4) : ‖C.P.symm z‖ ≤ 2*‖z‖ := by
  have h := C.near.lip _ 0 (inside C hz) (by simpa using C.near.pos)
  rw [right C hz,C.near.zero,sub_zero,sub_zero,norm_sub_rev] at h
  linarith [norm_le_norm_sub_add (C.P.symm z) z]

theorem smooth (hz : ‖z‖ ≤ r/4) : DifferentiableAt ℂ (C.P.symm : V → V) z := by
  obtain ⟨T,d⟩ := regular C.near (inside C hz)
  apply (C.P.hasFDerivAt_symm (f' := T) (C.target (by simpa using hz)) _).differentiableAt
  rwa [C.coe]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexInverse
