import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexChart
import Max.Hypotheses.PolyMax.Diagonal.RayTransverse

/-! # A transverse inverse for an arbitrary affine field line

The axial direction in space need not equal the direction of the
bias. The inverse kills the bias direction and recovers spatial
displacement orthogonally to the axis. It exists at every off-site
transverse center, including higher-order contacts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscFrame

open Electrostatics Conditioned BranchCone BranchChartPlane Diagonal.RayTransverse
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x c : Space}

structure Frame (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (L : ℕ) where
  live : ∃ i, q i ≠ 0
  off : ∀ i, x ≠ p i
  ray : c ≠ 0
  e : Space
  unit : ‖e‖ = 1
  B : Space →L[ℝ] Space
  kill : B c = 0
  null : ∀ v, B v = 0 → ∃ r : ℝ, v = r • c
  ortho : ∀ v, ⟪e,B v⟫ = 0
  recover : ∀ v, B (fderiv ℝ (field p q) x v) = perp e v
  bound : ∀ v, slope p q x * ‖B v‖ ≤ (2:ℝ)^L * ‖v‖

theorem exists_frame (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (nz : c ≠ 0)
    (trans : Transverse p q c x) : ∃ L, Nonempty (Frame p q x c L) := by
  obtain ⟨l,h⟩ := trans
  let D := fderiv ℝ (field p q) x
  let T := D + l.smulRight c
  let A := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)
  let a := A.symm c
  have pos : 0 < ‖a‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ A.symm.injective).mpr nz)
  let e := ‖a‖⁻¹ • a
  have unit : ‖e‖ = 1 := by
    rw [show e = ‖a‖⁻¹ • a from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ pos.ne'
  let P := ContinuousLinearMap.id ℝ Space - along e
  let B := P.comp A.symm.toContinuousLinearMap
  have eval (v : Space) : B v = perp e (A.symm v) := rfl
  have axis : ‖a‖ • e = a := by unfold e; rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have kill : B c = 0 := by
    change perp e a = 0
    rw [← axis,perp,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,
      sub_self]
  obtain ⟨L,le⟩ := pow_unbounded_of_one_lt (slope p q x * ‖B‖) (by norm_num : (1:ℝ) < 2)
  refine ⟨L,⟨active,off,nz,e,unit,B,kill,?_,?_,?_,?_⟩⟩
  · intro v hv
    rw [eval,perp,sub_eq_zero] at hv
    refine ⟨⟪e,A.symm v⟫ * ‖a‖⁻¹, A.symm.injective ?_⟩
    rw [map_smul,mul_smul]
    exact hv
  · exact fun v => projection unit _
  · intro v
    have inv : B (D v + l v • c) = perp e v := by
      change perp e (A.symm (A v)) = _
      rw [A.symm_apply_apply]
    rwa [map_add,map_smul,kill,smul_zero,add_zero] at inv
  · intro v
    calc
      _ ≤ slope p q x * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v)
        (slope_pos active off).le
      _ ≤ _ := by rw [← mul_assoc]; gcongr

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscFrame
