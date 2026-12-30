import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBranch
import Max.Hypotheses.PolyMax.Discrete.Dilation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Similarities among nonzero field levels

Any prescribed nonzero vector can replace any other by a common orthogonal
change of frame and a positive change of strength units. A spatial rescaling
is allowed independently, with the exact inverse-square factor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelMove

open Electrostatics Level Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] {p : I → Space} {q : I → ℝ} {z : J → Space}
  {c d x : Space} {a b : ℝ}

def shift (e : Space ≃ₗᵢ[ℝ] Space) (a : ℝ) : Space →L[ℝ] Space :=
  a • e.toContinuousLinearEquiv.toContinuousLinearMap

theorem shift_bij (e : Space ≃ₗᵢ[ℝ] Space) (ha : a ≠ 0) :
    Function.Bijective (shift e a) := by
  exact ⟨(smul_right_injective Space ha).comp e.injective,fun y =>
    ⟨e.symm (a⁻¹ • y),by change a • e (e.symm _) = y; rw [e.apply_symm_apply,smul_inv_smul₀ ha]⟩⟩

theorem transform (e : Space ≃ₗᵢ[ℝ] Space) (ha : 0 < a) (b : ℝ) (p : I → Space)
    (q : I → ℝ) (x : Space) :
    field (shift e a ∘ p) (b • q) (shift e a x) = shift e (b/a^2) (field p q x) := by
  change field (a • (e ∘ p)) (b • q) (a • e x) = (b/a^2) • e (field p q x)
  rw [field_dilate _ _ _ ha]
  congr 1
  simp only [field,weight,Function.comp_apply,e.isometry.dist_eq,map_sum,map_smul,map_sub]

theorem move (e : Space ≃ₗᵢ[ℝ] Space) (ha : 0 < a) (hb : b ≠ 0)
    (h : Regular p q c x) :
    Regular (shift e a ∘ p) (b • q) (shift e (b/a^2) c) (shift e a x) := by
  have off (i) : shift e a x ≠ (shift e a ∘ p) i :=
    (shift_bij e ha.ne').1.ne (h.off i)
  refine ⟨off,(transform e ha _ _ _ _).trans (congrArg _ h.value),?_⟩
  let T := shift e a
  let U := shift e (b/a^2)
  let f := field p q
  let g := field (T ∘ p) (b • q)
  have eq : g ∘ T = U ∘ f := funext (transform e ha b p q)
  have df := (hasStrictFDerivAt_field (q := q) h.off).hasFDerivAt
  have dg := (hasStrictFDerivAt_field (q := b • q) off).hasFDerivAt
  have left := dg.comp x T.hasFDerivAt
  have right := U.hasFDerivAt.comp x df
  have rule : (fderiv ℝ g (T x)).comp T = U.comp (fderiv ℝ f x) := by
    rw [show fderiv ℝ g (T x) = _ from dg.fderiv,show fderiv ℝ f x = _ from df.fderiv]
    exact left.unique (eq.symm ▸ right)
  apply (Function.Bijective.of_comp_iff _ (shift_bij e ha.ne')).mp
  change Function.Bijective ((fderiv ℝ g (T x)).comp T)
  rw [rule]
  exact (shift_bij e (div_ne_zero hb (pow_ne_zero _ ha.ne'))).comp h.bij

theorem normalize (hc : c ≠ 0) (hd : d ≠ 0) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) :
    ∃ (r : I → Space) (w : I → ℝ) (y : J → Space), Function.Injective r ∧
      (∀ i, 0 < q i * w i) ∧ Sample r w d y := by
  let b := ‖d‖ / ‖c‖
  have hb := div_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr hc)
  have hn : ‖b • c‖ = ‖d‖ := by
    rw [norm_smul,Real.norm_of_nonneg hb.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc)]
  let e := Submodule.reflection (ℝ ∙ (b • c - d))ᗮ
  have same : shift e (b/1^2) c = d := by
    simpa [e,shift,map_smul] using Submodule.reflection_sub hn
  have inj := (shift_bij e one_ne_zero).1
  refine ⟨shift e 1 ∘ p,b • q,shift e 1 ∘ z,inj.comp hp,?_,inj.comp s.inj,?_⟩
  · intro i
    change 0 < q i * (b * q i)
    rw [mul_left_comm]
    exact mul_pos hb (mul_self_pos.mpr (hq i))
  intro j
  rw [← same]
  exact move e zero_lt_one hb.ne' (s.reg j)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelMove
