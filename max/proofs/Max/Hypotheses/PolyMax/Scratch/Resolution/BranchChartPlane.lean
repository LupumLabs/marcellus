import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchEigen

/-! # The transverse inverse at a tested axis

Replace the eigenvalue along the axis by one, invert the resulting
linear isomorphism and project away the axis. No bound or nonvanishing
condition on the original eigenvalue enters this construction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartPlane

open Electrostatics Conditioned BranchCone BranchEigen
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

/-- Orthogonal projection onto the axis for a unit vector. -/
def along (e : Space) : Space →L[ℝ] Space := (innerSL ℝ e).smulRight e

theorem norm_perp (unit : ‖e‖ = 1) (v : Space) : ‖perp e v‖ ≤ ‖v‖ := by
  have eq := norm_add_sq_real (⟪e,v⟫ • e) (perp e v)
  rw [real_inner_smul_left,projection unit v, mul_zero,mul_zero,
    show ⟪e,v⟫ • e + perp e v = v by unfold perp; abel] at eq
  nlinarith only [eq,sq_nonneg ‖⟪e,v⟫ • e‖,norm_nonneg v,norm_nonneg (perp e v)]

/-- A two-sided inverse on the plane, annihilating the distinguished eigenaxis. -/
structure Inverse (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space)
    (L : ℕ) (B : Space →L[ℝ] Space) : Prop where
  unit : ‖e‖ = 1
  zero : B e = 0
  ortho : ∀ v, ⟪e,B v⟫ = 0
  left : ∀ v, B (fderiv ℝ (field p q) x v) = perp e v
  right : ∀ v, fderiv ℝ (field p q) x (B v) = perp e v
  bound : ∀ v, slope p q x * ‖B v‖ ≤ (2:ℝ)^L * ‖v‖

theorem exists_inverse (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (axis : Axis p q x e) (gain : Transverse p q x e L) :
    ∃ B, Inverse p q x e L B := by
  obtain ⟨un,r,eig⟩ := axis
  let D := fderiv ℝ (field p q) x
  let P := ContinuousLinearMap.id ℝ Space - along e
  let T := D.comp P + along e
  have eig' (v : Space) : ⟪e,D v⟫ = r * ⟪e,v⟫ := by
    rw [← symmetric_fderiv_field off q,eig,real_inner_smul_left]
  have eval (v : Space) : T v = D (perp e v) + ⟪e,v⟫ • e := rfl
  have fix (v : Space) (orth : ⟪e,v⟫ = 0) : T v = D v := by
    rw [eval,perp,orth,zero_smul,sub_zero,add_zero]
  have axial (v : Space) : ⟪e,T v⟫ = ⟪e,v⟫ := by
    rw [eval,inner_add_right,eig',projection un v,real_inner_smul_right]
    simp [un]
  have ker : T.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change T v = 0 at hv
    have ort : ⟪e,v⟫ = 0 := by rw [← axial v,hv,inner_zero_right]
    rw [fix v ort] at hv
    have b := gain v ort
    change D v = 0 at hv
    change _ ≤ _ * ‖D v‖ at b
    rw [hv,norm_zero,mul_zero] at b
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right b (slope_pos live off))
  let A := ContinuousLinearEquiv.ofBijective T ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  let B := A.symm.toContinuousLinearMap.comp P
  have cancel (v : Space) : T (B v) = perp e v := A.apply_symm_apply (P v)
  have orth (v : Space) : ⟪e,B v⟫ = 0 := by
    rw [← axial (B v),cancel,projection un v]
  have right (v : Space) : D (B v) = perp e v := by rw [← fix _ (orth v),cancel]
  have inj : Function.Injective T := A.injective
  refine ⟨B,un,inj ?_,orth,?_,right,?_⟩
  · rw [cancel,map_zero]
    simp [perp,un]
  · intro v
    apply inj
    change T (B (D v)) = _
    rw [cancel,fix _ (projection un v),perp,perp,map_sub,map_smul,eig']
    change _ = D v - _ • fderiv ℝ (field p q) x e
    rw [eig,smul_smul,mul_comm r]
  · intro v
    refine (gain _ (orth v)).trans ?_
    change _ * ‖D (B v)‖ ≤ _
    rw [right]
    exact mul_le_mul_of_nonneg_left (norm_perp un v) (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartPlane
