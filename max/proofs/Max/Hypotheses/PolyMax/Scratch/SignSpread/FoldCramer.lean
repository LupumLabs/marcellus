import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventPhysical
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A nonvanishing kernel vector from the free charge

If one column direction completes the range of a singular matrix,
Cramer's numerator for that right-hand side cannot vanish. This
works at a singular matrix without using the inverse of that matrix.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCramer

open Matrix Finset EventPhysical EventModel Electrostatics

set_option autoImplicit false
noncomputable section

open scoped Matrix

abbrev Coords := Axis → ℝ

private theorem replaced (A : Mat) (j : Axis) (b w : Coords) (hw : w j = 0) :
    (A.updateCol j b) *ᵥ w = A *ᵥ w := by
  funext k
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp [hw]
  simp [h]

theorem nonzero {A : Mat} {b v : Coords} (ker : A *ᵥ v = 0) (ne : v ≠ 0)
    (onto : ∀ y : Coords, ∃ (w : Coords) (d : ℝ), A *ᵥ w + d • b = y) :
    A.cramer b ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  change v j ≠ 0 at hj
  have surj : Function.Surjective (A.updateCol j b).mulVec := by
    intro y
    obtain ⟨w,d,eq⟩ := onto y
    let u := w - (w j / v j) • v
    have hu : u j = 0 := by
      simp [u,div_mul_cancel₀ _ hj]
    have image : A *ᵥ u = A *ᵥ w := by
      unfold u
      rw [mulVec_sub,mulVec_smul,ker,smul_zero,sub_zero]
    have extra : A.updateCol j b *ᵥ Pi.single j d = d • b := by
      rw [mulVec_single]
      funext k
      change A.updateCol j b k j * d = d * b k
      rw [Matrix.updateCol_apply,if_pos rfl,mul_comm]
    refine ⟨u + Pi.single j d,?_⟩
    rw [mulVec_add,replaced A _ _ _ hu,image,extra,eq]
  have good := (isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp surj)
  intro bad
  exact good.ne_zero (by rw [← cramer_apply,bad]; rfl)

def coord (u : Space) : Coords := fun a => u a

theorem entry {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (x u : Space) :
    coeff p q x *ᵥ coord u = coord (fderiv ℝ (field p q) x u) := by
  have eq (v : Space) : coord v = ⇑(basis.repr v) := by
    funext a
    simp [coord,basis]
  rw [eq,eq,coeff,LinearMap.toMatrix_mulVec_repr]
  rfl

theorem action {n : ℕ} {p : Fin n → Space} {x : Space} (off : ∀ j, x ≠ p j)
    (q : Fin n → ℝ) (i : Fin n) (u : Space) :
    matrix p q i x (exactInput p x) *ᵥ coord u =
      r2 x (p i)^2 • coord (jacobian p (adjusted p q i x) x u) := by
  rw [matrix_eq off,smul_mulVec,entry,fderiv_field off]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCramer
