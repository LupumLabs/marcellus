import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayNormal

/-! # Coordinate choice for a fixed affine field

A nonzero derivative may have a zero row. Add one nonzero row to
any zero components by a fixed output shear of determinant one.
The transformed affine coordinates are nonconstant, so each has
a centre where it vanishes. This costs at most two in output size.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShear

open RayVolume
set_option autoImplicit false
noncomputable section

abbrev Map := Space →L[ℝ] Space

structure Adapted (J U : Map) : Prop where
  preserve : ∀ y z w, triple (U y) (U z) (U w) = triple y z w
  small : ∀ y i, |U y i| ≤ 2 * ‖y‖
  live : ∀ i, ∃ v, U (J v) i ≠ 0
  injective : ∀ y, U y = 0 → y = 0

def shear (k : Fin 3) (w : Space) : Map :=
  ContinuousLinearMap.id ℝ Space + (EuclideanSpace.proj k).smulRight w

theorem apply (k : Fin 3) (w y : Space) (i : Fin 3) :
    shear k w y i = y i + y k * w i := rfl

theorem preserve {k : Fin 3} {w : Space} (h : w k = 0) (a b c : Space) :
    triple (shear k w a) (shear k w b) (shear k w c) = triple a b c := by
  fin_cases k <;>
    simp only [triple,apply,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] at h ⊢ <;>
    simp only [h] <;> ring

theorem exists_adapted {J : Map} (nz : J ≠ 0) : ∃ U, Adapted J U := by
  classical
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp nz
  have pick : ∃ k, J v k ≠ 0 := by
    by_contra! miss
    exact hv (by ext k; exact miss k)
  obtain ⟨k,nk⟩ := pick
  let w : Space := WithLp.toLp 2 (fun i => if J v i = 0 then (1:ℝ) else 0)
  have eq (i) : w i = if J v i = 0 then (1:ℝ) else 0 := rfl
  have van : w k = 0 := by rw [eq,if_neg nk]
  refine ⟨shear k w,preserve van,?_,?_,?_⟩
  · intro y i
    have bound (j) : |y j| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
    have small : |w i| ≤ 1 := by rw [eq]; split <;> simp
    rw [apply,two_mul]
    exact (abs_add_le ..).trans (add_le_add (bound i) (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) small).trans (bound k)))
  · intro i
    refine ⟨v,?_⟩
    rw [apply,eq]
    split <;> simp_all
  intro y h
  have zero : y k = 0 := by
    have e := congrArg (fun z : Space => z k) h
    simpa only [apply,van,mul_zero,add_zero,PiLp.zero_apply] using e
  ext i
  have e := congrArg (fun z : Space => z i) h
  simpa only [apply,zero,zero_mul,add_zero] using e

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShear
