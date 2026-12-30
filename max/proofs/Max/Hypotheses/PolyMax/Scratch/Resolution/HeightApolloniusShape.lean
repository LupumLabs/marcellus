import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusStretch

/-! # The partner map is one reflection or inversion

Two different observed points rule out a point sphere. Nonzero
equations then give actual planes or spheres of positive radius.
The formula for a plane is the affine reflection along its normal.
For a sphere the partner map agrees everywhere with Euclidean
inversion, including the convention at the center.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusShape

open EuclideanGeometry HeightApolloniusForm HeightApolloniusTransfer HeightApolloniusMate
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def reflect (b : Space) (c : ℝ) (x : Space) :=
  x - (2*(⟪b,x⟫+c)/‖b‖^2) • b

def center (A : Form) := (-(2*A.1)⁻¹) • A.2.1

def radiusSq (A : Form) := -(value A (center A))/A.1

variable {A : Form} {S : Set Space} {x y : Space}

theorem plane (a : A.1 = 0) :
    (∀ x, value A x = ⟪A.2.1,x⟫+A.2.2) ∧ mate A = reflect A.2.1 A.2.2 := by
  refine ⟨fun x => by simp [value,a],?_⟩
  ext x
  simp [mate,reflect,normal,value,a]

theorem gradient (a : A.1 ≠ 0) (x : Space) :
    normal A x = (2*A.1) • (x-center A) := by
  have eq : 2*A.1 * -(2*A.1)⁻¹ = -1 := by field_simp
  rw [normal,smul_sub,center,smul_smul,eq,neg_one_smul,sub_neg_eq_add]

theorem square (a : A.1 ≠ 0) (x : Space) :
    value A x = A.1*(dist x (center A)^2-radiusSq A) := by
  have h := shift A (center A) (x-center A)
  rw [add_sub_cancel,gradient a,sub_self,smul_zero,inner_zero_left,add_zero] at h
  rw [h,dist_eq_norm,radiusSq]
  field_simp
  ring

theorem spherical (a : A.1 ≠ 0) (pos : 0 < radiusSq A) :
    mate A = inversion (center A) (Real.sqrt (radiusSq A)) := by
  funext x
  by_cases e : x = center A
  · subst x
    simp [mate,gradient a]
  have n := norm_ne_zero_iff.mpr (sub_ne_zero.mpr e)
  rw [mate,gradient a,square a,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    smul_smul,inversion,div_pow,Real.sq_sqrt pos.le,dist_eq_norm]
  have eq : 2*(A.1*(‖x-center A‖^2-radiusSq A))/((2*A.1)^2*‖x-center A‖^2)*(2*A.1) =
      1-radiusSq A/‖x-center A‖^2 := by field_simp
  rw [eq]
  change x - _ • (x-center A) = _ • (x-center A) + center A
  module

theorem classify (na : A ≠ 0) (ha : Holds S A) (two : 1 < S.encard) :
    (∃ b : Space, ∃ c : ℝ, b ≠ 0 ∧ (∀ x, value A x = 0 ↔ ⟪b,x⟫+c = 0) ∧
      mate A = reflect b c) ∨
    (∃ o : Space, ∃ R : ℝ, 0 < R ∧ (∀ x, value A x = 0 ↔ dist x o = R) ∧
      mate A = inversion o R) := by
  obtain ⟨x,hx,e⟩ := Set.exists_ne_of_one_lt_encard two (center A)
  by_cases a : A.1 = 0
  · obtain ⟨h,m⟩ := plane a
    refine Or.inl ⟨A.2.1,A.2.2,fun z => ?_,fun y => by rw [h],m⟩
    exact na (Prod.ext a (Prod.ext z (by simpa [h,z] using ha x hx)))
  have sq (y) : value A y = 0 ↔ dist y (center A)^2 = radiusSq A := by
    rw [square a,mul_eq_zero,or_iff_right a,sub_eq_zero]
  have pos := (sq_pos_of_ne_zero (dist_ne_zero.mpr e)).trans_eq ((sq x).mp (ha x hx))
  refine Or.inr ⟨center A,_,Real.sqrt_pos.mpr pos,fun y => ?_,spherical a pos⟩
  rw [sq,← Real.sqrt_inj (sq_nonneg _) pos.le,Real.sqrt_sq (dist_nonneg)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusShape
