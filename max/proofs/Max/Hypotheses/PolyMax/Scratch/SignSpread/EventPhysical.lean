import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventModel

/-! # Physical meaning of the two polynomial residuals

For true inverse fifth powers the force residual is distance squared
times the field after inserting the demanded strength. The matrix
equals distance to the fourth power times its true spatial Jacobian.
The derivative holds the inserted strength fixed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventPhysical

open Finset Electrostatics Challenge Prepared Polar EventModel

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

def adjusted (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  (line p q i (increment p q i x)).2

theorem project (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :
    ⟪x - p i, field p q x⟫ =
      ∑ j, q j * exactInput p x j * r2 x (p j) * ⟪x - p i,x - p j⟫ := by
  rw [field,inner_sum]
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_right,weight,exactInput,r2]
  by_cases h : dist x (p j) = 0
  · simp [h]
  field_simp

theorem force (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (a : Axis) :
    residual p q i x (exactInput p x) a =
      r2 x (p i) * field p (adjusted p q i x) x a := by
  have id : field p (adjusted p q i x) x = field p q x + increment p q i x • ray p i x := by
    simpa only [adjusted,line,Generic.sites] using Polar.add p q i (increment p q i x) x
  rw [id,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,increment,project,ray,
    PiLp.smul_apply,smul_eq_mul,field,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [Finset.mul_sum,Finset.sum_mul,PiLp.smul_apply,smul_eq_mul,mul_add,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have d := dist_ne_zero.mpr (off i)
  have e := dist_ne_zero.mpr (off j)
  rw [forceTerm,weight,exactInput]
  unfold r2
  field_simp
  ring

def basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def coeff (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  LinearMap.toMatrix basis basis (fderiv ℝ (field p q) x).toLinearMap

theorem entries (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (a b : Axis) :
    coeff p q x a b = ∑ j, q j * exactInput p x j * tidal x (p j) a b := by
  have eq : coeff p q x a b =
      ⟪fderiv ℝ (field p q) x (EuclideanSpace.single b 1),EuclideanSpace.single a 1⟫ := by
    simp [coeff,basis,LinearMap.toMatrix_apply,EuclideanSpace.inner_single_right]
  rw [eq,fderiv_field off,jacobian_apply,sum_inner]
  apply sum_congr rfl
  intro j _
  have nz := dist_ne_zero.mpr (off j)
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,tidal,r2,exactInput]
  by_cases h : a = b <;>
    simp only [h,conj_trivial,if_true,if_false,EuclideanSpace.inner_single_right,PiLp.single_apply,
      one_mul] <;> field_simp

theorem shifted (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) (a b : Axis) :
    coeff p (adjusted p q i x) x a b = coeff p q x a b +
      increment p q i x * exactInput p x i * tidal x (p i) a b := by
  rw [entries off,entries off]
  simp only [adjusted,line,Generic.axis,Prod.mk_add_mk,Pi.add_apply,add_mul,sum_add_distrib]
  congr 1
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  simp

theorem matrix_eq (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) :
    matrix p q i x (exactInput p x) =
      r2 x (p i)^2 • coeff p (adjusted p q i x) x := by
  ext a b
  rw [matrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,shifted off,entries off,
    increment,project]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_add,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have d := dist_ne_zero.mpr (off i)
  simp only [jacTerm,r2,exactInput]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventPhysical
