import Max.Hypotheses.PolyMax.Sheet.Monic.Columns
import Max.Hypotheses.PolyMax.Sheet.Monic.Degree

/-! # The sign and simplicity of a root survive the coordinate change -/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Bidegree (direction jacobian)
open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {E : Finset (Fin n)} {p : Fin n → Space}
  {q : Fin n → ℝ} {t : ℝ} {z : Relative.Point j}

private theorem along_scale (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ)
    (z : Relative.Point j) (i k : Index j) :
    DifferentiableAt ℝ (fun r : ℝ => scale p E t (z + r • direction k) i) 0 := by
  rcases i with (_ | i) | i
  · exact differentiableAt_const _
  · simp only [scale,product,D_encode,Relative.D]
    fun_prop
  by_cases h : i.val ∈ E <;> simp [scale,pivot,h,Relative.D]
  fun_prop

private theorem along_output (root : Relative.system p q j t z = 0) (i k : Index j) :
    fderiv ℝ (system p q j E t) (encode p j E t z) (tangent p E t z k) (order j E i) =
      scale p E t z i * jacobian (Relative.system p q j t) z i k := by
  have diff : Differentiable ℝ (system p q j E t) :=
    differentiable_pi.mpr fun l => (Bidegree.smooth (system_degrees p q j E t l)).differentiable
      one_ne_zero
  have d := (diff (encode p j E t (z + (0 : ℝ) • direction k))).hasFDerivAt.comp_hasDerivAt
    0 (tangent_deriv p E t z k)
  have e := (hasFDerivAt_apply (𝕜 := ℝ) (order j E i) _).comp_hasDerivAt 0 d
  have a := (along_scale p E t z i k).hasDerivAt.mul (Relative.along p q t z (direction k) i)
  simp only [Function.comp_def,ContinuousLinearMap.proj_apply,system_encode,
    zero_smul,add_zero] at e
  simp only [zero_smul,add_zero,root,Pi.zero_apply,mul_zero,zero_add] at a
  exact e.unique a

private theorem determinant (root : Relative.system p q j t z = 0) :
    (jacobian (system p q j E t) (encode p j E t z)).det * (columns p E t z).det =
      (∏ i, scale p E t z i) * (jacobian (Relative.system p q j t) z).det := by
  let A := jacobian (system p q j E t) (encode p j E t z)
  let B := jacobian (Relative.system p q j t) z
  let e := order j E
  have eq : A.submatrix e e * columns p E t z = Matrix.diagonal (scale p E t z) * B := by
    ext i k
    rw [Matrix.diagonal_mul,Matrix.mul_apply,← along_output (E := E) root i k,
      ← Bidegree.jacobian_mulVec]
    unfold columns
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Bidegree.coord_eq]
    exact Equiv.sum_comp e (fun l => A (e i) l * Sum.elim (tangent p E t z k).1
      (tangent p E t z k).2 l)
  have sign := congrArg Matrix.det eq
  rwa [Matrix.det_mul,Matrix.det_mul,Matrix.det_submatrix_equiv_self,Matrix.det_diagonal] at sign

private theorem regular {y : Point j E}
    (nz : (jacobian (system p q j E t) y).det ≠ 0) :
    Function.Bijective (fderiv ℝ (system p q j E t) y) := by
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz)
  constructor
  · intro u v eq
    have a := Matrix.mulVec_injective_iff_isUnit.mpr unit
      (by rw [Bidegree.jacobian_mulVec,Bidegree.jacobian_mulVec,eq] :
        (jacobian (system p q j E t) y).mulVec (Sum.elim u.1 u.2) =
          (jacobian (system p q j E t) y).mulVec (Sum.elim v.1 v.2))
    exact Prod.ext (funext fun i => congrFun a (.inl i)) (funext fun i => congrFun a (.inr i))
  intro b
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit b
  rw [Bidegree.jacobian_mulVec_eq] at hv
  exact ⟨_,hv⟩

/-- Both sides use the same ordering for rows and columns. All rescalings
are positive on the real norm graph. -/
theorem comparison (ht : 0 < t) (E : Finset (Fin n)) (root : Relative.system p q j t z = 0)
    (simple : Function.Bijective (fderiv ℝ (Relative.system p q j t) z)) :
    Function.Bijective (fderiv ℝ (system p q j E t) (encode p j E t z)) ∧
    ∀ c : ℝ, 0 < c * (jacobian (system p q j E t) (encode p j E t z)).det ↔
       0 < c * (jacobian (Relative.system p q j t) z).det := by
  have d := distances ht root
  have a : 0 < ∏ i, scale p E t z i := prod_pos fun i _ => scale_pos d i
  have eq := determinant (E := E) root
  constructor
  · exact regular (left_ne_zero_of_mul (eq.symm ▸
      mul_ne_zero a.ne' (Bidegree.det_jacobian_ne_zero simple)))
  intro c
  rw [← mul_pos_iff_of_pos_right (columns_pos (E := E) d),mul_assoc,eq,
    mul_left_comm c, mul_pos_iff_of_pos_left a]

end
end Max.Hypotheses.PolyMax.Sheet.Monic
