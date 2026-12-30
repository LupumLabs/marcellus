import Max.Hypotheses.PolyMax.Index.Signed.Reflection

/-! # The first two moments in inverted coordinates

Write y = x / ‖x‖². The scalar tests against the radius and against a
half-turned vector use two different linear numerators over the same
distance cubes. The first needs only its constant term, while the second
has first derivative equal to the dipole moment.
-/

namespace Max.Hypotheses.PolyMax.Index.Infinity

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def invert (x : Space) := (‖x‖ ^ 2)⁻¹ • x

def kernel (a y : Space) := (Real.sqrt (1 - 2 * ⟪a, y⟫ + ‖a‖ ^ 2 * ‖y‖ ^ 2) ^ 3)⁻¹

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def moment (p : Fin n → Space) (q : Fin n → ℝ) (y : Space) :=
  ∑ i, (q i * kernel (p i) y) • p i

def testValue (p : Fin n → Space) (q : Fin n → ℝ) (k : ℝ) (y : Space) :=
  ∑ i, q i * ((1 - k * ⟪p i, y⟫) * kernel (p i) y)

@[simp] theorem kernel_zero (a : Space) : kernel a 0 = 1 := by simp [kernel]

@[simp] theorem moment_zero (p : Fin n → Space) (q : Fin n → ℝ) :
    moment p q 0 = ∑ i, q i • p i := by simp [moment]

@[simp] theorem test_zero (p : Fin n → Space) (q : Fin n → ℝ) (k : ℝ) :
    testValue p q k 0 = ∑ i, q i := by simp [testValue]

theorem kernel_deriv (a : Space) :
    HasFDerivAt (kernel a) ((3 : ℝ) • innerSL ℝ a) 0 := by
  have h := ((((innerSL ℝ a).hasFDerivAt (x := 0)).const_mul 2).const_sub 1).fun_add
    ((hasStrictFDerivAt_norm_sq (0 : Space)).hasFDerivAt.const_mul (‖a‖ ^ 2))
  have d := (h.sqrt (by simp)).pow 3
  have t := (hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : Space) d
  convert! t using 1
  ext v
  simp

theorem test_deriv (p : Fin n → Space) (q : Fin n → ℝ) (k : ℝ) :
    HasFDerivAt (testValue p q k) ((3 - k) • innerSL ℝ (∑ i, q i • p i)) 0 := by
  have h (i) := (((((innerSL ℝ (p i)).hasFDerivAt (x := 0)).const_mul k).const_sub 1).fun_mul
    (kernel_deriv (p i))).const_mul (q i)
  convert! (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)) using 1
  ext v
  simp only [sum_apply, smul_apply, innerSL_apply_apply,
    sum_inner, real_inner_smul_left, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem continuous_moment (p : Fin n → Space) (q : Fin n → ℝ) :
    ContinuousAt (moment p q) 0 := by
  refine tendsto_finsetSum (f := fun i y => (q i * kernel (p i) y) • p i)
    (a := fun i => (q i * kernel (p i) 0) • p i) _ ?_
  intro i _
  exact (tendsto_const_nhds.mul (kernel_deriv (p i)).continuousAt.tendsto).smul tendsto_const_nhds

theorem norm_invert (hx : x ≠ 0) : ‖invert x‖ = ‖x‖⁻¹ := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [invert, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem kernel_invert (hx : x ≠ 0) (a : Space) :
    kernel a (invert x) = ‖x‖ ^ 3 / dist x a ^ 3 := by
  have hn := norm_pos_iff.mpr hx
  have eq : 1 - 2 * ⟪a, invert x⟫ + ‖a‖ ^ 2 * ‖invert x‖ ^ 2 = (dist x a / ‖x‖) ^ 2 := by
    rw [norm_invert hx, invert, real_inner_smul_right, real_inner_comm x a,
      dist_eq_norm, div_pow, norm_sub_sq_real]
    field_simp
  rw [kernel, eq, Real.sqrt_sq (div_nonneg dist_nonneg hn.le), div_pow, inv_div]

theorem field_invert (p : Fin n → Space) (q : Fin n → ℝ) (hx : x ≠ 0) :
    ‖x‖ ^ 3 • field p q x =
      (∑ i, q i * kernel (p i) (invert x)) • x - moment p q (invert x) := by
  have hw (i) : q i * kernel (p i) (invert x) = ‖x‖ ^ 3 * weight p q x i := by
    rw [kernel_invert hx, weight]
    ring
  simp only [field_eq, moment, hw, smul_sub, Finset.smul_sum, smul_smul, Finset.mul_sum]

private theorem test_eq (p : Fin n → Space) (q : Fin n → ℝ) (k : ℝ) (y : Space) :
    testValue p q k y = (∑ i, q i * kernel (p i) y) - k * ⟪y, moment p q y⟫ := by
  rw [testValue, moment, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right, real_inner_comm y (p i)]
  ring

theorem radial_test (p : Fin n → Space) (q : Fin n → ℝ) (hx : x ≠ 0) :
    ⟪x, ‖x‖ ^ 3 • field p q x⟫ = ‖x‖ ^ 2 * testValue p q 1 (invert x) := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [field_invert p q hx, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, test_eq, invert, real_inner_smul_left]
  field_simp

theorem dipole_test (p : Fin n → Space) (q : Fin n → ℝ) (P : Space) (hx : x ≠ 0) :
    ⟪turn x P, ‖x‖ ^ 3 • field p q x⟫ =
      ‖x‖ ^ 2 * (⟪x, P⟫ * testValue p q 2 (invert x) + ⟪P, moment p q (invert x)⟫) := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [field_invert p q hx, inner_sub_right, real_inner_smul_right,
    real_inner_comm x (turn x P), turn_radial, turn_apply, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, test_eq, invert, real_inner_smul_left]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Index.Infinity
