import Navier.WeightedBarycentric.Response

namespace Navier.WeightedBarycentric.Regressions

noncomputable section

set_option maxHeartbeats 2000000

private def axis (t : ℝ) : Slope := WithLp.toLp 2 ![t, 0]

private def pair : Fin 2 → Slope := fun i => axis (2 * i.val)

theorem asymmetric_center : Finset.univ.centerMass (fun _ : Fin 2 => (1 : ℝ)) pair = axis 1 := by
  ext j
  fin_cases j <;> norm_num [Finset.centerMass, Fin.sum_univ_two, pair, axis]

theorem asymmetric_moments :
    (∑ _i : Fin 2, (1 : ℝ)) = 2 ∧
    (∑ i : Fin 2, (1 : ℝ) * ‖pair i - axis 0‖ ^ 2) = 4 ∧
    (∑ i : Fin 2, (1 : ℝ) * ‖pair i - Finset.univ.centerMass (fun _ : Fin 2 => (1 : ℝ)) pair‖ ^ 2) = 2 ∧
    ‖∑ i : Fin 2, (1 : ℝ) • (pair i - axis 0)‖ ^ 2 = 4 := by
  rw [asymmetric_center]
  norm_num [Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, pair, axis]

theorem asymmetric_variance_strictly_below_stored :
    (∑ i : Fin 2, (1 : ℝ) * ‖pair i - Finset.univ.centerMass (fun _ : Fin 2 => (1 : ℝ)) pair‖ ^ 2) <
      ∑ i : Fin 2, (1 : ℝ) * ‖pair i - axis 0‖ ^ 2 := by
  rw [asymmetric_moments.2.1, asymmetric_moments.2.2.1]
  norm_num

theorem asymmetric_certificate_uses_cancellation :
    (∑ _i : Fin 2, (1 : ℝ)) * ((∑ i : Fin 2, (1 : ℝ) * ‖pair i - axis 0‖ ^ 2) - 2) =
      ‖∑ i : Fin 2, (1 : ℝ) • (pair i - axis 0)‖ ^ 2 ∧
    ‖∑ i : Fin 2, (1 : ℝ) • (pair i - axis 0)‖ ^ 2 = (2 : ℝ) ^ 2 := by
  rw [asymmetric_moments.1, asymmetric_moments.2.1, asymmetric_moments.2.2.2]
  norm_num

theorem diagonal_residual_refuses_one :
    ¬ ‖(WithLp.toLp 2 ![(1 : ℝ), 1] : Slope)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
  norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem diagonal_residual_accepts_two :
    ‖(WithLp.toLp 2 ![(1 : ℝ), 1] : Slope)‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
  norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem zero_mass_nonempty (X : Fin 2 → Slope) (f : Slope → ℝ) (c : Slope) :
    (∑ i : Fin 2, (0 : ℝ) * f (X i)) = 0 ∧
      (∑ i : Fin 2, (0 : ℝ) • (X i - c)) = 0 ∧
      (∑ i : Fin 2, (0 : ℝ) * ‖X i - c‖ ^ 2) = 0 :=
  weighted_zero_mass Finset.univ (fun _ => 0) X f c (by simp) (by simp)

theorem coordinate_shift_scaled : ‖axis (1 / 2) - (2 : ℝ)⁻¹ • axis 0‖ ≤ (1 : ℝ) / 2 := by
  simpa using coordinate_uncertainty (X := axis 0) (y := axis (1 / 2)) (u := ![1, 0])
    (S := 2) (by norm_num) (by intro j; fin_cases j <;> norm_num [axis])

private theorem projection_lipschitz (x y : Slope) : |y 0 - x 0| ≤ 1 * ‖y - x‖ := by
  simpa only [one_mul, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) 0

private theorem projection_hessian (z : Slope) :
    ‖fderiv ℝ (fderiv ℝ (fun x : Slope => x 0)) z‖ ≤ (0 : ℝ) := by
  have hderiv : fderiv ℝ (fun x : Slope => x 0) = fun _ => (EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ) :=
    funext (fun x => (EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ).fderiv)
  rw [hderiv, fderiv_const_apply, norm_zero]

/-- The denominator is eight although retained mass is two. -/
theorem affine_original_denominator :
    |(∑ i : Fin 2, (1 : ℝ) * ((2 : ℝ)⁻¹ • pair i) 0) / 8 -
      ((∑ _i : Fin 2, (1 : ℝ)) / 8) * ((2 : ℝ)⁻¹ • axis 0) 0| ≤ 1 / 8 := by
  have h := scaled_original_mass_response Finset.univ (fun _ : Fin 2 => (1 : ℝ)) pair
    (K := Set.univ) (U := Set.univ) (f := fun x => x 0) (H := 0) (L := 1)
    (v := 2) (e := 2) (D := 8) (S := 2)
    (by simp) (by norm_num) (by norm_num) convex_univ (by simp) isOpen_univ
    (EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ).contDiff.contDiffOn
    (fun z _ => projection_hessian z) (fun x _ y _ => projection_lipschitz x y)
    (by norm_num) (by norm_num) (by simp) (c := axis 0) (by simp)
    (by rw [asymmetric_moments.2.1]; norm_num)
    (by rw [asymmetric_moments.1, asymmetric_moments.2.1, asymmetric_moments.2.2.2]; norm_num)
    (by norm_num) (by rw [asymmetric_moments.2.2.2]; norm_num)
  norm_num at h ⊢
  exact h

theorem affine_residual_term_is_exact :
    |(∑ i : Fin 2, (1 : ℝ) * ((2 : ℝ)⁻¹ • pair i) 0) / 8 -
      ((∑ _i : Fin 2, (1 : ℝ)) / 8) * ((2 : ℝ)⁻¹ • axis 0) 0| = (1 : ℝ) * 2 / (8 * 2) := by
  norm_num [Fin.sum_univ_two, pair, axis]

theorem affine_uncertainty_term_is_exact :
    |((axis (1 / 2)) 0) / 8 - ((2 : ℝ)⁻¹ • axis 0) 0 / 8| = (1 : ℝ) * 1 / (8 * 2) := by
  norm_num [axis]

theorem central_residual_correction_is_exact :
    (∑ i : Fin 2, (1 : ℝ) * ‖pair i - Finset.univ.centerMass (fun _ : Fin 2 => (1 : ℝ)) pair‖ ^ 2) =
      (∑ i : Fin 2, (1 : ℝ) * ‖pair i - axis 0‖ ^ 2) -
        ‖∑ i : Fin 2, (1 : ℝ) • (pair i - axis 0)‖ ^ 2 / (∑ _i : Fin 2, (1 : ℝ)) :=
  central_moment_sub_residual Finset.univ (fun _ => 1) pair (axis 0) (by norm_num)

theorem zero_mass_response (X : Fin 2 → Slope) (f : Slope → ℝ) (c : Slope) :
    |(∑ i : Fin 2, (0 : ℝ) * f (X i)) - (∑ _i : Fin 2, (0 : ℝ)) * f c| ≤
      (2 : ℝ) * 0 / 2 + (3 : ℝ) * 0 :=
  zero_mass_witness_response Finset.univ (fun _ => 0) X f c (by simp) (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def testMembers (b : Fin 2) : Finset (Fin 2) := if b = 0 then Finset.univ else ∅

private def testWitness (b : Fin 2) : ℝ := if b = 0 then 2 else 0

/-- The grouped theorem includes a valid empty group and preserves partial mass. -/
theorem grouped_affine_with_empty_group :
    |(∑ i : Fin 2, (1 : ℝ) * ((2 : ℝ)⁻¹ • pair i) 0) / 8 -
      ((∑ _i : Fin 2, (1 : ℝ)) / 8) * ((2 : ℝ)⁻¹ • axis 0) 0| ≤ 1 / 8 := by
  have hp : ‖(EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖x 0‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using PiLp.norm_apply_le x 0
  have h := retained_to_grouped_response Finset.univ Finset.univ testMembers
    (fun _ : Fin 2 => (1 : ℝ)) pair (fun i => (2 : ℝ)⁻¹ • pair i) (fun _ => axis 0)
    testWitness testWitness (fun _ _ => 0)
    (K := Set.univ) (U := Set.univ) (f := fun x => x 0) (L := 1) (H := 0) (D := 8) (S := 2)
    (by
      intro b _ b' _ hne
      fin_cases b <;> fin_cases b'
      all_goals first | exact (hne rfl).elim | decide)
    (by decide) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convex_univ (by simp) isOpen_univ
    (EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ).contDiff.contDiffOn
    (by
      intro z _
      change ‖fderiv ℝ (EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ) z‖ ≤ 1
      rw [ContinuousLinearMap.fderiv]
      exact hp)
    (fun z _ => projection_hessian z) (by simp) (by simp) (by simp)
    (by intro i hi j; norm_num [PiLp.smul_apply]; ring)
    (by intro b hb; fin_cases b <;> norm_num [testMembers, testWitness, Fin.sum_univ_two,
      pair, axis, EuclideanSpace.real_norm_sq_eq])
    (by intro b hb; fin_cases b <;> norm_num [testMembers, testWitness, Fin.sum_univ_two,
      pair, axis, EuclideanSpace.real_norm_sq_eq])
    (by intro b hb; fin_cases b <;> norm_num [testWitness])
    (by intro b hb; fin_cases b <;> norm_num [testMembers, testWitness, Fin.sum_univ_two,
      pair, axis, EuclideanSpace.real_norm_sq_eq])
  norm_num [Fin.sum_univ_two, testMembers, testWitness] at h
  norm_num [Fin.sum_univ_two]
  convert h using 1
  congr 2
  ring

private def quadratic (x : Slope) : ℝ := (x 0) ^ 2

private theorem quadratic_derivative (x : Slope) :
    fderiv ℝ quadratic x = (2 * x 0) • (EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ) := by
  ext z
  change (fderiv ℝ (fun t : Slope => t 0 ^ 2) x) z = (2 * x 0) * z 0
  simpa [nsmul_eq_mul] using congrArg (fun p => p z)
    (((EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2).fderiv

private theorem quadratic_hessian (x : Slope) :
    ‖fderiv ℝ (fderiv ℝ quadratic) x‖ ≤ (2 : ℝ) := by
  let p : Slope →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfirst : fderiv ℝ quadratic = fun z => (2 * z 0) • p :=
    funext (fun z => quadratic_derivative z)
  have hsecond := ((p.hasFDerivAt (x := x)).const_mul (2 : ℝ)).smul_const p
  have hsecond' := hsecond.fderiv
  simp only [p, EuclideanSpace.coe_proj] at hsecond'
  rw [hfirst]
  change ‖fderiv ℝ (fun z : Slope => (2 * z 0) • (EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ)) x‖ ≤ 2
  rw [hsecond']
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change |(2 * z 0) * w 0| ≤ 2 * ‖z‖ * ‖w‖
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0)
      (by norm_num))
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0)
    (abs_nonneg _) (by positivity)

theorem quadratic_sharp_remainder :
    |quadratic (axis 2) - quadratic (axis 0) - fderiv ℝ quadratic (axis 0) (axis 2 - axis 0)| ≤
      ((2 : ℝ) / 2) * ‖axis 2 - axis 0‖ ^ 2 :=
  sharp_response (f := quadratic) (x := axis 0) (y := axis 2) convex_univ (by simp) isOpen_univ
    ((EuclideanSpace.proj 0 : Slope →L[ℝ] ℝ).contDiff.pow 2).contDiffOn
    (fun x _ => quadratic_hessian x) (by simp) (by simp)

theorem quadratic_half_coefficient_is_exact :
    |quadratic (axis 2) - quadratic (axis 0) - fderiv ℝ quadratic (axis 0) (axis 2 - axis 0)| =
      ((2 : ℝ) / 2) * ‖axis 2 - axis 0‖ ^ 2 := by
  rw [quadratic_derivative (axis 0)]
  norm_num [quadratic, axis, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem quadratic_central_variance_term_is_exact :
    |(∑ i : Fin 2, (1 : ℝ) * quadratic (pair i)) / 8 -
      ((∑ _i : Fin 2, (1 : ℝ)) / 8) * quadratic (axis 1)| =
        (2 : ℝ) * 2 / (2 * 8 * 1 ^ 2) := by
  norm_num [Fin.sum_univ_two, quadratic, pair, axis]

end
end Navier.WeightedBarycentric.Regressions
