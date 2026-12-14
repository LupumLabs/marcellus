import Max.Remeshing.NearTangentSlabGeometry

/-! The exact signed row on the two retained exterior regions follows from
their physical fibers and a polynomial antiderivative. -/

namespace Max.NearTangentSlabMoments

open MeasureTheory Set Max.NearTangentSlabGeometry
open Max.IndependentSlabGeometry (Point currentHeight mem_currentDomain)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The physical current–field pairing depends only on the horizontal coordinate. -/
def density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  i 0 * (e 0 - (3 / 2) * e 1 * (x ^ 2 + x ^ 3))

theorem density_continuous (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : Continuous (density i e) := by
  unfold density
  fun_prop

private theorem density_integrable (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    IntegrableOn (fun p : Point => density i e p.1) intersection := by
  apply (((density_continuous i e).comp continuous_fst).continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
  intro p hp
  obtain ⟨x, y, z⟩ := (mem_currentDomain p).mp hp.1
  have abs_x : |p.1| ≤ 1 := abs_le.mpr ⟨x.1.le, x.2⟩
  have squared := (sq_le_sq₀ (abs_nonneg p.1) (by norm_num : (0 : ℝ) ≤ 1)).mpr abs_x
  rw [sq_abs, one_pow] at squared
  have nonnegative : 0 ≤ currentHeight p.1 := sq_nonneg p.1
  have height_le : currentHeight p.1 ≤ 1 := squared
  have top : 1 + currentHeight p.1 ≤ (2 : ℝ) := by linarith only [height_le]
  exact ⟨Ioc_subset_Icc_self x, Ioc_subset_Icc_self y, nonnegative.trans z.1.le, z.2.trans top⟩

private def powerPrimitive (n : ℕ) (x : ℝ) : ℝ := x ^ (n + 1) / (n + 1 : ℝ)

private theorem powerPrimitive_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (powerPrimitive n) (x ^ n) x := by
  have nonzero : (n + 1 : ℝ) ≠ 0 := by positivity
  refine (((hasDerivAt_id x).pow (n + 1)).div_const (n + 1 : ℝ)).congr_deriv ?_
  simp [Nat.cast_add, nonzero]

/-- The polynomial branch work is an exact antiderivative difference. -/
theorem integral_polynomial (i a b c d l r : ℝ) :
    let primitive := fun x : ℝ =>
      a * (c * x + d * (x ^ 4 / 4)) -
        (3 / 2) * b * (c * (x ^ 3 / 3 + x ^ 4 / 4) + d * (x ^ 6 / 6 + x ^ 7 / 7))
    (∫ x in l..r, i * (a - (3 / 2) * b * (x ^ 2 + x ^ 3)) * (c + d * x ^ 3)) =
      i * (primitive r - primitive l) := by
  intro primitive
  have continuous_density : Continuous (fun x : ℝ =>
      i * (a - (3 / 2) * b * (x ^ 2 + x ^ 3)) * (c + d * x ^ 3)) := by fun_prop
  have derivative (x : ℝ) : HasDerivAt (fun y => i * primitive y)
      (i * (a - (3 / 2) * b * (x ^ 2 + x ^ 3)) * (c + d * x ^ 3)) x := by
    have linear := ((hasDerivAt_id x).const_mul c).add ((powerPrimitive_derivative 3 x).const_mul d)
    have low := ((powerPrimitive_derivative 2 x).add (powerPrimitive_derivative 3 x)).const_mul c
    have high := ((powerPrimitive_derivative 5 x).add (powerPrimitive_derivative 6 x)).const_mul d
    have polynomial := ((linear.const_mul a).sub ((low.add high).const_mul ((3 / 2) * b))).const_mul i
    have target := polynomial.congr_deriv
      (show _ = i * (a - (3 / 2) * b * (x ^ 2 + x ^ 3)) * (c + d * x ^ 3) by ring)
    apply target.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => by
      norm_num [primitive, powerPrimitive, Pi.add_apply, Pi.sub_apply])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x)
    (continuous_density.intervalIntegrable l r)]
  ring

/-- Exact exterior moments on the admitted current and field coordinates. -/
theorem retained_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∫ p in retained, ⟪current i p, field e p⟫_ℝ) =
      i 0 * ((329536816388505600 / 189151184349560832) * e 0 +
        (-141862920114687000 / 189151184349560832) * e 1) := by
  simp_rw [pairing_density]
  change (∫ p in retained, density i e p.1) = _
  have integrable := density_integrable i e
  rw [retained, setIntegral_union retained_disjoint retainedRight_measurable
    (integrable.mono_set inter_subset_left) (integrable.mono_set inter_subset_left),
    integral_retained_left (density i e) (density_continuous i e),
    integral_retained_right (density i e) (density_continuous i e)]
  have left_width (x : ℝ) : 1 - delta + x ^ 3 / 2 = (1 - delta) + (1 / 2) * x ^ 3 := by ring
  have right_width (x : ℝ) : 1 + delta - x ^ 3 / 2 = (1 + delta) + (-1 / 2) * x ^ 3 := by ring
  simp_rw [left_width, right_width, density]
  rw [integral_polynomial (i 0) (e 0) (e 1) (1 - delta) (1 / 2),
    integral_polynomial (i 0) (e 0) (e 1) (1 + delta) (-1 / 2)]
  norm_num [delta, stripLower, stripUpper]
  ring

/-- The stored-minus-full work is the negative of the actual omitted work. -/
theorem retained_residual (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∫ p in retained, ⟪current i p, field e p⟫_ℝ) -
      (∫ p in intersection, ⟪current i p, field e p⟫_ℝ) =
        -(∫ p in omittedStrip, ⟪current i p, field e p⟫_ℝ) := by
  simp_rw [pairing_density]
  change (∫ p in retained, density i e p.1) - (∫ p in intersection, density i e p.1) =
    -(∫ p in omittedStrip, density i e p.1)
  have inside : retained ⊆ intersection := by
    rw [intersection_partition.1]
    exact subset_union_left
  have integrable := density_integrable i e
  rw [intersection_partition.1, setIntegral_union intersection_partition.2 omittedStrip_measurable
    (integrable.mono_set inside) (integrable.mono_set inter_subset_left)]
  ring

end

end Max.NearTangentSlabMoments

/-- info: 'Max.NearTangentSlabMoments.retained_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabMoments.retained_action

/-- info: 'Max.NearTangentSlabMoments.retained_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabMoments.retained_residual
