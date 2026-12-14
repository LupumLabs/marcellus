import Navier.Stokes3Analytic.Pressure

/-! The capped Gevrey transport commutator in Fourier coefficients. -/

namespace Navier.Stokes3Analytic.GevreyTransport

open Bilinear

/-- The bounded multiplier used before passing to the full Gevrey weight. -/
noncomputable def cappedWeight (θ K : ℝ) (L : Lengths) (l : Mode) : ℝ :=
  Real.exp (θ * min ‖kappa L l‖ K)

noncomputable def weightedCoeff (θ K : ℝ) (L : Lengths) (w : Coeff) : Coeff :=
  fun l => (cappedWeight θ K L l : ℂ) • w l

noncomputable def commutator (θ K : ℝ) (L : Lengths) (z e : Coeff) : Coeff :=
  weightedCoeff θ K L (B L z e) - B L z (weightedCoeff θ K L e)

theorem norm_weightedCoeff (θ K : ℝ) (L : Lengths) (w : Coeff) (l : Mode) :
    ‖weightedCoeff θ K L w l‖ = cappedWeight θ K L l * ‖w l‖ := by
  have positive : 0 < cappedWeight θ K L l := Real.exp_pos _
  rw [weightedCoeff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos positive]

private theorem cappedFrequency_add_le {K : ℝ} (cap : 0 ≤ K) (L : Lengths) (p m : Mode) :
    min ‖kappa L (p + m)‖ K ≤ min ‖kappa L p‖ K + min ‖kappa L m‖ K := by
  rcases le_total K ‖kappa L p‖ with large | small
  · rw [min_eq_right large]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min (norm_nonneg _) cap))
  rcases le_total K ‖kappa L m‖ with large | small_m
  · rw [min_eq_right large]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min (norm_nonneg _) cap))
  rw [min_eq_left small, min_eq_left small_m]
  exact (min_le_left _ _).trans (norm_kappa_add_le L p m)

theorem cappedWeight_add_le {θ K : ℝ} (radius : 0 ≤ θ) (cap : 0 ≤ K)
    (L : Lengths) (p m : Mode) :
    cappedWeight θ K L (p + m) ≤ cappedWeight θ K L p * cappedWeight θ K L m := by
  unfold cappedWeight
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (cappedFrequency_add_le cap L p m) radius

theorem cappedWeight_le_weight {θ K : ℝ} (radius : 0 ≤ θ) (L : Lengths) (p : Mode) :
    cappedWeight θ K L p ≤ weight θ L p := by
  unfold cappedWeight weight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) radius)

private theorem exp_sub_le_mul_exp (x y : ℝ) :
    Real.exp x - Real.exp y ≤ (x - y) * Real.exp x := by
  have tangent := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (x - y))
    (Real.exp_pos x).le
  rw [← Real.exp_add, show -(x - y) + x = y by ring] at tangent
  linarith

private theorem abs_exp_sub_le {x y d b : ℝ} (distance : |x - y| ≤ d)
    (bound_x : x ≤ b) (bound_y : y ≤ b) :
    |Real.exp x - Real.exp y| ≤ d * Real.exp b := by
  have d_nonneg := (abs_nonneg _).trans distance
  have bounds := abs_sub_le_iff.mp distance
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact (exp_sub_le_mul_exp x y).trans
      (mul_le_mul bounds.1 (Real.exp_le_exp.mpr bound_x) (Real.exp_pos _).le d_nonneg)
  · exact (exp_sub_le_mul_exp y x).trans
      (mul_le_mul bounds.2 (Real.exp_le_exp.mpr bound_y) (Real.exp_pos _).le d_nonneg)

/-- Capping the frequency preserves the commutator estimate, including the factor `θ`. -/
theorem abs_cappedWeight_sub_le_cap {θ K : ℝ} (radius : 0 ≤ θ) (cap : 0 ≤ K)
    (L : Lengths) (p m : Mode) :
    |cappedWeight θ K L (p + m) - cappedWeight θ K L m| ≤
      θ * min ‖kappa L p‖ K * (cappedWeight θ K L p * cappedWeight θ K L m) := by
  have forward := cappedFrequency_add_le cap L p m
  have reverse := cappedFrequency_add_le cap L (-p) (p + m)
  rw [neg_add_cancel_left, kappa_neg, norm_neg] at reverse
  unfold cappedWeight
  rw [← Real.exp_add]
  refine abs_exp_sub_le ?_ ?_ ?_
  · rw [abs_sub_le_iff, ← mul_sub, ← mul_sub]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) radius,
      mul_le_mul_of_nonneg_left (by linarith) radius⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left forward radius
  · exact le_add_of_nonneg_left (mul_nonneg radius (le_min (norm_nonneg _) cap))

theorem abs_cappedWeight_sub_le {θ K : ℝ} (radius : 0 ≤ θ) (cap : 0 ≤ K)
    (L : Lengths) (p m : Mode) :
    |cappedWeight θ K L (p + m) - cappedWeight θ K L m| ≤
      θ * ‖kappa L p‖ * (weight θ L p * cappedWeight θ K L m) := by
  refine (abs_cappedWeight_sub_le_cap radius cap L p m).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) radius)
    (mul_le_mul_of_nonneg_right (cappedWeight_le_weight radius L p) (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mul_nonneg radius (norm_nonneg _))

private theorem convolve_eq_support_sum {L : Lengths} {z e : Coeff} (s : Finset Mode)
    (support : ∀ j ∉ s, z j = 0) (l : Mode) :
    convolve L z e l = ∑ j ∈ s, term L z e l (l - j) := by
  rw [convolve, ← (Equiv.subLeft l).tsum_eq]
  refine tsum_eq_sum fun j outside => ?_
  change term L z e l (l - j) = 0
  have cancel : l - (l - j) = j := by abel
  simp [term, dot, cancel, support j outside]

private theorem term_weighted_right (θ K : ℝ) (L : Lengths) (z e : Coeff) (l m : Mode) :
    term L z (weightedCoeff θ K L e) l m =
      (cappedWeight θ K L m : ℂ) • term L z e l m := by
  simp only [term, weightedCoeff, smul_smul]
  congr 1
  ring

private theorem leray_smul_sub (L : Lengths) (l : Mode) (c : ℂ)
    (x y : EuclideanSpace ℂ (Fin 3)) :
    c • leray L l x - leray L l y = leray L l (c • x - y) := by
  by_cases mean : l = 0
  · simp [leray, mean]
  · simp only [leray_eq_starProjection L mean, map_smul, map_sub]

/-- Only the centre needs finite support. Each term uses the actual Leray transport. -/
theorem commutator_eq_leray_sum (θ K : ℝ) {L : Lengths} {z e : Coeff} (s : Finset Mode)
    (support : ∀ j ∉ s, z j = 0) (l : Mode) :
    commutator θ K L z e l = leray L l (∑ j ∈ s,
      ((cappedWeight θ K L l - cappedWeight θ K L (l - j) : ℝ) : ℂ) •
        term L z e l (l - j)) := by
  change (cappedWeight θ K L l : ℂ) • leray L l (convolve L z e l) -
    leray L l (convolve L z (weightedCoeff θ K L e) l) = _
  simp only [convolve_eq_support_sum s support, term_weighted_right]
  rw [leray_smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply congrArg (leray L l)
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_sub, sub_smul]

/-- The commutator is bounded by the convolution of the centre moment and weighted derivative. -/
theorem norm_commutator_le {θ K : ℝ} (radius : 0 ≤ θ) (cap : 0 ≤ K)
    {L : Lengths} {z e : Coeff} (s : Finset Mode) (support : ∀ j ∉ s, z j = 0) (l : Mode) :
    ‖commutator θ K L z e l‖ ≤ θ * ∑ j ∈ s,
      (‖kappa L j‖ * weight θ L j * ‖z j‖) *
        (‖kappa L (l - j)‖ * cappedWeight θ K L (l - j) * ‖e (l - j)‖) := by
  rw [commutator_eq_leray_sum θ K s support, Finset.mul_sum]
  refine (norm_leray_le L l _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
  intro j _
  have add_cancel : j + (l - j) = l := by abel
  have sub_cancel : l - (l - j) = j := by abel
  have weight_bound := abs_cappedWeight_sub_le radius cap L j (l - j)
  have term_bound := norm_term_le L z e l (l - j)
  rw [add_cancel] at weight_bound
  rw [sub_cancel] at term_bound
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ _ := mul_le_mul weight_bound term_bound (norm_nonneg _)
      (mul_nonneg (mul_nonneg radius (norm_nonneg _))
        (mul_nonneg (weight_pos θ L j).le (Real.exp_pos _).le))
    _ = _ := by ring

private theorem aligned_weights (θ : ℝ) (L : Lengths) (p : Mode) :
    cappedWeight θ (2 * ‖kappa L p‖) L p = Real.exp (θ * ‖kappa L p‖) ∧
    cappedWeight θ (2 * ‖kappa L p‖) L (p + p) = Real.exp (θ * (2 * ‖kappa L p‖)) := by
  have doubled : ‖kappa L (p + p)‖ = 2 * ‖kappa L p‖ := by
    rw [kappa_add, ← two_smul ℝ, norm_smul]
    norm_num
  have below : ‖kappa L p‖ ≤ 2 * ‖kappa L p‖ := by linarith [norm_nonneg (kappa L p)]
  constructor
  · rw [cappedWeight, min_eq_left below]
  · rw [cappedWeight, doubled, min_self]

/-- Collinear Fourier modes give both signs even when the cap is fixed at twice one frequency. -/
theorem cappedWeight_difference_signs {θ : ℝ} (radius : 0 < θ) (L : Lengths)
    {p : Mode} (nonzero : p ≠ 0) :
    let K := 2 * ‖kappa L p‖
    cappedWeight θ K L (-p + (p + p)) - cappedWeight θ K L (p + p) < 0 ∧
      0 < cappedWeight θ K L (p + p) - cappedWeight θ K L p := by
  have frequency : 0 < ‖kappa L p‖ := norm_pos_iff.mpr
    fun zero => nonzero ((Pressure.kappa_eq_zero_iff L p).mp zero)
  have ⟨lower, upper⟩ := aligned_weights θ L p
  have cancel : -p + (p + p) = p := by abel
  have strict : Real.exp (θ * ‖kappa L p‖) < Real.exp (θ * (2 * ‖kappa L p‖)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) radius)
  dsimp
  rw [cancel, lower, upper]
  exact ⟨sub_neg.mpr strict, sub_pos.mpr strict⟩

/-- Removing the centre weight already fails for a single aligned pair of Fourier modes. -/
theorem centre_weight_is_necessary {θ : ℝ} (radius : 0 < θ) (L : Lengths)
    {p : Mode} (nonzero : p ≠ 0) :
    let K := 2 * ‖kappa L p‖
    θ * ‖kappa L p‖ * cappedWeight θ K L p <
      |cappedWeight θ K L (p + p) - cappedWeight θ K L p| := by
  have frequency : 0 < ‖kappa L p‖ := norm_pos_iff.mpr
    fun zero => nonzero ((Pressure.kappa_eq_zero_iff L p).mp zero)
  set x := θ * ‖kappa L p‖ with x_def
  have x_pos : 0 < x := mul_pos radius frequency
  have ⟨lower, upper⟩ := aligned_weights θ L p
  have double : θ * (2 * ‖kappa L p‖) = x + x := by dsimp [x]; ring
  dsimp
  rw [lower, upper, double, ← x_def, Real.exp_add]
  calc
    x * Real.exp x < (Real.exp x - 1) * Real.exp x :=
      mul_lt_mul_of_pos_right (by linarith [Real.add_one_lt_exp x_pos.ne']) (Real.exp_pos x)
    _ = Real.exp x * Real.exp x - Real.exp x := by ring
    _ ≤ |Real.exp x * Real.exp x - Real.exp x| := le_abs_self _

/-- The uniform numerical coefficient of the scalar commutator estimate is sharp. -/
theorem no_smaller_uniform_constant {c : ℝ} (nonneg : 0 ≤ c) (smaller : c < 1)
    (L : Lengths) {p : Mode} (nonzero : p ≠ 0) :
    ∃ θ > 0, let K := 2 * ‖kappa L p‖
      c * (θ * ‖kappa L p‖ * (weight θ L p * cappedWeight θ K L p)) <
        |cappedWeight θ K L (p + p) - cappedWeight θ K L p| := by
  have frequency : 0 < ‖kappa L p‖ := norm_pos_iff.mpr
    fun zero => nonzero ((Pressure.kappa_eq_zero_iff L p).mp zero)
  let x := (1 - c) / 2
  have x_pos : 0 < x := by dsimp [x]; linarith
  have x_small : x < 1 := by dsimp [x]; linarith
  let θ := x / ‖kappa L p‖
  have scaled : θ * ‖kappa L p‖ = x := div_mul_cancel₀ _ frequency.ne'
  have double : θ * (2 * ‖kappa L p‖) = x + x := by linarith [scaled]
  have weighted : c * Real.exp x < 1 := by
    calc
      c * Real.exp x ≤ c * (1 / (1 - x)) :=
        mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval x_pos.le x_small) nonneg
      _ = c / (1 - x) := mul_one_div _ _
      _ < 1 := (div_lt_iff₀ (by linarith)).mpr (by dsimp [x]; linarith)
  have comparison : c * x * Real.exp x < Real.exp x - 1 := by
    have below := mul_lt_mul_of_pos_right weighted x_pos
    nlinarith [Real.add_one_le_exp x]
  have ⟨lower, upper⟩ := aligned_weights θ L p
  refine ⟨θ, div_pos x_pos frequency, ?_⟩
  dsimp only
  rw [lower, upper, weight, double, scaled, Real.exp_add]
  calc
    c * (x * (Real.exp x * Real.exp x)) = (c * x * Real.exp x) * Real.exp x := by ring
    _ < (Real.exp x - 1) * Real.exp x := mul_lt_mul_of_pos_right comparison (Real.exp_pos x)
    _ = Real.exp x * Real.exp x - Real.exp x := by ring
    _ ≤ |Real.exp x * Real.exp x - Real.exp x| := le_abs_self _

end Navier.Stokes3Analytic.GevreyTransport

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.norm_weightedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.norm_weightedCoeff

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.cappedWeight_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.cappedWeight_add_le

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.cappedWeight_le_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.cappedWeight_le_weight

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.abs_cappedWeight_sub_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.abs_cappedWeight_sub_le_cap

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.abs_cappedWeight_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.abs_cappedWeight_sub_le

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.commutator_eq_leray_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.commutator_eq_leray_sum

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.norm_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.norm_commutator_le

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.cappedWeight_difference_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.cappedWeight_difference_signs

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.centre_weight_is_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.centre_weight_is_necessary

/-- info: 'Navier.Stokes3Analytic.GevreyTransport.no_smaller_uniform_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransport.no_smaller_uniform_constant
