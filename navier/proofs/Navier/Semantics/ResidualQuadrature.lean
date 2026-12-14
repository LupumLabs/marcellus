import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Absolute residual budgets from endpoint values and bounded curvature. -/

namespace Navier.Semantics.ResidualQuadrature

open Set
open scoped NNReal

noncomputable section

def envelope (left right h : ℝ) (curvature : ℝ≥0) (t : ℝ) : ℝ :=
  (1 - t / h) * |left| + t / h * |right| + curvature / 2 * t * (h - t)

private theorem chord_upper {f f' f'' : ℝ → ℝ} {h M : ℝ} (duration : 0 < h)
    (continuous : ContinuousOn f (Icc 0 h))
    (first : ∀ t ∈ Ioo 0 h, HasDerivAt f (f' t) t)
    (second : ∀ t ∈ Ioo 0 h, HasDerivAt f' (f'' t) t)
    (curvature : ∀ t ∈ Ioo 0 h, -M ≤ f'' t)
    {t : ℝ} (time : t ∈ Icc 0 h) :
    f t ≤ (1 - t / h) * f 0 + t / h * f h + M / 2 * t * (h - t) := by
  let g u := f u + M / 2 * u ^ 2
  have convex : ConvexOn ℝ (Icc 0 h) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun u => f' u + M * u)
      (f'' := fun u => f'' u + M) (convex_Icc _ _)
      (continuous.add ((continuous_const.mul (continuous_id.pow 2)).continuousOn))
    · intro u hu
      rw [interior_Icc] at hu ⊢
      have derivative : HasDerivAt g (f' u + M * u) u := by
        convert! (first u hu).add (((hasDerivAt_id u).pow 2).const_mul (M / 2)) using 1
        simp
        ring
      exact derivative.hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu ⊢
      convert! ((second u hu).add ((hasDerivAt_id u).const_mul M)).hasDerivWithinAt
        (s := Ioo 0 h) using 1
      simp
    · intro u hu
      rw [interior_Icc] at hu
      linarith [curvature u hu]
  have weights : 0 ≤ 1 - t / h := sub_nonneg.mpr ((div_le_one duration).mpr time.2)
  have bound := convex.2 ⟨le_rfl, duration.le⟩ ⟨duration.le, le_rfl⟩
    weights (div_nonneg time.1 duration.le) (show 1 - t / h + t / h = 1 by ring)
  have point : (1 - t / h) • (0 : ℝ) + (t / h) • h = t := by
    simp [smul_eq_mul, duration.ne']
  rw [point] at bound
  dsimp [g] at bound
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at bound
  have identity : t / h * (f h + M / 2 * h ^ 2) = t / h * f h + M / 2 * t * h := by
    field_simp
  rw [identity] at bound
  nlinarith

/-- The absolute value need not be differentiable, even when the residual is smooth. -/
theorem abs_le_envelope {f f' f'' : ℝ → ℝ} {h : ℝ} (curvature : ℝ≥0)
    (duration : 0 < h) (continuous : ContinuousOn f (Icc 0 h))
    (first : ∀ t ∈ Ioo 0 h, HasDerivAt f (f' t) t)
    (second : ∀ t ∈ Ioo 0 h, HasDerivAt f' (f'' t) t)
    (bound : ∀ t ∈ Ioo 0 h, |f'' t| ≤ curvature)
    {t : ℝ} (time : t ∈ Icc 0 h) :
    |f t| ≤ envelope (f 0) (f h) h curvature t := by
  have left : 0 ≤ 1 - t / h := sub_nonneg.mpr ((div_le_one duration).mpr time.2)
  have right : 0 ≤ t / h := div_nonneg time.1 duration.le
  have upper := chord_upper duration continuous first second
    (fun u hu => (abs_le.mp (bound u hu)).1) time
  have lower := chord_upper (M := curvature) duration continuous.neg (fun u hu => (first u hu).neg)
    (fun u hu => (second u hu).neg) (fun u hu => by
      have := (abs_le.mp (bound u hu)).2
      linarith) time
  apply abs_le.mpr
  constructor
  · have a := mul_le_mul_of_nonneg_left (neg_le_abs (f 0)) left
    have b := mul_le_mul_of_nonneg_left (neg_le_abs (f h)) right
    dsimp [envelope]
    linarith
  · have a := mul_le_mul_of_nonneg_left (le_abs_self (f 0)) left
    have b := mul_le_mul_of_nonneg_left (le_abs_self (f h)) right
    dsimp [envelope]
    linarith

theorem envelope_continuous (left right h : ℝ) (curvature : ℝ≥0) :
    Continuous (envelope left right h curvature) := by
  unfold envelope
  fun_prop

theorem envelope_nonneg (left right : ℝ) {h t : ℝ} (curvature : ℝ≥0)
    (duration : 0 < h) (time : t ∈ Icc 0 h) :
    0 ≤ envelope left right h curvature t := by
  have weight : 0 ≤ 1 - t / h := sub_nonneg.mpr ((div_le_one duration).mpr time.2)
  exact add_nonneg (add_nonneg (mul_nonneg weight (abs_nonneg _))
    (mul_nonneg (div_nonneg time.1 duration.le) (abs_nonneg _)))
    (mul_nonneg (mul_nonneg (by positivity) time.1) (sub_nonneg.mpr time.2))

def budget (left right h : ℝ) (curvature : ℝ≥0) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, envelope left right h curvature u

theorem budget_zero (left right h : ℝ) (curvature : ℝ≥0) :
    budget left right h curvature 0 = 0 := by simp [budget]

theorem budget_derivative (left right h : ℝ) (curvature : ℝ≥0) (t : ℝ) :
    HasDerivAt (budget left right h curvature) (envelope left right h curvature t) t := by
  have continuous := envelope_continuous left right h curvature
  exact intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable 0 t)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

theorem budget_continuous (left right h : ℝ) (curvature : ℝ≥0) :
    Continuous (budget left right h curvature) :=
  continuous_iff_continuousAt.mpr fun t => (budget_derivative left right h curvature t).continuousAt

theorem budget_endpoint (left right : ℝ) {h : ℝ} (curvature : ℝ≥0) (duration : 0 ≤ h) :
    budget left right h curvature h = h / 2 * (|left| + |right|) + h ^ 3 * curvature / 12 := by
  rcases duration.eq_or_lt with zero | positive
  · subst h
    simp [budget]
  have identity : envelope left right h curvature = fun t =>
      |left| + ((|right| - |left|) / h + curvature * h / 2) * t - curvature / 2 * t ^ 2 := by
    funext t
    dsimp [envelope]
    ring
  rw [budget, identity, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · simp only [sub_zero, zero_pow (by decide : 3 ≠ 0), smul_eq_mul]
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem budget_mono (left right : ℝ) {h : ℝ} (curvature : ℝ≥0) (duration : 0 < h) :
    MonotoneOn (budget left right h curvature) (Icc 0 h) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (budget_continuous left right h curvature).continuousOn
  · intro t ht
    exact (budget_derivative left right h curvature t).hasDerivWithinAt
  · intro t ht
    exact envelope_nonneg left right curvature duration (interior_subset ht)

/-- Every prefix uses the same endpoint envelope; the endpoint cap also bounds the whole segment. -/
theorem integral_abs_le_budget {f f' f'' : ℝ → ℝ} {h t : ℝ} (curvature : ℝ≥0)
    (duration : 0 < h) (continuous : ContinuousOn f (Icc 0 h))
    (first : ∀ u ∈ Ioo 0 h, HasDerivAt f (f' u) u)
    (second : ∀ u ∈ Ioo 0 h, HasDerivAt f' (f'' u) u)
    (bound : ∀ u ∈ Ioo 0 h, |f'' u| ≤ curvature)
    (time : t ∈ Icc 0 h) :
    (∫ u in (0 : ℝ)..t, |f u|) ≤ budget (f 0) (f h) h curvature t := by
  apply intervalIntegral.integral_mono_on time.1
    ((continuous.abs.mono (Icc_subset_Icc_right time.2)).intervalIntegrable_of_Icc time.1)
    ((envelope_continuous _ _ _ _).intervalIntegrable 0 t)
  intro u hu
  exact abs_le_envelope curvature duration continuous first second bound
    ⟨hu.1, hu.2.trans time.2⟩

end
end Navier.Semantics.ResidualQuadrature

/-- info: 'Navier.Semantics.ResidualQuadrature.abs_le_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualQuadrature.abs_le_envelope

/-- info: 'Navier.Semantics.ResidualQuadrature.budget_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualQuadrature.budget_derivative

/-- info: 'Navier.Semantics.ResidualQuadrature.budget_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualQuadrature.budget_endpoint

/-- info: 'Navier.Semantics.ResidualQuadrature.budget_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualQuadrature.budget_mono

/-- info: 'Navier.Semantics.ResidualQuadrature.integral_abs_le_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualQuadrature.integral_abs_le_budget
