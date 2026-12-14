import Navier.Analysis.ShearEqualWeight

/-!
#. Factored equal-weight loss and one-sided phase control

The local comparisons retain one exact intercept and slope. Only the
complementary estimate may use independent lower enclosures for them.
The coefficient d here includes the amplitude factor ε³.
-/

namespace Navier.Shear.Nonlinear.Crossover.EqualWeight

open Real Set Support

set_option autoImplicit false
noncomputable section

variable {P : Set (ℂ × ℂ)} {V b c C β ρ d a B H u q : ℝ} {F Λ R : ℝ → ℝ}

/-- The supplied scalar profile is an upper bound for every local phase
and a lower trial for at least one. Its loss coefficient is bounded
directly, without dividing by u at the pure endpoint. -/
theorem of_factored (bounds : Bounds P 1) (pure : (0,V) ∈ pairs P) (hv : 0 < V)
    (loss : 0 < c) (cost : 0 < C) (margin : 0 < β) (chart : ρ ∈ Ioc (0 : ℝ) 1)
    (factor : ∀ u ∈ Icc (0 : ℝ) ρ, F u = V+b*u-Λ u*u^2)
    (control : ∀ u ∈ Icc (0 : ℝ) ρ, Λ u ∈ Icc c C)
    (phase : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → ‖A‖^2 ≤ ρ →
      squared P 1 A D ≤ F (‖A‖^2))
    (away : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → ρ < ‖A‖^2 →
      squared P 1 A D + β*(‖A‖^2)^2 ≤ V+b*‖A‖^2)
    (trial : ∀ u ∈ Ioc (0 : ℝ) ρ, ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧
      ‖A‖^2 = u ∧ F u ≤ squared P 1 A D) :
    EqualWeight P V b (min c β) C ρ := by
  refine ⟨bounds, pure, hv, lt_min loss margin, cost, chart, ?_, ?_⟩
  · intro A D unit
    rcases le_or_gt (‖A‖^2) ρ with inside | outside
    · have hu : ‖A‖^2 ∈ Icc (0 : ℝ) ρ := ⟨sq_nonneg _, inside⟩
      have cap := (phase A D unit inside).trans_eq (factor _ hu)
      have bound := (min_le_left c β).trans (control _ hu).1
      linarith only [cap, mul_le_mul_of_nonneg_right bound (sq_nonneg (‖A‖^2))]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_right c β)
      (sq_nonneg (‖A‖^2))) _).trans (away A D unit outside)
  intro u hu
  obtain ⟨A, D, unit, eq, lower⟩ := trial _ hu
  have h : u ∈ Icc (0 : ℝ) ρ := ⟨hu.1.le, hu.2⟩
  rw [factor _ h] at lower
  exact ⟨_, _, unit, eq, (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (control _ h).2 (sq_nonneg u)) _).trans lower⟩

/-- A one-sided bound with a phase factor q suffices even at q = 0. -/
theorem phase_control {m f : ℝ} (hd : 0 ≤ d) (hu : u ≤ ρ) (hq : 0 ≤ q)
    (budget : H ≤ 4*d*√(1-ρ)) (error : m-f + 4*d*√(1-u)*q ≤ H*q) :
    m ≤ f := by
  have upper := budget.trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (sub_le_sub_left hu 1)) (by positivity))
  linarith only [error, mul_le_mul_of_nonneg_right upper hq]

/-- Exact removal of the resonant cubic from the tangent. -/
theorem cubic_factor (hu : u ≤ 1) (d : ℝ) :
    2*d*u*(1-√(1-u)) = 2*d/(1+√(1-u))*u^2 := by
  rw [div_mul_eq_mul_div, eq_div_iff (show 1+√(1-u) ≠ 0 by positivity)]
  linear_combination -2*d*u * sq_sqrt (sub_nonneg.mpr hu)

theorem cubic_cost (hd : 0 ≤ d) (hu : u ∈ Icc (0 : ℝ) ρ) :
    2*d/(1+√(1-u)) ∈ Icc d (2*d/(1+√(1-ρ))) := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hi : √(1-u) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith only [hu.1])
    linarith only [mul_le_mul_of_nonneg_left hi hd]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add_right (sqrt_le_sqrt (sub_le_sub_left hu.2 1)) _)

/-- The residual R already has the intercept, linear term, and cubic
profile removed. Its bounds can have different signs and sizes. -/
theorem of_residual (bounds : Bounds P 1) (pure : (0,V) ∈ pairs P) (hv : 0 < V)
    (drive : 0 < d) (ha : 0 ≤ a) (small : B < d) (margin : 0 < β)
    (chart : ρ ∈ Ioc (0 : ℝ) 1) (budget : H ≤ 4*d*√(1-ρ))
    (factor : ∀ u ∈ Icc (0 : ℝ) ρ,
      F u = V+(b-2*d)*u+2*d*u*√(1-u)+R u*u^2)
    (error : ∀ u ∈ Icc (0 : ℝ) ρ, R u ∈ Icc (-a) B)
    (phase : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → ‖A‖^2 ≤ ρ → ∃ q : ℝ, 0 ≤ q ∧
      squared P 1 A D - F (‖A‖^2) + 4*d*√(1-‖A‖^2)*q ≤ H*q)
    (away : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → ρ < ‖A‖^2 →
      squared P 1 A D + β*(‖A‖^2)^2 ≤ V+b*‖A‖^2)
    (trial : ∀ u ∈ Ioc (0 : ℝ) ρ, ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧
      ‖A‖^2 = u ∧ F u ≤ squared P 1 A D) :
    EqualWeight P V b (min (d-B) β) (2*d/(1+√(1-ρ))+a) ρ := by
  refine of_factored (Λ := fun u => 2*d/(1+√(1-u))-R u)
    bounds pure hv (sub_pos.mpr small) (by positivity) margin chart ?_ ?_ ?_ away trial
  · intro u hu
    linear_combination factor u hu - cubic_factor (hu.2.trans chart.2) d
  · intro u hu
    have co := cubic_cost drive.le hu
    have e := error u hu
    exact ⟨sub_le_sub co.1 e.2, by linarith only [co.2, e.1]⟩
  intro A D unit inside
  obtain ⟨q, hq, e⟩ := phase A D unit inside
  exact phase_control drive.le inside hq budget e

/-- Independent enclosures can cover the remote region. An absolute
loss at the left boundary pays for the remaining uncertainty there. -/
theorem remote {s v₀ b₀ δ : ℝ} (hv : v₀ ≤ V) (hb : b₀ ≤ b)
    (hr : 0 ≤ ρ) (hu : ρ ≤ u) (margin : β ≤ c)
    (paid : δ ≤ (c-β)*ρ^2) (upper : s + c*u^2 ≤ v₀+b₀*u+δ) :
    s + β*u^2 ≤ V+b*u := by
  have budget := paid.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr hu 2) (sub_nonneg.mpr margin))
  linarith only [hv, budget, upper, mul_le_mul_of_nonneg_right hb (hr.trans hu)]

/-- An interval on the threshold is a consequence of the common
tangent. Both inequalities here use enclosing data only. -/
theorem enclosure {lo hi v₀ v₁ b₀ b₁ : ℝ} (g : EqualWeight P V b c C ρ)
    (hv : V ∈ Icc v₀ v₁) (hb : b ∈ Icc b₀ b₁)
    (left : 1 ≤ lo) (order : lo ≤ hi)
    (low : (lo-1)*v₁ ≤ b₀) (high : b₁ ≤ (hi-1)*v₀) :
    1+b/V ∈ Icc lo hi := by
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ g.positive]
    exact (mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr left)).trans (low.trans hb.1)
  rw [← le_sub_iff_add_le', div_le_iff₀ g.positive]
  exact (hb.2.trans high).trans (mul_le_mul_of_nonneg_left hv.1
    (sub_nonneg.mpr (left.trans order)))

end
end Navier.Shear.Nonlinear.Crossover.EqualWeight

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.of_factored' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.of_factored

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.phase_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.phase_control

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.cubic_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.cubic_factor

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.cubic_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.cubic_cost

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.of_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.of_residual

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.remote' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.remote

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.enclosure
