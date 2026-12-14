import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.LandedStop
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Contact

/-! # Separability of the landed examples

The landed interior stop (`LandedStop.landed_stop_kink`) uses three cells whose action has the cross
term `2 b(x₁) v₁ v₂` with `b(1/2) = 10/9`, so it is not separable diagonal. The landed irrational
contact (`Contact.irrational_contact`) is separable diagonal, and its optimal ordinate
`(5 - 2√2)/4` is an irrational root of `16 y² - 40 y + 17`: algebraic of degree two. For the
separable action `x₁'² + x₂'²` on the unit square the horizontal segment from `(1/4, 1/2)` to
`(3/4, 1/2)` on `[1/4, 3/4]` is a minimizer whose second coordinate has zero rate throughout, inside
the open square: `∫ x₁'² ≥ (Δx₁)²/(t₁ - t₀)` by `integral_defect`.
-/

open Set MeasureTheory

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord action)

noncomputable section

/-- Headline. The action of the landed interior-stop cells is not of the form
`a(x₁) v₁² + c(x₂) v₂²` on the unit square. -/
theorem landed_stop_not_separable :
    ¬ ∃ a c : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      action StopCalibration.LandedStop.landedCells x v = a x.1 * v.1 ^ 2 + c x.2 * v.2 ^ 2 := by
  rintro ⟨a, c, h⟩
  have m : ((1 / 2, 1 / 2) : Coord) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have e₁ := h _ m (1, 1)
  have e₂ := h _ m (1, -1)
  rw [StopCalibration.LandedStop.landed_action_eq m.1] at e₁ e₂
  simp only [StopCalibration.form, StopCalibration.Interior.ib,
    StopCalibration.Interior.weight_half] at e₁ e₂
  linarith

/-- Headline. The two landed contact cells have the separable diagonal action
`v₁²/8 + v₂²/(24 (2 - x₂))` on the unit square, and the optimal contact ordinate is an irrational
root of `16 y² - 40 y + 17`. -/
theorem contact_algebraic :
    (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      action StopCalibration.Contact.contactCells x v =
        (fun _ => (1 : ℝ) / 8) x.1 * v.1 ^ 2 + (fun y => 1 / (24 * (2 - y))) x.2 * v.2 ^ 2) ∧
    16 * ((5 - 2 * Real.sqrt 2) / 4) ^ 2 - 40 * ((5 - 2 * Real.sqrt 2) / 4) + 17 = 0 ∧
    Irrational ((5 - 2 * Real.sqrt 2) / 4) := by
  refine ⟨fun x hx v => ?_, ?_, StopCalibration.Contact.contact_irrational⟩
  · rw [StopCalibration.Contact.contact_action (by linarith [hx.2.2])]
    have : (2 - x.2) ≠ 0 := by linarith [hx.2.2]
    field_simp
  · have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [s]

/-- Headline (an interior pause of a separable minimizer). Let `r₀(t) = (t, 1/2)`. On
`[1/4, 3/4]` its coordinates are absolutely continuous with rates `1` and `0`, it lies in the open
unit square, and its action `∫ x₁'² + x₂'²` is at most that of every path with absolutely
continuous coordinates in the closed unit square, forward rates, integrable action and the ends
of `r₀`. -/
theorem separable_interior_pause :
    let r₀ : ℝ → Coord := fun t => (t, 1 / 2)
    AbsolutelyContinuousOnInterval (fun t => (r₀ t).1) (1 / 4) (3 / 4) ∧
    AbsolutelyContinuousOnInterval (fun t => (r₀ t).2) (1 / 4) (3 / 4) ∧
    (∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), r₀ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      deriv (fun s => (r₀ s).1) t = 1 ∧ deriv (fun s => (r₀ s).2) t = 0) ∧
    ∀ r : ℝ → Coord, AbsolutelyContinuousOnInterval (fun t => (r t).1) (1 / 4) (3 / 4) →
      AbsolutelyContinuousOnInterval (fun t => (r t).2) (1 / 4) (3 / 4) →
      (∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      (∀ᵐ t ∂volume.restrict (Ioc (1 / 4 : ℝ) (3 / 4)),
        0 ≤ deriv (fun s => (r s).1) t ∧ 0 ≤ deriv (fun s => (r s).2) t) →
      IntegrableOn (fun t => deriv (fun s => (r s).1) t ^ 2 + deriv (fun s => (r s).2) t ^ 2)
        (Ioc (1 / 4 : ℝ) (3 / 4)) →
      r (1 / 4) = r₀ (1 / 4) → r (3 / 4) = r₀ (3 / 4) →
      ∫ t in (1 / 4 : ℝ)..(3 / 4), (deriv (fun s => (r₀ s).1) t ^ 2 +
          deriv (fun s => (r₀ s).2) t ^ 2) ≤
        ∫ t in (1 / 4 : ℝ)..(3 / 4), (deriv (fun s => (r s).1) t ^ 2 +
          deriv (fun s => (r s).2) t ^ 2) := by
  intro r₀
  have d₁ (t : ℝ) : deriv (fun s => (r₀ s).1) t = 1 := by simp [r₀]
  have d₂ (t : ℝ) : deriv (fun s => (r₀ s).2) t = 0 := by simp [r₀]
  refine ⟨?_, ?_, fun t ht => ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num,
    by norm_num⟩, d₁ t, d₂ t⟩, fun r a₁ a₂ _ _ fin e₀ e₁ => ?_⟩
  · exact (ContDiff.contDiffOn (by fun_prop)).absolutelyContinuousOnInterval
  · exact (ContDiff.contDiffOn (by fun_prop)).absolutelyContinuousOnInterval
  have le : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have sq₁ :
      IntervalIntegrable (fun t => deriv (fun u => (r u).1) t ^ 2) volume (1 / 4) (3 / 4) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le]
    refine fin.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (deriv (fun u => (r u).2) t)]
  have sq₂ :
      IntervalIntegrable (fun t => deriv (fun u => (r u).2) t ^ 2) volume (1 / 4) (3 / 4) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le]
    refine fin.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (deriv (fun u => (r u).1) t)]
  have D := StopCalibration.integral_defect 1 a₁ sq₁
  have f₀ : (r (1 / 4)).1 = 1 / 4 := by rw [e₀]
  have f₁ : (r (3 / 4)).1 = 3 / 4 := by rw [e₁]
  rw [f₀, f₁] at D
  have n₁ : 0 ≤ ∫ t in (1 / 4 : ℝ)..(3 / 4), (deriv (fun u => (r u).1) t - 1) ^ 2 :=
    intervalIntegral.integral_nonneg le fun t _ => sq_nonneg _
  have n₂ : 0 ≤ ∫ t in (1 / 4 : ℝ)..(3 / 4), deriv (fun u => (r u).2) t ^ 2 :=
    intervalIntegral.integral_nonneg le fun t _ => sq_nonneg _
  rw [intervalIntegral.integral_add sq₁ sq₂]
  simp only [d₁, d₂, intervalIntegral.integral_const, smul_eq_mul]
  linarith

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.landed_stop_not_separable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms landed_stop_not_separable

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.contact_algebraic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contact_algebraic

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.separable_interior_pause'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separable_interior_pause

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
