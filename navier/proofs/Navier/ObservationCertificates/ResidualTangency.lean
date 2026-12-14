import Navier.ObservationCertificates.ResidualMemory
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A finite bridge and a non-hit tail certify the signed endpoint of the
same stationary law. The separation bound is an explicit input. -/

namespace Navier.ObservationCertificates.ResidualTangency

set_option autoImplicit false

noncomputable section

def phaseGap (rotation target : Circle) (n : ℕ) : ℝ :=
  1 - (((rotation ^ n : Circle) : ℂ) * starRingEnd ℂ (target : ℂ)).re

theorem phaseGap_eq_half_norm_sq (rotation target : Circle) (n : ℕ) :
    phaseGap rotation target n = ‖((rotation ^ n : Circle) : ℂ) - (target : ℂ)‖ ^ 2 / 2 := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
    Circle.norm_coe, Circle.norm_coe]
  unfold phaseGap
  ring

theorem power_gap_of_chord {rotation target : Circle} {n exponent : ℕ} {constant : ℝ}
    (constant_nonneg : 0 ≤ constant)
    (chord : constant / ((n : ℝ) + 1) ^ exponent ≤
      ‖((rotation ^ n : Circle) : ℂ) - (target : ℂ)‖) :
    (constant ^ 2 / 2) / ((n : ℝ) + 1) ^ (2 * exponent) ≤ phaseGap rotation target n := by
  rw [phaseGap_eq_half_norm_sq, Nat.mul_comm 2 exponent, pow_mul]
  calc
    _ = (constant / ((n : ℝ) + 1) ^ exponent) ^ 2 / 2 := by rw [div_pow, div_right_comm]
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) chord 2) (by norm_num)

theorem no_positive_hit_of_torsion_target {rotation target : Circle}
    (infinite : ¬ IsOfFinOrder rotation) (torsion : IsOfFinOrder target)
    {n : ℕ} (positive : 0 < n) : rotation ^ n ≠ target := by
  intro hit
  obtain ⟨period, period_pos, equal⟩ := torsion.exists_pow_eq_one
  apply infinite
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨n * period, Nat.mul_pos positive period_pos, by rw [pow_mul, hit, equal]⟩

/-- Infinite order proves coverage once an exact hit has been found. -/
theorem hit_iff_index {rotation target : Circle} (infinite : ¬ IsOfFinOrder rotation)
    {hit n : ℕ} (equal : rotation ^ hit = target) : rotation ^ n = target ↔ n = hit := by
  rw [← equal]
  exact ⟨fun h => (injective_pow_iff_not_isOfFinOrder.mpr infinite) h, fun h => congrArg (rotation ^ ·) h⟩

def envelope (scale ratio : ℝ) (degree n : ℕ) : ℝ :=
  scale * ((n : ℝ) + 1) ^ degree * ratio ^ n

/-- Its consecutive multiplier can only decrease after the checked start. -/
theorem envelope_le_of_ratio {scale ratio : ℝ} {degree start n : ℕ}
    (scale_nonneg : 0 ≤ scale) (ratio_nonneg : 0 ≤ ratio) (hn : start ≤ n)
    (step : ratio * (((start : ℝ) + 2) / ((start : ℝ) + 1)) ^ degree ≤ 1) :
    envelope scale ratio degree n ≤ envelope scale ratio degree start := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have ordered : (start : ℝ) ≤ n := Nat.cast_le.mpr hn
    have ratios : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤ ((start : ℝ) + 2) / ((start : ℝ) + 1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    have multiplier : ratio * (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ degree ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratios _) ratio_nonneg).trans step
    calc
      envelope scale ratio degree (n + 1) =
          envelope scale ratio degree n * (ratio * (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ degree) := by
        simp only [envelope, Nat.cast_add, Nat.cast_one, pow_succ ratio, div_pow]
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
        field_simp
      _ ≤ envelope scale ratio degree n := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left multiplier
          (show 0 ≤ envelope scale ratio degree n by unfold envelope; positivity)
      _ ≤ _ := ih

/-- The error is bounded in units of the positive dominant radius. Source
identity supplies this premise on the same sequence used by the prefix. -/
structure Decomposition (source : ℕ → ℝ) where
  rotation : Circle
  target : Circle
  transient : ℕ
  amplitude : ℝ
  radius : ℝ
  scale : ℝ
  ratio : ℝ
  degree : ℕ
  amplitude_pos : 0 < amplitude
  radius_pos : 0 < radius
  scale_nonneg : 0 ≤ scale
  ratio_nonneg : 0 ≤ ratio
  error : ∀ n, transient ≤ n →
    |source n - radius ^ n * (amplitude * phaseGap rotation target n)| ≤
      radius ^ n * envelope scale ratio degree n

/-- Add the gap exponent to the remainder degree before propagating a
comparison. The gap bound itself can come from a finite block or a tail. -/
theorem Decomposition.nonnegative_of_gap {source : ℕ → ℝ} (model : Decomposition source)
    {start n power : ℕ} {constant : ℝ} (transient : model.transient ≤ start) (hn : start ≤ n)
    (gap : constant / ((n : ℝ) + 1) ^ power ≤ phaseGap model.rotation model.target n)
    (initial : envelope model.scale model.ratio (model.degree + power) start ≤
      model.amplitude * constant)
    (step : model.ratio * (((start : ℝ) + 2) / ((start : ℝ) + 1)) ^ (model.degree + power) ≤ 1) :
    0 ≤ source n := by
  have h := (envelope_le_of_ratio model.scale_nonneg model.ratio_nonneg hn step).trans initial
  have split : envelope model.scale model.ratio (model.degree + power) n =
      envelope model.scale model.ratio model.degree n * ((n : ℝ) + 1) ^ power := by
    simp only [envelope, pow_add]
    ring
  rw [split, ← le_div_iff₀ (by positivity), mul_div_assoc] at h
  have bound := h.trans (mul_le_mul_of_nonneg_left gap model.amplitude_pos.le)
  have scaled := mul_le_mul_of_nonneg_left bound (pow_nonneg model.radius_pos.le n)
  have lower := (abs_le.mp (model.error n (transient.trans hn))).1
  linarith only [scaled, lower]

/-- The bridge covers `[entry, stop)`. The tail closes the domain only if
it starts by `stop`, with every excluded contact in that tail checked. -/
theorem nonnegative_of_cover {source : ℕ → ℝ} {rotation target : Circle} {entry stop tail : ℕ}
    (joined : tail ≤ stop)
    (early_sign : ∀ n, 0 < n → n < entry → 0 ≤ source n)
    (bridge : ∀ n, entry ≤ n → n < stop → 0 ≤ source n)
    (nonhit : ∀ n, tail ≤ n → rotation ^ n ≠ target → 0 ≤ source n)
    (hit : ∀ n, 0 < n → tail ≤ n → rotation ^ n = target → 0 ≤ source n) :
    ∀ n, 0 < n → 0 ≤ source n := by
  intro n hn
  rcases lt_or_ge n entry with early | later
  · exact early_sign n hn early
  rcases lt_or_ge n stop with finite | infinite
  · exact bridge n later finite
  by_cases contact : rotation ^ n = target
  · exact hit n hn (joined.trans infinite) contact
  · exact nonhit n (joined.trans infinite) contact

section Stationary

open ProjectedRate ResidualMemory

variable {S : Type*} [Fintype S] (law : StationaryKernel S)

/-- Positive slack is measured against the exact shifted Poisson endpoint. -/
def slack (primal dual : S → ℝ) (n : ℕ) : ℝ :=
  pairing law dual (action law primal) - pairing law dual (power law n (action law primal))

theorem budget_iff_slack_nonnegative {residual primal dual : S → ℝ}
    (adjoint : StationaryAdjoint law) (hp : law.IsPoissonWitness residual primal)
    (hd : adjoint.backward.IsPoissonWitness residual dual) {n : ℕ} (hn : 0 < n) :
    normalizedVariance law residual n ≤ law.varianceRate primal ↔ 0 ≤ slack law primal dual n := by
  rw [dual_endpoint law adjoint hp hd hn]
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold slack
  rw [add_le_iff_nonpos_right, div_le_iff₀ hpos, zero_mul]
  constructor <;> intro h <;> linarith only [h]

theorem budget_of_cover {residual primal dual : S → ℝ}
    (adjoint : StationaryAdjoint law) (hp : law.IsPoissonWitness residual primal)
    (hd : adjoint.backward.IsPoissonWitness residual dual) {rotation target : Circle}
    {entry stop tail : ℕ} (joined : tail ≤ stop)
    (early_sign : ∀ n, 0 < n → n < entry → 0 ≤ slack law primal dual n)
    (bridge : ∀ n, entry ≤ n → n < stop → 0 ≤ slack law primal dual n)
    (nonhit : ∀ n, tail ≤ n → rotation ^ n ≠ target → 0 ≤ slack law primal dual n)
    (hit : ∀ n, 0 < n → tail ≤ n → rotation ^ n = target → 0 ≤ slack law primal dual n) :
    ∀ n, 0 < n → normalizedVariance law residual n ≤ law.varianceRate primal := by
  intro n hn
  exact (budget_iff_slack_nonnegative law adjoint hp hd hn).mpr
    (nonnegative_of_cover joined early_sign bridge nonhit hit n hn)

end Stationary

end

end Navier.ObservationCertificates.ResidualTangency

/-- info: 'Navier.ObservationCertificates.ResidualTangency.budget_of_cover'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualTangency.budget_of_cover
