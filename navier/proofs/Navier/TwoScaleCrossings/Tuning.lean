import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact even-floor tuning for a retained three-route response.

The graph calculation supplies the retained rates, response coefficients, and
effective resistance. An induced voxel path and its response are additional
premises for applying the scalar identities to a physical route. -/

namespace Navier.TwoScaleCrossings

open Filter
open scoped Topology

noncomputable section

/-- Round the ideal third-route length down to an even integer. -/
def evenFloor (ideal : ℝ) : ℤ := 2 * ⌊ideal / 2⌋

theorem evenFloor_even (ideal : ℝ) : Even (evenFloor ideal) :=
  ⟨⌊ideal / 2⌋, two_mul _⟩

theorem evenFloor_remainder (ideal : ℝ) :
    0 ≤ ideal - (evenFloor ideal : ℝ) ∧ ideal - (evenFloor ideal : ℝ) < 2 := by
  have lower := Int.floor_le (ideal / 2)
  have upper := Int.lt_floor_add_one (ideal / 2)
  unfold evenFloor
  push_cast
  constructor <;> linarith

/-- A positive even edge count meeting the caller's geometric minimum.
Realization by an induced path is a separate geometric premise. -/
def AdmissibleRouteLength (minimum : ℕ) (length : ℤ) : Prop :=
  ∃ edges : ℕ, 0 < edges ∧ minimum ≤ edges ∧ Even edges ∧ (edges : ℤ) = length

/-- The even floor already supplies parity. Check positivity and the chosen lower bound. -/
theorem admissible_evenFloor_iff {minimum : ℕ} {ideal : ℝ} :
    AdmissibleRouteLength minimum (evenFloor ideal) ↔
      0 < evenFloor ideal ∧ (minimum : ℤ) ≤ evenFloor ideal := by
  constructor
  · rintro ⟨edges, positive, enough, _, rounded⟩
    rw [← rounded]
    exact ⟨by exact_mod_cast positive, by exact_mod_cast enough⟩
  · rintro ⟨positive, enough⟩
    let edges := (evenFloor ideal).toNat
    have rounded : (edges : ℤ) = evenFloor ideal := Int.toNat_of_nonneg positive.le
    refine ⟨edges, ?_, ?_, (Int.even_coe_nat edges).mp ?_, rounded⟩
    · exact_mod_cast (show 0 < (edges : ℤ) by rwa [rounded])
    · exact_mod_cast (show (minimum : ℤ) ≤ (edges : ℤ) by rwa [rounded])
    · rw [rounded]
      exact evenFloor_even ideal

/-- The reduced scalar response evaluated at the integer argument `length`. -/
def retainedRate (Q F : ℝ) (length : ℤ) (g : ℝ) : ℝ :=
  Q + F / ((length : ℝ) + g)

@[simp] theorem retainedRate_zero_coefficient (Q : ℝ) (length : ℤ) (g : ℝ) :
    retainedRate Q 0 length g = Q := by
  simp [retainedRate]

/-- The exact corrections for any length with positive effective resistance. -/
theorem retained_adjustment {Q₁ Q₂ F₁ F₂ g : ℝ} {length : ℤ}
    (gap_pos : 0 < Q₁ ^ 2 - Q₂) (resistance_pos : 0 < (length : ℝ) + g) :
    let A := Q₁ ^ 2 - Q₂
    let θ := F₂ / A - g - (length : ℝ)
    let D := F₂ - θ * A
    0 < D ∧
      retainedRate Q₁ F₁ length g - Q₁ = F₁ * A / D ∧
      retainedRate Q₂ F₂ length g - Q₁ ^ 2 = θ * A ^ 2 / D := by
  let A := Q₁ ^ 2 - Q₂
  let θ := F₂ / A - g - (length : ℝ)
  let D := F₂ - θ * A
  change 0 < D ∧ retainedRate Q₁ F₁ length g - Q₁ = F₁ * A / D ∧
    retainedRate Q₂ F₂ length g - Q₁ ^ 2 = θ * A ^ 2 / D
  have a_pos : 0 < A := gap_pos
  have denominator : D = A * ((length : ℝ) + g) := by
    dsimp only [D, θ]
    field_simp [a_pos.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [denominator]
    exact mul_pos a_pos resistance_pos
  · rw [retainedRate, add_sub_cancel_left, denominator]
    field_simp [a_pos.ne', resistance_pos.ne']
  · calc
      retainedRate Q₂ F₂ length g - Q₁ ^ 2 = F₂ / ((length : ℝ) + g) - A := by
        unfold retainedRate A
        ring
      _ = θ * A ^ 2 / D := by
        rw [denominator]
        dsimp only [θ]
        field_simp [a_pos.ne', resistance_pos.ne']
        ring

/-- Down-rounding gives a nonnegative correction if both the gap `Q₁² − Q₂` and
the effective resistance `ℓ + g` are positive.
Length admissibility is supplied separately by `AdmissibleRouteLength`. -/
theorem even_floor_scalar_tuning {Q₁ Q₂ F₁ F₂ g : ℝ}
    (gap_pos : 0 < Q₁ ^ 2 - Q₂)
    (resistance_pos : 0 < (evenFloor (F₂ / (Q₁ ^ 2 - Q₂) - g) : ℝ) + g) :
    let A := Q₁ ^ 2 - Q₂
    let ideal := F₂ / A - g
    let length := evenFloor ideal
    let θ := ideal - (length : ℝ)
    let D := F₂ - θ * A
    let q₁ := retainedRate Q₁ F₁ length g
    let q₂ := retainedRate Q₂ F₂ length g
    0 ≤ θ ∧ θ < 2 ∧ 0 < D ∧ 0 < F₂ ∧
      q₁ - Q₁ = F₁ * A / D ∧ q₂ - Q₁ ^ 2 = θ * A ^ 2 / D ∧ Q₁ ^ 2 ≤ q₂ := by
  obtain ⟨lower, upper⟩ := evenFloor_remainder (F₂ / (Q₁ ^ 2 - Q₂) - g)
  obtain ⟨denominator, first, second⟩ := retained_adjustment gap_pos resistance_pos
    (Q₁ := Q₁) (Q₂ := Q₂) (F₁ := F₁) (F₂ := F₂)
  refine ⟨lower, upper, denominator, ?_, first, second, ?_⟩
  · exact (add_pos_of_pos_of_nonneg denominator (mul_nonneg lower gap_pos.le)).trans_eq
      (sub_add_cancel _ _)
  · exact sub_nonneg.mp (second.symm ▸ div_nonneg (mul_nonneg lower (sq_nonneg _)) denominator.le)

/-- Apply the correction at a checked natural edge count ℓ with positive gap `Q₁² − Q₂`
and positive resistance `ℓ + g`. A geometric application supplies the induced path
and the graph response `qᵢ = Qᵢ + Fᵢ/(ℓ + g)` for both rates. -/
theorem even_floor_tuning {Q₁ Q₂ F₁ F₂ g : ℝ} {minimum : ℕ}
    (gap_pos : 0 < Q₁ ^ 2 - Q₂)
    (admissible : AdmissibleRouteLength minimum (evenFloor (F₂ / (Q₁ ^ 2 - Q₂) - g)))
    (resistance_pos : 0 < (evenFloor (F₂ / (Q₁ ^ 2 - Q₂) - g) : ℝ) + g) :
    let A := Q₁ ^ 2 - Q₂
    let ideal := F₂ / A - g
    ∃ edges : ℕ, 0 < edges ∧ minimum ≤ edges ∧ Even edges ∧ (edges : ℤ) = evenFloor ideal ∧
      let θ := ideal - (edges : ℝ)
      let D := F₂ - θ * A
      let q₁ := retainedRate Q₁ F₁ edges g
      let q₂ := retainedRate Q₂ F₂ edges g
      0 ≤ θ ∧ θ < 2 ∧ 0 < D ∧ 0 < F₂ ∧
        q₁ - Q₁ = F₁ * A / D ∧ q₂ - Q₁ ^ 2 = θ * A ^ 2 / D ∧ Q₁ ^ 2 ≤ q₂ := by
  obtain ⟨edges, positive, enough, parity, rounded⟩ := admissible
  refine ⟨edges, positive, enough, parity, rounded, ?_⟩
  have roundedReal : (edges : ℝ) = (evenFloor (F₂ / (Q₁ ^ 2 - Q₂) - g) : ℝ) := by
    exact_mod_cast rounded
  simpa only [rounded, roundedReal] using
    (even_floor_scalar_tuning (F₁ := F₁) gap_pos resistance_pos)

/-- Compare with the adjusted first rate, including its linear and square corrections. -/
theorem final_square_error (Q₁ q₁ q₂ : ℝ) :
    q₂ - q₁ ^ 2 = (q₂ - Q₁ ^ 2) - 2 * Q₁ * (q₁ - Q₁) - (q₁ - Q₁) ^ 2 := by
  ring

/-- Write the exact corrections at the reciprocal-length scale `t`.
When `A = t² a`, the floor identities give `B = F₁ a / D` and `C = θ a² / D`. -/
theorem normalized_rates {t Q B C Q₁ q₁ q₂ : ℝ} (retained : Q₁ = t * Q)
    (first : q₁ - Q₁ = t ^ 2 * B) (second : q₂ - Q₁ ^ 2 = t ^ 4 * C) :
    q₁ = t * (Q + t * B) ∧ q₂ = t ^ 2 * (Q ^ 2 + t ^ 2 * C) := by
  constructor
  · calc
      q₁ = Q₁ + t ^ 2 * B := by linarith only [first]
      _ = t * (Q + t * B) := by rw [retained]; ring
  · calc
      q₂ = Q₁ ^ 2 + t ^ 4 * C := by linarith only [second]
      _ = t ^ 2 * (Q ^ 2 + t ^ 2 * C) := by rw [retained]; ring

/-- The first-rate adjustment contributes at cubic order before taking the ratio. -/
theorem normalized_final_square_error {t Q B C Q₁ q₁ q₂ : ℝ} (retained : Q₁ = t * Q)
    (first : q₁ - Q₁ = t ^ 2 * B) (second : q₂ - Q₁ ^ 2 = t ^ 4 * C) :
    q₂ - q₁ ^ 2 = -2 * t ^ 3 * Q * B + t ^ 4 * (C - B ^ 2) := by
  rw [final_square_error Q₁, first, second, retained]
  ring

/-- Bounded normalized corrections and a nonzero retained leading coefficient
give the relative limit, even when the rounding remainder oscillates. -/
theorem normalized_ratio_tendsto_one {ι : Type*} {l : Filter ι}
    {t Q B C Q₁ q₁ q₂ : ι → ℝ} {f : ℝ}
    (scale : Tendsto t l (𝓝 0)) (nonzero_scale : ∀ᶠ i in l, t i ≠ 0)
    (leading : Tendsto Q l (𝓝 f)) (nonzero_leading : f ≠ 0)
    (first_bound : IsBoundedUnder (· ≤ ·) l (fun i => ‖B i‖))
    (second_bound : IsBoundedUnder (· ≤ ·) l (fun i => ‖C i‖))
    (rates : ∀ᶠ i in l, Q₁ i = t i * Q i ∧ q₁ i - Q₁ i = t i ^ 2 * B i ∧
      q₂ i - Q₁ i ^ 2 = t i ^ 4 * C i) :
    Tendsto (fun i => q₂ i / q₁ i ^ 2) l (𝓝 1) := by
  have squareScale : Tendsto (fun i => t i ^ 2) l (𝓝 0) := by simpa using scale.pow 2
  have numerator : Tendsto (fun i => Q i ^ 2 + t i ^ 2 * C i) l (𝓝 (f ^ 2)) := by
    simpa only [add_zero] using
      (leading.pow 2).add (squareScale.zero_mul_isBoundedUnder_le second_bound)
  have adjusted : Tendsto (fun i => Q i + t i * B i) l (𝓝 f) := by
    simpa only [add_zero] using leading.add (scale.zero_mul_isBoundedUnder_le first_bound)
  have leadingSquare := pow_ne_zero 2 nonzero_leading
  have normalized : Tendsto (fun i => (Q i ^ 2 + t i ^ 2 * C i) / (Q i + t i * B i) ^ 2)
      l (𝓝 1) := by
    simpa only [Pi.div_def, div_self leadingSquare] using
      numerator.div (adjusted.pow 2) leadingSquare
  apply normalized.congr'
  filter_upwards [nonzero_scale, rates] with i hi hr
  obtain ⟨first, second⟩ := normalized_rates hr.1 hr.2.1 hr.2.2
  rw [first, second, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hi)]

/-- Even an exact length target can put the second rate below the adjusted square. -/
theorem zero_remainder_below_final_square :
    let Q₁ : ℝ := 1 / 4
    let Q₂ : ℝ := -1 / 16
    let F₁ : ℝ := 1 / 8
    let F₂ : ℝ := 5 / 8
    let g : ℝ := 1
    let ideal := F₂ / (Q₁ ^ 2 - Q₂) - g
    let length := evenFloor ideal
    let q₁ := retainedRate Q₁ F₁ length g
    let q₂ := retainedRate Q₂ F₂ length g
    length = 4 ∧ 0 < (length : ℝ) + g ∧ 0 < q₁ ∧ 0 < q₂ ∧
      ideal - (length : ℝ) = 0 ∧ q₂ = Q₁ ^ 2 ∧ q₂ < q₁ ^ 2 := by
  norm_num [evenFloor, retainedRate]

/-- Rounding upward by less than two can put a positive second rate below the retained square. -/
theorem upward_rounding_undershoots :
    let Q₁ : ℝ := 1 / 4
    let Q₂ : ℝ := -1 / 16
    let F₁ : ℝ := 1 / 8
    let F₂ : ℝ := 1 / 2
    let g : ℝ := 1
    let ideal := F₂ / (Q₁ ^ 2 - Q₂) - g
    let length : ℤ := 4
    let q₁ := retainedRate Q₁ F₁ length g
    let q₂ := retainedRate Q₂ F₂ length g
    evenFloor ideal = 2 ∧ Even length ∧ 0 < (length : ℝ) + g ∧
      ideal < (length : ℝ) ∧ (length : ℝ) < ideal + 2 ∧ 0 < q₁ ∧ 0 < q₂ ∧ q₂ < Q₁ ^ 2 := by
  norm_num [evenFloor, retainedRate, even_iff_two_dvd]

/-- The reduced denominator can be positive at a negative rounded length. -/
theorem negative_rounded_length_with_positive_resistance :
    let Q₁ : ℝ := 1 / 2
    let Q₂ : ℝ := 1 / 8
    let F₂ : ℝ := 1 / 4
    let g : ℝ := 4
    let A := Q₁ ^ 2 - Q₂
    let ideal := F₂ / A - g
    let length := evenFloor ideal
    let θ := ideal - (length : ℝ)
    A = 1 / 8 ∧ length = -2 ∧ (length : ℝ) + g = 2 ∧ F₂ - θ * A = 1 / 4 ∧
      ¬ AdmissibleRouteLength 0 length := by
  dsimp only
  have rounded : evenFloor ((1 / 4 : ℝ) / ((1 / 2) ^ 2 - 1 / 8) - 4) = -2 := by
    norm_num [evenFloor]
  rw [rounded]
  refine ⟨by norm_num, rfl, by norm_num, by norm_num, ?_⟩
  rintro ⟨edges, _, _, _, h⟩
  omega

/-- A zero first coefficient preserves the first rate at an admissible positive length. -/
theorem zero_first_coefficient_keeps_rate :
    let Q₁ : ℝ := 1 / 2
    let Q₂ : ℝ := 1 / 8
    let F₂ : ℝ := 7 / 8
    let g : ℝ := 1
    let ideal := F₂ / (Q₁ ^ 2 - Q₂) - g
    let length := evenFloor ideal
    length = 6 ∧ AdmissibleRouteLength 6 length ∧ 0 < (length : ℝ) + g ∧
      retainedRate Q₁ 0 length g = Q₁ := by
  dsimp only
  have rounded : evenFloor ((7 / 8 : ℝ) / ((1 / 2) ^ 2 - 1 / 8) - 1) = 6 := by
    norm_num [evenFloor]
  refine ⟨rounded, admissible_evenFloor_iff.mpr ?_, ?_, retainedRate_zero_coefficient _ _ _⟩
  · rw [rounded]
    norm_num
  · rw [rounded]
    norm_num

end

end Navier.TwoScaleCrossings
