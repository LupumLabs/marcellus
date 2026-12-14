import Max.Remeshing.RemeshingProjectionCycle

/-! # Retaining one original signed read with a running energy budget -/

namespace Max.RemeshingSignedCarry

set_option autoImplicit false

/-- The empty budget carries no signed correction. -/
structure Correction (K : Type*) [Zero K] [LE K] where
  offset : K
  budget : K
  nonnegative : 0 ≤ budget
  empty : budget = 0 → offset = 0

namespace Correction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def zero : Correction K := ⟨0, 0, le_rfl, fun _ => rfl⟩

def append (c step : Correction K) : Correction K where
  offset := c.offset + step.offset
  budget := c.budget + step.budget
  nonnegative := add_nonneg c.nonnegative step.nonnegative
  empty h := by
    have hc : c.budget = 0 := by linarith [step.nonnegative, c.nonnegative]
    have hs : step.budget = 0 := by linarith [step.nonnegative, c.nonnegative]
    simp [c.empty hc, step.empty hs]

def charge (c : Correction K) : K := c.offset ^ 2 / c.budget

theorem append_charge_le (c step : Correction K) :
    (c.append step).charge ≤ c.charge + step.charge := by
  rcases c.nonnegative.eq_or_lt with hc | hc
  · simp [charge, append, ← hc, c.empty hc.symm]
  rcases step.nonnegative.eq_or_lt with hs | hs
  · simp [charge, append, ← hs, step.empty hs.symm]
  change (c.offset + step.offset) ^ 2 / (c.budget + step.budget) ≤
    c.offset ^ 2 / c.budget + step.offset ^ 2 / step.budget
  have identity : c.offset ^ 2 / c.budget + step.offset ^ 2 / step.budget -
      (c.offset + step.offset) ^ 2 / (c.budget + step.budget) =
      (step.budget * c.offset - c.budget * step.offset) ^ 2 /
        (c.budget * step.budget * (c.budget + step.budget)) := by
    field_simp [hc.ne', hs.ne', (add_pos hc hs).ne']
    ring
  apply sub_nonneg.mp
  rw [identity]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hc.le hs.le) (add_nonneg hc.le hs.le))

theorem charge_le (step : Correction K) {drop : K} (hd : 0 ≤ drop)
    (checked : step.offset ^ 2 ≤ step.budget * drop) : step.charge ≤ drop := by
  rcases step.nonnegative.eq_or_lt with h | h
  · simpa [charge, ← h] using hd
  · exact (div_le_iff₀ h).mpr (by simpa only [mul_comm drop] using checked)

theorem append_preserves_read (c step : Correction K) {before after : K}
    (signed : step.offset = before - after) : after + (c.append step).offset = before + c.offset := by
  change after + (c.offset + step.offset) = before + c.offset
  rw [signed]
  abel

end Correction

section OrthogonalProjection

open scoped InnerProductSpace
open RemeshingProjectionCycle (Projection wordMap wordMap_cons)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem residual_pairing (p : Projection H) (v e : H) (fixed : p e = 0) :
    ⟪v, e⟫_ℝ = ⟪v - p v, e⟫_ℝ := by
  rw [inner_sub_left, p.symmetric v e, fixed, inner_zero_right, sub_zero]

private theorem projection_pairing (p : Projection H) (v x : H) :
    ⟪v, x - p x⟫_ℝ = ⟪v - p v, x - p x⟫_ℝ := by
  apply residual_pairing
  rw [map_sub, show p.toLinearMap x = p x from rfl, show p.toLinearMap (p x) = p x from
    p.idempotent x, sub_self]

/-- The fixed read is the physical pairing against `v`. -/
noncomputable def correction (p : Projection H) (v x : H) : Correction ℝ where
  offset := ⟪v, x - p x⟫_ℝ
  budget := ‖v - p v‖ ^ 2
  nonnegative := sq_nonneg _
  empty h := by
    have hv : v - p v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    rw [projection_pairing, hv, inner_zero_left]

theorem projection_retains_read (p : Projection H) (v x : H) (c : Correction ℝ) :
    ⟪v, p x⟫_ℝ + (c.append (correction p v x)).offset = ⟪v, x⟫_ℝ + c.offset :=
  c.append_preserves_read _ (inner_sub_right _ _ _)

/-- Twice the augmented energy uses the current accumulated dual budget. -/
theorem projection_augmented_energy (p : Projection H) (v x : H) (c : Correction ℝ) :
    ‖p x‖ ^ 2 + (c.append (correction p v x)).charge ≤ ‖x‖ ^ 2 + c.charge := by
  have charge : (correction p v x).charge ≤ ‖x - p x‖ ^ 2 := by
    apply Correction.charge_le _ (sq_nonneg _)
    change ⟪v, x - p x⟫_ℝ ^ 2 ≤ ‖v - p v‖ ^ 2 * ‖x - p x‖ ^ 2
    rw [projection_pairing]
    simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using
      real_inner_mul_inner_self_le (v - p v) (x - p x)
  linarith [c.append_charge_le (correction p v x), p.pythagoras x]

noncomputable def replay (v : H) : List (Projection H) → H → Correction ℝ → Correction ℝ
  | [], _, c => c
  | p :: w, x, c => replay v w (p x) (c.append (correction p v x))

theorem replay_contract (w : List (Projection H)) (v x : H) (before : Correction ℝ) :
    let finish := wordMap w x
    let after := replay v w x before
    ⟪v, finish⟫_ℝ + after.offset = ⟪v, x⟫_ℝ + before.offset ∧
      ‖finish‖ ^ 2 + after.charge ≤ ‖x‖ ^ 2 + before.charge := by
  induction w generalizing x before with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons p w ih =>
    simp only [wordMap_cons, replay]
    exact ⟨(ih (p x) _).1.trans (projection_retains_read p v x before),
      (ih (p x) _).2.trans (projection_augmented_energy p v x before)⟩

end OrthogonalProjection

section FixedChargeControl

/-- On the two axes the second move increases energy if the metric uses the final budget. -/
theorem fixed_budget_does_not_contract :
    let horizontal := fun x : ℚ × ℚ => (x.1, (0 : ℚ))
    let vertical := fun x : ℚ × ℚ => ((0 : ℚ), x.2)
    let squared := fun x : ℚ × ℚ => x.1 ^ 2 + x.2 ^ 2
    let read := fun x : ℚ × ℚ => x.1 + x.2
    let v : ℚ × ℚ := (1, 1)
    let first := horizontal v
    let second := vertical first
    let firstOffset := read v - read first
    let secondOffset := read v - read second
    let firstBudget := squared (v - horizontal v)
    let secondBudget := firstBudget + squared (v - vertical v)
    firstBudget ≤ 2 ∧ secondBudget = 2 ∧
      squared first + firstOffset ^ 2 / 2 < squared second + secondOffset ^ 2 / 2 ∧
      squared first + firstOffset ^ 2 / firstBudget =
        squared second + secondOffset ^ 2 / secondBudget := by
  decide +kernel

end FixedChargeControl

end Max.RemeshingSignedCarry

/-- info: 'Max.RemeshingSignedCarry.projection_augmented_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingSignedCarry.projection_augmented_energy

/-- info: 'Max.RemeshingSignedCarry.replay_contract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingSignedCarry.replay_contract
