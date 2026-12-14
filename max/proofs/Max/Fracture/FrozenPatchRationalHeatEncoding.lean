import Max.Fracture.FrozenPatchRationalHeatWitness

/-! # Upper-contact separation from a cap on reduced drive denominators -/

namespace Max.FrozenPatchRationalHeatEncoding

open Max.FrozenPatchRationalHeatWitness
open scoped BigOperators
set_option autoImplicit false

private theorem drive_slack_of_denominator {drive : ℚ} {cap : ℕ} (admitted : drive.den ≤ cap) :
    1 / (4096 * (cap : ℚ)^4) ≤ (drive^2 - 29 / 64)^2 := by
  let numerator : ℤ := 64 * drive.num^2 - 29 * (drive.den : ℤ)^2
  have positive : 0 < (drive.den : ℚ) := by exact_mod_cast drive.den_pos
  have represented : (numerator : ℚ) / (64 * (drive.den : ℚ)^2) = drive^2 - 29 / 64 := by
    calc
      _ = ((drive.num : ℚ) / (drive.den : ℚ))^2 - 29 / 64 := by
        simp only [numerator, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
          Int.cast_natCast]
        field_simp [positive.ne']
      _ = _ := by rw [Rat.num_div_den]
  have nonzero : numerator ≠ 0 := by
    intro zero
    have impossible : Rat.sqrt (29 / 64 : ℚ) * Rat.sqrt (29 / 64 : ℚ) ≠ 29 / 64 := by
      decide +kernel
    apply impossible
    apply (Rat.exists_mul_self (29 / 64)).mp
    refine ⟨drive, ?_⟩
    rw [zero, Int.cast_zero, zero_div] at represented
    linarith only [represented]
  have integerSquare : (1 : ℤ) ≤ numerator^2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero nonzero)
  have square : (1 : ℚ) ≤ (numerator : ℚ)^2 := by exact_mod_cast integerSquare
  have denBound : (drive.den : ℚ) ≤ cap := by exact_mod_cast admitted
  have powerBound : 4096 * (drive.den : ℚ)^4 ≤ 4096 * (cap : ℚ)^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ positive.le denBound 4) (by norm_num)
  calc
    _ ≤ 1 / (4096 * (drive.den : ℚ)^4) := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) powerBound
    _ ≤ (numerator : ℚ)^2 / (4096 * (drive.den : ℚ)^4) :=
      div_le_div_of_nonneg_right square (by positivity)
    _ = _ := by rw [← represented, div_pow]; ring

private theorem slack_sum {n : ℕ} (atoms : Fin n → Atom) :
    ∑ i, (atoms i).weight * ((atoms i).drive^2 - 29 / 64)^2 =
      moment atoms 4 - (29 / 32) * moment atoms 2 + (29 / 64)^2 * moment atoms 0 := by
  simp only [FrozenPatchReachableSummary.moment, pow_zero, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The gap holds independently of atom count and weight denominators. -/
theorem upper_gap_of_denominators {n cap : ℕ} {atoms : Fin n → Atom} {target : ℚ}
    (fit : Fits atoms target) (admitted : ∀ i, (atoms i).drive.den ≤ cap) :
    1 / (1024 * (cap : ℚ)^4) ≤ 2871 / 1024 - target := by
  obtain ⟨_, valid, mass, _, second, fourth⟩ := fit
  have total : ∑ i, (atoms i).weight = 8 := by
    simpa only [FrozenPatchReachableSummary.moment, pow_zero, mul_one] using mass
  calc
    _ = (1 / 2) * ∑ i, (atoms i).weight * (1 / (4096 * (cap : ℚ)^4)) := by
      rw [← Finset.sum_mul, total]
      ring
    _ ≤ (1 / 2) * ∑ i, (atoms i).weight * ((atoms i).drive^2 - 29 / 64)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (drive_slack_of_denominator (admitted i)) (valid i).2.2.le)
        (by norm_num)
    _ = _ := by rw [slack_sum, mass, second, fourth]; ring

end Max.FrozenPatchRationalHeatEncoding
