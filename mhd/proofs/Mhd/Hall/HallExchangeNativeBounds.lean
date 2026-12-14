import Mhd.Helicity.HelicityContinuationMoments
import Mathlib.Analysis.Calculus.Taylor

/-!
# Rational bounds for unit-window native Hall exchange

The six-layer periodic unit strip has guide field `(0, 0, 1)` and unit contrast,
which sets the Hall coefficient to `(1, 1, 2, 2, 1, 1)`. At time one, Taylor
polynomials with Lagrange remainders bound the two moment coefficients.
The cosine estimate also bounds the attained minimax radius by the half-angle
identity.
-/

namespace Mhd.HallExchangeNativeBounds

private theorem half_taylor_error (f : ℝ → ℝ) (n : ℕ)
    (hsmooth : ContDiff ℝ (n + 1) f)
    (hderiv : ∀ x : ℝ, |iteratedDeriv (n + 1) f x| ≤ 1) :
    |f (1 / 2) - taylorWithinEval f n (Set.Icc 0 (1 / 2)) 0 (1 / 2)| ≤
      (1 / 2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨c, -, hc⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := n) (x₀ := 0) (x := 1 / 2) hpos.ne hsmooth.contDiffOn
  rw [Set.uIcc_of_le hpos.le, sub_zero] at hc
  rw [hc, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hpos.le _), Nat.abs_cast]
  simpa only [one_mul] using
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hderiv c)
      (pow_nonneg hpos.le (n + 1))) (Nat.cast_nonneg (n + 1).factorial)

/-- Degree eight includes the sine terms through degree seven. -/
private theorem sin_half_taylor : |Real.sin (1 / 2) - 309287 / 645120| ≤ 1 / 185794560 := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (1 / 2) := ⟨le_rfl, hpos.le⟩
  have hpoly : taylorWithinEval Real.sin 8 (Set.Icc 0 (1 / 2)) 0 (1 / 2) = 309287 / 645120 := by
    norm_num [taylor_within_apply, Finset.sum_range_succ, smul_eq_mul, Nat.factorial,
      Real.iteratedDerivWithin_sin_Icc _ hpos hzero, Real.iteratedDeriv_add_one_sin,
      Real.iteratedDeriv_add_one_cos, Pi.neg_apply]
  have h := half_taylor_error Real.sin 8 Real.contDiff_sin (Real.abs_iteratedDeriv_sin_le_one 9)
  rw [hpoly] at h
  norm_num [Nat.factorial] at h
  exact h

/-- Degree seven includes the cosine terms through degree six. -/
private theorem cos_half_taylor : |Real.cos (1 / 2) - 40439 / 46080| ≤ 1 / 10321920 := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (1 / 2) := ⟨le_rfl, hpos.le⟩
  have hpoly : taylorWithinEval Real.cos 7 (Set.Icc 0 (1 / 2)) 0 (1 / 2) = 40439 / 46080 := by
    norm_num [taylor_within_apply, Finset.sum_range_succ, smul_eq_mul, Nat.factorial,
      Real.iteratedDerivWithin_cos_Icc _ hpos hzero, Real.iteratedDeriv_add_one_sin,
      Real.iteratedDeriv_add_one_cos, Pi.neg_apply]
  have h := half_taylor_error Real.cos 7 Real.contDiff_cos (Real.abs_iteratedDeriv_cos_le_one 8)
  rw [hpoly] at h
  norm_num [Nat.factorial] at h
  exact h

/-- Enclosure of the first moment coefficient at the native horizon. -/
theorem sine_bounds :
    479425 / 1000000 ≤ Real.sin (1 / 2) ∧ Real.sin (1 / 2) ≤ 479426 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp sin_half_taylor
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Enclosure of the second moment coefficient at the native horizon. -/
theorem cosine_offset_bounds :
    -122418 / 1000000 ≤ Real.cos (1 / 2) - 1 ∧ Real.cos (1 / 2) - 1 ≤ -122417 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp cos_half_taylor
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The exact minimax radius lies above the lower millionth. -/
theorem radius_bounds :
    428516 / 1000000 < Real.sqrt 3 * |Real.sin (1 / 4)| ∧
      Real.sqrt 3 * |Real.sin (1 / 4)| ≤ 428517 / 1000000 := by
  have hsquare : (Real.sqrt 3 * |Real.sin (1 / 4)|) ^ 2 = 3 / 2 * (1 - Real.cos (1 / 2)) := by
    have h := Real.cos_two_mul_eq_one_sub (1 / 4)
    rw [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num] at h
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    linarith only [h]
  have hnonneg : 0 ≤ Real.sqrt 3 * |Real.sin (1 / 4)| := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp cos_half_taylor
  constructor
  · apply (sq_lt_sq₀ (by norm_num) hnonneg).mp
    rw [hsquare]
    linarith only [hhi]
  · apply (sq_le_sq₀ hnonneg (by norm_num)).mp
    rw [hsquare]
    linarith only [hlo]

private theorem radius_le_millionth_budget (budget : ℤ) :
    Real.sqrt 3 * |Real.sin (1 / 4)| ≤ (budget : ℝ) / 1000000 ↔ 428517 ≤ budget := by
  constructor
  · intro h
    have hlt : (428516 : ℝ) < budget :=
      (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000)).mp
        (radius_bounds.1.trans_le h)
    exact Int.add_one_le_iff.mpr (by exact_mod_cast hlt)
  · intro h
    have hle : (428517 : ℝ) ≤ budget := by exact_mod_cast h
    exact radius_bounds.2.trans (div_le_div_of_nonneg_right hle (by norm_num))

open Mhd.HallAdjoint (Triple)
open Mhd.HelicityContinuationMoments

/-- The net budget in integer millionths decides acceptance on the shared energy-four record. -/
theorem native_acceptance_millionths (candidate tolerance : ℤ) :
    (∀ (u v : Triple) (x y : ℝ → Strip), mass u v = 1 → x 0 = hidden u → y 0 = hidden v →
      IsNativeSolution 1 x y →
      |helicityDifference x y 1 - (candidate : ℝ) / 1000000| ≤ (tolerance : ℝ) / 1000000) ↔
      428517 ≤ tolerance - |candidate| := by
  rw [helicityDifference_minimax, one_mul, ← le_sub_iff_add_le, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000000), ← Int.cast_abs,
    ← sub_div, ← Int.cast_sub, radius_le_millionth_budget]

/-- Every scalar answer exceeds tolerance 0.42 on some compatible native solution. -/
theorem native_failure_at_42 (candidate : ℝ) :
    ∃ (u v : Triple) (x y : ℝ → Strip), mass u v = 1 ∧ x 0 = hidden u ∧ y 0 = hidden v ∧
      IsNativeSolution 1 x y ∧ (42 / 100 : ℝ) < |helicityDifference x y 1 - candidate| := by
  by_contra! huniform
  have h := (helicityDifference_minimax 1 1 candidate (42 / 100)).mp huniform
  simp only [one_mul] at h
  linarith only [h, radius_bounds.1, abs_nonneg candidate]

/-- The zero answer is within tolerance 0.43 on every compatible native solution. -/
theorem native_zero_success_at_43 :
    ∀ (u v : Triple) (x y : ℝ → Strip), mass u v = 1 → x 0 = hidden u → y 0 = hidden v →
      IsNativeSolution 1 x y → |helicityDifference x y 1| ≤ 43 / 100 := by
  have h := (helicityDifference_minimax 1 1 0 (43 / 100)).mpr (by
    simp only [one_mul, abs_zero, add_zero]
    linarith only [radius_bounds.2])
  simpa only [sub_zero] using h

/-- info: 'Mhd.HallExchangeNativeBounds.sine_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sine_bounds

/-- info: 'Mhd.HallExchangeNativeBounds.cosine_offset_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cosine_offset_bounds

/-- info: 'Mhd.HallExchangeNativeBounds.radius_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radius_bounds

/-- info: 'Mhd.HallExchangeNativeBounds.native_acceptance_millionths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_acceptance_millionths

/-- info: 'Mhd.HallExchangeNativeBounds.native_failure_at_42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_failure_at_42

/-- info: 'Mhd.HallExchangeNativeBounds.native_zero_success_at_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_zero_success_at_43

end Mhd.HallExchangeNativeBounds
