import Navier.FreeSurfaceResponseCurl.GraphStress.Law
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Quadratic Taylor normalization with a global error bound for nonnegative
slope square. The third derivative decreases in magnitude on this half-line. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Set Filter
open scoped Topology ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def inversePower (alpha q : ℝ) : ℝ := (1 + q) ^ (-alpha)

private theorem inversePower_hasDerivAt (alpha : ℝ) {q : ℝ} (hq : -1 < q) :
    HasDerivAt (inversePower alpha) (-alpha * inversePower (alpha + 1) q) q := by
  have hp : 1 + q ≠ 0 := ne_of_gt (by linarith)
  have derivative := (Real.hasDerivAt_rpow_const (p := -alpha) (Or.inl hp)).comp q
    ((hasDerivAt_id' q).const_add (1 : ℝ))
  have exponent : -alpha - 1 = -(alpha + 1) := by ring
  simpa only [inversePower, Function.comp_def, id, exponent, mul_one] using! derivative

private theorem inversePower_smooth (alpha : ℝ) {q : ℝ} {n : WithTop ℕ∞} (hq : -1 < q) :
    ContDiffAt ℝ n (inversePower alpha) q := by
  unfold inversePower
  exact (Real.contDiffAt_rpow_const_of_ne (p := -alpha) (x := 1 + q) (ne_of_gt (by linarith))).comp q
    (contDiffAt_const.add contDiffAt_id)

private def derivativeFactor (alpha : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => derivativeFactor alpha n * (-(alpha + n))

private theorem iterated_inversePower (alpha : ℝ) (n : ℕ) :
    EqOn (iteratedDeriv n (inversePower alpha))
      (fun q => derivativeFactor alpha n * inversePower (alpha + n) q) (Ioi (-1)) := by
  induction n with
  | zero =>
      intro q _
      simp [derivativeFactor]
  | succ n earlier =>
      intro q hq
      rw [iteratedDeriv_succ]
      have near : iteratedDeriv n (inversePower alpha) =ᶠ[𝓝 q]
          (fun x => derivativeFactor alpha n * inversePower (alpha + n) x) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hq) earlier
      rw [near.deriv_eq, ((inversePower_hasDerivAt (alpha + n) hq).const_mul _).deriv]
      simp only [derivativeFactor, Nat.cast_succ, ← mul_assoc]
      rw [add_assoc]

/-- Taylor's theorem with Lagrange remainder at the nonnegative slope square. -/
theorem normalizationTaylor_error {alpha q : ℝ} (ha : 0 ≤ alpha) (hq : 0 ≤ q) :
    |(1 + q) ^ (-alpha) - normalizationTaylor alpha q| ≤
      (alpha * (alpha + 1) * (alpha + 2) / 6) * q ^ 3 := by
  rcases hq.eq_or_lt with rfl | positive
  · simp [normalizationTaylor]
  have hq := positive.le
  have smooth {n : WithTop ℕ∞} (y : ℝ) (hy : 0 ≤ y) : ContDiffAt ℝ n (inversePower alpha) y :=
    inversePower_smooth alpha (by linarith)
  have onInterval : ContDiffOn ℝ (2 + 1 : ℕ) (inversePower alpha) (uIcc 0 q) := by
    rw [uIcc_of_le hq]
    intro y hy
    exact (smooth y hy.1).contDiffWithinAt
  have derivative (n : ℕ) : iteratedDerivWithin n (inversePower alpha) (Icc 0 q) 0 =
      derivativeFactor alpha n := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc positive)
      (smooth 0 le_rfl) ⟨le_rfl, hq⟩,
      iterated_inversePower alpha n (show 0 ∈ Ioi (-1 : ℝ) by norm_num)]
    simp [inversePower]
  have polynomial : taylorWithinEval (inversePower alpha) 2 (Icc 0 q) 0 q =
      normalizationTaylor alpha q := by
    rw [taylor_within_apply]
    simp_rw [derivative]
    norm_num [Finset.sum_range_succ, derivativeFactor, normalizationTaylor]
    ring
  obtain ⟨y, hy, remainder⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) positive.ne onInterval
  rw [uIoo_of_le hq] at hy
  rw [uIcc_of_le hq, polynomial, iterated_inversePower alpha 3 (show y ∈ Ioi (-1 : ℝ) by
    exact lt_trans (by norm_num) hy.1)] at remainder
  change |inversePower alpha q - normalizationTaylor alpha q| ≤ _
  rw [remainder]
  norm_num only [sub_zero, Nat.reduceAdd, Nat.factorial, Nat.reduceMul, Nat.cast_ofNat,
    derivativeFactor, Nat.cast_zero, Nat.cast_one, add_zero, abs_div, abs_mul, abs_neg,
    abs_one, one_mul, abs_of_nonneg ha]
  have powerPos : 0 ≤ inversePower (alpha + 3) y := Real.rpow_nonneg (by linarith [hy.1]) _
  have powerLe : inversePower (alpha + 3) y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [hy.1]) (by linarith)
  rw [abs_of_nonneg (show 0 ≤ alpha + 1 by positivity),
    abs_of_nonneg (show 0 ≤ alpha + 2 by positivity), abs_of_nonneg powerPos,
    abs_of_nonneg (pow_nonneg hq 3)]
  calc
    alpha * (alpha + 1) * (alpha + 2) * inversePower (alpha + 3) y * q ^ 3 / 6
        ≤ alpha * (alpha + 1) * (alpha + 2) * 1 * q ^ 3 / 6 := by gcongr
    _ = _ := by ring

theorem invSqrt_error {q : ℝ} (hq : 0 ≤ q) :
    |invSqrt q - taylorInvSqrt q| ≤ 5 / 16 * q ^ 3 := by
  have eq : (1 + q) ^ (-(1 / 2) : ℝ) = invSqrt q := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, invSqrt]
  simpa only [eq, taylorInvSqrt, show (1 / 2 : ℝ) * (1 / 2 + 1) * (1 / 2 + 2) / 6 =
    5 / 16 by norm_num] using normalizationTaylor_error (by norm_num : 0 ≤ (1 / 2 : ℝ)) hq

theorem invD_error {q : ℝ} (hq : 0 ≤ q) : |invD q - taylorInvD q| ≤ q ^ 3 := by
  have bound := normalizationTaylor_error (by norm_num : 0 ≤ (1 : ℝ)) hq
  norm_num [Real.rpow_neg_one] at bound
  exact bound

theorem invDSqrt_error {q : ℝ} (hq : 0 ≤ q) :
    |invDSqrt q - taylorInvDSqrt q| ≤ 35 / 16 * q ^ 3 := by
  have exponent : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  have eq : (1 + q) ^ (-(3 / 2) : ℝ) = invDSqrt q := by
    rw [Real.rpow_neg (by positivity), exponent, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow, invDSqrt]
  simpa only [eq, taylorInvDSqrt, show (3 / 2 : ℝ) * (3 / 2 + 1) * (3 / 2 + 2) / 6 =
    35 / 16 by norm_num] using normalizationTaylor_error (by norm_num : 0 ≤ (3 / 2 : ℝ)) hq

end
end Navier.FreeSurfaceResponseCurl.GraphStress
