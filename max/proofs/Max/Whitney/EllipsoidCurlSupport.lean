import Max.Whitney.WorkCurlBudget
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! A strict squared curl budget certificate for an ellipsoidal signed-work family. -/

namespace Max.EllipsoidCurlSupport

set_option autoImplicit false

open LinearMap (BilinForm)
open Max.WorkCurlBudget (Equilibrated energy lower_product pairing_sq_le_energy)

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A sign-safe squared test yields a strict bound on every allowed shifted pairing. -/
theorem sq_add_gt_of_support_test {s x a b : R}
    (hx : x ^ 2 ≤ a) (hb : 0 ≤ b) (gap : 0 < s ^ 2 - a - b)
    (strict : 4 * a * b < (s ^ 2 - a - b) ^ 2) :
    b < (s + x) ^ 2 := by
  by_contra! small
  have triangle : |s| ≤ |s + x| + |x| := by
    calc
      |s| = |s + x + -x| := by rw [add_neg_cancel_right]
      _ ≤ |s + x| + |-x| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have triangleSq : s ^ 2 ≤ (|s + x| + |x|) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg s) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mpr triangle
  have crossBound : s ^ 2 - a - b ≤ 2 * |s + x| * |x| := by
    have expand : (|s + x| + |x|) ^ 2 = (s + x) ^ 2 + x ^ 2 + 2 * |s + x| * |x| := by
      rw [add_sq', sq_abs, sq_abs]
    rw [expand] at triangleSq
    linarith only [triangleSq, small, hx]
  have crossNonnegative : 0 ≤ 2 * |s + x| * |x| := by positivity
  apply (not_lt_of_ge ?_) strict
  calc
    (s ^ 2 - a - b) ^ 2 ≤ (2 * |s + x| * |x|) ^ 2 :=
      (sq_le_sq₀ gap.le crossNonnegative).mpr crossBound
    _ = 4 * ((s + x) ^ 2 * x ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    _ ≤ 4 * (b * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul small hx (sq_nonneg _) hb) (by norm_num)
    _ = 4 * a * b := by ring

/-- At zero pairing variance the two tests reduce to the strict center comparison. -/
theorem support_test_zero_variance_iff {s b : R} :
    (0 < s ^ 2 - 0 - b ∧ 4 * 0 * b < (s ^ 2 - 0 - b) ^ 2) ↔ b < s ^ 2 := by
  simp only [sub_zero, mul_zero, zero_mul]
  exact ⟨fun h => sub_pos.mp h.1, fun h => ⟨sub_pos.mpr h, pow_pos (sub_pos.mpr h) 2⟩⟩

variable {V W X Z : Type*}
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X] [AddCommGroup Z] [Module R Z]

/-- A support certificate excludes the squared curl budget for every realizing field
at every enclosed parameter. A physical verdict also needs whole-frame reachability
and containment of the original signed-work data. -/
theorem energy_gt_of_support_certificate
    {B : BilinForm R X} {D : BilinForm R Z} {C : V →ₗ[R] X} {T : V →ₗ[R] W}
    {r : X} {y : W →ₗ[R] R} {b₀ : W} {L : Z →ₗ[R] W} {t : Z} {β : R}
    (hB : B.IsPosSemidef) (hD : D.IsPosSemidef) (equilibrium : Equilibrated B C T r y)
    (solve : D t = y.comp L) (positiveEnergy : 0 < energy B r) (nonnegativeBudget : 0 ≤ β)
    (positiveGap : 0 < (y b₀) ^ 2 - energy D t - β * energy B r)
    (strictSquaredGap :
      4 * energy D t * (β * energy B r) < ((y b₀) ^ 2 - energy D t - β * energy B r) ^ 2)
    {z : Z} (hz : energy D z ≤ 1) {v : V} (hv : T v = b₀ + L z) :
    β < energy B (C v) := by
  have variation : (y (L z)) ^ 2 ≤ energy D t := by
    have pairing : D t z = y (L z) := DFunLike.congr_fun solve z
    rw [← pairing]
    calc
      (D t z) ^ 2 ≤ energy D t * energy D z := pairing_sq_le_energy hD t z
      _ ≤ energy D t * 1 := mul_le_mul_of_nonneg_left hz (hD.isNonneg.nonneg t)
      _ = energy D t := mul_one _
  have strict : β * energy B r < (y (b₀ + L z)) ^ 2 := by
    rw [map_add]
    exact sq_add_gt_of_support_test variation (mul_nonneg nonnegativeBudget positiveEnergy.le)
      positiveGap strictSquaredGap
  apply lt_of_mul_lt_mul_right _ positiveEnergy.le
  exact strict.trans_le (by
    simpa only [mul_comm (energy B r)] using lower_product hB equilibrium hv)

end OrderedField

/-- Over the reals, the exact test is equivalent to strict square-root separation. -/
theorem support_test_iff_sqrt {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (0 < s ^ 2 - a - b ∧ 4 * a * b < (s ^ 2 - a - b) ^ 2) ↔
      Real.sqrt a + Real.sqrt b < |s| := by
  have crossNonnegative : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  have crossSq : (2 * Real.sqrt a * Real.sqrt b) ^ 2 = 4 * a * b := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    norm_num
  have sumSq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      a + b + 2 * Real.sqrt a * Real.sqrt b := by
    rw [add_sq', Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [← crossSq, ← sq_lt_sq₀ (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
    (abs_nonneg s), sumSq, sq_abs]
  constructor
  · rintro ⟨positiveGap, strictSquaredGap⟩
    have crossLt := (sq_lt_sq₀ crossNonnegative positiveGap.le).mp strictSquaredGap
    linarith only [crossLt]
  · intro separation
    have crossLt : 2 * Real.sqrt a * Real.sqrt b < s ^ 2 - a - b := by
      linarith only [separation]
    have positiveGap := crossNonnegative.trans_lt crossLt
    exact ⟨positiveGap, (sq_lt_sq₀ crossNonnegative positiveGap.le).mpr crossLt⟩

/-- The unsigned squared comparison can pass at an affordable pairing. -/
theorem squared_test_without_sign_unsound :
    ∃ s x a b : ℚ, 0 ≤ b ∧ x ^ 2 ≤ a ∧ s ^ 2 - a - b < 0 ∧
      4 * a * b < (s ^ 2 - a - b) ^ 2 ∧ (s + x) ^ 2 ≤ b :=
  ⟨0, 0, 1, 4, by norm_num⟩

/-- Equality in the squared comparison can occur exactly at the budget. -/
theorem squared_test_tangency :
    ∃ s x a b : ℚ, 0 ≤ b ∧ x ^ 2 ≤ a ∧ 0 < s ^ 2 - a - b ∧
      4 * a * b = (s ^ 2 - a - b) ^ 2 ∧ (s + x) ^ 2 = b :=
  ⟨2, -1, 1, 1, by norm_num⟩

end Max.EllipsoidCurlSupport

/-- info: 'Max.EllipsoidCurlSupport.sq_add_gt_of_support_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlSupport.sq_add_gt_of_support_test

/-- info: 'Max.EllipsoidCurlSupport.support_test_zero_variance_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlSupport.support_test_zero_variance_iff

/-- info: 'Max.EllipsoidCurlSupport.energy_gt_of_support_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlSupport.energy_gt_of_support_certificate

/-- info: 'Max.EllipsoidCurlSupport.support_test_iff_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlSupport.support_test_iff_sqrt

/-- info: 'Max.EllipsoidCurlSupport.squared_test_without_sign_unsound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlSupport.squared_test_without_sign_unsound

/-- info: 'Max.EllipsoidCurlSupport.squared_test_tangency' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlSupport.squared_test_tangency
