import Navier.Semantics.DriftAffineYoungKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! The finite-slab image impulse has the mixed-boundary cosine spectrum. -/

namespace Navier.Semantics.DriftAffineKernelIdentity

open Real Set Filter DriftStepProfile DriftAffineYoungKernel
open scoped Topology

set_option autoImplicit false

noncomputable section

private theorem summable_gaussian {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Summable (fun n : ℕ => Real.exp (-a * ((n : ℝ) + b) ^ 2)) := by
  have geometric := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine geometric.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast Nat.le_mul_self n
  have h := mul_le_mul_of_nonpos_left
    (hn.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_add_of_nonneg_right hb) 2)) (neg_nonpos.mpr ha.le)
  simpa only [mul_comm] using h

private def image (R x : ℝ) (n : ℤ) : ℝ :=
  (-1) ^ n * Real.exp (-(R * ((n : ℝ) + x / 2)) ^ 2)

private theorem norm_image (R x : ℝ) (n : ℤ) :
    ‖image R x n‖ = Real.exp (-R ^ 2 * ((n : ℝ) + x / 2) ^ 2) := by
  simp only [image, Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (Real.exp_pos _), mul_pow, neg_mul]

private theorem image_summable {R x : ℝ} (aspect : 0 < R) (depth : x ∈ Icc 0 1) :
    Summable (image R x) := by
  have square : 0 < R ^ 2 := by positivity
  apply Summable.of_nat_of_neg_add_one
  · refine (summable_gaussian square (show 0 ≤ x / 2 by linarith [depth.1])).of_norm_bounded ?_
    intro n
    rw [norm_image, Int.cast_natCast]
  · refine (summable_gaussian square (show 0 ≤ 1 - x / 2 by linarith [depth.2])).of_norm_bounded ?_
    intro n
    rw [norm_image]
    push_cast
    apply le_of_eq
    congr 1
    ring

private theorem image_pair (R x : ℝ) (n : ℕ) :
    image R x n + image R x (-(n + 1)) =
      (-1 : ℝ) ^ n * (Real.exp (-(n * R + R * x / 2) ^ 2) -
        Real.exp (-((n + 1) * R - R * x / 2) ^ 2)) := by
  have sign : (-1 : ℝ) ^ (-((n : ℤ) + 1)) = -((-1 : ℝ) ^ n) := by
    rw [zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by norm_cast,
      zpow_natCast, ← inv_pow]
    simp [pow_succ]
  unfold image
  rw [sign, zpow_natCast]
  push_cast
  rw [show R * (↑n + x / 2) = ↑n * R + R * x / 2 by ring,
    show R * (-(↑n + 1) + x / 2) = -((↑n + 1) * R - R * x / 2) by ring, neg_sq]
  ring

private theorem slabCurve_eq_images {R x : ℝ} (aspect : 0 < R) (depth : x ∈ Icc 0 1) :
    slabCurve R (R * x) = ∑' n : ℤ, image R x n := by
  have inside : R * x ∈ Icc 0 R :=
    ⟨mul_nonneg aspect.le depth.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left depth.2 aspect.le⟩
  refine tendsto_nhds_unique ((slabCurve_tendstoUniformlyOn aspect).tendsto_at inside) ?_
  refine ((image_summable aspect depth).hasSum.nat_add_neg_add_one.tendsto_sum_nat).congr fun N => ?_
  exact Finset.sum_congr rfl fun n _ => image_pair R x n

private def frequency (s x : ℝ) (n : ℤ) : ℂ :=
  let k := ((n : ℝ) + 1 / 2) * π
  Complex.exp (((-k ^ 2 * s : ℝ) : ℂ) + ((k * x : ℝ) : ℂ) * Complex.I)

private theorem norm_frequency (s x : ℝ) (n : ℤ) :
    ‖frequency s x n‖ = Real.exp (-(((n : ℝ) + 1 / 2) * π) ^ 2 * s) := by
  rw [frequency, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]

private theorem frequency_summable {s : ℝ} (age : 0 < s) (x : ℝ) : Summable (frequency s x) := by
  have decay : Summable (fun n : ℕ => Real.exp (-(π ^ 2 * s) * ((n : ℝ) + 1 / 2) ^ 2)) :=
    summable_gaussian (by positivity) (by norm_num)
  apply Summable.of_nat_of_neg_add_one
  · refine decay.of_norm_bounded fun n => le_of_eq ?_
    rw [norm_frequency, Int.cast_natCast]
    congr 1
    ring
  · refine decay.of_norm_bounded fun n => le_of_eq ?_
    rw [norm_frequency]
    push_cast
    congr 1
    ring

private theorem re_frequency (s x : ℝ) (n : ℤ) :
    (frequency s x n).re =
      Real.cos (((n : ℝ) + 1 / 2) * π * x) * Real.exp (-(((n : ℝ) + 1 / 2) * π) ^ 2 * s) := by
  rw [frequency, Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, mul_comm]

private theorem real_spectrum {s : ℝ} (age : 0 < s) (x : ℝ) : (∑' n : ℤ, frequency s x n).re =
    2 * ∑' n : ℕ, Real.cos (((n : ℝ) + 1 / 2) * π * x) *
      Real.exp (-(((n : ℝ) + 1 / 2) * π) ^ 2 * s) := by
  rw [Complex.re_tsum (frequency_summable age x),
    ← tsum_nat_add_neg_add_one (Complex.hasSum_re (frequency_summable age x).hasSum).summable,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [re_frequency, re_frequency, Int.cast_natCast]
  push_cast
  set k : ℝ := (↑n + 1 / 2) * π
  rw [show (-(↑n + 1) + 1 / 2) * π = -k by dsimp [k]; ring,
    show -k * x = -(k * x) by ring, Real.cos_neg, neg_sq]
  ring

private theorem poisson {R : ℝ} (aspect : 0 < R) (x : ℝ) :
    ((R / Real.sqrt π : ℝ) : ℂ) * (∑' n : ℤ, (image R x n : ℂ)) =
      ∑' n : ℤ, frequency (1 / R ^ 2) x n := by
  let a : ℝ := R ^ 2 / π
  let b : ℂ := -((R ^ 2 * x / (2 * π) : ℝ) : ℂ) - Complex.I / 2
  let C : ℂ := Complex.exp ((-(R * x / 2) ^ 2 : ℝ) : ℂ)
  let P (n : ℤ) : ℂ := Complex.exp (-π * (a : ℂ) * (n : ℂ) ^ 2 + 2 * π * b * n)
  let D (n : ℤ) : ℂ := Complex.exp (-π / (a : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
  have a_pos : 0 < a := by dsimp [a]; positivity
  have pi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have R_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr aspect.ne'
  have factor : ((a : ℂ) ^ (1 / 2 : ℂ)) = ((R / Real.sqrt π : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow a_pos.le, ← Real.sqrt_eq_rpow, show a = R ^ 2 / π from rfl,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq aspect.le]
  have images (n : ℤ) : C * P n = (image R x n : ℂ) := by
    dsimp only [C, P, image]
    rw [← Complex.exp_add]
    have arg : (((-(R * x / 2) ^ 2 : ℝ) : ℂ) + (-π * (a : ℂ) * (n : ℂ) ^ 2 + 2 * π * b * n)) =
        ((-(R * ((n : ℝ) + x / 2)) ^ 2 : ℝ) : ℂ) + (n : ℂ) * (-(π * Complex.I)) := by
      dsimp [a, b]
      push_cast
      field_simp
      ring
    rw [arg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_exp, mul_comm]
  have modes (n : ℤ) : C * D n = frequency (1 / R ^ 2) x n := by
    dsimp only [C, D, frequency]
    rw [← Complex.exp_add]
    congr 1
    dsimp [a, b]
    push_cast
    field_simp
    ring_nf
    have I_cube : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq, neg_one_mul]
    have I_fourth : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
      norm_num
    simp only [Complex.I_sq, I_cube, I_fourth]
    ring
  have transform : (∑' n : ℤ, P n) = 1 / ((a : ℂ) ^ (1 / 2 : ℂ)) * ∑' n : ℤ, D n :=
    Complex.tsum_exp_neg_quadratic (by simpa only [Complex.ofReal_re] using a_pos) b
  have nonzero : ((R / Real.sqrt π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  calc
    _ = ((R / Real.sqrt π : ℝ) : ℂ) * (C * ∑' n : ℤ, P n) := by
      apply congrArg (((R / Real.sqrt π : ℝ) : ℂ) * ·)
      rw [← tsum_mul_left]
      exact tsum_congr fun n => (images n).symm
    _ = C * ∑' n : ℤ, D n := by
      rw [transform, factor]
      field_simp
    _ = _ := by
      rw [← tsum_mul_left]
      exact tsum_congr modes

/-- The same normalized image kernel that differentiates the unit-flux step has precisely
the mixed Neumann/Dirichlet cosine spectrum at every positive diffusion age. -/
theorem impulse_eq_tsum_cos {s x : ℝ} (age : 0 < s) (depth : x ∈ Icc 0 1) :
    impulse s x = 2 * ∑' n : ℕ, Real.cos (((n : ℝ) + 1 / 2) * π * x) *
      Real.exp (-(((n : ℝ) + 1 / 2) * π) ^ 2 * s) := by
  let R := 1 / Real.sqrt s
  have aspect : 0 < R := by positivity
  have age_eq : 1 / R ^ 2 = s := by simp [R, Real.sq_sqrt age.le]
  have identity := poisson aspect x
  rw [age_eq, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at identity
  have real := congrArg Complex.re identity
  rw [Complex.ofReal_re, real_spectrum age x] at real
  change R / Real.sqrt π * slabCurve R (R * x) = _
  rwa [slabCurve_eq_images aspect depth]

end

end Navier.Semantics.DriftAffineKernelIdentity

/-- info: 'Navier.Semantics.DriftAffineKernelIdentity.impulse_eq_tsum_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineKernelIdentity.impulse_eq_tsum_cos
