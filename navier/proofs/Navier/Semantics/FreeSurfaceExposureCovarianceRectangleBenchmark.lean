import Navier.Semantics.FreeSurfaceWindowCrossBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The rectangle benchmark uses widths `(1/2, 1)` and one active
axis, `s⋆ = sin(π/2) = 1`, `α = 1/2`, `Λ = 2`, unit budgets `R₂ = S₂ = 1`, `M = 7,327`,
`J = 2,949`, `eps = 1/1000`. The cross decision on the resulting `Q` and `θ` accepts. Bounds used:
`H_n - log(n + 1/2)` decreasing (from the `artanh` series), `log 2 < 0.6931471808`,
`π > 3.141592`, a telescoped tail for the odd reciprocal cubes, and `√x ≤ y` from `x ≤ y²`. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark

open Set FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

local notation "π" => Real.pi

/-! ### Harmonic numbers -/

/-- `1/(n+1) ≤ log(n + 3/2) - log(n + 1/2)`, the first term of the `artanh` series at
`x = 1/(2n+2)`. -/
theorem inv_succ_le_log_step (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 3 / 2) - Real.log ((n : ℝ) + 1 / 2) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  set x : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hx1⟩)
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have e1 : 1 + x = ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1) := by
    rw [hx]
    field_simp
    ring
  have e2 : 1 - x = ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
    rw [hx]
    field_simp
    ring
  rw [e1, e2, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)] at h0
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e3 : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * x ^ (2 * 0 + 1) = 1 / ((n : ℝ) + 1) := by
    calc (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * x ^ (2 * 0 + 1) = 2 * x := by norm_num
      _ = 1 / ((n : ℝ) + 1) := by
        rw [hx]
        field_simp
  rw [e3] at h0
  linarith

/-- `H_n - log(n + 1/2)` is antitone. -/
theorem harmonic_sub_log_antitone {m n : ℕ} (h : m ≤ n) :
    FreeSurfaceExposureCovariance.harmonic n - Real.log ((n : ℝ) + 1 / 2) ≤
      FreeSurfaceExposureCovariance.harmonic m - Real.log ((m : ℝ) + 1 / 2) := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hstep := inv_succ_le_log_step n
    have hH : FreeSurfaceExposureCovariance.harmonic (n + 1) =
        FreeSurfaceExposureCovariance.harmonic n + 1 / ((n : ℝ) + 1) := by
      simp only [FreeSurfaceExposureCovariance.harmonic, Finset.sum_range_succ]
    rw [hH, show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 by push_cast; ring]
    linarith

theorem harmonic_46 :
    FreeSurfaceExposureCovariance.harmonic 46 =
      5943339269060627227 / 1345655451257488800 := by
  simp only [FreeSurfaceExposureCovariance.harmonic, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num

/-- The upper bound of `H_2949` used by the benchmark. -/
def harmonicBound : ℝ :=
  5943339269060627227 / 1345655451257488800 + 6 * 0.6931471808 + (5899 / 5952 - 1)

/-- `H_2949 ≤ H_46 + log(5899/93)`, with `log(5899/93) = 6 log 2 + log(5899/5952)`. -/
theorem harmonic_2949_le : FreeSurfaceExposureCovariance.harmonic 2949 ≤ harmonicBound := by
  have h := harmonic_sub_log_antitone (show 46 ≤ 2949 by norm_num)
  rw [harmonic_46] at h
  have hlog : Real.log ((2949 : ℕ) + 1 / 2 : ℝ) - Real.log ((46 : ℕ) + 1 / 2 : ℝ) =
      6 * Real.log 2 + Real.log (5899 / 5952) := by
    rw [← Real.log_div (by norm_num) (by norm_num),
      show (((2949 : ℕ) : ℝ) + 1 / 2) / (((46 : ℕ) : ℝ) + 1 / 2) = 2 ^ 6 * (5899 / 5952) by
        norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  have hr := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5899 / 5952 by norm_num)
  unfold harmonicBound
  linarith

/-! ### Odd reciprocal cubes -/

/-- `1/(p+1)³ ≤ (1/4)(1/p² - 1/(p+2)²)` for `p > 0`. -/
theorem odd_cube_step {p : ℝ} (hp : 0 < p) :
    1 / (p + 1) ^ 3 ≤ (1 / p ^ 2 - 1 / (p + 2) ^ 2) / 4 := by
  rw [div_sub_div _ _ (by positivity) (by positivity), div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) hp, mul_pos (mul_pos hp hp) (mul_pos hp hp)]

/-- Telescoped tail: `Σ_(j < K) 1/(2(m+j)+1)³ ≤ (1/4)(1/(2m)² - 1/(2(m+K))²)`. -/
theorem odd_cube_tail {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    ∑ j ∈ Finset.range K, 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ 3 ≤
      (1 / (2 * (m : ℝ)) ^ 2 - 1 / (2 * ((m + K : ℕ) : ℝ)) ^ 2) / 4 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hp : (0 : ℝ) < 2 * ((m + K : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + K)
      linarith
    have hstep := odd_cube_step hp
    rw [show (2 * ((m + K : ℕ) : ℝ) + 2) = 2 * ((m + (K + 1) : ℕ) : ℝ) by push_cast; ring] at hstep
    linarith

/-- The rational bound `c` of `Σ_(q odd) q⁻³`: ten exact terms and the tail bound `1/1600`. -/
def oddCubeBound : ℝ := 3237597973008257555852 / 3079976059450620705375 + 1 / 1600

theorem odd_cube_sum_le :
    ∑ k ∈ Finset.range 1475, 1 / (2 * (k : ℝ) + 1) ^ 3 ≤ oddCubeBound := by
  rw [show 1475 = 10 + 1465 by norm_num, Finset.sum_range_add]
  have htail := odd_cube_tail (m := 10) (by norm_num) 1465
  have hhead : ∑ k ∈ Finset.range 10, 1 / (2 * (k : ℝ) + 1) ^ 3 =
      3237597973008257555852 / 3079976059450620705375 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hcast : ∀ x : ℕ, (((10 + x : ℕ) : ℝ)) = 10 + (x : ℝ) := fun x => by push_cast; ring
  simp only [hcast] at htail
  have hpos : (0 : ℝ) ≤ 1 / (2 * ((10 + 1465 : ℕ) : ℝ)) ^ 2 := by positivity
  unfold oddCubeBound
  rw [hhead]
  have : ∑ x ∈ Finset.range 1465, 1 / (2 * ((10 + x : ℕ) : ℝ) + 1) ^ 3 =
      ∑ x ∈ Finset.range 1465, 1 / (2 * (10 + (x : ℝ)) + 1) ^ 3 :=
    Finset.sum_congr rfl fun x _ => by rw [hcast]
  push_cast at htail ⊢
  linarith

/-! ### The benchmark operands -/

/-- Widths `(1/2, 1)`: one active axis, `s⋆ = sin(π/2) = 1`, `α = 1/2`, `Λ = 2`, `M = 7,327`,
`J = 2,949`. The operand `8 c / π²` bounds the sum `(8/π²) Σ_(q odd ≤ J) q⁻³`
by `odd_cube_sum_le`. -/
def h25Ops : RectangleOperands := ⟨7327, 2949, 1, 1 / 2, 2, 1, 8 * oddCubeBound / π ^ 2⟩

theorem h25_sStar : h25Ops.sStar ≤ Real.sin (π * (1 / 2)) := by
  rw [mul_one_div, Real.sin_pi_div_two]
  norm_num [h25Ops]

theorem h25Ops_valid : h25Ops.Valid := by
  have hpi := Real.pi_gt_d6
  refine ⟨by norm_num [h25Ops], by norm_num [h25Ops], by norm_num [h25Ops], by norm_num [h25Ops],
    by norm_num [h25Ops], by norm_num [h25Ops], ?_, ?_, by norm_num [h25Ops]⟩
  · simp only [h25Ops, oddCubeBound]
    positivity
  · simp only [h25Ops, oddCubeBound]
    rw [div_le_iff₀ (by positivity)]
    norm_num
    nlinarith

/-- `θ = S₂/(α(M+1)) = 1/3664` at `S₂ = 1`. -/
theorem h25_theta : h25Ops.theta 1 = 1 / 3664 := by
  norm_num [RectangleOperands.theta, h25Ops]

def leadingBound : ℝ := 4873950319 / 25000000000000

def expansionBound : ℝ := 2069387143 / 50000000000000

def centeringBound : ℝ := 5673621199 / 100000000000000

theorem h25_Q_le :
    h25Ops.Q ≤ 1 / (2950 * 7328) + (leadingBound + expansionBound + centeringBound) ^ 2 := by
  have hpi := Real.pi_gt_d6
  have hpi0 : 0 < π := Real.pi_pos
  have hH := harmonic_2949_le
  have hH0 : 0 ≤ FreeSurfaceExposureCovariance.harmonic 2949 := by
    unfold FreeSurfaceExposureCovariance.harmonic
    exact Finset.sum_nonneg fun k _ => by positivity
  have haM : h25Ops.aM = 1 / 7327 ^ 2 + 2 / 7328 ^ 3 := by
    norm_num [RectangleOperands.aM, h25Ops]
  have hβ : h25Ops.β = 4379 / 7328 := by
    norm_num [RectangleOperands.β, h25Ops]
  have hnear : h25Ops.nearSq = 1 / (2950 * 7328) := by
    norm_num [RectangleOperands.nearSq, h25Ops]
  -- the leading term
  have hlead : h25Ops.leading ≤ leadingBound := by
    have hT : h25Ops.TJ ≤ 3 + 2 * harmonicBound := by
      simp only [RectangleOperands.TJ, h25Ops]
      norm_num
      linarith
    unfold RectangleOperands.leading
    rw [div_le_iff₀ (by norm_num [h25Ops]; positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by unfold leadingBound; norm_num [h25Ops]; positivity, ?_⟩
    have hT0 : 0 ≤ h25Ops.TJ := by
      simp only [RectangleOperands.TJ, h25Ops]
      norm_num
      linarith
    have h1 : h25Ops.aM * h25Ops.TJ ≤ h25Ops.aM * (3 + 2 * harmonicBound) :=
      mul_le_mul_of_nonneg_left hT (by rw [haM]; norm_num)
    have h2 : h25Ops.aM * (3 + 2 * harmonicBound) ≤ (leadingBound * (2 * 3.141592 * (1 / 2))) ^ 2 := by
      rw [haM]
      unfold harmonicBound leadingBound
      norm_num
    have h3 : (leadingBound * (2 * 3.141592 * (1 / 2))) ^ 2 ≤
        (leadingBound * (2 * π * h25Ops.α)) ^ 2 := by
      have : leadingBound * (2 * 3.141592 * (1 / 2)) ≤ leadingBound * (2 * π * h25Ops.α) := by
        simp only [h25Ops]
        unfold leadingBound
        nlinarith
      exact pow_le_pow_left₀ (by unfold leadingBound; norm_num) this 2
    linarith
  -- the expansion term
  have hexp : h25Ops.expansion ≤ expansionBound := by
    unfold RectangleOperands.expansion
    rw [hβ, div_le_iff₀ (by norm_num [h25Ops]; positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by unfold expansionBound; norm_num [h25Ops]; positivity, ?_⟩
    have h1 : ((h25Ops.d : ℝ) * h25Ops.J * ((h25Ops.J : ℝ) + 1) / 2) ≤
        (expansionBound * (3.141592 * (1 / 2) * 7327 ^ 2 * (4379 / 7328))) ^ 2 := by
      unfold expansionBound
      norm_num [h25Ops]
    have h2 : expansionBound * (3.141592 * (1 / 2) * 7327 ^ 2 * (4379 / 7328)) ≤
        expansionBound * (π * h25Ops.α * (h25Ops.M : ℝ) ^ 2 * (4379 / 7328)) := by
      simp only [h25Ops]
      unfold expansionBound
      push_cast
      nlinarith
    have h3 := pow_le_pow_left₀ (by unfold expansionBound; norm_num) h2 2
    linarith
  -- the centering term
  have hcen : h25Ops.centering ≤ centeringBound := by
    unfold RectangleOperands.centering
    refine Real.sqrt_le_iff.mpr ⟨by unfold centeringBound; norm_num, ?_⟩
    have hpi4 : (3.141592 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) hpi.le 4
    have e : h25Ops.UJ * (h25Ops.aM * h25Ops.Λ / (2 * π ^ 2 * h25Ops.α)) =
        16 * oddCubeBound * (1 / 7327 ^ 2 + 2 / 7328 ^ 3) / π ^ 4 := by
      rw [haM]
      simp only [h25Ops]
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have hc : 16 * oddCubeBound * (1 / 7327 ^ 2 + 2 / 7328 ^ 3) ≤
        centeringBound ^ 2 * 3.141592 ^ 4 := by
      unfold oddCubeBound centeringBound
      norm_num
    nlinarith [sq_nonneg centeringBound]
  -- assemble
  have hl0 : 0 ≤ h25Ops.leading := by
    unfold RectangleOperands.leading
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num [h25Ops]; positivity)
  have he0 : 0 ≤ h25Ops.expansion := by
    unfold RectangleOperands.expansion
    rw [hβ]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num [h25Ops]; positivity)
  have ha0 : 0 ≤ h25Ops.alternative := by
    unfold RectangleOperands.alternative
    rw [hβ]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num [h25Ops]; positivity)
  have hc0 : 0 ≤ h25Ops.centering := Real.sqrt_nonneg _
  have hmin : 0 ≤ min (h25Ops.leading + h25Ops.expansion) h25Ops.alternative + h25Ops.centering :=
    add_nonneg (le_min (add_nonneg hl0 he0) ha0) hc0
  have hle : min (h25Ops.leading + h25Ops.expansion) h25Ops.alternative + h25Ops.centering ≤
      leadingBound + expansionBound + centeringBound := by
    have := min_le_left (h25Ops.leading + h25Ops.expansion) h25Ops.alternative
    linarith
  unfold RectangleOperands.Q
  rw [hnear]
  have := pow_le_pow_left₀ hmin hle 2
  linarith

/-- At `M = 7,327` and `J = 2,949`, the cross decision accepts at `eps = 1/1000`
with unit budgets. -/
theorem h25_rectangle_accepts :
    crossDecision 2 (1 * 1 * h25Ops.Q) (h25Ops.theta 1) (1 / 1000) = .accept := by
  have hQ := h25_Q_le
  have hQ0 : 0 ≤ h25Ops.Q := RectangleOperands.Q_nonneg h25Ops_valid
  rw [crossDecision_accept_iff (by norm_num) (by simpa using hQ0)
    (RectangleOperands.theta_nonneg h25Ops_valid zero_le_one) (by norm_num), h25_theta]
  refine ⟨by norm_num, ?_⟩
  have hnum : 4 * (1 / (2950 * 7328) + (leadingBound + expansionBound + centeringBound) ^ 2) ≤
      (1 / 1000 - 1 / 3664 : ℝ) ^ 2 := by
    unfold leadingBound expansionBound centeringBound
    norm_num
  nlinarith

/-- For these operands, `RectangleCrossBound` and `v ≤ 2` bound the absolute exposure
change by `1/1000`. -/
theorem h25_rectangle_sound {v t m : ℝ} (h : RectangleCrossBound h25Ops 1 1 v t m)
    (hv : v ≤ 2) : |2 * m + t| ≤ 1 / 1000 := by
  have hacc := h25_rectangle_accepts
  exact crossDecision_accept_sound hacc h.admissible hv h.cross h.omitted

end
end Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.inv_succ_le_log_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.inv_succ_le_log_step

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.harmonic_sub_log_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.harmonic_sub_log_antitone

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.harmonic_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.harmonic_46

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.harmonic_2949_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.harmonic_2949_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.odd_cube_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.odd_cube_step

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.odd_cube_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.odd_cube_tail

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.odd_cube_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.odd_cube_sum_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_sStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_sStar

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25Ops_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25Ops_valid

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_theta

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_Q_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_Q_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_rectangle_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_rectangle_accepts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_rectangle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark.h25_rectangle_sound
