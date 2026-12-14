import Navier.ObservationCertificates.ResidualTangency
import Navier.ObservationCertificates.ResidualTangency.FiniteBridge
import Navier.ObservationCertificates.ResidualTangency.RationalRotation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A fixed non-hit control for the conservative tangency cutoff. -/

namespace Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl

open ResidualOrbitRotation

noncomputable section

def cutoff : ℕ := 2 ^ 45

def separationPower : ℕ := 100000000000

def gapPower : ℕ := 2 * separationPower

def chordConstant : ℝ := 1 / (2 : ℝ) ^ (separationPower + 1)

def gapConstant : ℝ := chordConstant ^ 2 / 2

/-- The Baker–Wüstholz bound for this exact rotation
and target, supplied as a premise to the control. -/
def PublishedSeparation : Prop :=
  ∀ n : ℕ, 0 < n → rationalRotation ^ n ≠ (-1 : Circle) →
    chordConstant / ((n : ℝ) + 1) ^ separationPower <
      ‖((rationalRotation ^ n : Circle) : ℂ) + 1‖

def source (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * (1 + ((rationalRotation ^ n : Circle) : ℂ).re) -
    (1 / 1000) * (2 / 5) ^ n

theorem no_positive_hit {n : ℕ} (hn : 0 < n) : rationalRotation ^ n ≠ (-1 : Circle) := by
  have torsion : IsOfFinOrder (-1 : Circle) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp [sq]⟩
  exact no_positive_hit_of_torsion_target rationalRotation_infinite_order torsion hn

private theorem gap_eq (n : ℕ) :
    phaseGap rationalRotation (-1) n = 1 + ((rationalRotation ^ n : Circle) : ℂ).re := by
  simp [phaseGap]

private theorem source_scaled (n : ℕ) :
    source n = (1 / 2 : ℝ) ^ n * (phaseGap rationalRotation (-1) n - (1 / 1000) * (4 / 5) ^ n) := by
  have hpow : (1 / 2 : ℝ) ^ n * (4 / 5) ^ n = (2 / 5) ^ n := by
    rw [← mul_pow]
    norm_num
  rw [source, gap_eq, ← hpow]
  ring

private def model : Decomposition source where
  rotation := rationalRotation
  target := -1
  transient := 0
  amplitude := 1
  radius := 1 / 2
  scale := 1 / 1000
  ratio := 4 / 5
  degree := 0
  amplitude_pos := by norm_num
  radius_pos := by norm_num
  scale_nonneg := by norm_num
  ratio_nonneg := by norm_num
  error n _ := by
    rw [source_scaled, one_mul, envelope, pow_zero, mul_one,
      show (1 / 2 : ℝ) ^ n * (phaseGap rationalRotation (-1) n - (1 / 1000) * (4 / 5) ^ n) -
          (1 / 2) ^ n * phaseGap rationalRotation (-1) n =
          -((1 / 2) ^ n * ((1 / 1000) * (4 / 5) ^ n)) by ring, abs_neg]
    exact abs_of_nonneg (by positivity) |>.le

private theorem log_two_bound : Real.log (2 : ℝ) ≤ 7 / 10 := by
  linarith [Real.log_two_lt_d9]

private theorem log_ratio_bound : Real.log (4 / 5 : ℝ) ≤ -(1 / 5) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 5 by norm_num)
  linarith

/-- The initial conservative tail inequality, checked in logarithms so the
large integer exponents are only ever used symbolically. -/
theorem cutoff_product :
    (2 : ℝ) ^ (gapPower + 2) * ((cutoff : ℝ) + 1) ^ gapPower *
      (4 / 5) ^ cutoff ≤ 1 := by
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hlogN : Real.log ((cutoff : ℝ) + 1) ≤ 46 * (7 / 10) := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ 46) := Real.log_le_log (by positivity) (by norm_num [cutoff])
      _ = 46 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left log_two_bound (by norm_num)
  calc
    _ ≤ ((gapPower + 2 : ℕ) : ℝ) * (7 / 10) + (gapPower : ℝ) * (46 * (7 / 10)) +
        (cutoff : ℝ) * -(1 / 5) := by
      gcongr
      · exact log_two_bound
      · exact log_ratio_bound
    _ ≤ _ := by norm_num [gapPower, separationPower, cutoff]

/-- The consecutive tail multiplier is at most one at the cutoff. -/
theorem cutoff_ratio :
    (4 / 5 : ℝ) * (((cutoff : ℝ) + 2) / ((cutoff : ℝ) + 1)) ^ gapPower ≤ 1 := by
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hratio : Real.log (((cutoff : ℝ) + 2) / ((cutoff : ℝ) + 1)) ≤
      1 / ((cutoff : ℝ) + 1) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  calc
    _ ≤ -(1 / 5) + (gapPower : ℝ) * (1 / ((cutoff : ℝ) + 1)) := by
      gcongr
      exact log_ratio_bound
    _ ≤ _ := by norm_num [cutoff, gapPower, separationPower]

private theorem gapConstant_eq : gapConstant = 1 / (2 * (2 : ℝ) ^ (gapPower + 2)) := by
  rw [gapConstant, chordConstant, div_pow, one_pow, ← pow_mul]
  rw [show (separationPower + 1) * 2 = gapPower + 2 by unfold gapPower; omega]
  ring

private theorem envelope_at_cutoff : envelope (1 / 1000) (4 / 5) gapPower cutoff ≤ gapConstant := by
  rw [gapConstant_eq, le_div_iff₀ (by positivity)]
  calc
    _ = (1 / 500 : ℝ) * ((2 : ℝ) ^ (gapPower + 2) * ((cutoff : ℝ) + 1) ^ gapPower *
        (4 / 5) ^ cutoff) := by unfold envelope; ring
    _ ≤ (1 / 500 : ℝ) * 1 := mul_le_mul_of_nonneg_left cutoff_product (by norm_num)
    _ ≤ _ := by norm_num

theorem nonnegative_tail (separation : PublishedSeparation) {n : ℕ} (hn : cutoff ≤ n) :
    0 ≤ source n := by
  have hn0 : 0 < n := (show 0 < cutoff by decide).trans_le hn
  have hchord : chordConstant / ((n : ℝ) + 1) ^ separationPower ≤
      ‖((rationalRotation ^ n : Circle) : ℂ) - ((-1 : Circle) : ℂ)‖ := by
    simpa using (separation n hn0 (no_positive_hit hn0)).le
  apply model.nonnegative_of_gap (start := cutoff) (power := gapPower) (constant := gapConstant)
    (Nat.zero_le _) hn
  · exact power_gap_of_chord (by unfold chordConstant; positivity) hchord
  · simpa only [model, zero_add, one_mul] using envelope_at_cutoff
  · simpa only [model, zero_add] using cutoff_ratio

private theorem source_nonnegative_of_relative {n : ℕ}
    (h : (1 / 1000 : ℝ) * (4 / 5) ^ n ≤ 1 + ((rationalRotation ^ n : Circle) : ℂ).re) :
    0 ≤ source n := by
  rw [source_scaled, gap_eq]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h)

end

/-- Check successive scaled source numerators with just a Gaussian integer
and two integer powers carried between steps. -/
private def checkPrefix : ℕ → GaussianInt → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | steps + 1, numerator, five, four =>
      decide (four ≤ 1000 * (five + numerator.re)) &&
        checkPrefix steps (numerator * rotationNumerator) (five * 5) (four * 4)

private theorem checkPrefix_sound (steps start : ℕ)
    (checked : checkPrefix steps (rotationNumerator ^ start) (5 ^ start) (4 ^ start) = true)
    {n : ℕ} (hstart : start ≤ n) (hstop : n < start + steps) :
    (4 : ℤ) ^ n ≤ 1000 * (5 ^ n + (rotationNumerator ^ n).re) := by
  induction steps generalizing start with
  | zero => omega
  | succ steps ih =>
    simp only [checkPrefix, Bool.and_eq_true, decide_eq_true_eq] at checked
    rcases eq_or_lt_of_le hstart with rfl | later
    · exact checked.1
    · exact ih (start + 1) (by simpa only [pow_succ] using checked.2) (by omega) (by omega)

set_option maxRecDepth 8192 in
private theorem prefix_checked : checkPrefix 264 rotationNumerator 5 4 = true := by
  decide +kernel

theorem nonnegative_prefix {n : ℕ} (hn : 0 < n) (hnM : n < 265) : 0 ≤ source n := by
  apply source_nonnegative_of_relative
  have hnZ := checkPrefix_sound 264 1 (by simpa only [pow_one] using prefix_checked) hn hnM
  have hnR : (4 : ℝ) ^ n ≤ 1000 * (5 ^ n + ((rotationNumerator ^ n).re : ℝ)) := by
    exact_mod_cast hnZ
  have hpos : (0 : ℝ) < 5 ^ n := by positivity
  rw [rationalRotation_re_pow, div_pow]
  calc
    _ = (4 : ℝ) ^ n / (1000 * 5 ^ n) := by ring
    _ ≤ (1000 * (5 ^ n + ((rotationNumerator ^ n).re : ℝ))) / (1000 * 5 ^ n) :=
      div_le_div_of_nonneg_right hnR (by positivity)
    _ = _ := by field_simp

theorem source_eq_closed_form (n : ℕ) :
    source n = (1 / 2 : ℝ) ^ n * (1 + (((3 + 4 * Complex.I) / 5) ^ n).re) -
      (1 / 1000) * (2 / 5) ^ n := by
  rw [source, Circle.coe_pow, rationalRotation_eq_complex]

theorem nonnegative_bridge {n : ℕ} (hnM : 265 ≤ n) (hnT : n ≤ cutoff) : 0 ≤ source n := by
  apply source_nonnegative_of_relative
  rw [Circle.coe_pow, rationalRotation_eq_complex]
  exact FiniteBridge.Witness.control_bridge FiniteBridge.nonhitWitness_metadata
    FiniteBridge.nonhitWitness_approximates hnM hnT

/-- The exact prefix, finite bridge, and conservative tail cover all positive
indices of the signed source. -/
theorem nonnegative (separation : PublishedSeparation) {n : ℕ} (hn : 0 < n) : 0 ≤ source n := by
  exact nonnegative_of_cover (source := source) (rotation := rationalRotation) (target := -1)
    (entry := 265) (stop := cutoff) (tail := cutoff)
    le_rfl (fun _ h0 hM => nonnegative_prefix h0 hM)
    (fun _ hM hT => nonnegative_bridge hM hT.le)
    (fun _ hT _ => nonnegative_tail separation hT)
    (fun _ h0 _ hit => (no_positive_hit h0 hit).elim) n hn

/-- info: '_private.Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl.0.Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl.prefix_checked'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_checked

/-- info: 'Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl.nonnegative'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonnegative

end Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl
