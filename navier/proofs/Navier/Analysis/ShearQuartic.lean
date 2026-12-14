import Navier.Analysis.ShearNonlinearTime
import Navier.Analysis.ShearPolynomial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# terminal polynomial and optimized value

The two lists specify the proposed numerator 2F + ∑ Nⱼ²/wⱼ.
The Fourier derivation is checked separately in Rust. Here the input
to the continuum transfer is a uniform fixed-time energy enclosure
using exactly this polynomial.
-/

namespace Navier.Shear.Nonlinear

open Real Set Polynomial

set_option autoImplicit false

def positiveTerms : List Term :=
  [⟨5, 0, 3564, 1⟩, ⟨6, 1, 192924, 25⟩,
   ⟨6, 2, 36, 1⟩, ⟨7, 0, 87940838459, 3638250⟩,
   ⟨8, 1, 1329754, 525⟩, ⟨8, 2, 36, 1⟩,
   ⟨9, 0, 1487109, 250⟩, ⟨9, 1, 2412, 25⟩,
   ⟨10, 0, 264459823, 1819125⟩, ⟨11, 1, 49804, 525⟩,
   ⟨12, 0, 125554423, 173250⟩, ⟨12, 2, 1296, 25⟩,
   ⟨13, 1, 280964, 525⟩, ⟨14, 0, 2152168267406233, 677471256000⟩,
   ⟨14, 2, 1296, 25⟩, ⟨15, 1, 642, 5⟩,
   ⟨16, 0, 834044, 4725⟩, ⟨17, 0, 118190491, 1039500⟩,
   ⟨17, 1, 324, 875⟩, ⟨20, 0, 1234844, 165375⟩,
   ⟨21, 1, 324, 875⟩, ⟨22, 0, 1464640351, 200103750⟩,
   ⟨23, 1, 72, 125⟩, ⟨25, 0, 982923, 14822500⟩,
   ⟨25, 1, 72, 125⟩, ⟨26, 0, 714851, 288750⟩,
   ⟨30, 0, 2523859559, 24546060000⟩, ⟨31, 0, 3165669, 16200625⟩,
   ⟨32, 0, 3, 875⟩, ⟨33, 0, 638971, 6352500⟩,
   ⟨36, 0, 11061, 85229375⟩, ⟨38, 0, 13, 13750⟩,
   ⟨40, 0, 2287, 1960000⟩, ⟨41, 0, 9, 27500⟩,
   ⟨42, 0, 99, 1408750⟩, ⟨46, 0, 2287, 1960000⟩,
   ⟨47, 0, 36, 704375⟩, ⟨53, 0, 36, 704375⟩,
   ⟨54, 0, 576, 81003125⟩, ⟨55, 0, 9, 30625⟩,
   ⟨60, 0, 576, 81003125⟩, ⟨62, 0, 288, 3521875⟩,
   ⟨64, 0, 9, 153125⟩, ⟨70, 0, 9, 153125⟩]

def negativeTerms : List Term :=
  [⟨5, 1, 2592, 1⟩, ⟨6, 0, 183107901, 12250⟩,
   ⟨7, 1, 4020358, 525⟩, ⟨7, 2, 72, 1⟩,
   ⟨8, 0, 356226174311629, 19356321600⟩, ⟨10, 1, 101086, 525⟩,
   ⟨11, 0, 38396178215837, 67747125600⟩, ⟨12, 1, 5046, 25⟩,
   ⟨13, 0, 8766589813, 3638250⟩, ⟨13, 2, 2592, 25⟩,
   ⟨14, 1, 241778, 525⟩, ⟨15, 0, 677094557, 404250⟩,
   ⟨18, 0, 1968201, 269500⟩, ⟨18, 1, 324, 875⟩,
   ⟨19, 0, 131587829, 11434500⟩, ⟨20, 1, 324, 875⟩,
   ⟨21, 0, 790937, 61875⟩, ⟨22, 1, 72, 125⟩,
   ⟨23, 0, 629906, 259875⟩, ⟨24, 0, 65072979, 247940000⟩,
   ⟨26, 1, 72, 125⟩, ⟨27, 0, 76206177, 123970000⟩,
   ⟨28, 0, 215181, 336875⟩, ⟨29, 0, 31421, 96250⟩,
   ⟨34, 0, 6828867, 64802500⟩, ⟨35, 0, 2011, 577500⟩,
   ⟨37, 0, 396, 16200625⟩, ⟨39, 0, 99, 704375⟩,
   ⟨43, 0, 2287, 980000⟩, ⟨50, 0, 72, 704375⟩,
   ⟨52, 0, 9, 61250⟩, ⟨57, 0, 1152, 81003125⟩,
   ⟨58, 0, 9, 61250⟩, ⟨59, 0, 144, 3521875⟩,
   ⟨65, 0, 144, 3521875⟩, ⟨67, 0, 18, 153125⟩]

noncomputable section

def numerator (t : ℝ) :=
  eval positiveTerms (exp (-t)) t - eval negativeTerms (exp (-t)) t

def quartic (t : ℝ) := numerator t / G t

variable {t T ε : ℝ}

theorem gain_range (ht : t ∈ Icc (0 : ℝ) 1) : G t ∈ Icc (16 / 25 : ℝ) 4 := by
  let x := exp (-t)
  have lo : 1 / 3 ≤ x := by
    refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg ht.2))
    rw [exp_neg, one_div, inv_le_inv₀ (by norm_num) (exp_pos _)]
    linarith [exp_one_lt_d9]
  have hi : x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have xp : 0 ≤ x := by positivity
  change gainSq x ∈ _
  unfold gainSq
  constructor
  · rcases le_total x (3 / 4) with h | h
    · have z : 1 ≤ 6 * (x - x^2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h)]
      linarith only [one_le_pow₀ z (n := 2), sq_nonneg (x^2), sq_nonneg (2 * (x^2 - x^5))]
    · have w : 9 / 2 * (1 - x) ≤ 6 * (x - x^2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)]
      have a : 1 - 4 * (1 - x) ≤ (x^2)^2 := by
        nlinarith only [sq_nonneg (x^2 - 1), sq_nonneg (x - 1)]
      linarith only [a, pow_le_pow_left₀ (by linarith) w 2, sq_nonneg (81 * (1 - x) - 8),
        sq_nonneg (2 * (x^2 - x^5))]
  · have mid : |6 * (x - x^2)| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x - 1/2)]
    have last : |2 * (x^2 - x^5)| ≤ 1 := by
      have h : x^2 - x^5 ≤ 2 * x^2 * (1 - x^2) := by
        linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hi),
          mul_nonneg (pow_nonneg xp 3) (sq_nonneg (1-x))]
      exact abs_le.mpr ⟨by linarith [pow_le_pow_of_le_one xp hi (show 2 ≤ 5 by decide)],
        by nlinarith only [h, sq_nonneg (x^2 - 1/2)]⟩
    linarith only [pow_le_one₀ (sq_nonneg x) (pow_le_one₀ xp hi) (n := 2),
      sq_le_sq.mpr (mid.trans (le_abs_self _)), sq_le_sq.mpr (last.trans (le_abs_self _))]

/-- Enclose a nonnegative difference of two nonnegative sums at the peak.
Swap lists for a loss. The two sides pay for rounding independently. -/
theorem LinearPeak.enclose_difference (p : LinearPeak T) (pos neg : List Term) (lo hi : ℕ)
    (lower : floorSum neg 522936639 648294973 + neg.length + lo ≤
      floorSum pos 522936638 648294972)
    (upper : floorSum pos 522936639 648294973 + pos.length ≤
      floorSum neg 522936638 648294972 + hi) :
    (eval pos (exp (-T)) T - eval neg (exp (-T)) T) * 10^10 ∈ Icc (lo : ℝ) hi := by
  have box := enclose_box (t := T) (x := 522936638) (X := 522936639)
    (y := 648294972) (Y := 648294973)
    (by constructor <;> norm_num <;> linarith [p.coordinate.1, p.coordinate.2])
    (by constructor <;> norm_num <;> linarith [p.time.1, p.time.2])
  have low := (Nat.cast_le (α := ℝ)).mpr lower
  have high := (Nat.cast_le (α := ℝ)).mpr upper
  push_cast at low high
  exact ⟨by linarith only [low, (box pos).1, (box neg).2],
    by linarith only [high, (box pos).2, (box neg).1]⟩

theorem LinearPeak.loss_box (p : LinearPeak T) :
    -numerator T * 10^10 ∈ Icc (7302860031 : ℝ) 7302992654 := by
  rw [numerator, neg_sub]
  exact_mod_cast p.enclose_difference negativeTerms positiveTerms 7302860031 7302992654
    (by decide) (by decide)

theorem LinearPeak.numerator_bound (p : LinearPeak T) :
    numerator T * 10^10 ≤ -7302860031 := by
  linarith only [p.loss_box.1]

/-- At the linear peak, changing the denominator works in our favor:
G only falls, and the reference numerator is negative. -/
theorem LinearPeak.quartic_rise (p : LinearPeak T) (ht : t ∈ Icc (0 : ℝ) 1) :
    quartic t - quartic T ≤ 1250000 * |t - T| := by
  have pos : 0 < G t := by linarith [(gain_range ht).1]
  have peak : 0 < G T := pos.trans_le (p.max ht)
  have neg : quartic T ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith only [p.numerator_bound]) peak.le
  have diff : numerator t - numerator T ≤ 783884 * |t - T| := by
    have a := (abs_le.mp (lip positiveTerms ht p.mem)).2
    have b := (abs_le.mp (lip negativeTerms ht p.mem)).1
    rw [show cost positiveTerms = 392061 by decide] at a
    rw [show cost negativeTerms = 391823 by decide] at b
    push_cast at a b
    unfold numerator
    linarith only [a, b]
  have eq : quartic T * G T = numerator T := div_mul_cancel₀ _ peak.ne'
  apply le_of_mul_le_mul_right _ pos
  rw [sub_mul, show quartic t * G t = numerator t from div_mul_cancel₀ _ pos.ne']
  linarith only [eq, diff, abs_nonneg (t - T), mul_le_mul_of_nonpos_left (p.max ht) neg,
    mul_le_mul_of_nonneg_left ((gain_range ht).1) (abs_nonneg (t - T))]

theorem LinearPeak.quartic_upper (p : LinearPeak T) (ht : t ∈ Icc (0 : ℝ) 1) :
    quartic t - quartic T ≤ 50168576 * |t - T| :=
  (p.quartic_rise ht).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

/-- Uniform scaled-branch remainder on the half disk, after restoring
physical energy. This is the remaining fixed-time analytic obligation. -/
def Timewise (J : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, |J t - ε^2 * G t - ε^4 * quartic t| ≤ (16 / 3 * 10^36) * ε^6

theorem LinearPeak.optimized (p : LinearPeak T) {J : ℝ → ℝ} (err : Timewise J ε) :
    |sSup (J '' Icc (0 : ℝ) 1) - ε^2 * G T - ε^4 * quartic T| ≤ 54 * 10^35 * ε^6 := by
  obtain ⟨lo, hi⟩ := p.sup_bounds_of_upper (fun _ ht => p.quartic_rise ht) err
  have := show 0 ≤ ε^6 by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.numerator_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.numerator_bound

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.quartic_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.quartic_upper

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.optimized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.optimized

/-- info: 'Navier.Shear.Nonlinear.gain_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.gain_range

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.quartic_rise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.quartic_rise
