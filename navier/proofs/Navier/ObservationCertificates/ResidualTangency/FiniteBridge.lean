import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.GCD

/-! The compressed finite cover for torsion targets `1` and `-1`, including
the outward phase checks for both supplied witnesses. -/

namespace Navier.ObservationCertificates.ResidualTangency.FiniteBridge

open scoped BigOperators ComplexConjugate

/-- A coprime rational approximation separates every index in the finite block
from the integer grid. The approximation is supplied as an outward error bound. -/
theorem integer_grid_separation {a b T n k : ℤ} {alpha : ℝ}
    (hcoprime : Int.gcd a b = 1) (hTb : T < b)
    (hn : 1 ≤ n) (hnT : n ≤ T)
    (happrox : |alpha - (a : ℝ) / (b : ℝ)| ≤ 1 / (2 * (b : ℝ) * (T : ℝ))) :
    1 / (2 * (b : ℝ)) ≤ |(n : ℝ) * alpha - (k : ℝ)| := by
  have hT : 0 < T := by omega
  have hb : 0 < b := hT.trans hTb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hnR : (0 : ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n by omega)
  have hnTR : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hdet : n * a - k * b ≠ 0 := by
    intro hz
    have hdvd : b ∣ n * a := ⟨k, by rw [mul_comm b k]; exact sub_eq_zero.mp hz⟩
    have hdn := Int.dvd_of_dvd_mul_left_of_gcd_one hdvd (by rwa [Int.gcd_comm])
    have hbn := Int.le_of_dvd (show 0 < n by omega) hdn
    omega
  have hnum : (1 : ℝ) ≤ |(n : ℝ) * (a : ℝ) - (k : ℝ) * (b : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdet
  have hscale :
      |(n : ℝ) * ((a : ℝ) / (b : ℝ)) - (k : ℝ)| * (b : ℝ) =
        |(n : ℝ) * (a : ℝ) - (k : ℝ) * (b : ℝ)| := by
    calc
      _ = |((n : ℝ) * ((a : ℝ) / (b : ℝ)) - (k : ℝ)) * (b : ℝ)| := by
        rw [abs_mul, abs_of_pos hbR]
      _ = _ := by congr 1; field_simp
  have hgrid : 1 / (b : ℝ) ≤ |(n : ℝ) * ((a : ℝ) / (b : ℝ)) - (k : ℝ)| :=
    (div_le_iff₀ hbR).2 (hscale.symm ▸ hnum)
  have herr : |(n : ℝ) * (alpha - (a : ℝ) / (b : ℝ))| ≤ 1 / (2 * (b : ℝ)) := by
    calc
      _ = (n : ℝ) * |alpha - (a : ℝ) / (b : ℝ)| := by rw [abs_mul, abs_of_nonneg hnR]
      _ ≤ (T : ℝ) * (1 / (2 * (b : ℝ) * (T : ℝ))) :=
        mul_le_mul hnTR happrox (abs_nonneg _) hTR.le
      _ = _ := by field_simp
  have hsplit : (n : ℝ) * ((a : ℝ) / (b : ℝ)) - (k : ℝ) =
      ((n : ℝ) * alpha - (k : ℝ)) + -((n : ℝ) * (alpha - (a : ℝ) / (b : ℝ))) := by
    ring
  have htriangle : 1 / (b : ℝ) ≤
      |(n : ℝ) * alpha - (k : ℝ)| + |(n : ℝ) * (alpha - (a : ℝ) / (b : ℝ))| := by
    calc
      _ ≤ |(n : ℝ) * ((a : ℝ) / (b : ℝ)) - (k : ℝ)| := hgrid
      _ ≤ _ := by
        rw [hsplit, ← abs_neg ((n : ℝ) * (alpha - (a : ℝ) / (b : ℝ)))]
        exact abs_add_le _ _
  have hinv : (1 / (b : ℝ)) = 2 * (1 / (2 * (b : ℝ))) := by field_simp
  linarith

/-- Separation from the integer grid gives a cosine gap. Subtract an even
integer to choose a representative of absolute value at most one. -/
theorem cosine_gap_of_integer_separation {x delta : ℝ} (hdelta : 0 ≤ delta)
    (hsep : ∀ k : ℤ, delta ≤ |x - (k : ℝ)|) :
    2 * delta ^ 2 ≤ 1 - Real.cos (Real.pi * x) := by
  let m : ℤ := ⌊(x + 1) / 2⌋
  let y : ℝ := x - (m : ℝ) * 2
  have hlo : (m : ℝ) ≤ (x + 1) / 2 := Int.floor_le _
  have hhi : (x + 1) / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hy : |y| ≤ 1 := by
    apply abs_le.mpr
    dsimp [y]
    constructor <;> linarith
  have hnear : delta ≤ |y| := by
    simpa only [y, Int.cast_mul, Int.cast_ofNat] using hsep (m * 2)
  have hperiod : Real.cos (Real.pi * y) = Real.cos (Real.pi * x) := by
    rw [show Real.pi * y = Real.pi * x - (m : ℝ) * (2 * Real.pi) by dsimp [y]; ring,
      Real.cos_sub_int_mul_two_pi]
  have habs : Real.cos (Real.pi * |y|) = Real.cos (Real.pi * y) := by
    rw [← Real.cos_abs (Real.pi * y), abs_mul, abs_of_pos Real.pi_pos]
  have hsin : delta ≤ Real.sin (Real.pi / 2 * |y|) :=
    hnear.trans (Real.le_sin_mul (abs_nonneg y) hy)
  calc
    2 * delta ^ 2 ≤ 2 * Real.sin (Real.pi / 2 * |y|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdelta hsin 2) (by norm_num)
    _ = 1 - Real.cos (Real.pi * |y|) := by
      rw [show Real.pi * |y| = 2 * (Real.pi / 2 * |y|) by ring, Real.cos_two_mul_eq_one_sub]
      ring
    _ = 1 - Real.cos (Real.pi * x) := by rw [habs, hperiod]

/-- Integer grid separation works for each of the two torsion targets. -/
theorem torsion_gap_of_integer_separation {x delta : ℝ} {zeta : ℂ}
    (hdelta : 0 ≤ delta) (hsep : ∀ k : ℤ, delta ≤ |x - (k : ℝ)|)
    (hzeta : zeta = 1 ∨ zeta = -1) :
    2 * delta ^ 2 ≤ 1 - (conj zeta * Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)).re := by
  rcases hzeta with rfl | rfl
  · simpa only [map_one, one_mul, Complex.exp_ofReal_mul_I_re] using
      cosine_gap_of_integer_separation hdelta hsep
  · have hshift : ∀ k : ℤ, delta ≤ |(x - 1) - (k : ℝ)| := by
      intro k
      rw [show x - 1 - (k : ℝ) = x - ((k + 1 : ℤ) : ℝ) by push_cast; ring]
      exact hsep (k + 1)
    have hcos : Real.cos (Real.pi * (x - 1)) = -Real.cos (Real.pi * x) := by
      rw [show Real.pi * (x - 1) = Real.pi * x - Real.pi by ring, Real.cos_sub_pi]
    simpa only [map_neg, map_one, neg_one_mul, Complex.neg_re, Complex.exp_ofReal_mul_I_re, hcos] using
      cosine_gap_of_integer_separation hdelta hshift

/-- The rational grid certificate bounds the real-part gap throughout the
finite block for a rotation written as `exp (i * pi * alpha)`. -/
theorem finite_torsion_gap {a b T : ℤ} {n : ℕ} {alpha : ℝ} {q zeta : ℂ}
    (hcoprime : Int.gcd a b = 1) (hTb : T < b)
    (hn : 1 ≤ n) (hnT : (n : ℤ) ≤ T)
    (happrox : |alpha - (a : ℝ) / (b : ℝ)| ≤ 1 / (2 * (b : ℝ) * (T : ℝ)))
    (hq : q = Complex.exp (((Real.pi * alpha : ℝ) : ℂ) * Complex.I))
    (hzeta : zeta = 1 ∨ zeta = -1) :
    1 / (2 * (b : ℝ) ^ 2) ≤ 1 - (conj zeta * q ^ n).re := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hsep (k : ℤ) : 1 / (2 * (b : ℝ)) ≤ |(n : ℝ) * alpha - (k : ℝ)| := by
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    simpa only [Int.cast_natCast] using integer_grid_separation hcoprime hTb hn' hnT happrox (k := k)
  have hpow : q ^ n =
      Complex.exp (((Real.pi * ((n : ℝ) * alpha) : ℝ) : ℂ) * Complex.I) := by
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, show 1 / (2 * (b : ℝ) ^ 2) = 2 * (1 / (2 * (b : ℝ))) ^ 2 by field_simp]
  exact torsion_gap_of_integer_separation (by positivity) hsep hzeta

noncomputable section

/-- The phase of the supplied rational rotation, in units of `pi`. -/
def controlAlpha : ℝ := 2 * Real.arctan (1 / 2) / Real.pi

theorem control_rotation_eq_exp :
    (3 + 4 * Complex.I) / 5 = Complex.exp (((Real.pi * controlAlpha : ℝ) : ℂ) * Complex.I) := by
  have hangle : Real.pi * controlAlpha = 2 * Real.arctan (1 / 2) := by
    unfold controlAlpha
    field_simp [Real.pi_ne_zero]
  have hcos : Real.cos (Real.pi * controlAlpha) = 3 / 5 := by
    rw [hangle, Real.cos_two_mul, Real.cos_sq_arctan]
    norm_num
  have hs : Real.sin (Real.arctan (1 / 2)) = (1 / 2) * Real.cos (Real.arctan (1 / 2)) :=
    (div_eq_iff (Real.cos_arctan_pos _).ne').1 (by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
  have hsin : Real.sin (Real.pi * controlAlpha) = 4 / 5 := by
    rw [hangle, Real.sin_two_mul, hs,
      show 2 * ((1 / 2 : ℝ) * Real.cos (Real.arctan (1 / 2))) * Real.cos (Real.arctan (1 / 2)) =
        Real.cos (Real.arctan (1 / 2)) ^ 2 by ring,
      Real.cos_sq_arctan]
    norm_num
  rw [Complex.exp_ofReal_mul_I, hcos, hsin]
  push_cast
  ring

end

/-- Integer fields of a finite-cover witness. -/
structure Witness where
  a : ℤ
  b : ℕ
  T : ℕ
  M : ℕ

/-- Exact obligations on the integer fields for the supplied rational rotation
and its relative remainder envelope `(1/1000) * (4/5)^n`. -/
structure Witness.Metadata (w : Witness) : Prop where
  numerator_positive : 0 < w.a
  start_positive : 1 ≤ w.M
  endpoints : w.M ≤ w.T
  denominator_gt_end : w.T < w.b
  coprime : Int.gcd w.a (w.b : ℤ) = 1
  remainder : 2 * w.b ^ 2 * 4 ^ w.M ≤ 1000 * 5 ^ w.M

/-- The outward approximation required in addition to the integer metadata. -/
def Witness.Approximates (w : Witness) (alpha : ℝ) : Prop :=
  |alpha - (w.a : ℝ) / (w.b : ℝ)| ≤ 1 / (2 * (w.b : ℝ) * (w.T : ℝ))

/-- The finite bridge shipped with the general logarithmic tail. -/
def nonhitWitness : Witness :=
  ⟨44875637465349, 152034616645736, 35184372088832, 265⟩

/-- The finite bridge shipped with the rotation-specific Yamada tail. -/
def yamadaWitness : Witness :=
  ⟨331693, 1123746, 262144, 98⟩

set_option exponentiation.threshold 265 in
theorem nonhitWitness_metadata : nonhitWitness.Metadata where
  numerator_positive := by decide
  start_positive := by decide
  endpoints := by decide
  denominator_gt_end := by decide
  coprime := by decide
  remainder := by decide

theorem yamadaWitness_metadata : yamadaWitness.Metadata where
  numerator_positive := by decide
  start_positive := by decide
  endpoints := by decide
  denominator_gt_end := by decide
  coprime := by decide
  remainder := by decide

theorem Witness.control_gap {w : Witness} (hw : w.Metadata)
    (happrox : w.Approximates controlAlpha) {n : ℕ} (hn : w.M ≤ n) (hnT : n ≤ w.T) :
    1 / (2 * (w.b : ℝ) ^ 2) ≤ 1 + (((3 + 4 * Complex.I) / 5) ^ n).re := by
  have hTb : (w.T : ℤ) < (w.b : ℤ) := by exact_mod_cast hw.denominator_gt_end
  have hnT' : (n : ℤ) ≤ (w.T : ℤ) := by exact_mod_cast hnT
  have happrox' : |controlAlpha - (w.a : ℝ) / ((w.b : ℤ) : ℝ)| ≤
      1 / (2 * ((w.b : ℤ) : ℝ) * ((w.T : ℤ) : ℝ)) := by
    simpa only [Int.cast_natCast, Witness.Approximates] using happrox
  simpa only [map_neg, map_one, neg_one_mul, Complex.neg_re, sub_neg_eq_add, Int.cast_natCast] using
    finite_torsion_gap hw.coprime hTb (hw.start_positive.trans hn) hnT' happrox'
      control_rotation_eq_exp (Or.inr (rfl : (-1 : ℂ) = -1))

theorem Witness.remainder_le {w : Witness} (hw : w.Metadata) {n : ℕ} (hn : w.M ≤ n) :
    (1 / 1000 : ℝ) * (4 / 5) ^ n ≤ 1 / (2 * (w.b : ℝ) ^ 2) := by
  have hb : 0 < (w.b : ℝ) := by exact_mod_cast (Nat.zero_le w.T).trans_lt hw.denominator_gt_end
  have hcross : (2 : ℝ) * (w.b : ℝ) ^ 2 * 4 ^ w.M ≤ 1000 * 5 ^ w.M := by
    exact_mod_cast hw.remainder
  calc
    _ ≤ (1 / 1000 : ℝ) * (4 / 5) ^ w.M := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ = 4 ^ w.M / (1000 * 5 ^ w.M) := by rw [div_pow]; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa only [one_mul, mul_comm (4 ^ w.M : ℝ)] using hcross

/-- The finite gap dominates the relative remainder at every covered index. -/
theorem Witness.control_bridge {w : Witness} (hw : w.Metadata)
    (happrox : w.Approximates controlAlpha) {n : ℕ} (hn : w.M ≤ n) (hnT : n ≤ w.T) :
    (1 / 1000 : ℝ) * (4 / 5) ^ n ≤ 1 + (((3 + 4 * Complex.I) / 5) ^ n).re :=
  (w.remainder_le hw hn).trans (w.control_gap hw happrox hn hnT)

private def atanPartial (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => atanPartial x j + (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℕ)

private theorem cast_atanPartial (x : ℚ) (n : ℕ) :
    (atanPartial x n : ℝ) =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (x : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℕ) := by
  induction n with
  | zero => simp [atanPartial]
  | succ n ih => simp [atanPartial, Finset.sum_range_succ, ih]

/-- Consecutive even and odd partial sums enclose the principal arctangent. -/
private theorem atan_partial_bounds {x : ℚ} (hx : 0 ≤ x) (hx₁ : x < 1) (k : ℕ) :
    (atanPartial x (2 * k) : ℝ) ≤ Real.arctan x ∧
      Real.arctan x ≤ (atanPartial x (2 * k + 1) : ℝ) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hxR₁ : (x : ℝ) < 1 := by exact_mod_cast hx₁
  let f (j : ℕ) : ℝ := (x : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℕ)
  have hanti : Antitone f := by
    intro i j hij
    have hexp : 2 * i + 1 ≤ 2 * j + 1 := by omega
    have hden : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hexp
    dsimp [f]
    exact (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hxR hxR₁.le hexp) (by positivity)).trans
      (div_le_div_of_nonneg_left (pow_nonneg hxR _) (by positivity) hden)
  have hs := Real.hasSum_arctan (x := (x : ℝ))
    (show ‖(x : ℝ)‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hxR])
  have ht : Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * f j)
      Filter.atTop (nhds (Real.arctan x)) := by
    simpa only [f, mul_div_assoc] using hs.tendsto_sum_nat
  constructor
  · simpa only [cast_atanPartial, f, mul_div_assoc] using hanti.alternating_series_le_tendsto ht k
  · simpa only [cast_atanPartial, f, mul_div_assoc] using hanti.tendsto_le_alternating_series ht k

private def phaseSeriesPairs : ℕ := 64

private def atanLo (x : ℚ) : ℚ := atanPartial x (2 * phaseSeriesPairs)
private def atanHi (x : ℚ) : ℚ := atanPartial x (2 * phaseSeriesPairs + 1)
private def piLo : ℚ := 16 * atanLo (1 / 5) - 4 * atanHi (1 / 239)
private def piHi : ℚ := 16 * atanHi (1 / 5) - 4 * atanLo (1 / 239)
private def alphaLo : ℚ := 2 * atanLo (1 / 2) / piHi
private def alphaHi : ℚ := 2 * atanHi (1 / 2) / piLo

set_option exponentiation.threshold 257 in
set_option maxRecDepth 4096 in
private theorem bounds_data :
    0 ≤ atanLo (1 / 2) ∧ 0 < piLo := by decide +kernel

set_option exponentiation.threshold 257 in
set_option maxRecDepth 4096 in
private theorem nonhit_rational_bounds :
    (nonhitWitness.a : ℚ) / nonhitWitness.b - 1 / (2 * nonhitWitness.b * nonhitWitness.T) ≤ alphaLo ∧
      alphaHi ≤ (nonhitWitness.a : ℚ) / nonhitWitness.b + 1 / (2 * nonhitWitness.b * nonhitWitness.T) := by
  decide +kernel

set_option exponentiation.threshold 257 in
set_option maxRecDepth 4096 in
private theorem yamada_rational_bounds :
    (yamadaWitness.a : ℚ) / yamadaWitness.b - 1 / (2 * yamadaWitness.b * yamadaWitness.T) ≤ alphaLo ∧
      alphaHi ≤ (yamadaWitness.a : ℚ) / yamadaWitness.b + 1 / (2 * yamadaWitness.b * yamadaWitness.T) := by
  decide +kernel

private theorem phase_arctan_bounds {x : ℚ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    (atanLo x : ℝ) ≤ Real.arctan x ∧ Real.arctan x ≤ (atanHi x : ℝ) :=
  atan_partial_bounds hx hx₁ phaseSeriesPairs

/-- The 128-term alternating arctangent enclosures, combined with Machin's
identity, give this rational enclosure of the phase. -/
private theorem control_alpha_enclosure : (alphaLo : ℝ) ≤ controlAlpha ∧ controlAlpha ≤ (alphaHi : ℝ) := by
  have hhalf := phase_arctan_bounds (x := 1 / 2) (by norm_num) (by norm_num)
  have hfifth := phase_arctan_bounds (x := 1 / 5) (by norm_num) (by norm_num)
  have h239 := phase_arctan_bounds (x := 1 / 239) (by norm_num) (by norm_num)
  have hMachin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [← one_div, ← one_div] at hMachin
  push_cast at hhalf hfifth h239
  have hpiLo : (piLo : ℝ) ≤ Real.pi := by
    simp only [piLo, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    linarith [hfifth.1, h239.2]
  have hpiHi : Real.pi ≤ (piHi : ℝ) := by
    simp only [piHi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    linarith [hfifth.2, h239.1]
  have hpiLoPos : (0 : ℝ) < piLo := by exact_mod_cast bounds_data.2
  have hhalfLo : (0 : ℝ) ≤ atanLo (1 / 2) := by exact_mod_cast bounds_data.1
  have hhalfHi : (0 : ℝ) ≤ atanHi (1 / 2) := by
    have h : 0 ≤ Real.arctan (1 / 2) := Real.arctan_nonneg.mpr (by norm_num)
    exact h.trans hhalf.2
  constructor
  · simp only [alphaLo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, controlAlpha]
    exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hhalfLo) Real.pi_pos hpiHi).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf.1 (by norm_num)) Real.pi_pos.le)
  · simp only [alphaHi, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, controlAlpha]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf.2 (by norm_num)) Real.pi_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hhalfHi) hpiLoPos hpiLo)

private theorem approximates_of_bounds {w : Witness} {lo hi : ℚ}
    (hangle : (lo : ℝ) ≤ controlAlpha ∧ controlAlpha ≤ (hi : ℝ))
    (hb : (w.a : ℚ) / w.b - 1 / (2 * (w.b : ℚ) * w.T) ≤ lo ∧
      hi ≤ (w.a : ℚ) / w.b + 1 / (2 * (w.b : ℚ) * w.T)) :
    w.Approximates controlAlpha := by
  unfold Witness.Approximates
  rw [abs_le]
  have hlo := hangle.1
  have hhi := hangle.2
  have hlob : (((w.a : ℚ) / w.b - 1 / (2 * (w.b : ℚ) * w.T) : ℚ) : ℝ) ≤ lo := by
    exact_mod_cast hb.1
  have hhib : (hi : ℝ) ≤ (((w.a : ℚ) / w.b + 1 / (2 * (w.b : ℚ) * w.T) : ℚ) : ℝ) := by
    exact_mod_cast hb.2
  push_cast at hlob hhib
  exact ⟨by linarith, by linarith⟩

/-- Checked outward phase approximation for the supplied general non-hit witness. -/
theorem nonhitWitness_approximates : nonhitWitness.Approximates controlAlpha :=
  approximates_of_bounds control_alpha_enclosure nonhit_rational_bounds

/-- Checked outward phase approximation for the supplied Yamada witness. -/
theorem yamadaWitness_approximates : yamadaWitness.Approximates controlAlpha :=
  approximates_of_bounds control_alpha_enclosure yamada_rational_bounds

end Navier.ObservationCertificates.ResidualTangency.FiniteBridge

/-- info: 'Navier.ObservationCertificates.ResidualTangency.FiniteBridge.finite_torsion_gap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualTangency.FiniteBridge.finite_torsion_gap

/-- info: 'Navier.ObservationCertificates.ResidualTangency.FiniteBridge.nonhitWitness_approximates'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualTangency.FiniteBridge.nonhitWitness_approximates

/-- info: 'Navier.ObservationCertificates.ResidualTangency.FiniteBridge.yamadaWitness_approximates'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualTangency.FiniteBridge.yamadaWitness_approximates
