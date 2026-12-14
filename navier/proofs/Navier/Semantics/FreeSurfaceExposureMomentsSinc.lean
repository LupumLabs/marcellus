import Navier.Semantics.FreeSurfacePhaseTaylor
import Navier.FreeSurfaceResponse.ExposureCovariance.Stage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! `sinc` is the mean of `cos (x t)` over `t ∈ [0, 1]`, hence
antitone on `[0, π]`. The Taylor branch uses the nine-term `sincPolynomial` on `[0, 1]`, with error
at most `z^17 / 17!` and below `2⁻⁶⁵` for `z ≤ 1/2`. The quotient branch uses monotone
division of a `sin` enclosure by an enclosure of the argument, with integer floor and ceiling
division for word inputs. The three-factor interval products use outward shifts and a
product radius. -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open Set
open Navier.Semantics.FreeSurfacePhaseTaylor (sinePolynomial sinePolynomial_error_le
  pi_q48_bounds sqrt_two_q48_bounds scale)
open Navier.FreeSurfaceResponse.ExposureCovariance (product product_mem floor_shift ceil_shift
  floor_shift_le_div div_le_ceil_shift InWords inWords_scaled)

set_option autoImplicit false

noncomputable section

/-! ### sinc as a mean -/

theorem sinc_eq_integral (x : ℝ) : Real.sinc x = ∫ t in (0 : ℝ)..1, Real.cos (x * t) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hx, integral_cos,
      Real.sinc_of_ne_zero hx]
    simp [div_eq_inv_mul]

theorem sinc_abs (x : ℝ) : Real.sinc |x| = Real.sinc x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact Real.sinc_neg x

/-- `sinc` is antitone on `[0, π]` (H65, true half). -/
theorem sinc_antitoneOn : AntitoneOn Real.sinc (Icc 0 Real.pi) := by
  intro a ha b hb hab
  rw [sinc_eq_integral, sinc_eq_integral]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun t => Real.cos (b * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => Real.cos (a * t)).intervalIntegrable _ _) ?_
  intro t ht
  apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ha.1 ht.1)
  · calc b * t ≤ b * 1 := mul_le_mul_of_nonneg_left ht.2 hb.1
      _ ≤ Real.pi := by rw [mul_one]; exact hb.2
  · exact mul_le_mul_of_nonneg_right hab ht.1

theorem abs_sinc_le_inv {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div, div_eq_mul_inv]
  calc |Real.sin x| * |x|⁻¹ ≤ 1 * |x|⁻¹ :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x) (inv_nonneg.mpr (abs_nonneg x))
    _ = |x|⁻¹ := one_mul _

/-! ### Taylor branch -/

/-- `sinePolynomial z / z`: nine terms, degree sixteen. -/
def sincPolynomial (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * z ^ (2 * j) / (Nat.factorial (2 * j + 1) : ℝ)

theorem mul_sincPolynomial (z : ℝ) : z * sincPolynomial z = sinePolynomial z := by
  simp only [sincPolynomial, sinePolynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sincPolynomial_zero : sincPolynomial 0 = 1 := by
  simp [sincPolynomial, Finset.sum_range_succ]

theorem sincPolynomial_error_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    |sincPolynomial z - Real.sinc z| ≤ z ^ 17 / (Nat.factorial 17 : ℝ) := by
  rcases h0.eq_or_lt with hz | hz
  · subst hz
    simp [sincPolynomial_zero]
  · have e : sincPolynomial z - Real.sinc z = (sinePolynomial z - Real.sin z) / z := by
      rw [Real.sinc_of_ne_zero hz.ne', ← mul_sincPolynomial]
      field_simp
    rw [e, abs_div, abs_of_pos hz, div_le_iff₀ hz]
    calc |sinePolynomial z - Real.sin z| ≤ z ^ 18 / (Nat.factorial 17 : ℝ) :=
          sinePolynomial_error_le h0 h1
      _ = z ^ 17 / (Nat.factorial 17 : ℝ) * z := by ring

theorem taylor_remainder_lt {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    z ^ 17 / (Nat.factorial 17 : ℝ) < 1 / 2 ^ 65 := by
  calc z ^ 17 / (Nat.factorial 17 : ℝ) ≤ (1 / 2) ^ 17 / (Nat.factorial 17 : ℝ) := by
        gcongr
    _ < 1 / 2 ^ 65 := by norm_num [Nat.factorial]

/-- The Taylor polynomial on rationals, for kernel words. -/
def sincPolyQ (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, (-1 : ℚ) ^ j * z ^ (2 * j) / (Nat.factorial (2 * j + 1) : ℚ)

theorem sincPolyQ_cast (z : ℚ) : (sincPolyQ z : ℝ) = sincPolynomial z := by
  simp [sincPolyQ, sincPolynomial]

/-- Lower Taylor endpoint at the upper argument bound. -/
def taylorLower (hi : ℚ) : ℚ := sincPolyQ hi - hi ^ 17 / (Nat.factorial 17 : ℚ)

/-- Upper Taylor endpoint at the lower argument bound. -/
def taylorUpper (lo : ℚ) : ℚ := sincPolyQ lo + lo ^ 17 / (Nat.factorial 17 : ℚ)

/-- (c) Taylor branch: a rational enclosure `0 ≤ lo ≤ |A| ≤ hi ≤ 1` gives
`taylorLower hi ≤ sinc A ≤ taylorUpper lo`. -/
theorem sinc_taylor_encloses {lo hi : ℚ} {A : ℝ} (h0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ |A|)
    (hhi : |A| ≤ hi) (h1 : hi ≤ 1) :
    (taylorLower hi : ℝ) ≤ Real.sinc A ∧ Real.sinc A ≤ taylorUpper lo := by
  have l0 : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have u1 : (hi : ℝ) ≤ 1 := by exact_mod_cast h1
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have memA : |A| ∈ Icc 0 Real.pi := ⟨abs_nonneg A, by linarith⟩
  have memlo : (lo : ℝ) ∈ Icc 0 Real.pi := ⟨l0, by linarith⟩
  have memhi : (hi : ℝ) ∈ Icc 0 Real.pi := ⟨l0.trans (hlo.trans hhi), by linarith⟩
  have m1 := sinc_antitoneOn memA memhi hhi
  have m2 := sinc_antitoneOn memlo memA hlo
  rw [sinc_abs] at m1 m2
  have ehi := abs_le.mp (sincPolynomial_error_le memhi.1 u1)
  have elo := abs_le.mp (sincPolynomial_error_le l0 (hlo.trans (hhi.trans u1)))
  simp only [taylorLower, taylorUpper]
  push_cast
  rw [sincPolyQ_cast, sincPolyQ_cast]
  constructor <;> linarith [ehi.1, ehi.2, elo.1, elo.2]

/-! ### Quotient branch -/

def quotientLower (nlo dlo dhi : ℝ) : ℝ := if 0 ≤ nlo then nlo / dhi else nlo / dlo

def quotientUpper (nhi dlo dhi : ℝ) : ℝ := if 0 ≤ nhi then nhi / dlo else nhi / dhi

theorem div_encloses {N D nlo nhi dlo dhi : ℝ} (hd : 0 < dlo) (hD1 : dlo ≤ D) (hD2 : D ≤ dhi)
    (hN1 : nlo ≤ N) (hN2 : N ≤ nhi) :
    quotientLower nlo dlo dhi ≤ N / D ∧ N / D ≤ quotientUpper nhi dlo dhi := by
  have hD : 0 < D := hd.trans_le hD1
  have hh : 0 < dhi := hD.trans_le hD2
  constructor
  · unfold quotientLower
    split_ifs with h
    · calc nlo / dhi ≤ nlo / D := div_le_div_of_nonneg_left h hD hD2
        _ ≤ N / D := div_le_div_of_nonneg_right hN1 hD.le
    · push Not at h
      calc nlo / dlo ≤ nlo / D := by
            rw [div_le_div_iff₀ hd hD]
            nlinarith
        _ ≤ N / D := div_le_div_of_nonneg_right hN1 hD.le
  · unfold quotientUpper
    split_ifs with h
    · calc N / D ≤ nhi / D := div_le_div_of_nonneg_right hN2 hD.le
        _ ≤ nhi / dlo := div_le_div_of_nonneg_left h hd hD1
    · push Not at h
      calc N / D ≤ nhi / D := div_le_div_of_nonneg_right hN2 hD.le
        _ ≤ nhi / dhi := by
            rw [div_le_div_iff₀ hD hh]
            nlinarith

/-- (c) Quotient branch: `sinc A = (ρ sin A) / (ρ A)` for any scale `ρ > 0` (for example the
evaluator's `√2`), so enclosures of both, the divisor's with a positive lower end `dlo`, give an
enclosure of `sinc A`. -/
theorem sinc_quotient_encloses {A ρ nlo nhi dlo dhi : ℝ} (hρ : 0 < ρ) (hd : 0 < dlo)
    (hD1 : dlo ≤ ρ * A) (hD2 : ρ * A ≤ dhi) (hN1 : nlo ≤ ρ * Real.sin A)
    (hN2 : ρ * Real.sin A ≤ nhi) :
    quotientLower nlo dlo dhi ≤ Real.sinc A ∧ Real.sinc A ≤ quotientUpper nhi dlo dhi := by
  have hA : 0 < A := by
    by_contra h
    push Not at h
    nlinarith
  have e : Real.sinc A = ρ * Real.sin A / (ρ * A) := by
    rw [Real.sinc_of_ne_zero hA.ne', mul_div_mul_left _ _ hρ.ne']
  rw [e]
  exact div_encloses hd hD1 hD2 hN1 hN2

/-- `π u` from the Q48 bracket `PI_Q48`. -/
theorem pi_mul_encloses {u : ℝ} (hu : 0 ≤ u) :
    884279719003555 / scale * u ≤ Real.pi * u ∧ Real.pi * u ≤ 884279719003556 / scale * u :=
  ⟨mul_le_mul_of_nonneg_right pi_q48_bounds.1.le hu,
    mul_le_mul_of_nonneg_right pi_q48_bounds.2.le hu⟩

/-- `√2 π u` from the Q48 brackets of `√2` and `π`. -/
theorem sqrt_two_pi_mul_encloses {u : ℝ} (hu : 0 ≤ u) :
    398065729532860 / scale * (884279719003555 / scale) * u ≤ Real.sqrt 2 * (Real.pi * u) ∧
      Real.sqrt 2 * (Real.pi * u) ≤ 398065729532861 / scale * (884279719003556 / scale) * u := by
  have p := pi_mul_encloses hu
  have r := sqrt_two_q48_bounds
  have hs : (0 : ℝ) < 398065729532860 / scale := by norm_num [scale]
  have hpu : 0 ≤ 884279719003555 / scale * u := mul_nonneg (by norm_num [scale]) hu
  constructor
  · calc 398065729532860 / scale * (884279719003555 / scale) * u =
          398065729532860 / scale * (884279719003555 / scale * u) := by ring
      _ ≤ Real.sqrt 2 * (Real.pi * u) :=
          mul_le_mul r.1.le p.1 hpu (Real.sqrt_nonneg 2)
  · calc Real.sqrt 2 * (Real.pi * u) ≤ 398065729532861 / scale * (884279719003556 / scale * u) :=
          mul_le_mul r.2.le p.2 (mul_nonneg Real.pi_pos.le hu) (by norm_num [scale])
      _ = _ := by ring

/-! ### Integer division of words (no reciprocal) -/

theorem intDiv_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Int.ediv_mul_le a hb.ne'

/-- Ceiling division `-((-a) / b)`; for `b > 0` an upper bound of `a / b` (`le_ceilDiv`). -/
def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

theorem le_ceilDiv (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  have h := intDiv_le (-a) b hb
  simp only [ceilDiv, Int.cast_neg] at h ⊢
  rw [neg_div] at h
  linarith

/-- Lower quotient word at `2⁻ᵠ` from numerator and divisor words. Precondition `0 < dlo`: the
helper does not test it, and at `dlo = 0` the division yields `0`. `sinc_quotient_words` assumes
it; a caller must establish it on the branch that reaches the quotient. -/
def quotientWordLower (nlo dlo dhi : ℤ) (q : ℕ) : ℤ :=
  if 0 ≤ nlo then nlo * 2 ^ q / dhi else nlo * 2 ^ q / dlo

/-- Upper quotient word at `2⁻ᵠ`. Same precondition `0 < dlo` as `quotientWordLower`. -/
def quotientWordUpper (nhi dlo dhi : ℤ) (q : ℕ) : ℤ :=
  if 0 ≤ nhi then ceilDiv (nhi * 2 ^ q) dlo else ceilDiv (nhi * 2 ^ q) dhi

/-- (c) Quotient branch on words: numerator and divisor words on a common grid `2⁻ᵖ`, a positive
lower divisor word `dlo`, one floor division for the lower word and one ceiling division for the
upper word. -/
theorem sinc_quotient_words {A ρ : ℝ} {nlo nhi dlo dhi : ℤ} {p q : ℕ} (hρ : 0 < ρ) (hd : 0 < dlo)
    (hD : InWords p (dlo, dhi) (ρ * A)) (hN : InWords p (nlo, nhi) (ρ * Real.sin A)) :
    InWords q (quotientWordLower nlo dlo dhi q, quotientWordUpper nhi dlo dhi q) (Real.sinc A) := by
  have hdr : (0 : ℝ) < dlo := by exact_mod_cast hd
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hQ : (0 : ℝ) < 2 ^ q := by positivity
  have hdh : dlo ≤ dhi := by
    have h := hD.1.trans hD.2
    simp only at h
    exact_mod_cast (div_le_div_iff_of_pos_right hP).mp h
  have hdh' : 0 < dhi := hd.trans_le hdh
  have hdlo : ((dlo : ℝ) / 2 ^ p) > 0 := div_pos hdr hP
  have enc := sinc_quotient_encloses hρ hdlo hD.1 hD.2 hN.1 hN.2
  have scaleQ (n d : ℤ) : ((n : ℝ) / 2 ^ p) / ((d : ℝ) / 2 ^ p) = ((n * 2 ^ q : ℤ) : ℝ) / d / 2 ^ q := by
    push_cast
    field_simp
  constructor
  · refine le_trans ?_ enc.1
    unfold quotientWordLower quotientLower
    have hnlo : (0 ≤ nlo) ↔ (0 : ℝ) ≤ (nlo : ℝ) / 2 ^ p := by
      rw [div_nonneg_iff]
      constructor
      · intro h; left; exact ⟨by exact_mod_cast h, hP.le⟩
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact_mod_cast h
        · linarith
    by_cases h : 0 ≤ nlo
    · rw [if_pos h, if_pos (hnlo.mp h), scaleQ]
      exact div_le_div_of_nonneg_right (intDiv_le _ _ hdh') hQ.le
    · rw [if_neg h, if_neg (fun h' => h (hnlo.mpr h')), scaleQ]
      exact div_le_div_of_nonneg_right (intDiv_le _ _ hd) hQ.le
  · refine le_trans enc.2 ?_
    unfold quotientWordUpper quotientUpper
    have hnhi : (0 ≤ nhi) ↔ (0 : ℝ) ≤ (nhi : ℝ) / 2 ^ p := by
      rw [div_nonneg_iff]
      constructor
      · intro h; left; exact ⟨by exact_mod_cast h, hP.le⟩
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact_mod_cast h
        · linarith
    by_cases h : 0 ≤ nhi
    · rw [if_pos h, if_pos (hnhi.mp h), scaleQ]
      exact div_le_div_of_nonneg_right (le_ceilDiv _ _ hd) hQ.le
    · rw [if_neg h, if_neg (fun h' => h (hnhi.mpr h')), scaleQ]
      exact div_le_div_of_nonneg_right (le_ceilDiv _ _ hdh') hQ.le

/-! ### Three-factor interval products with outward rounding -/

/-- Corner hull of a three-factor product. -/
def product3 (a b c : ℤ × ℤ) : ℤ × ℤ := product (product a b) c

/-- Floor the lower and ceiling the upper endpoint by `s` bits. -/
def outward (interval : ℤ × ℤ) (s : ℕ) : ℤ × ℤ :=
  (floor_shift interval.1 s, ceil_shift interval.2 s)

theorem product3_mem (a b c : ℤ × ℤ) {x y z : ℝ} (hx1 : (a.1 : ℝ) ≤ x) (hx2 : x ≤ a.2)
    (hy1 : (b.1 : ℝ) ≤ y) (hy2 : y ≤ b.2) (hz1 : (c.1 : ℝ) ≤ z) (hz2 : z ≤ c.2) :
    ((product3 a b c).1 : ℝ) ≤ x * y * z ∧ x * y * z ≤ (product3 a b c).2 := by
  obtain ⟨p1, p2⟩ := product_mem a b hx1 hx2 hy1 hy2
  exact product_mem (product a b) c p1 p2 hz1 hz2

/-- (e) Each factor in its word interval puts the product in the outward-shifted corner hull,
on the grid `2⁻ᵠ` with `q + s = p₁ + p₂ + p₃`. -/
theorem product3_words {p₁ p₂ p₃ s q : ℕ} (hq : q + s = p₁ + p₂ + p₃) {a b c : ℤ × ℤ}
    {x y z : ℝ} (hx : InWords p₁ a x) (hy : InWords p₂ b y) (hz : InWords p₃ c z) :
    InWords q (outward (product3 a b c) s) (x * y * z) := by
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  obtain ⟨y1, y2⟩ := inWords_scaled hy
  obtain ⟨z1, z2⟩ := inWords_scaled hz
  obtain ⟨P1, P2⟩ := product3_mem a b c x1 x2 y1 y2 z1 z2
  have hQ : (0 : ℝ) < 2 ^ q := by positivity
  have hS : (0 : ℝ) < 2 ^ s := by positivity
  have e : x * 2 ^ p₁ * (y * 2 ^ p₂) * (z * 2 ^ p₃) = x * y * z * 2 ^ q * 2 ^ s := by
    rw [mul_assoc (x * y * z), ← pow_add, hq, pow_add, pow_add]
    ring
  rw [e] at P1 P2
  constructor
  · rw [div_le_iff₀ hQ]
    refine (floor_shift_le_div _ s).trans ?_
    rw [div_le_iff₀ hS]
    exact P1
  · rw [le_div_iff₀ hQ]
    refine le_trans ?_ (div_le_ceil_shift _ s)
    rw [le_div_iff₀ hS]
    exact P2

/-- (e) G1 for three factors: midpoint magnitudes `m` and radii `r` give the product radius
`∏ (m + r) - ∏ m`. -/
theorem product3_error {x y z x' y' z' rx ry rz mx my mz : ℝ} (hx : |x - x'| ≤ rx)
    (hy : |y - y'| ≤ ry) (hz : |z - z'| ≤ rz) (hmx : |x'| ≤ mx) (hmy : |y'| ≤ my)
    (hmz : |z'| ≤ mz) :
    |x * y * z - x' * y' * z'| ≤ (mx + rx) * (my + ry) * (mz + rz) - mx * my * mz := by
  have ay : |y| ≤ my + ry := by
    calc |y| = |y' + (y - y')| := by ring_nf
      _ ≤ |y'| + |y - y'| := abs_add_le _ _
      _ ≤ my + ry := add_le_add hmy hy
  have az : |z| ≤ mz + rz := by
    calc |z| = |z' + (z - z')| := by ring_nf
      _ ≤ |z'| + |z - z'| := abs_add_le _ _
      _ ≤ mz + rz := add_le_add hmz hz
  have e : x * y * z - x' * y' * z' =
      (x - x') * y * z + x' * (y - y') * z + x' * y' * (z - z') := by ring
  have t1 : |(x - x') * y * z| ≤ rx * (my + ry) * (mz + rz) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hx ay (abs_nonneg _) ((abs_nonneg _).trans hx))
      az (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans ay))
  have t2 : |x' * (y - y') * z| ≤ mx * ry * (mz + rz) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hmx hy (abs_nonneg _) ((abs_nonneg _).trans hmx))
      az (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hmx) ((abs_nonneg _).trans hy))
  have t3 : |x' * y' * (z - z')| ≤ mx * my * rz := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hmx hmy (abs_nonneg _) ((abs_nonneg _).trans hmx))
      hz (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hmx) ((abs_nonneg _).trans hmy))
  rw [e]
  calc _ ≤ |(x - x') * y * z + x' * (y - y') * z| + |x' * y' * (z - z')| := abs_add_le _ _
    _ ≤ |(x - x') * y * z| + |x' * (y - y') * z| + |x' * y' * (z - z')| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ rx * (my + ry) * (mz + rz) + mx * ry * (mz + rz) + mx * my * rz :=
        add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- Unit factors with a common radius `e`: `(1 + e)^3 - 1`, linear term `3 e`. -/
theorem product3_unit_error {x y z x' y' z' e : ℝ} (hx : |x - x'| ≤ e) (hy : |y - y'| ≤ e)
    (hz : |z - z'| ≤ e) (hmx : |x'| ≤ 1) (hmy : |y'| ≤ 1) (hmz : |z'| ≤ 1) :
    |x * y * z - x' * y' * z'| ≤ (1 + e) ^ 3 - 1 := by
  have h := product3_error hx hy hz hmx hmy hmz
  linarith [show (1 + e) * (1 + e) * (1 + e) - 1 * 1 * 1 = (1 + e) ^ 3 - 1 by ring]

/-- Outward shifting widens by at most one unit at each end. -/
theorem outward_width (interval : ℤ × ℤ) (s : ℕ) :
    (((outward interval s).2 - (outward interval s).1 : ℤ) : ℝ) ≤
      ((interval.2 - interval.1 : ℤ) : ℝ) / 2 ^ s + 2 := by
  have hS : (0 : ℝ) < 2 ^ s := by positivity
  have l := Navier.FreeSurfaceResponse.ExposureCovariance.lt_floor_shift_succ_mul interval.1 s
  have u := Navier.FreeSurfaceResponse.ExposureCovariance.ceil_shift_pred_mul_lt interval.2 s
  have l' : (interval.1 : ℝ) < ((floor_shift interval.1 s : ℤ) + 1) * 2 ^ s := by exact_mod_cast l
  have u' : ((ceil_shift interval.2 s : ℤ) - 1) * (2 : ℝ) ^ s < interval.2 := by exact_mod_cast u
  simp only [outward]
  push_cast
  have key : ((ceil_shift interval.2 s : ℝ) - floor_shift interval.1 s - 2) * 2 ^ s <
      (interval.2 : ℝ) - interval.1 := by
    have e : ((ceil_shift interval.2 s : ℝ) - floor_shift interval.1 s - 2) * 2 ^ s =
        ((ceil_shift interval.2 s : ℝ) - 1) * 2 ^ s - ((floor_shift interval.1 s : ℝ) + 1) * 2 ^ s := by
      ring
    rw [e]
    linarith
  rw [← sub_le_iff_le_add, le_div_iff₀ hS]
  exact key.le

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_eq_integral

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_abs

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_antitoneOn

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.abs_sinc_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.abs_sinc_le_inv

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.mul_sincPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.mul_sincPolynomial

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sincPolynomial_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sincPolynomial_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sincPolynomial_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sincPolynomial_error_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.taylor_remainder_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.taylor_remainder_lt

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sincPolyQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sincPolyQ_cast

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_taylor_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_taylor_encloses

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.div_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.div_encloses

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_quotient_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_quotient_encloses

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.pi_mul_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.pi_mul_encloses

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sqrt_two_pi_mul_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sqrt_two_pi_mul_encloses

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.intDiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.intDiv_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.le_ceilDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.le_ceilDiv

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_quotient_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_quotient_words

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.product3_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.product3_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.product3_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.product3_words

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.product3_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.product3_error

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.product3_unit_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.product3_unit_error

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.outward_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.outward_width
