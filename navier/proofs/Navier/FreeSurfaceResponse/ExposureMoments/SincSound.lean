import Navier.FreeSurfaceResponse.ExposureMoments.Outward
import Navier.Semantics.FreeSurfaceExposureMomentsSinc

/-! Soundness of `sinc.rs` and of `normalized`: every word encloses `sinc (π m s / 2^64)` at Q62,
and `window` encloses the product of the two axis factors. The Taylor branch is the outward
recurrence of the nine-term polynomial plus one unit for `A^17 / 17! < 2⁻⁶⁵`; the quotient branch
reads the evaluator's sine at `⌊m s / 2⌋`, whose dropped half unit `π / 2^64` is inside the
normalization pad. Facts about the evaluator enter only through `EvaluatorSound`. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

open Navier.Semantics.FreeSurfaceExposureMoments (sincPolynomial sincPolynomial_error_le
  taylor_remainder_lt sinc_antitoneOn sinc_abs)
open Navier.Semantics.FreeSurfacePhaseTaylor (pi_q48_bounds sqrt_two_q48_bounds)

set_option autoImplicit false

/-! ### `argument` -/

theorem argument_eq (p : ℤ) (bits : ℕ) :
    argument p bits = outward (PI_LO * p, (PI_LO + 1) * p) (112 - bits) := rfl

/-- `argument p bits` encloses `A = π p / 2^64` at `2^-bits`. -/
theorem argument_words {p : ℤ} (hp : 0 ≤ p) {bits : ℕ} (hb : bits ≤ 112) :
    InWords bits (argument p bits) (Real.pi * p / 2 ^ 64) := by
  rw [argument_eq]
  refine outward_words ?_
  rw [show bits + (112 - bits) = 112 by omega]
  have pl := pi_q48_bounds.1
  have pu := pi_q48_bounds.2
  have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
  norm_num [Navier.Semantics.FreeSurfacePhaseTaylor.scale] at pl pu
  refine ⟨?_, ?_⟩ <;> push_cast <;> simp only [PI_LO]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

theorem argument_nonneg {p : ℤ} (hp : 0 ≤ p) (bits : ℕ) : 0 ≤ (argument p bits).1 := by
  rw [argument_eq]
  exact ExposureCovariance.floor_shift_nonneg (by unfold PI_LO; positivity) _

/-! ### `polynomial` -/

/-- `Z^(2j) / (2j + 1)!`. -/
noncomputable def sincTerm (Z : ℝ) (j : ℕ) : ℝ := Z ^ (2 * j) / (Nat.factorial (2 * j + 1) : ℝ)

/-- `Σ_{j ≤ n} (-1)^j Z^(2j) / (2j + 1)!`. -/
noncomputable def sincPartial (Z : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * sincTerm Z j

theorem sincPartial_eight (Z : ℝ) : sincPartial Z 8 = sincPolynomial Z := by
  simp only [sincPartial, sincTerm, sincPolynomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem denominators_getD {n : ℕ} (hn : n < 8) :
    DENOMINATORS.getD n 1 = (2 * n + 2) * (2 * n + 3) := by
  interval_cases n <;> rfl

theorem sincTerm_succ (Z : ℝ) (n : ℕ) :
    sincTerm Z (n + 1) = sincTerm Z n * Z ^ 2 / ((2 * n + 2) * (2 * n + 3)) := by
  simp only [sincTerm]
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The invariant of the `polynomial` loop after `n` passes, at `Z = z / 2^62`. -/
structure PolynomialInvariant (Z : ℝ) (n : ℕ) (state : ℤ × ℤ × Interval) : Prop where
  low_nonneg : 0 ≤ state.1
  low : (state.1 : ℝ) ≤ sincTerm Z n * 2 ^ 62
  high : sincTerm Z n * 2 ^ 62 ≤ state.2.1
  total : InWords 62 state.2.2 (sincPartial Z n)

theorem polynomial_init (Z : ℝ) :
    PolynomialInvariant Z 0 (SINC_ONE, SINC_ONE, (SINC_ONE, SINC_ONE)) := by
  refine ⟨by norm_num [SINC_ONE], ?_, ?_, ?_⟩
  · norm_num [sincTerm, SINC_ONE]
  · norm_num [sincTerm, SINC_ONE]
  · refine ⟨?_, ?_⟩ <;> norm_num [sincPartial, sincTerm, SINC_ONE]

theorem polynomial_step_sound {Z : ℝ} {square : Interval} (h0 : 0 ≤ square.1)
    (h1 : (square.1 : ℝ) ≤ Z ^ 2 * 2 ^ 62) (h2 : Z ^ 2 * 2 ^ 62 ≤ square.2) {n : ℕ} (hn : n < 8)
    {state : ℤ × ℤ × Interval} (inv : PolynomialInvariant Z n state) :
    PolynomialInvariant Z (n + 1) (polynomial_step square state n) := by
  have hden := denominators_getD hn
  set den : ℤ := DENOMINATORS.getD n 1
  have hd : (0 : ℤ) < den := by rw [hden]; positivity
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hdr : (den : ℝ) = (2 * n + 2) * (2 * n + 3) := by rw [hden]; push_cast; ring
  have hT : 0 ≤ sincTerm Z n :=
    div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg Z) n) (by positivity)
  have hZ : 0 ≤ Z ^ 2 := sq_nonneg Z
  have hP : (0 : ℝ) < 2 ^ 62 := by positivity
  have succ := sincTerm_succ Z n
  rw [← hdr] at succ
  have sq1 : (0 : ℝ) ≤ square.1 := by exact_mod_cast h0
  have lowR : (0 : ℝ) ≤ state.1 := by exact_mod_cast inv.low_nonneg
  -- the new lower term
  have fs_nonneg : 0 ≤ floor_shift (state.1 * square.1) SINC_BITS :=
    ExposureCovariance.floor_shift_nonneg (mul_nonneg inv.low_nonneg h0) _
  have low_eq : (floor_shift (state.1 * square.1) SINC_BITS).tdiv den =
      floor_shift (state.1 * square.1) SINC_BITS / den := Int.tdiv_eq_ediv_of_nonneg fs_nonneg
  have new_low : (((floor_shift (state.1 * square.1) SINC_BITS).tdiv den : ℤ) : ℝ) ≤
      sincTerm Z (n + 1) * 2 ^ 62 := by
    rw [low_eq]
    have a := floor_div_le (x := floor_shift (state.1 * square.1) SINC_BITS) hd
    rw [floor_div_eq hd] at a
    have b := floor_shift_le (state.1 * square.1) SINC_BITS
    have c : ((state.1 * square.1 : ℤ) : ℝ) ≤ sincTerm Z n * 2 ^ 62 * (Z ^ 2 * 2 ^ 62) := by
      push_cast
      exact mul_le_mul inv.low h1 sq1 (by positivity)
    refine a.trans ?_
    calc ((floor_shift (state.1 * square.1) SINC_BITS : ℤ) : ℝ) / den ≤
        ((state.1 * square.1 : ℤ) : ℝ) / 2 ^ SINC_BITS / den := div_le_div_of_nonneg_right b hd'.le
      _ ≤ sincTerm Z n * 2 ^ 62 * (Z ^ 2 * 2 ^ 62) / 2 ^ 62 / den := by
        simp only [SINC_BITS]
        gcongr
      _ = sincTerm Z (n + 1) * 2 ^ 62 := by
        rw [succ]
        field_simp
  have new_low_nonneg : 0 ≤ (floor_shift (state.1 * square.1) SINC_BITS).tdiv den := by
    rw [low_eq]
    exact Int.ediv_nonneg fs_nonneg hd.le
  -- the new upper term
  have new_high : sincTerm Z (n + 1) * 2 ^ 62 ≤
      (ceil_div (ceil_shift (state.2.1 * square.2) SINC_BITS) den : ℝ) := by
    have a := le_ceil_div (x := ceil_shift (state.2.1 * square.2) SINC_BITS) hd
    have b := le_ceil_shift (state.2.1 * square.2) SINC_BITS
    have c : sincTerm Z n * 2 ^ 62 * (Z ^ 2 * 2 ^ 62) ≤ ((state.2.1 * square.2 : ℤ) : ℝ) := by
      push_cast
      exact mul_le_mul inv.high h2 (by positivity) ((mul_nonneg hT hP.le).trans inv.high)
    refine le_trans ?_ a
    calc sincTerm Z (n + 1) * 2 ^ 62 = sincTerm Z n * 2 ^ 62 * (Z ^ 2 * 2 ^ 62) / 2 ^ 62 / den := by
          rw [succ]
          field_simp
      _ ≤ ((state.2.1 * square.2 : ℤ) : ℝ) / 2 ^ SINC_BITS / den := by
        simp only [SINC_BITS]
        gcongr
      _ ≤ ((ceil_shift (state.2.1 * square.2) SINC_BITS : ℤ) : ℝ) / den :=
        div_le_div_of_nonneg_right b hd'.le
  -- the new total
  have part : sincPartial Z (n + 1) = sincPartial Z n + (-1 : ℝ) ^ (n + 1) * sincTerm Z (n + 1) := by
    simp only [sincPartial]
    rw [Finset.sum_range_succ]
  obtain ⟨t1, t2⟩ := inWords_scaled inv.total
  refine ⟨new_low_nonneg, new_low, new_high, ?_⟩
  simp only [polynomial_step]
  split_ifs with hpar
  · have sgn : (-1 : ℝ) ^ (n + 1) = -1 := by
      rw [pow_succ, Even.neg_one_pow (Nat.even_iff.mpr hpar)]
      ring
    rw [part, sgn]
    refine inWords_of_scaled ?_ ?_ <;> push_cast <;> nlinarith [new_low, new_high]
  · have sgn : (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [pow_succ, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
      ring
    rw [part, sgn]
    refine inWords_of_scaled ?_ ?_ <;> push_cast <;> nlinarith [new_low, new_high]

theorem polynomial_loop {Z : ℝ} {square : Interval} (h0 : 0 ≤ square.1)
    (h1 : (square.1 : ℝ) ≤ Z ^ 2 * 2 ^ 62) (h2 : Z ^ 2 * 2 ^ 62 ≤ square.2) :
    ∀ n ≤ 8, PolynomialInvariant Z n
      ((List.range n).foldl (polynomial_step square) (SINC_ONE, SINC_ONE, (SINC_ONE, SINC_ONE)))
  | 0, _ => polynomial_init Z
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append]
    exact polynomial_step_sound h0 h1 h2 (by omega) (polynomial_loop h0 h1 h2 n (by omega))

/-- `polynomial z` encloses the nine-term polynomial at `z / 2^62`. -/
theorem polynomial_words (z : ℤ) :
    InWords 62 (polynomial z) (sincPolynomial ((z : ℝ) / 2 ^ 62)) := by
  have hP : (0 : ℝ) < 2 ^ 62 := by positivity
  have e : ((z : ℝ) / 2 ^ 62) ^ 2 * 2 ^ 62 = ((z * z : ℤ) : ℝ) / 2 ^ SINC_BITS := by
    simp only [SINC_BITS]
    push_cast
    field_simp
  have inv := polynomial_loop (Z := (z : ℝ) / 2 ^ 62)
    (square := (floor_shift (z * z) SINC_BITS, ceil_shift (z * z) SINC_BITS))
    (ExposureCovariance.floor_shift_nonneg (mul_self_nonneg z) _)
    (by rw [e]; exact floor_shift_le _ _) (by rw [e]; exact le_ceil_shift _ _) 8 le_rfl
  rw [← sincPartial_eight]
  exact inv.total

/-! ### `taylor` -/

theorem sinc_bounds_of_bracket {A lo hi : ℝ} (h0 : 0 ≤ lo) (hlo : lo ≤ A) (hhi : A ≤ hi)
    (h1 : hi ≤ 1 / 2) :
    sincPolynomial hi - 1 / 2 ^ 65 < Real.sinc A ∧ Real.sinc A < sincPolynomial lo + 1 / 2 ^ 65 := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have memA : A ∈ Set.Icc 0 Real.pi := ⟨h0.trans hlo, by linarith⟩
  have memlo : lo ∈ Set.Icc 0 Real.pi := ⟨h0, by linarith⟩
  have memhi : hi ∈ Set.Icc 0 Real.pi := ⟨h0.trans (hlo.trans hhi), by linarith⟩
  have m1 := sinc_antitoneOn memA memhi hhi
  have m2 := sinc_antitoneOn memlo memA hlo
  have ehi := abs_le.mp (sincPolynomial_error_le memhi.1 (by linarith))
  have elo := abs_le.mp (sincPolynomial_error_le h0 (by linarith))
  have rhi := taylor_remainder_lt memhi.1 h1
  have rlo := taylor_remainder_lt h0 (by linarith)
  constructor <;> linarith

/-- The Taylor branch: a bracket `0 ≤ lo ≤ A ≤ hi ≤ 1/2` at Q62 encloses `sinc A` at Q62. -/
theorem taylor_words {bracket : Interval} {A : ℝ} (h0 : 0 ≤ bracket.1)
    (hA : InWords 62 bracket A) (h1 : bracket.2 ≤ TAYLOR_LIMIT) :
    InWords 62 (taylor bracket) (Real.sinc A) := by
  have hP : (0 : ℝ) < 2 ^ 62 := by positivity
  have hb0 : (0 : ℝ) ≤ (bracket.1 : ℝ) / 2 ^ 62 := by positivity
  have hb1 : (bracket.2 : ℝ) / 2 ^ 62 ≤ 1 / 2 := by
    have : (bracket.2 : ℝ) ≤ 2 ^ 61 := by exact_mod_cast h1
    rw [div_le_iff₀ hP]
    linarith
  have hb2 : (0 : ℤ) ≤ bracket.2 := by
    have := hA.1.trans hA.2
    rw [div_le_div_iff_of_pos_right hP] at this
    exact_mod_cast h0.trans (by exact_mod_cast this)
  obtain ⟨s1, s2⟩ := sinc_bounds_of_bracket hb0 hA.1 hA.2 hb1
  have p1 := (polynomial_words bracket.2).1
  have p2 := (polynomial_words bracket.1).2
  unfold taylor
  refine clamp_words ⟨?_, ?_⟩ ?_
  · simp only
    push_cast
    rw [sub_div]
    have : (1 : ℝ) / 2 ^ 62 ≥ 1 / 2 ^ 65 := by norm_num
    linarith
  · simp only
    push_cast
    rw [add_div]
    have : (1 : ℝ) / 2 ^ 62 ≥ 1 / 2 ^ 65 := by norm_num
    linarith
  · rw [SINC_ONE]
    push_cast
    nlinarith [Real.abs_sinc_le_one A]

/-! ### `normalized` -/

/-- `normalized` divides an enclosure of `√2 base` by `√2` outward and pads one unit: it encloses
any `target` in `[-1, 1]` within `2⁻⁴⁸` of `base`. -/
theorem normalized_words {x : Interval} {base target : ℝ}
    (hx : InWords 48 x (Real.sqrt 2 * base)) (near : |target - base| ≤ 1 / 2 ^ 48)
    (unit : |target| ≤ 1) : InWords 48 (normalized x) target := by
  have r1 := sqrt_two_q48_bounds.1
  have r2 := sqrt_two_q48_bounds.2
  norm_num [Navier.Semantics.FreeSurfacePhaseTaylor.scale] at r1 r2
  have hP : (0 : ℝ) < 2 ^ 48 := by positivity
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  have nb := abs_le.mp near
  have ub := abs_le.mp unit
  have lo_ok : (directed x.1 false : ℝ) ≤ base * 2 ^ 48 := by
    unfold directed
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_le]
    split_ifs with hn
    · -- negative: divide by ROOT_LO
      have hd : (0 : ℤ) < ROOT_LO := by unfold ROOT_LO; norm_num
      refine (floor_div_le hd).trans ?_
      have hn' : (x.1 : ℝ) < 0 := by exact_mod_cast hn
      rw [div_le_iff₀ (by exact_mod_cast hd)]
      push_cast
      simp only [PHASE_ONE, ROOT_LO]
      push_cast
      nlinarith
    · have hd : (0 : ℤ) < ROOT_LO + 1 := by unfold ROOT_LO; norm_num
      refine (floor_div_le hd).trans ?_
      have hn' : (0 : ℝ) ≤ x.1 := by exact_mod_cast (not_lt.mp hn)
      rw [div_le_iff₀ (by exact_mod_cast hd)]
      push_cast
      simp only [PHASE_ONE, ROOT_LO]
      push_cast
      nlinarith
  have hi_ok : base * 2 ^ 48 ≤ (directed x.2 true : ℝ) := by
    unfold directed
    simp only [↓reduceIte, decide_eq_true_eq]
    split_ifs with hn
    · have hd : (0 : ℤ) < ROOT_LO := by unfold ROOT_LO; norm_num
      refine le_trans ?_ (le_ceil_div hd)
      have hn' : (0 : ℝ) ≤ x.2 := by exact_mod_cast hn
      rw [le_div_iff₀ (by exact_mod_cast hd)]
      push_cast
      simp only [PHASE_ONE, ROOT_LO]
      push_cast
      nlinarith
    · have hd : (0 : ℤ) < ROOT_LO + 1 := by unfold ROOT_LO; norm_num
      refine le_trans ?_ (le_ceil_div hd)
      have hn' : (x.2 : ℝ) < 0 := by exact_mod_cast (not_le.mp hn)
      rw [le_div_iff₀ (by exact_mod_cast hd)]
      push_cast
      simp only [PHASE_ONE, ROOT_LO]
      push_cast
      nlinarith
  unfold normalized
  simp only [larger_eq_max, smaller_eq_min]
  refine inWords_of_scaled ?_ ?_ <;> push_cast <;> simp only [PHASE_ONE] <;> push_cast
  · refine max_le ?_ (by nlinarith)
    have : base * 2 ^ 48 - 1 ≤ target * 2 ^ 48 := by
      have := nb.1
      have h := mul_le_mul_of_nonneg_right this hP.le
      rw [show -(1 / 2 ^ 48 : ℝ) * 2 ^ 48 = -1 by norm_num] at h
      nlinarith
    linarith
  · refine le_min ?_ (by nlinarith)
    have : target * 2 ^ 48 ≤ base * 2 ^ 48 + 1 := by
      have := nb.2
      have h := mul_le_mul_of_nonneg_right this hP.le
      rw [show (1 / 2 ^ 48 : ℝ) * 2 ^ 48 = 1 by norm_num] at h
      nlinarith
    linarith

/-! ### `quotient` -/

theorem latticeAngle_axis (w : ℕ) : latticeAngle (1, 0) (w, 0) = 2 * Real.pi * w / 2 ^ 64 := by
  simp only [latticeAngle, Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle,
    Navier.FreeSurface.PhaseModel.period]
  push_cast
  ring

/-- The sine read at `⌊p / 2⌋ mod 2^64` is within `2⁻⁴⁸` of `sin (π p / 2^64)`. -/
theorem half_word_near (p : ℕ) :
    |Real.sin (Real.pi * p / 2 ^ 64) - Real.sin (latticeAngle (1, 0) ((p >>> 1) % TURN, 0))| ≤
      1 / 2 ^ 48 := by
  rw [latticeAngle_axis]
  set h := p / 2
  have hshift : p >>> 1 = h := by rw [Nat.shiftRight_eq_div_pow]
  rw [hshift]
  have hw : ((h % TURN : ℕ) : ℝ) = h - ((h / TURN : ℕ) : ℝ) * 2 ^ 64 := by
    have h1 := Nat.mod_add_div h TURN
    have h2 : ((h % TURN : ℕ) : ℝ) + ((TURN : ℕ) : ℝ) * ((h / TURN : ℕ) : ℝ) = h := by
      exact_mod_cast h1
    have hT : ((TURN : ℕ) : ℝ) = 2 ^ 64 := by norm_num [TURN]
    rw [hT] at h2
    linarith
  have hsin : Real.sin (2 * Real.pi * ((h % TURN : ℕ) : ℝ) / 2 ^ 64) =
      Real.sin (2 * Real.pi * h / 2 ^ 64) := by
    rw [hw, show 2 * Real.pi * ((h : ℝ) - ((h / TURN : ℕ) : ℝ) * 2 ^ 64) / 2 ^ 64 =
      2 * Real.pi * h / 2 ^ 64 - ((h / TURN : ℕ) : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_sub_nat_mul_two_pi _ _
  rw [hsin]
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  have hp : (p : ℝ) = 2 * h + (p % 2 : ℕ) := by
    have h1 := Nat.div_add_mod p 2
    have h2 : ((2 * (p / 2) + p % 2 : ℕ) : ℝ) = p := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hr : ((p % 2 : ℕ) : ℝ) ≤ 1 := by
    have : p % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt p (by norm_num))
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ ((p % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : Real.pi * p / 2 ^ 64 - 2 * Real.pi * h / 2 ^ 64 = Real.pi * ((p % 2 : ℕ) : ℝ) / 2 ^ 64 := by
    rw [hp]
    ring
  rw [e, abs_of_nonneg (by positivity)]
  have := Real.pi_lt_four
  calc Real.pi * ((p % 2 : ℕ) : ℝ) / 2 ^ 64 ≤ 4 * 1 / 2 ^ 64 := by gcongr
    _ ≤ 1 / 2 ^ 48 := by norm_num

/-- The quotient branch: when the Q62 upper bound of `A` exceeds `1/2`, `quotient` encloses
`sinc A` at Q62. -/
theorem quotient_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) {p : ℕ}
    (hbranch : TAYLOR_LIMIT < (argument p SINC_BITS).2) :
    InWords 62 (quotient evaluate p) (Real.sinc (Real.pi * p / 2 ^ 64)) := by
  set A := Real.pi * (p : ℝ) / 2 ^ 64
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  -- `(PI_LO + 1) p > 2^111`, so `p > 2^61` and the Q48 lower bound is positive
  have big : (2 : ℤ) ^ 111 < (PI_LO + 1) * p := by
    have h := hbranch
    simp only [argument, SINC_BITS, TAYLOR_LIMIT, show 112 - 62 = 50 by rfl] at h
    rw [ceil_shift_eq] at h
    by_contra hle
    push Not at hle
    have := ExposureCovariance.ceil_shift_le_of_le_mul (x := (PI_LO + 1) * p) (c := 2 ^ 61) 50
      (by rw [← pow_add]; exact hle)
    omega
  have hd : 0 < (argument p 48).1 := by
    have h61 : (2 : ℤ) ^ 61 < p := by
      by_contra hle
      push Not at hle
      have : (PI_LO + 1) * p ≤ (PI_LO + 1) * 2 ^ 61 :=
        mul_le_mul_of_nonneg_left hle (by unfold PI_LO; norm_num)
      simp only [PI_LO] at this big
      omega
    have : (1 : ℤ) * 2 ^ 64 ≤ PI_LO * p := by
      have : PI_LO * 2 ^ 61 ≤ PI_LO * p := mul_le_mul_of_nonneg_left h61.le (by unfold PI_LO; norm_num)
      simp only [PI_LO] at this ⊢
      omega
    have := ExposureCovariance.le_floor_shift_of_mul_le 64 this
    simp only [argument, show 112 - 48 = 64 by rfl]
    rw [floor_shift_eq]
    omega
  have dv := argument_words hp0 (bits := 48) (by norm_num)
  have hd2 : 0 < (argument p 48).2 := by
    have := dv.1.trans dv.2
    rw [div_le_div_iff_of_pos_right (by positivity)] at this
    have : (argument p 48).1 ≤ (argument p 48).2 := by exact_mod_cast this
    omega
  set sine := normalized (evaluate (1, 0) ((p >>> 1) % TURN, 0)).2
  have sn : InWords 48 sine (Real.sin A) :=
    normalized_words (base := Real.sin (latticeAngle (1, 0) ((p >>> 1) % TURN, 0)))
      (target := Real.sin A) (hev.sine (1, 0) ((p >>> 1) % TURN, 0)) (half_word_near p)
      (Real.abs_sin_le_one _)
  set d := argument p 48
  have core := Navier.Semantics.FreeSurfaceExposureMoments.sinc_quotient_words (A := A) (ρ := 1)
    (nlo := sine.1) (nhi := sine.2) (dlo := d.1) (dhi := d.2) (p := 48) (q := 62) one_pos hd
    (by rw [one_mul]; exact dv) (by rw [one_mul]; exact sn)
  have lower : (if sine.1 * SINC_ONE ≥ 0 then floor_div (sine.1 * SINC_ONE) d.2
      else floor_div (sine.1 * SINC_ONE) d.1) =
      Navier.Semantics.FreeSurfaceExposureMoments.quotientWordLower sine.1 d.1 d.2 62 := by
    simp only [Navier.Semantics.FreeSurfaceExposureMoments.quotientWordLower, SINC_ONE]
    by_cases hn : (0 : ℤ) ≤ sine.1
    · rw [if_pos (by positivity), if_pos hn, floor_div_eq hd2]
    · rw [if_neg (by intro h; exact hn (by nlinarith)), if_neg hn, floor_div_eq hd]
  have upper : (if sine.2 * SINC_ONE ≥ 0 then ceil_div (sine.2 * SINC_ONE) d.1
      else ceil_div (sine.2 * SINC_ONE) d.2) =
      Navier.Semantics.FreeSurfaceExposureMoments.quotientWordUpper sine.2 d.1 d.2 62 := by
    simp only [Navier.Semantics.FreeSurfaceExposureMoments.quotientWordUpper,
      Navier.Semantics.FreeSurfaceExposureMoments.ceilDiv, SINC_ONE]
    by_cases hn : (0 : ℤ) ≤ sine.2
    · rw [if_pos (by positivity), if_pos hn, ceil_div_eq hd]
    · rw [if_neg (by intro h; exact hn (by nlinarith)), if_neg hn, ceil_div_eq hd2]
  unfold quotient
  simp only
  rw [lower, upper]
  refine clamp_words core ?_
  rw [SINC_ONE]
  push_cast
  nlinarith [Real.abs_sinc_le_one A]

/-! ### `sinc` and `window` -/

/-- `sinc m s` encloses `sinc (π m s / 2^64)` at Q62 for every multiple and every span `s ≥ 1`. -/
theorem sinc_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (m : ℕ) {s : ℕ}
    (hs : 1 ≤ s) : InWords 62 (sinc evaluate m s) (Real.sinc (Real.pi * (m * s : ℕ) / 2 ^ 64)) := by
  unfold sinc
  simp only
  by_cases h0 : m = 0
  · rw [if_pos h0]
    subst h0
    simp only [zero_mul, Nat.cast_zero, mul_zero, zero_div, Real.sinc_zero]
    exact ⟨by norm_num [SINC_ONE], by norm_num [SINC_ONE]⟩
  rw [if_neg h0]
  by_cases hz : m * s &&& (TURN - 1) = 0
  · rw [if_pos hz]
    have hmod : m * s % 2 ^ 64 = 0 := by
      rw [← Nat.and_two_pow_sub_one_eq_mod]
      exact hz
    obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hpos : 0 < m * s := Nat.mul_pos (Nat.pos_of_ne_zero h0) hs
    have hn0 : n ≠ 0 := by
      rintro rfl
      omega
    have e : Real.pi * ((m * s : ℕ) : ℝ) / 2 ^ 64 = n * Real.pi := by
      rw [hn]
      push_cast
      ring
    rw [e, Real.sinc_of_ne_zero (by positivity), Real.sin_nat_mul_pi, zero_div]
    exact zero_words 62
  rw [if_neg hz]
  by_cases hb : (argument ((m * s : ℕ) : ℤ) SINC_BITS).2 ≤ TAYLOR_LIMIT
  · rw [if_pos hb]
    have a : InWords 62 (argument ((m * s : ℕ) : ℤ) SINC_BITS)
        (Real.pi * ((m * s : ℕ) : ℝ) / 2 ^ 64) := by
      have := argument_words (bits := 62) (Int.natCast_nonneg (m * s)) (by norm_num)
      simpa [SINC_BITS] using this
    exact taylor_words (argument_nonneg (Int.natCast_nonneg _) _) a hb
  · rw [if_neg hb]
    exact quotient_words hev (not_le.mp hb)

theorem magnitude_cast (c : ℤ) : ((magnitude c : ℕ) : ℝ) = |(c : ℝ)| := by
  unfold magnitude
  split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast h)]
    have : (0 : ℤ) ≤ -c := by omega
    rw [show (((-c).toNat : ℕ) : ℝ) = (((-c).toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg this]
    push_cast
    ring
  · have : (0 : ℤ) ≤ c := not_lt.mp h
    rw [abs_of_nonneg (by exact_mod_cast this)]
    rw [show ((c.toNat : ℕ) : ℝ) = ((c.toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg this]

theorem sinc_axis (evaluate : Evaluator) (hev : EvaluatorSound evaluate) (c : ℤ) {s : ℕ}
    (hs : 1 ≤ s) :
    InWords 62 (sinc evaluate (magnitude c) s) (Real.sinc (c * (Real.pi * s / 2 ^ 64))) := by
  have h := sinc_words hev (magnitude c) hs
  have e : Real.pi * ((magnitude c * s : ℕ) : ℝ) / 2 ^ 64 = |(c : ℝ) * (Real.pi * s / 2 ^ 64)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi * s / 2 ^ 64)]
    push_cast
    rw [magnitude_cast]
    ring
  rwa [e, sinc_abs] at h

/-- `window k span` encloses `sinc (k₀ π s₀ / 2^64) sinc (k₁ π s₁ / 2^64)` at Q62. -/
theorem window_words {evaluate : Evaluator} (hev : EvaluatorSound evaluate) (k : ℤ × ℤ)
    {span : ℕ × ℕ} (h1 : 1 ≤ span.1) (h2 : 1 ≤ span.2) :
    InWords 62 (window evaluate k span)
      (Real.sinc (k.1 * (Real.pi * span.1 / 2 ^ 64)) * Real.sinc (k.2 * (Real.pi * span.2 / 2 ^ 64))) := by
  unfold window
  refine clamp_words (product_words_words (p₁ := 62) (p₂ := 62) (by rfl)
    (sinc_axis evaluate hev k.1 h1) (sinc_axis evaluate hev k.2 h2)) ?_
  rw [abs_mul, SINC_ONE]
  push_cast
  have a := Real.abs_sinc_le_one (k.1 * (Real.pi * span.1 / 2 ^ 64))
  have b := Real.abs_sinc_le_one (k.2 * (Real.pi * span.2 / 2 ^ 64))
  have : |Real.sinc (k.1 * (Real.pi * span.1 / 2 ^ 64))| *
      |Real.sinc (k.2 * (Real.pi * span.2 / 2 ^ 64))| ≤ 1 :=
    mul_le_one₀ a (abs_nonneg _) b
  nlinarith

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.argument_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.argument_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.argument_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.argument_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.argument_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.argument_nonneg

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sincPartial_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sincPartial_eight

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.denominators_getD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.denominators_getD

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sincTerm_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sincTerm_succ

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.polynomial_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.polynomial_init

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.polynomial_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.polynomial_step_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.polynomial_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.polynomial_loop

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.polynomial_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.polynomial_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sinc_bounds_of_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sinc_bounds_of_bracket

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.taylor_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.taylor_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.normalized_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.normalized_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.latticeAngle_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.latticeAngle_axis

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.half_word_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.half_word_near

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.quotient_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.quotient_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sinc_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sinc_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.magnitude_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.magnitude_cast

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sinc_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sinc_axis

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.window_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.window_words
