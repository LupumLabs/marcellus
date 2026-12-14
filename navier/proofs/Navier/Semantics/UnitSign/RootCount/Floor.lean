import Navier.Semantics.UnitSign.RootCount.Count
import Navier.Semantics.UnitSign.Separation.Leaves

/-! The floor class `p ≥ x^d` on `[0, 1]` (J9, report 9.1).

`p : ℝ[X]` of degree `d`, coefficients of absolute value `≤ H`, `H ≥ 1`. Per charged root
`z = x + i y`, `r = |z|`:
* second order without derivatives (`norm_pow_sub_taylor_le`): for `|a|, |b| ≤ 1`,
  `|a^j - b^j - j b^(j-1)(a - b)| ≤ |a - b|^2 j(j - 1)/2`, by
  `D_(j+1) = a D_j + j b^(j-1)(a - b)^2`. With `z - x = i y` and real coefficients,
  `p(x) = -Re ∑ a_j D_j(z, x) ≤ y^2 H (d + 1)^3 / 2` (`eval_re_le_of_isRoot`).
* `p(x) ≥ x^d` and `y ≤ r/d` give `x^d ≥ r^d / 2` (Bernoulli), so `r^d ≤ y^2 H (d + 1)^3`;
  `y > r/d` is direct. Either way `1/(2y) ≤ √(H (d + 1)^3 / r^d)` (`floor_root_gap`, J9; the
  report's `√H (d + 1)^(3/2) r^(-d/2)`).
* with J5 at any `0 < c < 1/2`, `λ = ((1 - 2c)/(1 - c))^2`:
  `log₂ (1 / ∏ 2 Im z) ≤ s log₂ √(H (d + 1)^3) + (d / (4λ)) log₂ (2H(1 - c)/(c |p(0)|))`,
  `s = |S(p)|` (`floor_gap_log`), the report's product bound in logarithms.
* for `p : ℤ[X]` of degree `d ≥ 1`, height `2^τ`, positive on `[0, 1]` with `p ≥ x^d` there,
  `c = 1/4`, `s ≤ (τ + 5) d^(2/3)`: a valid native certificate with at most
  `1 + (τ + 5) d^(2/3) (1 + τ/2 + (3/2) log₂ (d + 1)) + (9d/16)(τ + log₂ 6)` leaves
  (`certificate_floor`; any `c` in `certificate_floor_param`), and at most `(τ + 7)^2 d`
  (`certificate_floor_linear`).

The hypothesis `p ≥ x^d` enters only at the real projections `x` of the charged roots, and the
per-root bound needs it: for `m ≥ 6`, `V = (x^(m+2) - 4x + 1)^2 + x^(2m+2)(4x - 1)^2` (height
`17`, positive) has a charged root `z` with `1/(2 Im z) > √(17 (d + 1)^3 / |z|^d)`, `d = 2m + 4`
(`floorless_root`; the proof finds `z` within `q = x0^(m+1)(4x0 - 1) ≤ 4^(-(2m+2))` of the zero
`x0` of the first square), so `V` is outside the class (`floorless_not_floor`). No leaf lower
bound for `V` is claimed. -/

namespace Navier.Semantics.UnitSign

open Polynomial Finset ComplexConjugate

set_option autoImplicit false

noncomputable section

namespace RootCount

/-- The second-order remainder of `t ↦ t^j` on the closed unit disc. -/
theorem norm_pow_sub_taylor_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (j : ℕ) :
    ‖a ^ j - b ^ j - j * b ^ (j - 1) * (a - b)‖ ≤ ‖a - b‖ ^ 2 * (j * (j - 1) / 2) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hrec : a ^ (n + 1) - b ^ (n + 1) - ((n + 1 : ℕ) : ℂ) * b ^ (n + 1 - 1) * (a - b) =
        a * (a ^ n - b ^ n - n * b ^ (n - 1) * (a - b)) + n * b ^ (n - 1) * (a - b) ^ 2 := by
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [hrec]
    have hbn : ‖b‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
    calc ‖a * (a ^ n - b ^ n - n * b ^ (n - 1) * (a - b)) + n * b ^ (n - 1) * (a - b) ^ 2‖
        ≤ ‖a‖ * ‖a ^ n - b ^ n - n * b ^ (n - 1) * (a - b)‖ +
            n * ‖b‖ ^ (n - 1) * ‖a - b‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, norm_pow, Complex.norm_natCast, le_refl]
      _ ≤ 1 * (‖a - b‖ ^ 2 * (n * (n - 1) / 2)) + n * 1 * ‖a - b‖ ^ 2 := by
          gcongr
      _ = ‖a - b‖ ^ 2 * (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1) / 2) := by
          push_cast; ring

/-- Real coefficients, a complex root `z = x + i y` with `|z| ≤ 1`, `|x| ≤ 1`:
`p(x) ≤ y^2 H (d + 1)^3 / 2`. -/
theorem eval_re_le_of_isRoot (p : ℝ[X]) {H : ℝ} (hH : ∀ i, |p.coeff i| ≤ H) {z : ℂ}
    (hz : (p.map (algebraMap ℝ ℂ)).IsRoot z) (hz1 : ‖z‖ ≤ 1) :
    p.eval z.re ≤ z.im ^ 2 * H * (p.natDegree + 1) ^ 3 / 2 := by
  set x := z.re
  set n := p.natDegree
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm z).trans hz1
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  set D : ℕ → ℂ := fun j => z ^ j - (x : ℂ) ^ j - j * (x : ℂ) ^ (j - 1) * (z - x)
  have hzx : z - x = z.im * Complex.I := by
    apply Complex.ext <;> simp [x]
  have hnorm : ‖z - x‖ = |z.im| := by
    rw [hzx, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- the root equation, expanded
  have hsum : (p.map (algebraMap ℝ ℂ)).eval z =
      ((p.eval x : ℝ) : ℂ) + ∑ j ∈ range (n + 1), (p.coeff j : ℂ) * D j +
        ∑ j ∈ range (n + 1), (p.coeff j : ℂ) * (j * (x : ℂ) ^ (j - 1) * (z - x)) := by
    have h1 : (p.map (algebraMap ℝ ℂ)).eval z = ∑ j ∈ range (n + 1), (p.coeff j : ℂ) * z ^ j := by
      rw [eval_eq_sum_range, natDegree_map]
      simp [coeff_map]
      rfl
    have h2 : ((p.eval x : ℝ) : ℂ) = ∑ j ∈ range (n + 1), (p.coeff j : ℂ) * (x : ℂ) ^ j := by
      rw [eval_eq_sum_range]
      push_cast
      rfl
    rw [h1, h2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [D]
    ring
  -- the linear term is purely imaginary
  have hlin :
      (∑ j ∈ range (n + 1), (p.coeff j : ℂ) * (j * (x : ℂ) ^ (j - 1) * (z - x))).re = 0 := by
    rw [Complex.re_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [hzx]
    have : (p.coeff j : ℂ) * (j * (x : ℂ) ^ (j - 1) * (z.im * Complex.I)) =
        ((p.coeff j * j * x ^ (j - 1) * z.im : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have hre := congrArg Complex.re hsum
  rw [hz.eq_zero, Complex.zero_re, Complex.add_re, Complex.add_re, hlin, add_zero,
    Complex.ofReal_re] at hre
  -- bound the remainder
  have hD : ∀ j ∈ range (n + 1), ‖(p.coeff j : ℂ) * D j‖ ≤ H * (z.im ^ 2 * ((n + 1) ^ 2 / 2)) := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := norm_pow_sub_taylor_le hz1 hx1 j
    rw [hnorm, sq_abs] at h
    have hjj : (j : ℝ) * (j - 1) / 2 ≤ (n + 1) ^ 2 / 2 := by
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      nlinarith
    calc |p.coeff j| * ‖D j‖ ≤ H * (z.im ^ 2 * (j * (j - 1) / 2)) :=
          mul_le_mul (hH j) h (norm_nonneg _) hH0
      _ ≤ H * (z.im ^ 2 * ((n + 1) ^ 2 / 2)) := by gcongr
  have hbound : ‖∑ j ∈ range (n + 1), (p.coeff j : ℂ) * D j‖ ≤
      z.im ^ 2 * H * (n + 1) ^ 3 / 2 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hD).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring_nf
    rfl
  have hle := Complex.abs_re_le_norm (∑ j ∈ range (n + 1), (p.coeff j : ℂ) * D j)
  have := abs_le.mp hle
  linarith

end RootCount

open RootCount

/-- J9, per root. `p : ℝ[X]` of degree `d`, coefficients of absolute value `≤ H`, `H ≥ 1`,
`p(x) ≥ x^d` on `[0, 1]`: every charged root `z` has `1/(2 Im z) ≤ √(H (d + 1)^3 / |z|^d)`. -/
theorem floor_root_gap (p : ℝ[X]) {H : ℝ} (hH1 : 1 ≤ H) (hH : ∀ i, |p.coeff i| ≤ H)
    (hfloor : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ p.natDegree ≤ p.eval x) {z : ℂ}
    (hz : z ∈ Charge.roots p) :
    1 / (2 * z.im) ≤ √(H * (p.natDegree + 1) ^ 3 / ‖z‖ ^ p.natDegree) := by
  obtain ⟨hr, hy, hT⟩ := Finset.mem_filter.mp hz
  set d := p.natDegree with hd_def
  set x := z.re
  set y := z.im
  set r := ‖z‖ with hr_def
  have hpC : p.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h
    rw [h, roots_zero] at hr
    exact Multiset.notMem_zero _ (Multiset.mem_toFinset.mp hr)
  have hroot : (p.map (algebraMap ℝ ℂ)).IsRoot z :=
    (mem_roots hpC).mp (Multiset.mem_toFinset.mp hr)
  have hd2 : 2 ≤ d := by
    have h1 := charge_roots_card p
    have h2 : 1 ≤ (Charge.roots p).card := Finset.card_pos.mpr ⟨z, hz⟩
    omega
  have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hrx : r ^ 2 < x := (norm_sub_half_lt_iff z).mp hT
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hr_def, Complex.sq_norm, Complex.normSq_apply]; ring
  have hxr : x ≤ r := Complex.re_le_norm z
  have hr0 : 0 < r := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hx0 : 0 < x := by nlinarith
  have hx1 : x ≤ 1 := by linarith
  have hfl : x ^ d ≤ p.eval x := hfloor x ⟨hx0.le, hx1⟩
  have hev : p.eval x ≤ y ^ 2 * H * (d + 1) ^ 3 / 2 := eval_re_le_of_isRoot p hH hroot hr1
  have hH0 : 0 < H := by linarith
  -- `r^d ≤ 4 y^2 H (d + 1)^3`
  have key : r ^ d ≤ 4 * y ^ 2 * H * (d + 1) ^ 3 := by
    rcases le_or_gt y (r / d) with hyr | hyr
    · have hu : y ^ 2 / r ^ 2 ≤ 1 / d ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : y * d ≤ r := by rwa [le_div_iff₀ (by positivity)] at hyr
        have h2 := mul_self_le_mul_self (by positivity : 0 ≤ y * d) this
        nlinarith
      have hbern := one_add_mul_le_pow (a := -(y ^ 2 / r ^ 2)) (by
        have : y ^ 2 / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith) d
      have hdu : (d : ℝ) * (y ^ 2 / r ^ 2) ≤ 1 / 2 := by
        calc (d : ℝ) * (y ^ 2 / r ^ 2) ≤ (d : ℝ) * (1 / (d : ℝ) ^ 2) := by gcongr
          _ = 1 / (d : ℝ) := by field_simp
          _ ≤ 1 / 2 := by gcongr
      have hx2 : x ^ 2 = r ^ 2 * (1 + -(y ^ 2 / r ^ 2)) := by
        field_simp; linarith
      have hxd : r ^ (2 * d) / 2 ≤ x ^ (2 * d) := by
        have e : x ^ (2 * d) = r ^ (2 * d) * (1 + -(y ^ 2 / r ^ 2)) ^ d := by
          rw [pow_mul, hx2, mul_pow, ← pow_mul]
        rw [e]
        have h1 : 1 / 2 ≤ (1 + -(y ^ 2 / r ^ 2)) ^ d := by linarith
        nlinarith [pow_pos hr0 (2 * d)]
      have hxd' : r ^ d / 2 ≤ x ^ d := by
        have h1 : (r ^ d / 2) ^ 2 ≤ (x ^ d) ^ 2 := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm d 2]
          nlinarith [pow_pos hr0 (2 * d)]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
      have hpos : 0 ≤ y ^ 2 * H * (d + 1) ^ 3 := by positivity
      linarith
    · have h1 : r ^ d ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1 hd2
      have h2 : r < d * y := by rwa [div_lt_iff₀ (by positivity), mul_comm] at hyr
      have h3 : r ^ 2 ≤ d ^ 2 * y ^ 2 := by nlinarith
      have h4 : (d : ℝ) ^ 2 ≤ 4 * (d + 1) ^ 3 := by nlinarith
      have h5 : (d : ℝ) ^ 2 * y ^ 2 ≤ 4 * y ^ 2 * H * (d + 1) ^ 3 := by
        have : (d : ℝ) ^ 2 * y ^ 2 ≤ 4 * (d + 1) ^ 3 * y ^ 2 :=
          mul_le_mul_of_nonneg_right h4 (sq_nonneg y)
        nlinarith [mul_le_mul_of_nonneg_left hH1
          (by positivity : (0 : ℝ) ≤ 4 * (d + 1) ^ 3 * y ^ 2)]
      linarith
  rw [Real.le_sqrt (by positivity) (by positivity), div_pow, le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- J9, product bound in logarithms. With J5 at `0 < c < 1/2`, `λ = ((1 - 2c)/(1 - c))^2`:
`log₂ (1 / ∏ 2 Im z) ≤ s log₂ √(H (d + 1)^3) + (d / (4λ)) log₂ (2H(1 - c)/(c |p(0)|))`,
`s = |S(p)|`; equivalently `∏ 2 Im z ≥ B^(-s) (c |p(0)| / (2H(1 - c)))^(d/(4λ))`,
`B = √H (d + 1)^(3/2)`. -/
theorem floor_gap_log (p : ℝ[X]) {H c : ℝ} (hH1 : 1 ≤ H) (hH : ∀ i, |p.coeff i| ≤ H)
    (hfloor : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ p.natDegree ≤ p.eval x) (hc0 : 0 < c)
    (hc : c < 1 / 2) (h0 : p.eval 0 ≠ 0) :
    Real.logb 2 (1 / ∏ z ∈ Charge.roots p, 2 * z.im) ≤
      (Charge.roots p).card * Real.logb 2 √(H * (p.natDegree + 1) ^ 3) +
        p.natDegree / (4 * ((1 - 2 * c) / (1 - c)) ^ 2) *
          Real.logb 2 (2 * H * (1 - c) / (c * |p.eval 0|)) := by
  set d := p.natDegree with hd_def
  set S := Charge.roots p
  set A : ℝ := H * (d + 1) ^ 3 with hA
  set lam := ((1 - 2 * c) / (1 - c)) ^ 2 with hlam
  have hA0 : 0 < A := by positivity
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlam0 : 0 < lam := by
    have : 0 < (1 - 2 * c) / (1 - c) := div_pos (by linarith) (by linarith)
    positivity
  have hpos : ∀ z ∈ S, 0 < 2 * z.im := fun z hz => by
    have := (Finset.mem_filter.mp hz).2.1
    linarith
  have hnorm : ∀ z ∈ S, 0 < ‖z‖ := fun z hz => by
    refine norm_pos_iff.mpr fun h => ?_
    have := (Finset.mem_filter.mp hz).2.1
    rw [h, Complex.zero_im] at this
    exact lt_irrefl _ this
  -- the logarithm of the product is the sum of the logarithms
  have hsum : Real.logb 2 (1 / ∏ z ∈ S, 2 * z.im) = ∑ z ∈ S, Real.logb 2 (1 / (2 * z.im)) := by
    have e : 1 / ∏ z ∈ S, 2 * z.im = ∏ z ∈ S, 1 / (2 * z.im) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [e, Real.logb, Real.log_prod fun z hz => (one_div_pos.mpr (hpos z hz)).ne',
      Finset.sum_div]
    rfl
  -- per root
  have hroot : ∀ z ∈ S, Real.logb 2 (1 / (2 * z.im)) ≤
      Real.logb 2 √A + d / 2 * (Real.log (1 / ‖z‖) / Real.log 2) := by
    intro z hz
    have hg := floor_root_gap p hH1 hH hfloor hz
    have hr := hnorm z hz
    have h1 := Real.log_le_log (one_div_pos.mpr (hpos z hz)) hg
    rw [Real.log_sqrt (by positivity), Real.log_div hA0.ne' (by positivity), Real.log_pow] at h1
    have hinv1 : Real.log (1 / (2 * z.im)) = -Real.log (2 * z.im) := by rw [one_div, Real.log_inv]
    have hinv2 : Real.log (1 / ‖z‖) = -Real.log ‖z‖ := by rw [one_div, Real.log_inv]
    rw [hinv1] at h1
    unfold Real.logb
    rw [Real.log_sqrt hA0.le, hinv1, hinv2, div_le_iff₀ hL]
    have e : (Real.log A / 2 / Real.log 2 + d / 2 * (-Real.log ‖z‖ / Real.log 2)) *
        Real.log 2 = (Real.log A - d * Real.log ‖z‖) / 2 := by
      field_simp
      ring
    rw [e]
    exact h1
  have hJ5 := charge_radial_sum p hH hc0 hc h0
  rw [hsum]
  calc ∑ z ∈ S, Real.logb 2 (1 / (2 * z.im))
      ≤ ∑ z ∈ S, (Real.logb 2 √A + d / 2 * (Real.log (1 / ‖z‖) / Real.log 2)) :=
        Finset.sum_le_sum hroot
    _ = S.card * Real.logb 2 √A +
          d / 2 / Real.log 2 * ∑ z ∈ S, Real.log (1 / ‖z‖) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ ≤ S.card * Real.logb 2 √A + d / 2 / Real.log 2 *
          (1 / (2 * lam) * Real.log (2 * H * (1 - c) / (c * |p.eval 0|))) := by
        gcongr
    _ = _ := by
        unfold Real.logb
        field_simp
        ring

/-- The floor class, certificate form, any `0 < c < 1/2`: `p : ℤ[X]` of degree `d`, height
`2^τ`, positive on `[0, 1]`, `p(x) ≥ x^d` there: a valid native `Positive` certificate with at
most `1 + s (1 + log₂ √(2^τ (d + 1)^3)) + (d/(4λ)) log₂ (2 · 2^τ (1 - c)/(c |p(0)|))` leaves,
`s = |S(p)|`, `λ = ((1 - 2c)/(1 - c))^2`. -/
theorem certificate_floor_param (p : ℤ[X]) {τ : ℕ} {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / 2)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p)
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ^ p.natDegree ≤ aeval u p) :
    ∃ cert : Certificate, cert.Valid (p.map (Int.castRingHom ℚ)) ∧ cert.PositiveShape ∧
      cert.degree = cert.cofactor.natDegree ∧
      (cert.leaves.length : ℝ) ≤ 1 +
        (Charge.roots (p.map (Int.castRingHom ℝ))).card *
          (1 + Real.logb 2 √(2 ^ τ * (p.natDegree + 1) ^ 3)) +
        p.natDegree / (4 * ((1 - 2 * c) / (1 - c)) ^ 2) *
          Real.logb 2 (2 * 2 ^ τ * (1 - c) / (c * |((p.eval 0 : ℤ) : ℝ)|)) := by
  set pQ := p.map (Int.castRingHom ℚ)
  set pR := p.map (Int.castRingHom ℝ)
  have hR : pQ.map (algebraMap ℚ ℝ) = pR := by
    simp only [pQ, pR, Polynomial.map_map]
    congr 1
  have haeval : ∀ u : ℝ, aeval u p = pR.eval u := fun u => by
    simp only [pR, aeval_def, eval₂_eq_eval_map]
    rfl
  have hposQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u pQ := fun u hu => by
    have e : aeval u pQ = aeval u p := by
      simp only [pQ]
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
    rw [e]
    exact hpos u hu
  obtain ⟨cert, hc', hshape, hdeg, hlen, -⟩ := certificate_charges pQ hposQ
  refine ⟨cert, hc', hshape, hdeg, ?_⟩
  rw [hR] at hlen
  have hdegR : pR.natDegree = p.natDegree := natDegree_map_eq_of_injective
    (RingHom.injective_int _) p
  have hHR : ∀ i, |pR.coeff i| ≤ 2 ^ τ := fun i => by
    simp only [pR, coeff_map, eq_intCast]
    exact_mod_cast hτ i
  have hfloorR : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ pR.natDegree ≤ pR.eval x := fun x hx => by
    rw [hdegR, ← haeval]
    exact hfloor x hx
  have h0R : pR.eval 0 = ((p.eval 0 : ℤ) : ℝ) := by
    simp only [pR, eval_map, eval₂_at_zero, ← coeff_zero_eq_eval_zero, eq_intCast]
  have h0 : pR.eval 0 ≠ 0 := by
    have := hpos 0 ⟨le_rfl, zero_le_one⟩
    rw [haeval] at this
    exact this.ne'
  have hlog := floor_gap_log pR (one_le_pow₀ (by norm_num)) hHR hfloorR hc0 hc h0
  rw [hdegR, h0R] at hlog
  have hprod : 0 < ∏ z ∈ Charge.roots pR, 2 * z.im := Finset.prod_pos fun z hz => by
    have := (Finset.mem_filter.mp hz).2.1
    linarith
  have hsum := Separation.sum_level_le hprod le_rfl
  have h : (cert.leaves.length : ℝ) ≤
      1 + ((∑ z ∈ Charge.roots pR, Charge.level z : ℕ) : ℝ) := by exact_mod_cast hlen
  linarith

/-- J9, leaves, with the J3 cap at `c = 1/4`. `p : ℤ[X]` of degree `d ≥ 1`, height `2^τ`,
positive on `[0, 1]` with `p(x) ≥ x^d` there: a valid native `Positive` certificate with at most
`1 + (τ + 5) d^(2/3) (1 + τ/2 + (3/2) log₂ (d + 1)) + (9d/16)(τ + log₂ 6)` leaves. -/
theorem certificate_floor (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p)
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ^ p.natDegree ≤ aeval u p) :
    ∃ cert : Certificate, cert.Valid (p.map (Int.castRingHom ℚ)) ∧ cert.PositiveShape ∧
      cert.degree = cert.cofactor.natDegree ∧
      (cert.leaves.length : ℝ) ≤ 1 +
        (τ + 5) * (p.natDegree : ℝ) ^ ((2 : ℝ) / 3) *
          (1 + τ / 2 + 3 / 2 * Real.logb 2 (p.natDegree + 1)) +
        9 * p.natDegree / 16 * (τ + Real.logb 2 6) := by
  obtain ⟨cert, hc, hshape, hdeg, hlen⟩ :=
    certificate_floor_param p (c := 1 / 4) (by norm_num) (by norm_num) hτ hpos hfloor
  refine ⟨cert, hc, hshape, hdeg, ?_⟩
  set d := p.natDegree with hd_def
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have haeval : ∀ n : ℤ, aeval (n : ℝ) p = ((p.eval n : ℤ) : ℝ) := fun n => by
    rw [aeval_def, eval₂_eq_eval_map, eval_intCast_map, eq_intCast, Int.cast_id]
  have h0 : p.eval 0 ≠ 0 := by
    have := hpos 0 ⟨le_rfl, zero_le_one⟩
    have e := haeval 0
    push_cast at e
    rw [e] at this
    exact_mod_cast this.ne'
  have h1 : p.eval 1 ≠ 0 := by
    have := hpos 1 ⟨zero_le_one, le_rfl⟩
    have e := haeval 1
    push_cast at e
    rw [e] at this
    exact_mod_cast this.ne'
  have hs := charge_card_le_height p hd hτ h0 h1
  have hp0 : (1 : ℝ) ≤ |((p.eval 0 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  -- the constants at `c = 1/4`
  have hlam : (d : ℝ) / (4 * ((1 - 2 * (1 / 4 : ℝ)) / (1 - 1 / 4)) ^ 2) = 9 * d / 16 := by
    field_simp
    norm_num
  have hK : Real.logb 2 (2 * 2 ^ τ * (1 - 1 / 4) / (1 / 4 * |((p.eval 0 : ℤ) : ℝ)|)) ≤
      τ + Real.logb 2 6 := by
    have h6 : 2 * 2 ^ τ * (1 - 1 / 4) / (1 / 4 * |((p.eval 0 : ℤ) : ℝ)|) ≤ 6 * 2 ^ τ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) τ]
    calc _ ≤ Real.logb 2 (6 * 2 ^ τ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h6
      _ = τ + Real.logb 2 6 := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          ring
  have hB : Real.logb 2 √(2 ^ τ * ((d : ℝ) + 1) ^ 3) = τ / 2 + 3 / 2 * Real.logb 2 (d + 1) := by
    unfold Real.logb
    rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    push_cast
    field_simp
  rw [hlam, hB] at hlen
  have hcoef : 0 ≤ 1 + (τ / 2 + 3 / 2 * Real.logb 2 (d + 1)) := by
    have : 0 ≤ Real.logb 2 ((d : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  have h1' : ((Charge.roots (p.map (Int.castRingHom ℝ))).card : ℝ) *
      (1 + (τ / 2 + 3 / 2 * Real.logb 2 (d + 1))) ≤
      (τ + 5) * (d : ℝ) ^ ((2 : ℝ) / 3) * (1 + (τ / 2 + 3 / 2 * Real.logb 2 (d + 1))) :=
    mul_le_mul_of_nonneg_right hs hcoef
  have h2' : 9 * (d : ℝ) / 16 * Real.logb 2 (2 * 2 ^ τ * (1 - 1 / 4) /
      (1 / 4 * |((p.eval 0 : ℤ) : ℝ)|)) ≤ 9 * d / 16 * (τ + Real.logb 2 6) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  linarith

/-- J9, linear: under the hypotheses of `certificate_floor`, at most `(τ + 7)^2 d` leaves. -/
theorem certificate_floor_linear (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p)
    (hfloor : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ^ p.natDegree ≤ aeval u p) :
    ∃ cert : Certificate, cert.Valid (p.map (Int.castRingHom ℚ)) ∧ cert.PositiveShape ∧
      cert.degree = cert.cofactor.natDegree ∧
      (cert.leaves.length : ℝ) ≤ (τ + 7) ^ 2 * p.natDegree := by
  obtain ⟨cert, hc, hshape, hdeg, hlen⟩ := certificate_floor p hd hτ hpos hfloor
  refine ⟨cert, hc, hshape, hdeg, hlen.trans ?_⟩
  set d : ℝ := (p.natDegree : ℝ) with hd_def
  have hd1 : (1 : ℝ) ≤ d := by simp only [hd_def]; exact_mod_cast hd
  set u : ℝ := d ^ ((1 : ℝ) / 3) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hd1 (by norm_num)
  have hu3 : u ^ 3 = d := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hu2 : d ^ ((2 : ℝ) / 3) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hL1 := Real.log_two_gt_d9
  have hL : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith
  -- `log₂ (d + 1) ≤ 3u / log 2`
  have hlog : Real.logb 2 (d + 1) ≤ 3 * u / Real.log 2 := by
    unfold Real.logb
    gcongr
    calc Real.log (d + 1) ≤ Real.log ((1 + u) ^ 3) := by
          refine Real.log_le_log (by linarith) ?_
          rw [← hu3]; nlinarith
      _ = 3 * Real.log (1 + u) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 3 * u := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
          linarith
  have hlog' : Real.logb 2 (d + 1) ≤ 433 / 100 * u := by
    refine hlog.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h3 : 3 ≤ 433 / 100 * Real.log 2 := by linarith
    nlinarith
  have h6 : Real.logb 2 6 ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  have hu2d : u ^ 2 ≤ d := by rw [← hu3]; nlinarith
  rw [hu2]
  have e1 : (τ + 5) * u ^ 2 * (1 + τ / 2 + 3 / 2 * Real.logb 2 (d + 1)) ≤
      (τ + 5) * (1 + τ / 2) * d + (τ + 5) * (3 / 2 * (433 / 100)) * d := by
    have ha : (τ + 5) * u ^ 2 * (1 + τ / 2) ≤ (τ + 5) * (1 + τ / 2) * d := by
      have := mul_le_mul_of_nonneg_left hu2d (by positivity : (0 : ℝ) ≤ (τ + 5) * (1 + τ / 2))
      linarith
    have hb : (τ + 5) * u ^ 2 * (3 / 2 * Real.logb 2 (d + 1)) ≤
        (τ + 5) * (3 / 2 * (433 / 100)) * d := by
      have h1 : u ^ 2 * Real.logb 2 (d + 1) ≤ 433 / 100 * d := by
        calc u ^ 2 * Real.logb 2 (d + 1) ≤ u ^ 2 * (433 / 100 * u) :=
              mul_le_mul_of_nonneg_left hlog' (by positivity)
          _ = 433 / 100 * u ^ 3 := by ring
          _ = 433 / 100 * d := by rw [hu3]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (τ + 5) * (3 / 2))
      nlinarith
    nlinarith
  have e2 : 9 * d / 16 * (τ + Real.logb 2 6) ≤ 9 * d / 16 * (τ + 3) := by gcongr
  have key : 1 + ((τ + 5) * (1 + τ / 2) * d + (τ + 5) * (3 / 2 * (433 / 100)) * d) +
      9 * d / 16 * (τ + 3) ≤ (τ + 7) ^ 2 * d := by
    nlinarith [mul_nonneg (mul_nonneg hτ0 hτ0) (by linarith : (0 : ℝ) ≤ d),
      mul_nonneg hτ0 (by linarith : (0 : ℝ) ≤ d)]
  linarith

/-! Sharpness of the floor hypothesis (foreman note to J9). -/

namespace RootCount

/-- `|a^j - b^j| ≤ j |a - b| M^(j - 1)` on the disc of radius `M`. -/
theorem norm_pow_sub_pow_le {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (j : ℕ) :
    ‖a ^ j - b ^ j‖ ≤ j * ‖a - b‖ * M ^ (j - 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  induction j with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by ring
    rw [e]
    rcases n with _ | n
    · simp
    · have hbn : ‖b ^ (n + 1)‖ ≤ M ^ (n + 1) := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb _
      calc ‖a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b)‖
          ≤ ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ + ‖b ^ (n + 1)‖ * ‖a - b‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ M * ((n + 1 : ℕ) * ‖a - b‖ * M ^ (n + 1 - 1)) + M ^ (n + 1) * ‖a - b‖ := by
            gcongr
        _ = ((n + 1 + 1 : ℕ) : ℝ) * ‖a - b‖ * M ^ (n + 1 + 1 - 1) := by
            simp only [Nat.add_sub_cancel]
            push_cast
            ring

/-- `17408 (2N + 1)^3 25^(2N) < 96^(2N)` for `N ≥ 8`. -/
theorem floorless_numeric {N : ℕ} (hN : 8 ≤ N) :
    17408 * (2 * N + 1) ^ 3 * 25 ^ (2 * N) < 96 ^ (2 * N) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have h1 : (2 * (N + 1) + 1) ^ 3 ≤ 8 * (2 * N + 1) ^ 3 := by
      have : 2 * (N + 1) + 1 ≤ 2 * (2 * N + 1) := by omega
      calc (2 * (N + 1) + 1) ^ 3 ≤ (2 * (2 * N + 1)) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * (2 * N + 1) ^ 3 := by ring
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, pow_add, pow_add]
    calc 17408 * (2 * (N + 1) + 1) ^ 3 * (25 ^ (2 * N) * 25 ^ 2)
        ≤ 17408 * (8 * (2 * N + 1) ^ 3) * (25 ^ (2 * N) * 25 ^ 2) := by gcongr
      _ = 5000 * (17408 * (2 * N + 1) ^ 3 * 25 ^ (2 * N)) := by ring
      _ < 5000 * 96 ^ (2 * N) := by omega
      _ ≤ 96 ^ (2 * N) * 96 ^ 2 := by nlinarith [Nat.zero_le (96 ^ (2 * N))]

end RootCount

namespace RootCount

theorem three_mul_add_five_le_two_pow {m : ℕ} (hm : 5 ≤ m) : 3 * m + 5 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

/-- `2 (m + 2) (1/4)^(m + 2) ≤ 1/2`. -/
theorem floorless_small (m : ℕ) : 2 * ((m : ℝ) + 2) * (1 / 4) ^ (m + 2) ≤ 1 / 2 := by
  have hm2 : ((m : ℝ) + 2) ≤ 2 ^ (m + 2) := by
    have := Nat.lt_two_pow_self (n := m + 2)
    exact_mod_cast this.le
  have e : (1 / 4 : ℝ) ^ (m + 2) * 2 ^ (m + 2) = (1 / 2) ^ (m + 2) := by
    rw [← mul_pow]; norm_num
  have h12 : ((1 : ℝ) / 2) ^ (m + 2) ≤ 1 / 4 := by
    calc ((1 : ℝ) / 2) ^ (m + 2) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have h0 : (0 : ℝ) < (1 / 4) ^ (m + 2) := by positivity
  calc 2 * ((m : ℝ) + 2) * (1 / 4) ^ (m + 2) ≤ 2 * 2 ^ (m + 2) * (1 / 4) ^ (m + 2) := by
        gcongr
    _ = 2 * (1 / 2) ^ (m + 2) := by rw [← e]; ring
    _ ≤ 1 / 2 := by linarith

/-- `(1 + 4δ)^k ≤ 2` for `δ = (1/4)^(m + 2) / 2` and `k ≤ m + 2`. -/
theorem floorless_pow_le (m : ℕ) {k : ℕ} (hk : k ≤ m + 2) :
    (1 + 4 * ((1 / 4 : ℝ) ^ (m + 2) / 2)) ^ k ≤ 2 := by
  set δ : ℝ := (1 / 4) ^ (m + 2) / 2
  have hδ0 : 0 ≤ δ := by positivity
  calc (1 + 4 * δ) ^ k ≤ (1 + 4 * δ) ^ (m + 2) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ Real.exp (4 * δ) ^ (m + 2) := by
        gcongr; linarith [Real.add_one_le_exp (4 * δ)]
    _ = Real.exp (4 * δ * (m + 2)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ Real.exp (1 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have := floorless_small m
        simp only [δ]
        linarith
    _ ≤ 2 := exp_half_lt_two.le

/-- A zero `x0` of `x^(m+2) - 4x + 1` just right of `1/4`, and
`q = x0^(m+1) (4 x0 - 1) ∈ (0, (1/4)^(2m+2)]`. -/
theorem floorless_x0 (m : ℕ) :
    ∃ x0 : ℝ, 1 / 4 < x0 ∧ x0 ≤ 1 / 4 + (1 / 4) ^ (m + 2) / 2 ∧
      x0 ^ (m + 2) - 4 * x0 + 1 = 0 ∧ 0 < x0 ^ (m + 1) * (4 * x0 - 1) ∧
      x0 ^ (m + 1) * (4 * x0 - 1) ≤ (1 / 4) ^ (2 * m + 2) := by
  set δ : ℝ := (1 / 4) ^ (m + 2) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hpow : ∀ k ≤ m + 2, (1 / 4 + δ) ^ k ≤ (1 / 4) ^ k * 2 := fun k hk => by
    have e : (1 / 4 + δ) ^ k = (1 / 4) ^ k * (1 + 4 * δ) ^ k := by rw [← mul_pow]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (floorless_pow_le m hk) (by positivity)
  obtain ⟨x0, ⟨hx1, hx2⟩, hfx⟩ : ∃ x0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 4 + δ),
      x0 ^ (m + 2) - 4 * x0 + 1 = 0 := by
    have hcont : ContinuousOn (fun x : ℝ => x ^ (m + 2) - 4 * x + 1)
        (Set.Icc (1 / 4) (1 / 4 + δ)) := by fun_prop
    refine intermediate_value_Icc' (by linarith) hcont ⟨?_, ?_⟩
    · show (1 / 4 + δ) ^ (m + 2) - 4 * (1 / 4 + δ) + 1 ≤ 0
      have := hpow (m + 2) le_rfl
      rw [hδ] at this ⊢
      linarith
    · show (0 : ℝ) ≤ (1 / 4) ^ (m + 2) - 4 * (1 / 4) + 1
      have : (0 : ℝ) < (1 / 4) ^ (m + 2) := by positivity
      linarith
  have hx0 : 1 / 4 < x0 := by
    rcases eq_or_lt_of_le hx1 with h | h
    · rw [← h] at hfx
      have : (0 : ℝ) < (1 / 4) ^ (m + 2) := by positivity
      linarith
    · exact h
  refine ⟨x0, hx0, hx2, hfx, mul_pos (pow_pos (by linarith) _) (by linarith), ?_⟩
  have h1 : x0 ^ (m + 1) ≤ (1 / 4) ^ (m + 1) * 2 :=
    (pow_le_pow_left₀ (by linarith) hx2 _).trans (hpow (m + 1) (by omega))
  have h2 : 4 * x0 - 1 ≤ 4 * δ := by linarith
  calc x0 ^ (m + 1) * (4 * x0 - 1) ≤ (1 / 4) ^ (m + 1) * 2 * (4 * δ) :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
    _ = (1 / 4) ^ (2 * m + 2) := by
        rw [hδ, show 2 * m + 2 = (m + 1) + (m + 1) by ring, pow_add,
          pow_succ (1 / 4 : ℝ) (m + 1)]
        ring

/-- `x0 ∈ (1/4, 1/2]` a zero of `x^(m+2) - 4x + 1`, `q > 0`, `q (m + 2)(m + 1) ≤ 1`, `|z| ≤ 1`:
on `|z - x0| = q`, `|z^(m+2) - 4z + 1| ≥ 5q/2`. -/
theorem floorless_Q1 {m : ℕ} {x0 q : ℝ} (hx0 : 1 / 4 < x0) (hx0h : x0 ≤ 1 / 2)
    (hfx : x0 ^ (m + 2) - 4 * x0 + 1 = 0) (hq0 : 0 < q) (hqm : q * ((m + 2) * (m + 1)) ≤ 1)
    {z : ℂ} (hz : ‖z - x0‖ = q) (hzn : ‖z‖ ≤ 1) :
    5 / 2 * q ≤ ‖z ^ (m + 2) - 4 * z + 1‖ := by
  have hx0C : (x0 : ℂ) ^ (m + 2) - 4 * x0 + 1 = 0 := by exact_mod_cast hfx
  have hx0n : ‖(x0 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hD := norm_pow_sub_taylor_le hzn hx0n (m + 2)
  rw [hz, show m + 2 - 1 = m + 1 from rfl] at hD
  set D := z ^ (m + 2) - (x0 : ℂ) ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * (x0 : ℂ) ^ (m + 1) * (z - x0)
  have hD' : ‖D‖ ≤ q / 2 := by
    refine hD.trans ?_
    push_cast
    nlinarith
  set c : ℝ := (m + 2) * x0 ^ (m + 1) - 4
  have e : z ^ (m + 2) - 4 * z + 1 = D + (c : ℂ) * (z - x0) := by
    simp only [D, c]
    push_cast
    linear_combination hx0C
  have hsm : (m + 2) * x0 ^ (m + 1) ≤ 1 := by
    have h1 : x0 ^ (m + 1) ≤ (1 / 2) ^ (m + 1) := pow_le_pow_left₀ (by linarith) hx0h _
    have h3 : ((m : ℝ) + 2) ≤ 2 ^ (m + 1) := by
      have := Nat.lt_two_pow_self (n := m + 1)
      exact_mod_cast this
    have e2 : ((1 : ℝ) / 2) ^ (m + 1) * 2 ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    calc (m + 2) * x0 ^ (m + 1) ≤ 2 ^ (m + 1) * (1 / 2) ^ (m + 1) :=
          mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = 1 := by rw [mul_comm, e2]
  have hlin : 3 * q ≤ ‖(c : ℂ) * (z - x0)‖ := by
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
    have : c ≤ -3 := by simp only [c]; linarith
    rw [abs_of_neg (by linarith)]
    nlinarith
  rw [e]
  have h := norm_sub_norm_le ((c : ℂ) * (z - x0)) (-D)
  rw [norm_neg, sub_neg_eq_add, add_comm] at h
  linarith

/-- On `|z - x0| = q`, `|z|, x0 ≤ 1/2`, `m ≥ 5`: `|z^(m+1) (4z - 1)| ≤ 2q`,
`q = x0^(m+1) (4 x0 - 1)`. -/
theorem floorless_Q2 {m : ℕ} (hm : 5 ≤ m) {x0 : ℝ} (hx0 : 0 < x0) (hx0h : x0 ≤ 1 / 2) {z : ℂ}
    (hz : ‖z - x0‖ = x0 ^ (m + 1) * (4 * x0 - 1)) (hzn : ‖z‖ ≤ 1 / 2)
    (hq0 : 0 < x0 ^ (m + 1) * (4 * x0 - 1)) :
    ‖z ^ (m + 1) * (4 * z - 1)‖ ≤ 2 * (x0 ^ (m + 1) * (4 * x0 - 1)) := by
  set q := x0 ^ (m + 1) * (4 * x0 - 1) with hq
  have hx0n : ‖(x0 : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx0h
  have e : z ^ (m + 1) * (4 * z - 1) = ((q : ℝ) : ℂ) +
      (4 * (z ^ (m + 2) - (x0 : ℂ) ^ (m + 2)) - (z ^ (m + 1) - (x0 : ℂ) ^ (m + 1))) := by
    rw [hq]; push_cast; ring
  have h1 := norm_pow_sub_pow_le hzn hx0n (m + 2)
  have h2 := norm_pow_sub_pow_le hzn hx0n (m + 1)
  rw [hz, show m + 2 - 1 = m + 1 from rfl] at h1
  rw [hz, show m + 1 - 1 = m from rfl] at h2
  have hp : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have h2m : ((1 : ℝ) / 2) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  have h3m : ((3 * m + 5 : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast three_mul_add_five_le_two_pow hm
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hdiff : ‖4 * (z ^ (m + 2) - (x0 : ℂ) ^ (m + 2)) - (z ^ (m + 1) - (x0 : ℂ) ^ (m + 1))‖
      ≤ q := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    rw [hp] at h1
    have key : (4 * ((m + 2 : ℕ) : ℝ) * ((1 / 2) ^ m / 2) + (m + 1 : ℕ) * (1 / 2) ^ m) * q ≤ q := by
      have : (4 * ((m + 2 : ℕ) : ℝ) * ((1 / 2) ^ m / 2) + (m + 1 : ℕ) * (1 / 2) ^ m) =
          ((3 * m + 5 : ℕ) : ℝ) * (1 / 2) ^ m := by push_cast; ring
      rw [this]
      have : ((3 * m + 5 : ℕ) : ℝ) * (1 / 2) ^ m ≤ 1 := by
        calc ((3 * m + 5 : ℕ) : ℝ) * (1 / 2) ^ m ≤ 2 ^ m * (1 / 2) ^ m :=
              mul_le_mul_of_nonneg_right h3m hhalf.le
          _ = 1 := by rw [mul_comm, h2m]
      nlinarith
    nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  linarith

end RootCount

/-- `V = (x^(m+2) - 4x + 1)^2 + x^(2m+2) (4x - 1)^2` expanded. For `m ≥ 2` the eight exponents
are distinct, so the height is `17`; for `m ≤ 1` some of them coincide. -/
theorem floorless_expand (m : ℕ) :
    ((X ^ (m + 2) - 4 * X + 1) ^ 2 + X ^ (2 * m + 2) * (4 * X - 1) ^ 2 : ℤ[X]) =
      C 17 * X ^ (2 * m + 4) - C 8 * X ^ (2 * m + 3) + X ^ (2 * m + 2) - C 8 * X ^ (m + 3) +
        C 2 * X ^ (m + 2) + C 16 * X ^ 2 - C 8 * X + 1 := by
  simp only [map_ofNat]
  ring

/-- The floor hypothesis of `floor_root_gap` is needed (foreman's witness). For `m ≥ 6` the
polynomial `V = (x^(m+2) - 4x + 1)^2 + x^(2m+2)(4x - 1)^2`, positive on `ℝ`, of degree `2m + 4`
and height `17`, has a charged root with `1/(2 Im z) > √(17 (2m + 5)^3 / |z|^(2m+4))`: the
per-root bound of the floor class fails, so `V(x) < x^(2m+4)` somewhere on `[0, 1]`. -/
theorem floorless_root {m : ℕ} (hm : 6 ≤ m) :
    ∃ z ∈ Charge.roots (((X ^ (m + 2) - 4 * X + 1) ^ 2 + X ^ (2 * m + 2) * (4 * X - 1) ^ 2 :
      ℤ[X]).map (Int.castRingHom ℝ)),
      √(17 * (2 * m + 5) ^ 3 / ‖z‖ ^ (2 * m + 4)) < 1 / (2 * z.im) := by
  set P := (((X ^ (m + 2) - 4 * X + 1) ^ 2 + X ^ (2 * m + 2) * (4 * X - 1) ^ 2 :
    ℤ[X]).map (Int.castRingHom ℝ)) with hP
  set F := P.map (algebraMap ℝ ℂ) with hF
  have hFe : ∀ z : ℂ, F.eval z = (z ^ (m + 2) - 4 * z + 1) ^ 2 +
      (z ^ (m + 1) * (4 * z - 1)) ^ 2 := fun z => by
    simp only [hF, hP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, map_X, Polynomial.map_one, Polynomial.map_ofNat, eval_add, eval_mul,
      eval_pow, eval_sub, eval_X, eval_one, eval_ofNat]
    ring
  have hPe : ∀ x : ℝ, P.eval x = (x ^ (m + 2) - 4 * x + 1) ^ 2 +
      (x ^ (m + 1) * (4 * x - 1)) ^ 2 := fun x => by
    simp only [hP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, map_X, Polynomial.map_one, Polynomial.map_ofNat, eval_add, eval_mul,
      eval_pow, eval_sub, eval_X, eval_one, eval_ofNat]
    ring
  obtain ⟨x0, hx0, hx0h, hfx, hq0, hqle⟩ := floorless_x0 m
  set q := x0 ^ (m + 1) * (4 * x0 - 1) with hq
  have h48 : (1 / 4 : ℝ) ^ (m + 2) ≤ 1 / 4 ^ 8 := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hx0h' : x0 ≤ 1 / 4 + 1 / 4 ^ 8 / 2 := by linarith
  have hq14 : q ≤ 1 / 4 ^ 14 := by
    refine hqle.trans ?_
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hqm : q * ((m + 2) * (m + 1)) ≤ 1 := by
    have h2 : (2 : ℕ) ^ (m + 2) ≤ 4 ^ (m + 1) := by
      rw [show 4 ^ (m + 1) = 2 ^ (2 * (m + 1)) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : ((m : ℝ) + 2) ≤ 4 ^ (m + 1) := by
      have := Nat.lt_two_pow_self (n := m + 2)
      exact_mod_cast (this.le.trans h2)
    have h3 : ((m : ℝ) + 1) ≤ 4 ^ (m + 1) := by linarith
    have h4 : ((m : ℝ) + 2) * (m + 1) ≤ 4 ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by ring, pow_add]
      exact mul_le_mul h1 h3 (by positivity) (by positivity)
    have h5 : (1 / 4 : ℝ) ^ (2 * m + 2) * 4 ^ (2 * m + 2) = 1 := by
      rw [← mul_pow]; norm_num
    calc q * ((m + 2) * (m + 1)) ≤ (1 / 4) ^ (2 * m + 2) * 4 ^ (2 * m + 2) :=
          mul_le_mul hqle h4 (by positivity) (by positivity)
      _ = 1 := h5
  have hx0C : (x0 : ℂ) ^ (m + 2) - 4 * x0 + 1 = 0 := by exact_mod_cast hfx
  have hc : ‖F.eval (x0 : ℂ)‖ < 5 / 4 * q ^ 2 := by
    have e : F.eval (x0 : ℂ) = ((q ^ 2 : ℝ) : ℂ) := by
      rw [hFe, hx0C, hq]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [pow_pos hq0 2]
  have hx0n : ‖(x0 : ℂ)‖ = x0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hcirc : ∀ z : ℂ, ‖z - x0‖ = q → 5 / 4 * q ^ 2 ≤ ‖F.eval z‖ := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 / 2 := by
      calc ‖z‖ = ‖(z - x0) + x0‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x0‖ + ‖(x0 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 2 := by rw [hz, hx0n]; linarith
    have hQ1 := floorless_Q1 hx0 (by linarith) hfx hq0 hqm hz (hzn.trans (by norm_num))
    have hQ2 := floorless_Q2 (by omega) (by linarith) (by linarith) hz hzn hq0
    rw [hFe]
    have h := norm_sub_norm_le ((z ^ (m + 2) - 4 * z + 1) ^ 2)
      (-((z ^ (m + 1) * (4 * z - 1)) ^ 2))
    rw [norm_neg, sub_neg_eq_add, norm_pow, norm_pow] at h
    have h1 : (5 / 2 * q) ^ 2 ≤ ‖z ^ (m + 2) - 4 * z + 1‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQ1 2
    have h2 : ‖z ^ (m + 1) * (4 * z - 1)‖ ^ 2 ≤ (2 * q) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hQ2 2
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    linarith
  obtain ⟨a, ha, had⟩ := exists_root_of_le_norm hq0 hc hcirc
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, roots_zero] at ha
    exact Multiset.notMem_zero _ ha
  have haroot : F.IsRoot a := (mem_roots hF0).mp ha
  have him : a.im ≠ 0 := by
    intro h0
    have h := Charge.eval_of_isRoot_real haroot h0
    rw [hPe] at h
    have hA := sq_nonneg (a.re ^ (m + 2) - 4 * a.re + 1)
    have hB := sq_nonneg (a.re ^ (m + 1) * (4 * a.re - 1))
    have h1 : (a.re ^ (m + 2) - 4 * a.re + 1) ^ 2 = 0 := by linarith
    have h2 : (a.re ^ (m + 1) * (4 * a.re - 1)) ^ 2 = 0 := by linarith
    have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    rcases mul_eq_zero.mp h2' with h3 | h3
    · have : a.re = 0 := pow_eq_zero_iff (by omega) |>.mp h3
      rw [this] at h1'
      norm_num at h1'
    · have : a.re = 1 / 4 := by linarith
      rw [this] at h1'
      have : (0 : ℝ) < (1 / 4) ^ (m + 2) := by positivity
      linarith
  obtain ⟨z, hzroot, hzim, hzd⟩ : ∃ z : ℂ, F.IsRoot z ∧ 0 < z.im ∧ ‖z - x0‖ < q := by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · refine ⟨conj a, Charge.isRoot_conj haroot, by rw [Complex.conj_im]; linarith, ?_⟩
      rw [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]
      exact had
    · exact ⟨a, haroot, hpos, had⟩
  have hT : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 := by
    calc ‖z - (1 / 2 : ℂ)‖ = ‖(z - x0) + ((x0 - 1 / 2 : ℝ) : ℂ)‖ := by push_cast; ring_nf
      _ ≤ ‖z - x0‖ + ‖((x0 - 1 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < 1 / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          linarith
  have hmem : z ∈ Charge.roots P :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hF0).mpr hzroot), hzim, hT⟩
  refine ⟨z, hmem, ?_⟩
  -- the violation
  have himq : z.im < q := by
    have h := Complex.abs_im_le_norm (z - x0)
    have e : (z - x0).im = z.im := by simp
    rw [e] at h
    linarith [le_abs_self z.im]
  have hzlow : 6 / 25 ≤ ‖z‖ := by
    have := norm_sub_norm_le (x0 : ℂ) (x0 - z)
    rw [sub_sub_cancel, hx0n, norm_sub_rev] at this
    linarith
  have hy0 : 0 < 1 / (2 * z.im) := by positivity
  rw [Real.sqrt_lt' hy0]
  set k := 2 * m + 4 with hk
  have hnum : (17408 : ℝ) * (2 * m + 5) ^ 3 * 25 ^ k < 96 ^ k := by
    have h' := floorless_numeric (N := m + 2) (by omega)
    rw [show 2 * (m + 2) = k by omega] at h'
    have : ((17408 * (2 * (m + 2) + 1) ^ 3 * 25 ^ k : ℕ) : ℝ) < ((96 ^ k : ℕ) : ℝ) := by
      exact_mod_cast h'
    push_cast at this
    linarith [show (2 * ((m : ℝ) + 2) + 1) = 2 * m + 5 by ring]
  have e96 : (96 : ℝ) ^ k = 6 ^ k * 16 ^ (2 * m + 2) * 256 := by
    rw [hk, show (96 : ℝ) = 6 * 16 by norm_num, mul_pow, show 2 * m + 4 = (2 * m + 2) + 2 by ring,
      pow_add (16 : ℝ)]
    norm_num
    ring
  have h6 : (0 : ℝ) < 6 ^ k := by positivity
  have hmid : 17 * (2 * (m : ℝ) + 5) ^ 3 / (6 / 25) ^ k < 16 ^ (2 * m + 2) / 4 := by
    rw [div_pow, div_div_eq_mul_div, div_lt_div_iff₀ h6 (by norm_num)]
    rw [e96] at hnum
    linarith
  have hzk : (6 / 25 : ℝ) ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ (by norm_num) hzlow k
  have hleft : 17 * (2 * (m : ℝ) + 5) ^ 3 / ‖z‖ ^ k ≤ 17 * (2 * (m : ℝ) + 5) ^ 3 / (6 / 25) ^ k :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hzk
  have hright : 16 ^ (2 * m + 2) / 4 ≤ (1 / (2 * q)) ^ 2 := by
    have hq2 : q ^ 2 ≤ (1 / 4) ^ (4 * m + 4) := by
      calc q ^ 2 ≤ ((1 / 4) ^ (2 * m + 2)) ^ 2 := pow_le_pow_left₀ hq0.le hqle 2
        _ = (1 / 4) ^ (4 * m + 4) := by rw [← pow_mul]; ring_nf
    rw [div_pow, one_pow, mul_pow, le_div_iff₀ (by positivity)]
    have e : (16 : ℝ) ^ (2 * m + 2) * (1 / 4) ^ (4 * m + 4) = 1 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul,
        show 2 * (2 * m + 2) = 4 * m + 4 by ring, ← mul_pow]
      norm_num
    calc 16 ^ (2 * m + 2) / 4 * (2 ^ 2 * q ^ 2) = 16 ^ (2 * m + 2) * q ^ 2 := by ring
      _ ≤ 16 ^ (2 * m + 2) * (1 / 4) ^ (4 * m + 4) := by gcongr
      _ = 1 := e
  have hlast : (1 / (2 * q)) ^ 2 < (1 / (2 * z.im)) ^ 2 := by
    have : 1 / (2 * q) < 1 / (2 * z.im) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact pow_lt_pow_left₀ this (by positivity) two_ne_zero
  linarith

/-- The floor class excludes `V`: `V(x) < x^(2m+4)` somewhere on `[0, 1]`, for `m ≥ 6`. -/
theorem floorless_not_floor {m : ℕ} (hm : 6 ≤ m) :
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x ^ (((X ^ (m + 2) - 4 * X + 1) ^ 2 + X ^ (2 * m + 2) * (4 * X - 1) ^ 2 :
        ℤ[X]).map (Int.castRingHom ℝ)).natDegree ≤
      (((X ^ (m + 2) - 4 * X + 1) ^ 2 + X ^ (2 * m + 2) * (4 * X - 1) ^ 2 :
        ℤ[X]).map (Int.castRingHom ℝ)).eval x := by
  intro hfloor
  set V : ℤ[X] := (X ^ (m + 2) - 4 * X + 1) ^ 2 + X ^ (2 * m + 2) * (4 * X - 1) ^ 2 with hV
  have hcoeff : ∀ i, |V.coeff i| ≤ 17 := fun i => by
    rw [hV, floorless_expand]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have htop : V.coeff (2 * m + 4) = 17 := by
    rw [hV, floorless_expand]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have hdeg : V.natDegree = 2 * m + 4 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [htop]; norm_num))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hi' : 2 * m + 4 < i := by exact_mod_cast hi
    rw [hV, floorless_expand]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have hdegR : (V.map (Int.castRingHom ℝ)).natDegree = 2 * m + 4 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
  have hHR : ∀ i, |(V.map (Int.castRingHom ℝ)).coeff i| ≤ 17 := fun i => by
    rw [coeff_map, eq_intCast, ← Int.cast_abs]
    exact_mod_cast hcoeff i
  obtain ⟨z, hz, hlt⟩ := floorless_root hm
  have hgap := floor_root_gap (V.map (Int.castRingHom ℝ)) (by norm_num) hHR hfloor hz
  rw [hdegR] at hgap
  push_cast at hgap
  have e : (2 * (m : ℝ) + 4 + 1) = 2 * m + 5 := by ring
  rw [e] at hgap
  linarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.RootCount.norm_pow_sub_taylor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.norm_pow_sub_taylor_le

/-- info: 'Navier.Semantics.UnitSign.RootCount.eval_re_le_of_isRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.eval_re_le_of_isRoot

/-- info: 'Navier.Semantics.UnitSign.floor_root_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.floor_root_gap

/-- info: 'Navier.Semantics.UnitSign.floor_gap_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.floor_gap_log

/-- info: 'Navier.Semantics.UnitSign.certificate_floor_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_floor_param

/-- info: 'Navier.Semantics.UnitSign.certificate_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_floor

/-- info: 'Navier.Semantics.UnitSign.certificate_floor_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_floor_linear

/-- info: 'Navier.Semantics.UnitSign.floorless_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.floorless_root

/-- info: 'Navier.Semantics.UnitSign.floorless_not_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.floorless_not_floor
