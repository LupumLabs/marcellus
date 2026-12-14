import Navier.Semantics.UnitSign.RootCount.Jensen
import Navier.Semantics.UnitSign.Charge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Jensen on discs tangent to the unit circle at `1` (report 4.1, 9.1).

`p : ℂ[X]`, every coefficient of modulus `≤ H`, `p(0) ≠ 0`, `0 < c < 1/2`. On the circle
`|z - c| = 1 - c` one has `c |1 - z|^2 = (1 - c)(1 - |z|^2)` and `|z| ≤ 1`, so the geometric
series gives `|(z - 1)^2 p(z)| ≤ 2 H (1 - c) / c` (`tangent_circle_bound`). Jensen through
`w = (1 - c) z / (1 - 2 c + c z)` (`jensen_tangent`):
`∏_a max(1, |1 - 2c + c a| / ((1 - c) |a|)) ≤ 2 H (1 - c) / (c |p(0)|)` over the roots of `p`
with multiplicity; the double root `1` of the factor `(z - 1)^2` contributes `1`.

Per root in the closed disc `|a|^2 ≤ Re a` on `[0, 1]`:
* `c = 1/4` (disc of center `1/4`, radius `3/4`, `w = 3z / (2 + z)`): the factor is
  `|2 + a| / (3 |a|) ≥ exp((2/9)(1 - Re a))`, from `|2 + a|^2 - 9|a|^2 ≥ 4(1 - Re a)`,
  `|2 + a|^2 ≤ 9` and `log u ≥ 1 - 1/u` (`exp_le_tangent_factor`). Summed:
  `∑ (1 - Re a) ≤ (9/2) log(6H / |p(0)|)` (`tangent_weighted_count`, J1). Every constant of the
  report checks: center, radius, boundary identity `3(1 - |z|^2) = |1 - z|^2`, bound `6H`, map,
  factor `2/9`.
* general `c`, `λ = ((1 - 2c)/(1 - c))^2`: `|a0 + c a|^2 ≥ (1 - c)^2 (λ + (1 - λ)|a|^2)` with
  `a0 = 1 - 2c`, and concavity of `log` gives the factor `≥ |a|^(-λ)`
  (`radial_le_log_tangent_factor`); summed, `λ ∑ log(1/|a|) ≤ log(2H(1 - c)/(c |p(0)|))`
  (`tangent_radial_sum`). For real `p` the charged roots and their conjugates halve it
  (`charge_radial_sum`, J5).

What J1 and J5 exclude: for `δ > 0`, at most `(9/2) log(6H/|p(0)|) / δ` roots of `T` with
`1 - Re a ≥ δ`; for `0 < r < 1`, at most `log(2H(1-c)/(c|p(0)|)) / (λ log(1/r))` roots of `T`
of modulus `≤ r`; uniformly in the degree. What they do not: neither bounds `Im a` from below;
a root may sit exponentially close to the axis with `1 - Re a` bounded below
(`RootCount.Families`). -/

namespace Navier.Semantics.UnitSign

open Polynomial ComplexConjugate
open RootCount

set_option autoImplicit false

noncomputable section

namespace RootCount

/-- The open disc on `[0, 1]`: `|z - 1/2| < 1/2 ↔ |z|^2 < Re z`. -/
theorem norm_sub_half_lt_iff (z : ℂ) : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ↔ ‖z‖ ^ 2 < z.re := by
  have e : ‖z - (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - z.re + 1 / 4 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    ring
  constructor
  · intro h
    have h2 : ‖z - (1 / 2 : ℂ)‖ ^ 2 < (1 / 2) ^ 2 := by
      gcongr
    linarith
  · intro h
    have h2 : ‖z - (1 / 2 : ℂ)‖ ^ 2 < (1 / 2) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2

/-- The coefficient bound: `|p(z)| ≤ H ∑_{i ≤ deg p} |z|^i`. -/
theorem norm_eval_le_geom (p : ℂ[X]) {H : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (z : ℂ) :
    ‖p.eval z‖ ≤ H * ∑ i ∈ Finset.range (p.natDegree + 1), ‖z‖ ^ i := by
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hH i) (by positivity)

/-- On the circle `|z - c| = 1 - c`, `0 < c < 1`: `|(z - 1)^2 p(z)| ≤ 2 H (1 - c) / c`. -/
theorem tangent_circle_bound (p : ℂ[X]) {H c : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hc0 : 0 < c)
    (hc1 : c < 1) {z : ℂ} (hz : ‖z - c‖ = 1 - c) :
    ‖((X - C 1) ^ 2 * p).eval z‖ ≤ 2 * H * (1 - c) / c := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  set r := ‖z‖ with hr
  have hr1 : r ≤ 1 := by
    calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - c‖ + ‖(c : ℂ)‖ := norm_add_le _ _
      _ = 1 := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]; ring
  have hid : c * ‖z - 1‖ ^ 2 = (1 - c) * (1 - r ^ 2) := by
    have h1 : ‖z - c‖ ^ 2 = (1 - c) ^ 2 := by rw [hz]
    rw [hr]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im] at h1 ⊢
    linear_combination h1
  set S := ∑ i ∈ Finset.range (p.natDegree + 1), r ^ i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hgeom : (1 - r) * S = 1 - r ^ (p.natDegree + 1) := by
    have := geom_sum_mul r (p.natDegree + 1)
    rw [hS]
    linarith
  have hpz := norm_eval_le_geom p hH z
  have heval : ‖((X - C 1) ^ 2 * p).eval z‖ = ‖z - 1‖ ^ 2 * ‖p.eval z‖ := by
    simp [norm_pow]
  rw [heval, le_div_iff₀ hc0]
  have hrp : 0 ≤ r ^ (p.natDegree + 1) := by positivity
  have hr0 : 0 ≤ r := norm_nonneg z
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  calc ‖z - 1‖ ^ 2 * ‖p.eval z‖ * c = (1 - c) * (1 - r ^ 2) * ‖p.eval z‖ := by
        rw [← hid]; ring
    _ ≤ (1 - c) * (1 - r ^ 2) * (H * S) :=
        mul_le_mul_of_nonneg_left hpz (mul_nonneg (by linarith) h1r)
    _ = (1 - c) * H * ((1 + r) * ((1 - r) * S)) := by ring
    _ = (1 - c) * H * ((1 + r) * (1 - r ^ (p.natDegree + 1))) := by rw [hgeom]
    _ ≤ (1 - c) * H * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hH0)
        calc (1 + r) * (1 - r ^ (p.natDegree + 1)) ≤ (1 + r) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ 2 := by linarith
    _ = 2 * H * (1 - c) := by ring

/-- Tangent-disc Jensen, `0 < c < 1/2`, `p(0) ≠ 0`, coefficients of modulus `≤ H`:
`∏_a max |1 - 2c + c a| ((1 - c)|a|) / ((1 - c)|a|) ≤ 2 H (1 - c) / (c |p(0)|)` over the roots
of `p` with multiplicity. -/
theorem jensen_tangent (p : ℂ[X]) {H c : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hc0 : 0 < c)
    (hc : c < 1 / 2) (h0 : p.eval 0 ≠ 0) :
    (p.roots.map fun a => max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) /
      ((1 - c) * ‖a‖)).prod ≤ 2 * H * (1 - c) / (c * ‖p.eval 0‖) := by
  have hp : p ≠ 0 := fun h => h0 (by simp [h])
  have hpos0 : 0 < ‖p.eval 0‖ := norm_pos_iff.mpr h0
  have hH0 : 0 < H := lt_of_lt_of_le hpos0 (by
    rw [← coeff_zero_eq_eval_zero]; exact hH 0)
  have hc1 : 0 < 1 - c := by linarith
  set K := 2 * H * (1 - c) / c with hK
  have hK0 : 0 < K := by positivity
  set F : ℂ[X] := (X - C 1) ^ 2 * p with hF
  have hX : (X - C (1 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero 1)
  have hF0 : F ≠ 0 := mul_ne_zero hX hp
  have hn1c : ‖(1 - c : ℂ)‖ = 1 - c := by
    rw [show (1 - c : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc1]
  have hnc : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  set D : ℂ[X] := C (-(c : ℂ)) * X + C (1 - c : ℂ) with hD
  have hDm : D.mahlerMeasure = 1 - c := by
    rw [hD, mahlerMeasure_linear, norm_neg, hnc, hn1c]
    exact max_eq_right (by linarith)
  have hD0 : D ≠ 0 := by
    intro h
    have := hDm
    rw [h, mahlerMeasure_zero] at this
    linarith
  -- the denominator of the substitution does not vanish on the unit circle
  have hden : ∀ w : ℂ, ‖w‖ = 1 → (1 - c : ℂ) - c * w ≠ 0 := by
    intro w hw h
    have h1 : (1 - c : ℂ) = c * w := sub_eq_zero.mp h
    have h2 := congrArg (‖·‖) h1
    simp only [hn1c, norm_mul, hw, mul_one, hnc] at h2
    linarith
  set μ : ℂ → ℂ := fun w => (1 - 2 * c : ℂ) * w / ((1 - c : ℂ) - c * w) with hμ
  have hcirc : ∀ w : ℂ, ‖w‖ = 1 → ‖μ w - c‖ = 1 - c := by
    intro w hw
    have hd := hden w hw
    have e : μ w - c = (1 - c : ℂ) * ((1 - c : ℂ) * w - c) /
        ((1 - c : ℂ) - c * w) := by
      simp only [hμ]
      field_simp
      ring
    have hn : ‖(1 - c : ℂ) * w - c‖ = ‖(1 - c : ℂ) - c * w‖ := by
      have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hw
        simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
        linarith
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      linear_combination ((1 - c) ^ 2 - c ^ 2) * hw2
    rw [e, norm_div, norm_mul, hn, hn1c, mul_div_assoc, div_self (norm_ne_zero_iff.mpr hd),
      mul_one]
  have hJ := jensen_linear F (fun a => (1 - 2 * c : ℂ) + c * a)
    (fun a => -((1 - c : ℂ) * a)) D μ hK0 hD0
    (fun w hw a _ => by
      have hd := hden w hw
      simp only [hD, hμ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring)
    (fun w hw => tangent_circle_bound p hH hc0 (by linarith) (hcirc w hw))
  -- read off the roots, degree and leading coefficient of `F`
  have hroots : F.roots = Multiset.replicate 2 1 + p.roots := by
    rw [hF, roots_mul hF0, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]
  have hdeg : F.natDegree = p.natDegree + 2 := by
    rw [hF, natDegree_mul hX hp, natDegree_pow, natDegree_X_sub_C]
    ring
  have hlead : F.leadingCoeff = p.leadingCoeff := by
    rw [hF, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X_sub_C, one_pow, one_mul]
  have h1 : max ‖(1 - 2 * c : ℂ) + c * 1‖ ‖-((1 - c : ℂ) * 1)‖ = 1 - c := by
    have e : (1 - 2 * c : ℂ) + c * 1 = (1 - c : ℂ) := by ring
    rw [e, mul_one, norm_neg, hn1c, max_self]
  rw [hroots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    h1, hdeg, hlead, hDm] at hJ
  -- the per-root maxima of `jensen_linear` are those of the statement
  have hmax : (p.roots.map fun a => max ‖(1 - 2 * c : ℂ) + c * a‖
      ‖-((1 - c : ℂ) * a)‖) =
      p.roots.map fun a => max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) := by
    refine Multiset.map_congr rfl fun a _ => ?_
    rw [norm_neg, norm_mul, hn1c]
  rw [hmax] at hJ
  -- `|p(0)| = |lead p| ∏ |a|`
  have hev : ‖p.eval 0‖ = ‖p.leadingCoeff‖ * (p.roots.map fun a => ‖a‖).prod := by
    rw [eval_eq_prod_roots, norm_mul, norm_prod_multiset, Multiset.map_map]
    congr 2
    ext a
    simp
  have hlead0 : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hprod0 : 0 < (p.roots.map fun a => ‖a‖).prod := by
    have := hpos0
    rw [hev] at this
    exact pos_of_mul_pos_right this hlead0.le
  have hden' : (p.roots.map fun a => (1 - c) * ‖a‖).prod =
      (1 - c) ^ p.natDegree * (p.roots.map fun a => ‖a‖).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_roots_eq]
  rw [Multiset.prod_map_div, hden', div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : 0 < (1 - c) ^ p.natDegree := by positivity
  have key : ‖p.leadingCoeff‖ * (p.roots.map fun a =>
      max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖)).prod ≤ K * (1 - c) ^ p.natDegree := by
    have hc2 : 0 < (1 - c) ^ 2 := by positivity
    rw [pow_add] at hJ
    nlinarith
  rw [hev]
  calc (p.roots.map fun a => max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖)).prod *
        (c * (‖p.leadingCoeff‖ * (p.roots.map fun a => ‖a‖).prod))
      = c * (p.roots.map fun a => ‖a‖).prod * (‖p.leadingCoeff‖ * (p.roots.map fun a =>
          max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖)).prod) := by ring
    _ ≤ c * (p.roots.map fun a => ‖a‖).prod * (K * (1 - c) ^ p.natDegree) := by gcongr
    _ = 2 * H * (1 - c) * ((1 - c) ^ p.natDegree * (p.roots.map fun a => ‖a‖).prod) := by
        rw [hK]; field_simp

/-- The Jensen factor is at least `1`. -/
theorem one_le_tangent_factor {a : ℂ} {c : ℝ} (hc1 : c < 1) (ha0 : a ≠ 0) :
    1 ≤ max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) / ((1 - c) * ‖a‖) := by
  have hpos : 0 < (1 - c) * ‖a‖ := mul_pos (by linarith) (norm_pos_iff.mpr ha0)
  rw [le_div_iff₀ hpos, one_mul]
  exact le_max_right _ _

/-- Per root, `c = 1/4`: for `|a|^2 ≤ Re a`, `a ≠ 0`, the factor `|2 + a| / (3|a|)` is at least
`exp((2/9)(1 - Re a))`. -/
theorem exp_le_tangent_factor {a : ℂ} {c : ℝ} (hc : c = 1 / 4) (ha : ‖a‖ ^ 2 ≤ a.re)
    (ha0 : a ≠ 0) :
    Real.exp (2 / 9 * (1 - a.re)) ≤
      max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) / ((1 - c) * ‖a‖) := by
  subst hc
  set x := a.re
  set y := a.im
  have hr2 : ‖a‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hr0 : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set q : ℂ := (1 - 2 * ((1 / 4 : ℝ) : ℂ)) + ((1 / 4 : ℝ) : ℂ) * a
  have hq2 : ‖q‖ ^ 2 = ((2 + x) ^ 2 + y ^ 2) / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [q, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    norm_num
    ring
  set N := (2 + x) ^ 2 + y ^ 2 with hN
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hx0 : 0 ≤ x := by nlinarith [sq_nonneg y]
  have hN9 : N ≤ 9 := by nlinarith
  have hNr : 4 * (1 - x) ≤ N - 9 * ‖a‖ ^ 2 := by nlinarith
  have hN0 : 0 < N := by nlinarith
  set ρ := ‖q‖ / ((1 - 1 / 4) * ‖a‖)
  have hρ0 : 0 < ρ := div_pos (by
    have : 0 < ‖q‖ ^ 2 := by rw [hq2]; positivity
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using this)) (by positivity)
  have hρ2 : ρ ^ 2 = N / (9 * ‖a‖ ^ 2) := by
    simp only [ρ]
    rw [div_pow, hq2, mul_pow]
    field_simp
    ring
  have hlog : 4 / 9 * (1 - x) ≤ Real.log (ρ ^ 2) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (pow_pos hρ0 2)
    rw [hρ2, inv_div] at h1
    rw [hρ2]
    refine le_trans ?_ h1
    have : 9 * ‖a‖ ^ 2 / N ≤ 1 - 4 / 9 * (1 - x) := by
      rw [div_le_iff₀ hN0]
      nlinarith [mul_le_mul_of_nonneg_left hN9 (by linarith : (0 : ℝ) ≤ 1 - x)]
    linarith
  have hexp : Real.exp (2 / 9 * (1 - x)) ^ 2 ≤ ρ ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos hρ0 2)]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have h1 : Real.exp (2 / 9 * (1 - x)) ≤ ρ :=
    (pow_le_pow_iff_left₀ (Real.exp_pos _).le hρ0.le two_ne_zero).mp hexp
  exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end RootCount

/-- J1, the weighted count. `p : ℂ[X]` with coefficients of modulus `≤ H` and `p(0) ≠ 0`:
`∑ (1 - Re z) ≤ (9/2) log(6H / |p(0)|)` over the roots in the open disc on `[0, 1]`, with
multiplicity. -/
theorem tangent_weighted_count (p : ℂ[X]) {H : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H)
    (h0 : p.eval 0 ≠ 0) :
    ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2).map fun z => 1 - z.re).sum ≤
      9 / 2 * Real.log (6 * H / ‖p.eval 0‖) := by
  set c : ℝ := 1 / 4 with hc
  have hJ := jensen_tangent p hH (c := c) (by norm_num [hc]) (by norm_num [hc]) h0
  have hne : ∀ a ∈ p.roots, a ≠ 0 := fun a ha h => by
    have hp : p ≠ 0 := fun h' => h0 (by simp [h'])
    have := (mem_roots hp).mp ha
    rw [h] at this
    exact h0 this
  have hG := exp_sum_filter_le_prod p.roots (fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2)
    (fun z => 2 / 9 * (1 - z.re))
    (fun a => max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) / ((1 - c) * ‖a‖))
    (fun a ha => one_le_tangent_factor (by norm_num [hc]) (hne a ha))
    (fun a ha hT => exp_le_tangent_factor hc ((norm_sub_half_lt_iff a).mp hT).le (hne a ha))
  have hK : 2 * H * (1 - c) / (c * ‖p.eval 0‖) = 6 * H / ‖p.eval 0‖ := by
    rw [hc]
    field_simp
    ring
  rw [hK] at hJ
  have hpos : 0 < 6 * H / ‖p.eval 0‖ := lt_of_lt_of_le (Real.exp_pos _) (hG.trans hJ)
  have h := Real.log_le_log (Real.exp_pos _) (hG.trans hJ)
  rw [Real.log_exp, Multiset.sum_map_mul_left] at h
  linarith

namespace RootCount

/-- Per root, general `c`: for `|a|^2 ≤ Re a`, `a ≠ 0`, `λ log(1/|a|)` is at most the log of
the Jensen factor, `λ = ((1 - 2c)/(1 - c))^2`. -/
theorem radial_le_log_tangent_factor {a : ℂ} {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / 2)
    (ha : ‖a‖ ^ 2 ≤ a.re) (ha0 : a ≠ 0) :
    ((1 - 2 * c) / (1 - c)) ^ 2 * Real.log (1 / ‖a‖) ≤
      Real.log (max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) / ((1 - c) * ‖a‖)) := by
  set x := a.re
  set y := a.im
  set r := ‖a‖
  have hr0 : 0 < r := norm_pos_iff.mpr ha0
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    simp only [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hc1 : 0 < 1 - c := by linarith
  set a0 := 1 - 2 * c
  have ha0' : 0 < a0 := by simp only [a0]; linarith
  set lam := (a0 / (1 - c)) ^ 2
  have hlam0 : 0 ≤ lam := sq_nonneg _
  have hlam1 : lam ≤ 1 := by
    simp only [lam]
    rw [div_pow, div_le_one (by positivity)]
    nlinarith
  set q : ℂ := (1 - 2 * c : ℂ) + c * a
  have hq2 : ‖q‖ ^ 2 = (a0 + c * x) ^ 2 + c ^ 2 * y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [q, a0, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    norm_num
    ring
  -- `|q|^2 ≥ (1 - c)^2 (λ + (1 - λ) r^2)`
  have hlow : (1 - c) ^ 2 * (lam * 1 + (1 - lam) * r ^ 2) ≤ ‖q‖ ^ 2 := by
    have e : (1 - c) ^ 2 * (lam * 1 + (1 - lam) * r ^ 2) =
        a0 ^ 2 + (2 * a0 * c + c ^ 2) * r ^ 2 := by
      simp only [lam, a0]
      field_simp
      ring
    rw [e, hq2]
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * a0 * c)]
  -- concavity of `log`
  have hconc : lam * Real.log 1 + (1 - lam) * Real.log (r ^ 2) ≤
      Real.log (lam * 1 + (1 - lam) * r ^ 2) := by
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos)
      (Set.mem_Ioi.mpr (pow_pos hr0 2)) hlam0 (by linarith : 0 ≤ 1 - lam) (by ring)
    simpa [smul_eq_mul] using this
  have hmid : 0 < lam * 1 + (1 - lam) * r ^ 2 := by
    rcases eq_or_lt_of_le hlam1 with h | h
    · rw [h]; norm_num
    · have : 0 < (1 - lam) * r ^ 2 := mul_pos (by linarith) (pow_pos hr0 2)
      linarith
  have hq0 : 0 < ‖q‖ := by
    have : 0 < ‖q‖ ^ 2 := lt_of_lt_of_le (by positivity) hlow
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using this)
  have hlogq : 2 * Real.log (1 - c) + (1 - lam) * (2 * Real.log r) ≤ 2 * Real.log ‖q‖ := by
    have h1 := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (by positivity) hmid.ne', Real.log_pow, Real.log_pow] at h1
    rw [Real.log_one, mul_zero, zero_add, Real.log_pow] at hconc
    push_cast at h1 hconc
    linarith
  have hfac : Real.log (‖q‖ / ((1 - c) * r)) = Real.log ‖q‖ - Real.log (1 - c) - Real.log r := by
    rw [Real.log_div hq0.ne' (by positivity), Real.log_mul hc1.ne' hr0.ne']
    ring
  have hinv : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  calc lam * Real.log (1 / r) = -lam * Real.log r := by rw [hinv]; ring
    _ ≤ Real.log (‖q‖ / ((1 - c) * r)) := by rw [hfac]; nlinarith
    _ ≤ _ := Real.log_le_log (div_pos hq0 (by positivity))
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

/-- J5 over `ℂ`: `λ ∑ log(1/|a|) ≤ log(2H(1 - c)/(c |p(0)|))` over the roots in the open disc on
`[0, 1]`, with multiplicity, `λ = ((1 - 2c)/(1 - c))^2`, `0 < c < 1/2`. -/
theorem tangent_radial_sum (p : ℂ[X]) {H c : ℝ} (hH : ∀ i, ‖p.coeff i‖ ≤ H) (hc0 : 0 < c)
    (hc : c < 1 / 2) (h0 : p.eval 0 ≠ 0) :
    ((1 - 2 * c) / (1 - c)) ^ 2 *
        ((p.roots.filter fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2).map fun z =>
          Real.log (1 / ‖z‖)).sum ≤
      Real.log (2 * H * (1 - c) / (c * ‖p.eval 0‖)) := by
  have hJ := jensen_tangent p hH hc0 hc h0
  have hne : ∀ a ∈ p.roots, a ≠ 0 := fun a ha h => by
    have hp : p ≠ 0 := fun h' => h0 (by simp [h'])
    have := (mem_roots hp).mp ha
    rw [h] at this
    exact h0 this
  have hG := exp_sum_filter_le_prod p.roots (fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2)
    (fun z => ((1 - 2 * c) / (1 - c)) ^ 2 * Real.log (1 / ‖z‖))
    (fun a => max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) / ((1 - c) * ‖a‖))
    (fun a ha => one_le_tangent_factor (by linarith) (hne a ha))
    (fun a ha hT => by
      have h1 := one_le_tangent_factor (c := c) (by linarith) (hne a ha)
      rw [← Real.exp_log (by linarith : 0 < max ‖(1 - 2 * c : ℂ) + c * a‖ ((1 - c) * ‖a‖) /
        ((1 - c) * ‖a‖))]
      exact Real.exp_le_exp.mpr (radial_le_log_tangent_factor hc0 hc
        ((norm_sub_half_lt_iff a).mp hT).le (hne a ha)))
  have h := Real.log_le_log (Real.exp_pos _) (hG.trans hJ)
  rwa [Real.log_exp, Multiset.sum_map_mul_left] at h

/-- Charged roots and their conjugates, summed against a conjugation-invariant `f ≥ 0`, are at
most the sum over the roots in `P` with multiplicity. -/
theorem two_mul_sum_charge_le (p : ℝ[X]) (P : ℂ → Prop) [DecidablePred P] (f : ℂ → ℝ)
    (hP : ∀ z ∈ Charge.roots p, P z ∧ P (conj z)) (hf : ∀ z, f (conj z) = f z)
    (hf0 : ∀ a ∈ (p.map (algebraMap ℝ ℂ)).roots, P a → 0 ≤ f a) :
    2 * ∑ z ∈ Charge.roots p, f z ≤ (((p.map (algebraMap ℝ ℂ)).roots.filter P).map f).sum := by
  classical
  set S := Charge.roots p
  set pC := p.map (algebraMap ℝ ℂ)
  have hmem : ∀ z ∈ S, z ∈ pC.roots ∧ 0 < z.im := fun z hz => by
    obtain ⟨hr, him, -⟩ := Finset.mem_filter.mp hz
    exact ⟨Multiset.mem_toFinset.mp hr, him⟩
  have hpC : ∀ z ∈ S, pC ≠ 0 := fun z hz h => by
    have := (hmem z hz).1
    rw [h, roots_zero] at this
    exact Multiset.notMem_zero _ this
  have hdisj : Disjoint S (S.image conj) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz'
    have h1 := (hmem _ hz).2
    have h2 := (hmem w hw).2
    rw [Complex.conj_im] at h1
    linarith
  have hsum : ∑ z ∈ S ∪ S.image conj, f z = 2 * ∑ z ∈ S, f z := by
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h => (RingHom.injective (starRingEnd ℂ)) h)]
    simp only [hf]
    ring
  rw [← hsum]
  refine sum_finset_le_sum_filter _ P _ f (fun a ha => ?_) hf0
  rcases Finset.mem_union.mp ha with ha | ha
  · exact ⟨(hmem a ha).1, (hP a ha).1⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨?_, (hP w hw).2⟩
    have hroot := (mem_roots (hpC w hw)).mp (hmem w hw).1
    exact (mem_roots (hpC w hw)).mpr (Charge.isRoot_conj hroot)

/-- The open disc on `[0, 1]` is conjugation invariant. -/
theorem norm_conj_sub_half (z : ℂ) : ‖conj z - (1 / 2 : ℂ)‖ = ‖z - (1 / 2 : ℂ)‖ := by
  have h : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [← Complex.norm_conj (z - 1 / 2), map_sub, h]

end RootCount

/-- J5. `p : ℝ[X]` with coefficients of absolute value `≤ H`, `p(0) ≠ 0`, `0 < c < 1/2`: over the
charged roots (distinct, `Im z > 0`, open disc on `[0, 1]`),
`∑ log(1/|z|) ≤ (1/(2λ)) log(2H(1 - c)/(c |p(0)|))`, `λ = ((1 - 2c)/(1 - c))^2`. -/
theorem charge_radial_sum (p : ℝ[X]) {H c : ℝ} (hH : ∀ i, |p.coeff i| ≤ H) (hc0 : 0 < c)
    (hc : c < 1 / 2) (h0 : p.eval 0 ≠ 0) :
    ∑ z ∈ Charge.roots p, Real.log (1 / ‖z‖) ≤
      1 / (2 * ((1 - 2 * c) / (1 - c)) ^ 2) * Real.log (2 * H * (1 - c) / (c * |p.eval 0|)) := by
  set pC := p.map (algebraMap ℝ ℂ)
  have hHC : ∀ i, ‖pC.coeff i‖ ≤ H := fun i => by
    simp only [pC, coeff_map, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
    exact hH i
  have h0C : pC.eval 0 = ((p.eval 0 : ℝ) : ℂ) := by
    rw [eval_map, eval₂_at_zero, ← coeff_zero_eq_eval_zero]
    rfl
  have h0C' : pC.eval 0 ≠ 0 := by rw [h0C]; exact_mod_cast h0
  have hR := tangent_radial_sum pC hHC hc0 hc h0C'
  rw [h0C, Complex.norm_real, Real.norm_eq_abs] at hR
  have h2 := two_mul_sum_charge_le p (fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2)
    (fun z => Real.log (1 / ‖z‖))
    (fun z hz => by
      obtain ⟨-, -, hT⟩ := Finset.mem_filter.mp hz
      exact ⟨hT, by rw [norm_conj_sub_half]; exact hT⟩)
    (fun z => by rw [Complex.norm_conj])
    (fun a _ hT => by
      have h1 := (norm_sub_half_lt_iff a).mp hT
      have hre : a.re ≤ ‖a‖ := Complex.re_le_norm a
      have ha1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a]
      rcases eq_or_lt_of_le (norm_nonneg a) with h | h
      · rw [← h]; simp
      · exact Real.log_nonneg (by rw [le_div_iff₀ h, one_mul]; exact ha1))
  have hlam : 0 < ((1 - 2 * c) / (1 - c)) ^ 2 := by
    have : 0 < (1 - 2 * c) / (1 - c) := div_pos (by linarith) (by linarith)
    positivity
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.RootCount.tangent_circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.tangent_circle_bound

/-- info: 'Navier.Semantics.UnitSign.RootCount.jensen_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.jensen_tangent

/-- info: 'Navier.Semantics.UnitSign.RootCount.exp_le_tangent_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.exp_le_tangent_factor

/-- info: 'Navier.Semantics.UnitSign.tangent_weighted_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_weighted_count

/-- info: 'Navier.Semantics.UnitSign.RootCount.radial_le_log_tangent_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.radial_le_log_tangent_factor

/-- info: 'Navier.Semantics.UnitSign.RootCount.tangent_radial_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.tangent_radial_sum

/-- info: 'Navier.Semantics.UnitSign.RootCount.two_mul_sum_charge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.two_mul_sum_charge_le

/-- info: 'Navier.Semantics.UnitSign.charge_radial_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_radial_sum
