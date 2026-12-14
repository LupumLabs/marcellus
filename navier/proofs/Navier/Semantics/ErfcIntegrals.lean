import Navier.Semantics.ErfcShape

/-! The integrated complementary error function and the Gaussian moments of the laminar step
layer and its moment table.

`ierfc x = c exp (-x²) - x erfc x`, `c = 1 / √π`, has derivative `-erfc` (E2), decreases to `0`,
so `ierfc ≥ 0`, and `ierfc ≤ c exp (-x²)` for `x ≥ 0`; for `x > 0`, the difference
`c exp (-x²) / (2 x²) - ierfc` has derivative `erfc - c exp (-x²) (1 / x + 1 / x³) ≤ 0` by Mills
and tends to `0`, so `ierfc x ≤ c exp (-x²) / (2 x²)` (E6). `exp (-z) ≤ 1 / (1 + z + z² / 2 +
z³ / 6)` for `z ≥ 0` (E13).

Moments: with `R = erfc`, `E = exp (-a²)`, `I = ierfc`, each integrand `f ≥ 0` has an explicit
antiderivative `F` (checked by differentiation), polynomial in `a`, `c`, `R`, `E` and, for
`I²`, `gaussPart (√2 a)`; `F` increases to its limit `L`, so `∫_0^X f ≤ L - F (0)`:
`∫ I ≤ 1 / 4`, `∫ a I ≤ c / 6`, `∫ I² ≤ (√2 - 1) c / 3`, `∫ a I² ≤ (4 - π) / (16 π)`,
`∫ a² R ≤ c / 3`, `∫ a³ R² ≤ (3 π - 8) / (16 π)`. The far moments use the pointwise far bounds:
`∫_a0^X a I² ≤ exp (-2 a0²) / (16 π a0⁴)` and `∫_a0^X a³ R² ≤ exp (-2 a0²) / (4 π)` for
`a0 > 0`. The mass moment `∫ √a I ≤ 4 c / 15`: two integrations by parts give
`(8 c / 15) ∫ a^(5/2) E`, and `a^(3/2) ≤ 1 / 4 + 3 a² / 4` (from
`3 u⁴ - 4 u³ + 1 = (u - 1)² (3 u² + 2 u + 1)`) bounds it by `(8 c / 15) / 2`. Gaussian
envelopes: `∫_0^X exp (-β a²) ≤ √π / (2 √β)` from the half-line Gaussian, and
`2 β ∫ a^(2m) exp (-β a²) ≤ (2 m - 1) ∫ a^(2m - 2) exp (-β a²)` by one integration by parts. -/

namespace Navier.Semantics.ErfcIntegrals

open Real Set Filter MeasureTheory
open scoped Topology
open Erfc ErfcShape

set_option autoImplicit false

noncomputable section

/-! ### Limits and monotone integrals -/

/-- `x^n exp (-x²) → 0`. -/
theorem tendsto_pow_mul_gauss (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * exp (-x ^ 2)) atTop (𝓝 0) := by
  have base := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_pow_atTop (n := 2) two_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds base ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    simp only [Function.comp]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by nlinarith) n)
      (exp_pos _).le

/-- A function below `C x^n exp (-x²)` in absolute value tends to `0`. -/
theorem tendsto_of_abs_le_gauss {g : ℝ → ℝ} (n : ℕ) (C : ℝ)
    (bound : ∀ᶠ x in atTop, |g x| ≤ C * (x ^ n * exp (-x ^ 2))) : Tendsto g atTop (𝓝 0) := by
  have limit := (tendsto_pow_mul_gauss n).const_mul C
  rw [mul_zero] at limit
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using bound) limit

/-- `erfc ≤ 1` on `[0, ∞)`. -/
theorem erfc_le_one {x : ℝ} (hx : 0 ≤ x) : erfc x ≤ 1 := by
  have := erfc_antitone hx
  rwa [erfc_zero] at this

/-- `exp (-x²) ≤ 1`. -/
theorem gauss_le_one (x : ℝ) : exp (-x ^ 2) ≤ 1 := by
  rw [exp_le_one_iff]
  nlinarith [sq_nonneg x]

/-- Each term `x^k erfc^i exp (-x²)^j` with `i + j ≥ 1` tends to `0`. -/
theorem tendsto_term (k i j : ℕ) (hij : 1 ≤ i + j) :
    Tendsto (fun x : ℝ => x ^ k * erfc x ^ i * exp (-x ^ 2) ^ j) atTop (𝓝 0) := by
  refine tendsto_of_abs_le_gauss k 1 ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  have r0 := erfc_nonneg x
  have r1 := erfc_le_exp hx
  have e0 := exp_pos (-x ^ 2)
  have e1 := gauss_le_one x
  have power : erfc x ^ i * exp (-x ^ 2) ^ j ≤ exp (-x ^ 2) := by
    calc erfc x ^ i * exp (-x ^ 2) ^ j ≤ exp (-x ^ 2) ^ i * exp (-x ^ 2) ^ j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 r1 i) (by positivity)
      _ = exp (-x ^ 2) ^ (i + j) := by rw [pow_add]
      _ ≤ exp (-x ^ 2) ^ 1 := pow_le_pow_of_le_one e0.le e1 hij
      _ = exp (-x ^ 2) := pow_one _
  rw [abs_of_nonneg (by positivity), one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left power (by positivity)

/-- A function monotone on `[x0, ∞)` with limit `L` stays below `L`. -/
theorem le_of_tendsto_of_monotoneOn {F : ℝ → ℝ} {L x0 : ℝ} (mono : MonotoneOn F (Ici x0))
    (lim : Tendsto F atTop (𝓝 L)) {x : ℝ} (hx : x0 ≤ x) : F x ≤ L :=
  ge_of_tendsto lim ((eventually_ge_atTop x).mono fun _ hy => mono hx (hx.trans hy) hy)

/-- A function antitone on `[x0, ∞)` with limit `L` stays above `L`. -/
theorem ge_of_tendsto_of_antitoneOn {F : ℝ → ℝ} {L x0 : ℝ} (anti : AntitoneOn F (Ici x0))
    (lim : Tendsto F atTop (𝓝 L)) {x : ℝ} (hx : x0 ≤ x) : L ≤ F x :=
  le_of_tendsto lim ((eventually_ge_atTop x).mono fun _ hy => anti hx (hx.trans hy) hy)

/-- A function with nonnegative derivative on `(a, ∞)` grows on `(a, ∞)`. -/
theorem grows_of_deriv_Ioi {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ x, a < x → HasDerivAt f (f' x) x)
    (hpos : ∀ x, a < x → 0 ≤ f' x) {x y : ℝ} (hx : a < x) (hxy : x ≤ y) : f x ≤ f y := by
  have mono : MonotoneOn f (Icc x y) := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun z hz => (hd z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      exact (hd z (lt_trans hx hz.1)).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      rw [(hd z (lt_trans hx hz.1)).deriv]
      exact hpos z (lt_trans hx hz.1))
  exact mono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- **The moment engine.** A continuous `f ≥ 0` on `(0, ∞)` with antiderivative `F` and
`F → L` has `∫_0^X f ≤ L - F 0` for `X ≥ 0`. -/
theorem integral_le_of_tendsto {f F : ℝ → ℝ} {L : ℝ} (hd : ∀ x, HasDerivAt F (f x) x)
    (hf : Continuous f) (pos : ∀ x, 0 < x → 0 ≤ f x) (lim : Tendsto F atTop (𝓝 L)) {X : ℝ}
    (hX : 0 ≤ X) : ∫ x in (0 : ℝ)..X, f x ≤ L - F 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hf.intervalIntegrable 0 X)]
  have mono : MonotoneOn F (Ici 0) := fun x hx y _ hxy =>
    grows_of_deriv_Ici hd (fun t ht => pos t (lt_of_le_of_lt hx ht)) hxy
  linarith [le_of_tendsto_of_monotoneOn mono lim hX]

/-! ### Derivatives -/

/-- `erfc' = -2 c exp (-x²)`. -/
theorem hasDerivAt_erfc_root (x : ℝ) : HasDerivAt erfc (-(2 * rootPi * exp (-x ^ 2))) x := by
  refine (hasDerivAt_erfc x).congr_deriv ?_
  rw [rootPi, div_eq_mul_inv]

/-- `(exp (-x²))' = -2 x exp (-x²)`. -/
theorem hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun x => exp (-x ^ 2)) (-(2 * x) * exp (-x ^ 2)) x := by
  have := (hasDerivAt_pow 2 x).neg.exp
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  norm_num
  ring

/-- `c √π = 1`. -/
theorem rootPi_mul_sqrt : rootPi * Real.sqrt π = 1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.2 pi_pos).ne'

/-- `erfc → 0` in the `R` form. -/
theorem tendsto_erfc_zero : Tendsto erfc atTop (𝓝 0) := tendsto_erfc

/-! ### The integrated complementary error function (E2, E6) -/

/-- `ierfc x = c exp (-x²) - x erfc x`. -/
def ierfc (x : ℝ) : ℝ := rootPi * exp (-x ^ 2) - x * erfc x

/-- **E2.** `ierfc' = -erfc`. -/
theorem hasDerivAt_ierfc (x : ℝ) : HasDerivAt ierfc (-erfc x) x := by
  have := ((hasDerivAt_gauss x).const_mul rootPi).sub ((hasDerivAt_id' x).mul
    (hasDerivAt_erfc_root x))
  refine this.congr_deriv ?_
  ring

/-- `ierfc` is continuous. -/
theorem continuous_ierfc : Continuous ierfc :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_ierfc x).continuousAt

/-- `x erfc x → 0`. -/
theorem tendsto_mul_erfc : Tendsto (fun x => x * erfc x) atTop (𝓝 0) := by
  refine (tendsto_term 1 1 0 (by norm_num)).congr fun x => ?_
  ring

/-- `ierfc → 0`. -/
theorem tendsto_ierfc : Tendsto ierfc atTop (𝓝 0) := by
  have := (tendsto_gauss.const_mul rootPi).sub tendsto_mul_erfc
  rw [mul_zero, sub_zero] at this
  exact this

/-- `ierfc` decreases. -/
theorem ierfc_antitone : Antitone ierfc := by
  intro x y hxy
  have hd : ∀ t, HasDerivAt (fun t => -ierfc t) (erfc t) t := fun t => by
    have := (hasDerivAt_ierfc t).neg
    rwa [neg_neg] at this
  have := grows_of_deriv_Ici hd (fun t _ => erfc_nonneg t) hxy
  linarith

/-- **E6.** `ierfc ≥ 0`. -/
theorem ierfc_nonneg (x : ℝ) : 0 ≤ ierfc x :=
  ge_of_tendsto_of_antitoneOn (ierfc_antitone.antitoneOn _) tendsto_ierfc (le_refl x)

/-- **E6.** `ierfc x ≤ c exp (-x²)` for `x ≥ 0`. -/
theorem ierfc_le {x : ℝ} (hx : 0 ≤ x) : ierfc x ≤ rootPi * exp (-x ^ 2) := by
  have := mul_nonneg hx (erfc_nonneg x)
  unfold ierfc
  linarith

/-- `ierfc 0 = c`. -/
theorem ierfc_zero : ierfc 0 = rootPi := by simp [ierfc]

/-- **E6, far.** `ierfc x ≤ c exp (-x²) / (2 x²)` for `x > 0`: the difference has derivative
`erfc - c exp (-x²) (1 / x + 1 / x³) ≤ 0` and tends to `0`. -/
theorem ierfc_le_far {x : ℝ} (hx : 0 < x) : ierfc x ≤ rootPi * exp (-x ^ 2) / (2 * x ^ 2) := by
  set D : ℝ → ℝ := fun t => rootPi * exp (-t ^ 2) / (2 * t ^ 2) - ierfc t with hD
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => -D t)
      (rootPi * exp (-t ^ 2) * (1 / t + 1 / t ^ 3) - erfc t) t := by
    intro t ht
    have := ((((hasDerivAt_gauss t).const_mul rootPi).div ((hasDerivAt_pow 2 t).const_mul 2)
      (by positivity)).sub (hasDerivAt_ierfc t)).neg
    refine this.congr_deriv ?_
    have := ht.ne'
    norm_num
    field_simp
    ring
  have slope : ∀ t, x / 2 < t → 0 ≤ rootPi * exp (-t ^ 2) * (1 / t + 1 / t ^ 3) - erfc t := by
    intro t ht
    have t0 : 0 < t := by linarith
    have mills := erfc_le_mills t0
    have e : exp (-t ^ 2) / (Real.sqrt π * t) = rootPi * exp (-t ^ 2) * (1 / t) := by
      rw [rootPi]
      field_simp
    have extra : 0 ≤ rootPi * exp (-t ^ 2) * (1 / t ^ 3) := by
      have := rootPi_pos
      positivity
    have split : rootPi * exp (-t ^ 2) * (1 / t + 1 / t ^ 3) =
        rootPi * exp (-t ^ 2) * (1 / t) + rootPi * exp (-t ^ 2) * (1 / t ^ 3) := by ring
    rw [e] at mills
    linarith
  have anti : AntitoneOn D (Ici x) := fun a ha b _ hab => by
    have := grows_of_deriv_Ioi (fun t ht => hd t (by linarith)) slope
      (by linarith [show x ≤ a from ha]) hab
    linarith
  have lim : Tendsto D atTop (𝓝 0) := by
    have first : Tendsto (fun t => rootPi * exp (-t ^ 2) / (2 * t ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_abs_le_gauss 0 rootPi ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      have := rootPi_pos
      have e := exp_pos (-t ^ 2)
      rw [abs_of_nonneg (by positivity), pow_zero, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * t ^ 2 by nlinarith)
        (by positivity : (0 : ℝ) ≤ rootPi * exp (-t ^ 2))]
    simpa using first.sub tendsto_ierfc
  have := ge_of_tendsto_of_antitoneOn anti lim (le_refl x)
  simp only [hD] at this
  linarith

/-! ### E13 -/

/-- The cubic decay word `1 / (1 + z + z² / 2 + z³ / 6)`. -/
def cubicDecay (z : ℝ) : ℝ := 1 / (1 + z + z ^ 2 / 2 + z ^ 3 / 6)

/-- **E13.** `exp (-z) ≤ 1 / (1 + z + z² / 2 + z³ / 6)` for `z ≥ 0`. -/
theorem exp_neg_le_cubicDecay {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ cubicDecay z := by
  have h := Real.sum_le_exp_of_nonneg hz 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.succ_eq_add_one, zero_add, pow_zero, pow_one, div_one] at h
  have h' : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ exp z := by
    norm_num at h
    linarith
  rw [exp_neg, cubicDecay, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h'

/-- The cubic decay word decreases on `[0, ∞)`. -/
theorem cubicDecay_anti {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) : cubicDecay w ≤ cubicDecay z := by
  unfold cubicDecay
  apply one_div_le_one_div_of_le (by positivity)
  have : z ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hz hzw 2
  have : z ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ hz hzw 3
  linarith

/-! ### Moments of the step profile -/

/-- The engine with a supersolution: `f ≤ F'` on `(0, ∞)`, `f ≥ 0` there and `F → L` give
`∫_0^X f ≤ L - F 0`. -/
theorem integral_le_of_super {f F F' : ℝ → ℝ} {L : ℝ} (hd : ∀ x, HasDerivAt F (F' x) x)
    (hf : Continuous f) (hF' : Continuous F') (pos : ∀ x, 0 ≤ x → 0 ≤ f x)
    (below : ∀ x, 0 ≤ x → f x ≤ F' x) (lim : Tendsto F atTop (𝓝 L)) {X : ℝ} (hX : 0 ≤ X) :
    ∫ x in (0 : ℝ)..X, f x ≤ L - F 0 := by
  have mono := intervalIntegral.integral_mono_on hX (hf.intervalIntegrable (μ := volume) 0 X)
    (hF'.intervalIntegrable 0 X) (fun x hx => below x hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hF'.intervalIntegrable 0 X)] at mono
  have grow : MonotoneOn F (Ici 0) := fun x hx y _ hxy =>
    grows_of_deriv_Ici hd (fun t ht => (pos t (hx.trans ht.le)).trans
      (below t (hx.trans ht.le))) hxy
  linarith [le_of_tendsto_of_monotoneOn grow lim hX]

/-- **`∫_0^X ierfc ≤ 1 / 4`**, with `F = -a² R / 2 + c a E / 2 + 1 / 2 - R / 4`. -/
theorem integral_ierfc_le {X : ℝ} (hX : 0 ≤ X) : ∫ a in (0 : ℝ)..X, ierfc a ≤ 1 / 4 := by
  have hd : ∀ a, HasDerivAt (fun a => -(a ^ 2 * erfc a) / 2 + rootPi * a * exp (-a ^ 2) / 2 +
      1 / 2 - erfc a / 4) (ierfc a) a := by
    intro a
    have r := hasDerivAt_erfc_root a
    have e := hasDerivAt_gauss a
    have := (((((hasDerivAt_pow 2 a).mul r).neg.div_const 2).add
      ((((hasDerivAt_id' a).const_mul rootPi).mul e).div_const 2)).add_const (1 / 2)).sub
      (r.div_const 4)
    refine this.congr_deriv ?_
    simp only [ierfc]
    push_cast
    ring
  have lim : Tendsto (fun a => -(a ^ 2 * erfc a) / 2 + rootPi * a * exp (-a ^ 2) / 2 +
      1 / 2 - erfc a / 4) atTop (𝓝 (1 / 2)) := by
    have := ((((tendsto_term 2 1 0 (by norm_num)).neg.div_const 2).add
      ((tendsto_term 1 0 1 (by norm_num)).const_mul rootPi |>.div_const 2)).add_const (1 / 2)).sub
      ((tendsto_term 0 1 0 (by norm_num)).div_const 4)
    simp only [neg_zero, zero_div, mul_zero, zero_add, sub_zero] at this
    refine this.congr fun a => ?_
    ring
  have := integral_le_of_tendsto hd continuous_ierfc (fun a _ => ierfc_nonneg a) lim hX
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
    zero_div, mul_zero, exp_zero, erfc_zero, zero_add] at this
  linarith

/-- **`∫_0^X a ierfc ≤ c / 6`**, with `F = -a³ R / 3 + c (2 a² - 1) E / 6`. -/
theorem integral_mul_ierfc_le {X : ℝ} (hX : 0 ≤ X) :
    ∫ a in (0 : ℝ)..X, a * ierfc a ≤ rootPi / 6 := by
  have hd : ∀ a, HasDerivAt (fun a => -(a ^ 3 * erfc a) / 3 +
      rootPi * (2 * a ^ 2 - 1) * exp (-a ^ 2) / 6) (a * ierfc a) a := by
    intro a
    have r := hasDerivAt_erfc_root a
    have e := hasDerivAt_gauss a
    have := (((hasDerivAt_pow 3 a).mul r).neg.div_const 3).add
      (((((hasDerivAt_pow 2 a).const_mul 2).sub_const 1).const_mul rootPi).mul e |>.div_const 6)
    refine this.congr_deriv ?_
    simp only [ierfc]
    push_cast
    ring
  have lim : Tendsto (fun a => -(a ^ 3 * erfc a) / 3 +
      rootPi * (2 * a ^ 2 - 1) * exp (-a ^ 2) / 6) atTop (𝓝 0) := by
    have := (((tendsto_term 3 1 0 (by norm_num)).neg.div_const 3).add
      ((((tendsto_term 2 0 1 (by norm_num)).const_mul 2).sub (tendsto_term 0 0 1 (by norm_num))).const_mul
        rootPi |>.div_const 6))
    simp only [neg_zero, zero_div, mul_zero, sub_zero, add_zero] at this
    refine this.congr fun a => ?_
    ring
  have := integral_le_of_tendsto hd (continuous_id.mul continuous_ierfc)
    (fun a ha => mul_nonneg ha.le (ierfc_nonneg a)) lim hX
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
    zero_div, mul_zero, exp_zero, zero_sub, mul_neg, mul_one, neg_div, sub_neg_eq_add,
    zero_add] at this
  linarith

/-- **`∫_0^X a² erfc ≤ c / 3`**, with `F = a³ R / 3 + c (1 - (1 + a²) E) / 3`. -/
theorem integral_sq_mul_erfc_le {X : ℝ} (hX : 0 ≤ X) :
    ∫ a in (0 : ℝ)..X, a ^ 2 * erfc a ≤ rootPi / 3 := by
  have hd : ∀ a, HasDerivAt (fun a => a ^ 3 * erfc a / 3 +
      rootPi * (1 - (1 + a ^ 2) * exp (-a ^ 2)) / 3) (a ^ 2 * erfc a) a := by
    intro a
    have r := hasDerivAt_erfc_root a
    have e := hasDerivAt_gauss a
    have := (((hasDerivAt_pow 3 a).mul r).div_const 3).add
      ((((hasDerivAt_const a (1 : ℝ)).sub (((hasDerivAt_pow 2 a).const_add 1).mul e)).const_mul
        rootPi).div_const 3)
    refine this.congr_deriv ?_
    push_cast
    ring
  have lim : Tendsto (fun a => a ^ 3 * erfc a / 3 +
      rootPi * (1 - (1 + a ^ 2) * exp (-a ^ 2)) / 3) atTop (𝓝 (rootPi / 3)) := by
    have := ((tendsto_term 3 1 0 (by norm_num)).div_const 3).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_term 0 0 1 (by norm_num)).add
        (tendsto_term 2 0 1 (by norm_num)))).const_mul rootPi |>.div_const 3)
    simp only [zero_div, add_zero, sub_zero, mul_one, zero_add] at this
    refine this.congr fun a => ?_
    ring
  have := integral_le_of_tendsto hd ((continuous_pow 2).mul continuous_erfc)
    (fun a _ => mul_nonneg (sq_nonneg a) (erfc_nonneg a)) lim hX
  norm_num at this
  linarith

/-- **`∫_0^X a ierfc² ≤ (4 - π) / (16 π)`**, with
`F = a⁴ R² / 4 - c a³ E R / 2 + c² a² E² / 4 + c a E R / 4 + R² / 16 - c² E² / 4`. -/
theorem integral_mul_ierfc_sq_le {X : ℝ} (hX : 0 ≤ X) :
    ∫ a in (0 : ℝ)..X, a * ierfc a ^ 2 ≤ (4 - π) / (16 * π) := by
  have hd : ∀ a, HasDerivAt (fun a => a ^ 4 * erfc a ^ 2 / 4 -
      rootPi * a ^ 3 * exp (-a ^ 2) * erfc a / 2 + rootPi ^ 2 * a ^ 2 * exp (-a ^ 2) ^ 2 / 4 +
      rootPi * a * exp (-a ^ 2) * erfc a / 4 + erfc a ^ 2 / 16 -
      rootPi ^ 2 * exp (-a ^ 2) ^ 2 / 4) (a * ierfc a ^ 2) a := by
    intro a
    have r := hasDerivAt_erfc_root a
    have e := hasDerivAt_gauss a
    have := (((((((hasDerivAt_pow 4 a).mul (r.pow 2)).div_const 4).sub
      (((((hasDerivAt_pow 3 a).const_mul rootPi).mul e).mul r).div_const 2)).add
      ((((hasDerivAt_pow 2 a).const_mul (rootPi ^ 2)).mul (e.pow 2)).div_const 4)).add
      (((((hasDerivAt_id' a).const_mul rootPi).mul e).mul r).div_const 4)).add
      ((r.pow 2).div_const 16)).sub (((e.pow 2).const_mul (rootPi ^ 2)).div_const 4)
    refine this.congr_deriv ?_
    simp only [ierfc, Pi.pow_apply, Pi.mul_apply]
    push_cast
    ring
  have lim : Tendsto (fun a => a ^ 4 * erfc a ^ 2 / 4 -
      rootPi * a ^ 3 * exp (-a ^ 2) * erfc a / 2 + rootPi ^ 2 * a ^ 2 * exp (-a ^ 2) ^ 2 / 4 +
      rootPi * a * exp (-a ^ 2) * erfc a / 4 + erfc a ^ 2 / 16 -
      rootPi ^ 2 * exp (-a ^ 2) ^ 2 / 4) atTop (𝓝 0) := by
    have := ((((((tendsto_term 4 2 0 (by norm_num)).div_const 4).sub
      (((tendsto_term 3 1 1 (by norm_num)).const_mul rootPi).div_const 2)).add
      (((tendsto_term 2 0 2 (by norm_num)).const_mul (rootPi ^ 2)).div_const 4)).add
      (((tendsto_term 1 1 1 (by norm_num)).const_mul rootPi).div_const 4)).add
      ((tendsto_term 0 2 0 (by norm_num)).div_const 16)).sub
      (((tendsto_term 0 0 2 (by norm_num)).const_mul (rootPi ^ 2)).div_const 4)
    simp only [zero_div, mul_zero, sub_zero, add_zero] at this
    refine this.congr fun a => ?_
    ring
  have := integral_le_of_tendsto hd (continuous_id.mul (continuous_ierfc.pow 2))
    (fun a ha => mul_nonneg ha.le (sq_nonneg _)) lim hX
  have value : (0 : ℝ) - (0 ^ 4 * erfc 0 ^ 2 / 4 - rootPi * 0 ^ 3 * exp (-0 ^ 2) * erfc 0 / 2 +
      rootPi ^ 2 * 0 ^ 2 * exp (-0 ^ 2) ^ 2 / 4 + rootPi * 0 * exp (-0 ^ 2) * erfc 0 / 4 +
      erfc 0 ^ 2 / 16 - rootPi ^ 2 * exp (-0 ^ 2) ^ 2 / 4) = (4 - π) / (16 * π) := by
    simp only [erfc_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      exp_zero, rootPi_sq]
    field_simp
    ring
  linarith

/-- **`∫_0^X a³ erfc² ≤ (3 π - 8) / (16 π)`**, with
`F = -c a (2 a² + 3) E R / 4 + c² (a² + 2) E² / 4 + (4 a⁴ - 3) R² / 16`. -/
theorem integral_cube_mul_erfc_sq_le {X : ℝ} (hX : 0 ≤ X) :
    ∫ a in (0 : ℝ)..X, a ^ 3 * erfc a ^ 2 ≤ (3 * π - 8) / (16 * π) := by
  have hd : ∀ a, HasDerivAt (fun a => -(rootPi * a * (2 * a ^ 2 + 3) * exp (-a ^ 2) * erfc a) / 4 +
      rootPi ^ 2 * (a ^ 2 + 2) * exp (-a ^ 2) ^ 2 / 4 + (4 * a ^ 4 - 3) * erfc a ^ 2 / 16)
      (a ^ 3 * erfc a ^ 2) a := by
    intro a
    have r := hasDerivAt_erfc_root a
    have e := hasDerivAt_gauss a
    have := ((((((hasDerivAt_id' a).const_mul rootPi).mul
      (((hasDerivAt_pow 2 a).const_mul 2).add_const 3)).mul e).mul r).neg.div_const 4).add
      (((((hasDerivAt_pow 2 a).add_const 2).const_mul (rootPi ^ 2)).mul (e.pow 2)).div_const 4) |>.add
      (((((hasDerivAt_pow 4 a).const_mul 4).sub_const 3).mul (r.pow 2)).div_const 16)
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    push_cast
    ring
  have lim : Tendsto (fun a => -(rootPi * a * (2 * a ^ 2 + 3) * exp (-a ^ 2) * erfc a) / 4 +
      rootPi ^ 2 * (a ^ 2 + 2) * exp (-a ^ 2) ^ 2 / 4 + (4 * a ^ 4 - 3) * erfc a ^ 2 / 16)
      atTop (𝓝 0) := by
    have := (((((tendsto_term 3 1 1 (by norm_num)).const_mul 2).add
      ((tendsto_term 1 1 1 (by norm_num)).const_mul 3)).const_mul rootPi).neg.div_const 4).add
      ((((tendsto_term 2 0 2 (by norm_num)).add ((tendsto_term 0 0 2 (by norm_num)).const_mul 2)).const_mul
        (rootPi ^ 2)).div_const 4) |>.add
      ((((tendsto_term 4 2 0 (by norm_num)).const_mul 4).sub
        ((tendsto_term 0 2 0 (by norm_num)).const_mul 3)).div_const 16)
    simp only [zero_div, mul_zero, sub_zero, add_zero, neg_zero] at this
    refine this.congr fun a => ?_
    ring
  have := integral_le_of_tendsto hd ((continuous_pow 3).mul (continuous_erfc.pow 2))
    (fun a ha => mul_nonneg (pow_nonneg ha.le 3) (sq_nonneg _)) lim hX
  have value : (0 : ℝ) - (-(rootPi * 0 * (2 * 0 ^ 2 + 3) * exp (-0 ^ 2) * erfc 0) / 4 +
      rootPi ^ 2 * (0 ^ 2 + 2) * exp (-0 ^ 2) ^ 2 / 4 + (4 * 0 ^ 4 - 3) * erfc 0 ^ 2 / 16) =
      (3 * π - 8) / (16 * π) := by
    simp only [erfc_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      exp_zero, rootPi_sq]
    field_simp
    ring
  linarith

/-- `gaussPart → √π / 2`. -/
theorem tendsto_gaussPart : Tendsto gaussPart atTop (𝓝 (Real.sqrt π / 2)) := by
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  have := (tendsto_erfc.const_sub 1).const_mul (Real.sqrt π / 2)
  rw [sub_zero, mul_one] at this
  refine this.congr fun x => ?_
  rw [erfc]
  field_simp
  ring

/-- `gaussPart ≤ √π / 2`. -/
theorem gaussPart_le (x : ℝ) : gaussPart x ≤ Real.sqrt π / 2 := by
  have := gaussPart_add_Ioi x
  have : 0 ≤ ∫ s in Ioi x, exp (-s ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => (exp_pos _).le
  linarith

/-- `exp (-(√2 a)²) = exp (-a²)²`. -/
theorem gauss_sqrt_two (a : ℝ) : exp (-(Real.sqrt 2 * a) ^ 2) = exp (-a ^ 2) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **`∫_0^X ierfc² ≤ (√2 - 1) c / 3`**, with
`F = a³ R² / 3 - 2 c a² E R / 3 + c² a E² / 3 + c E R / 3 + (2 c² / 3) √2 A (√2 a)`. -/
theorem integral_ierfc_sq_le {X : ℝ} (hX : 0 ≤ X) :
    ∫ a in (0 : ℝ)..X, ierfc a ^ 2 ≤ (Real.sqrt 2 - 1) * rootPi / 3 := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd : ∀ a, HasDerivAt (fun a => a ^ 3 * erfc a ^ 2 / 3 -
      2 * rootPi * a ^ 2 * exp (-a ^ 2) * erfc a / 3 + rootPi ^ 2 * a * exp (-a ^ 2) ^ 2 / 3 +
      rootPi * exp (-a ^ 2) * erfc a / 3 +
      2 * rootPi ^ 2 / 3 * (Real.sqrt 2 * gaussPart (Real.sqrt 2 * a))) (ierfc a ^ 2) a := by
    intro a
    have r := hasDerivAt_erfc_root a
    have e := hasDerivAt_gauss a
    have g := ((hasDerivAt_gaussPart (Real.sqrt 2 * a)).comp a
      ((hasDerivAt_id' a).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2)
    rw [gauss_sqrt_two] at g
    have := (((((hasDerivAt_pow 3 a).mul (r.pow 2)).div_const 3).sub
      (((((hasDerivAt_pow 2 a).const_mul (2 * rootPi)).mul e).mul r).div_const 3)).add
      ((((hasDerivAt_id' a).const_mul (rootPi ^ 2)).mul (e.pow 2)).div_const 3)).add
      (((e.const_mul rootPi).mul r).div_const 3) |>.add (g.const_mul (2 * rootPi ^ 2 / 3))
    refine this.congr_deriv ?_
    simp only [ierfc, Pi.pow_apply, Pi.mul_apply]
    push_cast
    linear_combination (2 * rootPi ^ 2 / 3 * exp (-a ^ 2) ^ 2) * s2
  have lim : Tendsto (fun a => a ^ 3 * erfc a ^ 2 / 3 -
      2 * rootPi * a ^ 2 * exp (-a ^ 2) * erfc a / 3 + rootPi ^ 2 * a * exp (-a ^ 2) ^ 2 / 3 +
      rootPi * exp (-a ^ 2) * erfc a / 3 +
      2 * rootPi ^ 2 / 3 * (Real.sqrt 2 * gaussPart (Real.sqrt 2 * a))) atTop
      (𝓝 (2 * rootPi ^ 2 / 3 * (Real.sqrt 2 * (Real.sqrt π / 2)))) := by
    have far : Tendsto (fun a : ℝ => Real.sqrt 2 * a) atTop atTop :=
      tendsto_id.const_mul_atTop (Real.sqrt_pos.2 (by norm_num))
    have := (((((tendsto_term 3 2 0 (by norm_num)).div_const 3).sub
      (((tendsto_term 2 1 1 (by norm_num)).const_mul (2 * rootPi)).div_const 3)).add
      (((tendsto_term 1 0 2 (by norm_num)).const_mul (rootPi ^ 2)).div_const 3)).add
      (((tendsto_term 0 1 1 (by norm_num)).const_mul rootPi).div_const 3)).add
      (((tendsto_gaussPart.comp far).const_mul (Real.sqrt 2)).const_mul (2 * rootPi ^ 2 / 3))
    simp only [zero_div, mul_zero, sub_zero, add_zero, zero_add] at this
    refine this.congr fun a => ?_
    simp only [Function.comp_apply]
    ring
  have := integral_le_of_tendsto hd (continuous_ierfc.pow 2) (fun a _ => sq_nonneg _) lim hX
  have value : 2 * rootPi ^ 2 / 3 * (Real.sqrt 2 * (Real.sqrt π / 2)) -
      ((0 : ℝ) ^ 3 * erfc 0 ^ 2 / 3 - 2 * rootPi * 0 ^ 2 * exp (-0 ^ 2) * erfc 0 / 3 +
        rootPi ^ 2 * 0 * exp (-0 ^ 2) ^ 2 / 3 + rootPi * exp (-0 ^ 2) * erfc 0 / 3 +
        2 * rootPi ^ 2 / 3 * (Real.sqrt 2 * gaussPart (Real.sqrt 2 * 0))) =
      (Real.sqrt 2 - 1) * rootPi / 3 := by
    simp only [erfc_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      exp_zero, mul_zero, gaussPart_zero]
    have := rootPi_mul_sqrt
    linear_combination (Real.sqrt 2 * rootPi / 3) * this
  linarith

/-! ### The mass moment -/

/-- `u ↦ (2 / 3) u³ I (u²) + (4 / 15) u⁵ R (u²) + (c / 15) (4 - (4 + 3 u⁴) E (u²))`, a
supersolution of `2 u² I (u²)`. -/
def massSuper (u : ℝ) : ℝ :=
  2 / 3 * u ^ 3 * ierfc (u ^ 2) + 4 / 15 * u ^ 5 * erfc (u ^ 2) +
    rootPi / 15 * (4 - (4 + 3 * u ^ 4) * exp (-(u ^ 2) ^ 2))

/-- The derivative of the mass supersolution exceeds `2 u² I (u²)` by
`(4 c / 15) u³ (u - 1)² (3 u² + 2 u + 1) E (u²)`. -/
theorem hasDerivAt_massSuper (u : ℝ) : HasDerivAt massSuper (2 * u ^ 2 * ierfc (u ^ 2) +
    4 * rootPi / 15 * u ^ 3 * ((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1)) * exp (-(u ^ 2) ^ 2)) u := by
  have q := hasDerivAt_pow 2 u
  have i := (hasDerivAt_ierfc (u ^ 2)).comp u q
  have r := (hasDerivAt_erfc_root (u ^ 2)).comp u q
  have e := (hasDerivAt_gauss (u ^ 2)).comp u q
  have := ((((hasDerivAt_pow 3 u).const_mul (2 / 3)).mul i).add
    (((hasDerivAt_pow 5 u).const_mul (4 / 15)).mul r)).add
    ((((hasDerivAt_const u (4 : ℝ)).sub
      ((((hasDerivAt_pow 4 u).const_mul 3).const_add 4).mul e)).const_mul (rootPi / 15)))
  refine this.congr_deriv ?_
  simp only [ierfc, Function.comp_apply]
  push_cast
  ring

/-- `massSuper → 4 c / 15`. -/
theorem tendsto_massSuper : Tendsto massSuper atTop (𝓝 (4 * rootPi / 15)) := by
  have square : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  -- each term is below a power of `u` times `exp (-u⁴)`
  have small : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ k * exp (-(u ^ 2) ^ 2)) atTop (𝓝 0) := by
    intro k
    have base := (tendsto_pow_mul_gauss k).comp square
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds base ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with u hu
      positivity
    · filter_upwards [eventually_ge_atTop 1] with u hu
      simp only [Function.comp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by nlinarith) k)
        (exp_pos _).le
  have first : Tendsto (fun u => 2 / 3 * u ^ 3 * ierfc (u ^ 2)) atTop (𝓝 0) := by
    have := (small 3).const_mul (2 / 3 * rootPi)
    rw [mul_zero] at this
    refine squeeze_zero' ?_ ?_ this
    · filter_upwards [eventually_ge_atTop 0] with u hu
      have := ierfc_nonneg (u ^ 2)
      positivity
    · filter_upwards [eventually_ge_atTop 0] with u hu
      have := ierfc_le (sq_nonneg u)
      have : 0 ≤ 2 / 3 * u ^ 3 := by positivity
      nlinarith
  have second : Tendsto (fun u => 4 / 15 * u ^ 5 * erfc (u ^ 2)) atTop (𝓝 0) := by
    have := (small 5).const_mul (4 / 15)
    rw [mul_zero] at this
    refine squeeze_zero' ?_ ?_ this
    · filter_upwards [eventually_ge_atTop 0] with u hu
      have := erfc_nonneg (u ^ 2)
      positivity
    · filter_upwards [eventually_ge_atTop 0] with u hu
      have := erfc_le_exp (sq_nonneg u)
      have : 0 ≤ 4 / 15 * u ^ 5 := by positivity
      nlinarith
  have third := ((tendsto_const_nhds (x := (4 : ℝ))).sub (((small 0).const_mul 4).add
    ((small 4).const_mul 3))).const_mul (rootPi / 15)
  simp only [mul_zero, add_zero, sub_zero] at third
  have := (first.add second).add third
  rw [zero_add, zero_add, show rootPi / 15 * 4 = 4 * rootPi / 15 by ring] at this
  refine this.congr fun u => ?_
  simp only [massSuper]
  ring

/-- **The mass moment.** `∫_0^X √a ierfc a ≤ 4 c / 15` for `X ≥ 0`: by `a = u²` it is
`∫_0^√X 2 u² I (u²)`, below the supersolution's limit `4 c / 15`. -/
theorem integral_sqrt_mul_ierfc_le {X : ℝ} (hX : 0 ≤ X) :
    ∫ a in (0 : ℝ)..X, Real.sqrt a * ierfc a ≤ 4 * rootPi / 15 := by
  have change : ∫ a in (0 : ℝ)..X, Real.sqrt a * ierfc a =
      ∫ u in (0 : ℝ)..Real.sqrt X, 2 * u ^ 2 * ierfc (u ^ 2) := by
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.sqrt X)
      (f := fun u => u ^ 2) (f' := fun u => 2 * u) (g := fun a => Real.sqrt a * ierfc a)
      (fun u _ => by simpa using hasDerivAt_pow 2 u) (by fun_prop)
      (Real.continuous_sqrt.mul continuous_ierfc)
    simp only [Function.comp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.sq_sqrt hX] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (Real.sqrt_nonneg X)] at hu
    rw [Real.sqrt_sq hu.1]
    ring
  rw [change]
  have ci : Continuous fun u : ℝ => ierfc (u ^ 2) := continuous_ierfc.comp (continuous_pow 2)
  have ce : Continuous fun u : ℝ => exp (-(u ^ 2) ^ 2) := by fun_prop
  have bound := integral_le_of_super (f := fun u => 2 * u ^ 2 * ierfc (u ^ 2)) hasDerivAt_massSuper
    ((continuous_const.mul (continuous_pow 2)).mul ci)
    (((continuous_const.mul (continuous_pow 2)).mul ci).add
      ((continuous_const.mul (continuous_pow 3)).mul
        (by fun_prop : Continuous fun u : ℝ => (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1)) |>.mul ce)) (fun u _ => by have := ierfc_nonneg (u ^ 2); positivity) (fun u _ => by
      have : 0 ≤ 4 * rootPi / 15 * u ^ 3 * ((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1)) *
          exp (-(u ^ 2) ^ 2) := by
        have := rootPi_pos
        have : 0 ≤ 3 * u ^ 2 + 2 * u + 1 := by nlinarith [sq_nonneg (u + 1 / 3)]
        positivity
      linarith) tendsto_massSuper (Real.sqrt_nonneg X)
  have zero : massSuper 0 = 0 := by simp [massSuper]
  rw [zero, sub_zero] at bound
  exact bound

/-! ### Far moments -/

/-- `∫_a0^X a exp (-a²)² ≤ exp (-a0²)² / 4`. -/
theorem integral_mul_gauss_sq_le (a0 X : ℝ) :
    ∫ a in a0..X, a * exp (-a ^ 2) ^ 2 ≤ exp (-a0 ^ 2) ^ 2 / 4 := by
  have hd : ∀ a ∈ uIcc a0 X, HasDerivAt (fun a => -(exp (-a ^ 2) ^ 2) / 4)
      (a * exp (-a ^ 2) ^ 2) a := by
    intro a _
    have := ((hasDerivAt_gauss a).pow 2).neg.div_const 4
    refine this.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun a : ℝ => a * exp (-a ^ 2) ^ 2).intervalIntegrable _ _)]
  have := sq_nonneg (exp (-X ^ 2))
  linarith

/-- **The far speed moment.** `∫_a0^X a ierfc² ≤ c² exp (-a0²)² / (16 a0⁴)` for
`0 < a0 ≤ X`. -/
theorem integral_mul_ierfc_sq_far {a0 X : ℝ} (h0 : 0 < a0) (h : a0 ≤ X) :
    ∫ a in a0..X, a * ierfc a ^ 2 ≤ rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 / (16 * a0 ^ 4) := by
  have point : ∀ a ∈ Icc a0 X, a * ierfc a ^ 2 ≤
      rootPi ^ 2 / (4 * a0 ^ 4) * (a * exp (-a ^ 2) ^ 2) := by
    intro a ha
    have a0' : 0 < a := lt_of_lt_of_le h0 ha.1
    have far := ierfc_le_far a0'
    have sq : ierfc a ^ 2 ≤ (rootPi * exp (-a ^ 2) / (2 * a ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (ierfc_nonneg a) far 2
    have fourth : a0 ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ h0.le ha.1 4
    have e := exp_pos (-a ^ 2)
    have c := rootPi_pos
    calc a * ierfc a ^ 2 ≤ a * (rootPi * exp (-a ^ 2) / (2 * a ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left sq a0'.le
      _ = rootPi ^ 2 / (4 * a ^ 4) * (a * exp (-a ^ 2) ^ 2) := by
          field_simp
          ring
      _ ≤ rootPi ^ 2 / (4 * a0 ^ 4) * (a * exp (-a ^ 2) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have mono := intervalIntegral.integral_mono_on h
    ((continuous_id.mul (continuous_ierfc.pow 2)).intervalIntegrable (μ := volume) a0 X)
    ((by fun_prop : Continuous fun a => rootPi ^ 2 / (4 * a0 ^ 4) *
      (a * exp (-a ^ 2) ^ 2)).intervalIntegrable a0 X) point
  rw [intervalIntegral.integral_const_mul] at mono
  have tail := integral_mul_gauss_sq_le a0 X
  calc _ ≤ _ := mono
    _ ≤ rootPi ^ 2 / (4 * a0 ^ 4) * (exp (-a0 ^ 2) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left tail (by positivity)
    _ = _ := by field_simp; ring

/-- **The far shear moment.** `∫_a0^X a³ erfc² ≤ c² exp (-a0²)² / 4` for `0 < a0 ≤ X`. -/
theorem integral_cube_mul_erfc_sq_far {a0 X : ℝ} (h0 : 0 < a0) (h : a0 ≤ X) :
    ∫ a in a0..X, a ^ 3 * erfc a ^ 2 ≤ rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 / 4 := by
  have point : ∀ a ∈ Icc a0 X, a ^ 3 * erfc a ^ 2 ≤ rootPi ^ 2 * (a * exp (-a ^ 2) ^ 2) := by
    intro a ha
    have a0' : 0 < a := lt_of_lt_of_le h0 ha.1
    have mills := erfc_le_mills a0'
    have m : erfc a ≤ rootPi * exp (-a ^ 2) / a := by
      rw [rootPi]
      convert mills using 1
      field_simp
    have sq : erfc a ^ 2 ≤ (rootPi * exp (-a ^ 2) / a) ^ 2 :=
      pow_le_pow_left₀ (erfc_nonneg a) m 2
    calc a ^ 3 * erfc a ^ 2 ≤ a ^ 3 * (rootPi * exp (-a ^ 2) / a) ^ 2 :=
          mul_le_mul_of_nonneg_left sq (by positivity)
      _ = rootPi ^ 2 * (a * exp (-a ^ 2) ^ 2) := by
          field_simp
  have mono := intervalIntegral.integral_mono_on h
    (((continuous_pow 3).mul (continuous_erfc.pow 2)).intervalIntegrable (μ := volume) a0 X)
    ((by fun_prop : Continuous fun a => rootPi ^ 2 *
      (a * exp (-a ^ 2) ^ 2)).intervalIntegrable a0 X) point
  rw [intervalIntegral.integral_const_mul] at mono
  have tail := integral_mul_gauss_sq_le a0 X
  have c := rootPi_pos
  calc _ ≤ _ := mono
    _ ≤ rootPi ^ 2 * (exp (-a0 ^ 2) ^ 2 / 4) := mul_le_mul_of_nonneg_left tail (by positivity)
    _ = _ := by ring

/-! ### Gaussian envelopes -/

/-- `∫_0^X exp (-β a²) ≤ √π / (2 √β)` for `β > 0`, `X ≥ 0`. -/
theorem integral_gauss_le {β X : ℝ} (hβ : 0 < β) :
    ∫ a in (0 : ℝ)..X, exp (-β * a ^ 2) ≤ Real.sqrt π / (2 * Real.sqrt β) := by
  have root : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have change : ∫ a in (0 : ℝ)..X, exp (-β * a ^ 2) =
      (Real.sqrt β)⁻¹ * gaussPart (Real.sqrt β * X) := by
    have := intervalIntegral.integral_comp_mul_left (fun u => exp (-u ^ 2)) (c := Real.sqrt β)
      (a := 0) (b := X) root.ne'
    rw [mul_zero, smul_eq_mul] at this
    rw [gaussPart, ← this]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt hβ.le, neg_mul]
  rw [change]
  have := gaussPart_le (Real.sqrt β * X)
  rw [inv_mul_eq_div, div_le_div_iff₀ root (by positivity)]
  nlinarith

/-- **One integration by parts.** `2 β ∫_0^X a^(2m+2) exp (-β a²) ≤
(2 m + 1) ∫_0^X a^(2m) exp (-β a²)` for `X ≥ 0`. -/
theorem integral_pow_gauss_step {β X : ℝ} (hX : 0 ≤ X) (m : ℕ) :
    2 * β * ∫ a in (0 : ℝ)..X, a ^ (2 * m + 2) * exp (-β * a ^ 2) ≤
      (2 * m + 1) * ∫ a in (0 : ℝ)..X, a ^ (2 * m) * exp (-β * a ^ 2) := by
  have hd : ∀ a ∈ uIcc 0 X, HasDerivAt (fun a => a ^ (2 * m + 1) * exp (-β * a ^ 2))
      ((2 * m + 1) * (a ^ (2 * m) * exp (-β * a ^ 2)) -
        2 * β * (a ^ (2 * m + 2) * exp (-β * a ^ 2))) a := by
    intro a _
    have e : HasDerivAt (fun a => exp (-β * a ^ 2)) (-β * (2 * a) * exp (-β * a ^ 2)) a := by
      have := ((hasDerivAt_pow 2 a).const_mul (-β)).exp
      refine this.congr_deriv ?_
      push_cast
      ring
    have := (hasDerivAt_pow (2 * m + 1) a).mul e
    refine this.congr_deriv ?_
    push_cast
    ring
  have int : ∀ n : ℕ, IntervalIntegrable (fun a => a ^ n * exp (-β * a ^ 2)) volume 0 X :=
    fun n => (by fun_prop : Continuous fun a : ℝ => a ^ n * exp (-β * a ^ 2)).intervalIntegrable _ _
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((int (2 * m)).const_mul _).sub ((int (2 * m + 2)).const_mul _))
  rw [intervalIntegral.integral_sub ((int (2 * m)).const_mul _) ((int (2 * m + 2)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at total
  have : 0 ≤ X ^ (2 * m + 1) * exp (-β * X ^ 2) := by positivity
  simp only [ne_eq, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul, sub_zero] at total
  linarith

/-- The odd double factorial `∏_{j < m} (2 j + 1)`. -/
def oddFactorial (m : ℕ) : ℝ := ∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)

/-- **Gaussian envelopes.** `∫_0^X a^(2m) exp (-β a²) ≤ (2m - 1)!! / (2 β)^m · √π / (2 √β)`
for `β > 0`, `X ≥ 0`. -/
theorem integral_pow_gauss_le {β X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) (m : ℕ) :
    ∫ a in (0 : ℝ)..X, a ^ (2 * m) * exp (-β * a ^ 2) ≤
      oddFactorial m / (2 * β) ^ m * (Real.sqrt π / (2 * Real.sqrt β)) := by
  induction m with
  | zero =>
    simpa [oddFactorial] using integral_gauss_le (X := X) hβ
  | succ m ih =>
    have step := integral_pow_gauss_step hX m (β := β)
    have pos : 0 ≤ (2 * (m : ℝ) + 1) := by positivity
    have bound := mul_le_mul_of_nonneg_left ih pos
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    have value : oddFactorial (m + 1) / (2 * β) ^ (m + 1) * (Real.sqrt π / (2 * Real.sqrt β)) =
        (2 * m + 1) * (oddFactorial m / (2 * β) ^ m * (Real.sqrt π / (2 * Real.sqrt β))) /
          (2 * β) := by
      rw [oddFactorial, Finset.prod_range_succ, ← oddFactorial, pow_succ]
      field_simp
    rw [value, le_div_iff₀ (by positivity)]
    linarith

/-- `∫_x^y erfc (t / 2) = 2 ierfc (x / 2) - 2 ierfc (y / 2)`. -/
theorem integral_shape (x y : ℝ) :
    ∫ t in x..y, shape t = 2 * ierfc (x / 2) - 2 * ierfc (y / 2) := by
  have hd : ∀ t ∈ uIcc x y, HasDerivAt (fun t => -(2 * ierfc (t / 2))) (shape t) t := by
    intro t _
    have := (((hasDerivAt_ierfc (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)).const_mul
      2).neg
    refine this.congr_deriv ?_
    simp only [shape]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_shape.intervalIntegrable _ _)]
  ring

end

end Navier.Semantics.ErfcIntegrals

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_pow_mul_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_pow_mul_gauss

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_of_abs_le_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_of_abs_le_gauss

/-- info: 'Navier.Semantics.ErfcIntegrals.erfc_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.erfc_le_one

/-- info: 'Navier.Semantics.ErfcIntegrals.gauss_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.gauss_le_one

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_term

/-- info: 'Navier.Semantics.ErfcIntegrals.le_of_tendsto_of_monotoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.le_of_tendsto_of_monotoneOn

/-- info: 'Navier.Semantics.ErfcIntegrals.ge_of_tendsto_of_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.ge_of_tendsto_of_antitoneOn

/-- info: 'Navier.Semantics.ErfcIntegrals.grows_of_deriv_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.grows_of_deriv_Ioi

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_le_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_le_of_tendsto

/-- info: 'Navier.Semantics.ErfcIntegrals.hasDerivAt_erfc_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.hasDerivAt_erfc_root

/-- info: 'Navier.Semantics.ErfcIntegrals.hasDerivAt_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.hasDerivAt_gauss

/-- info: 'Navier.Semantics.ErfcIntegrals.rootPi_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.rootPi_mul_sqrt

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_erfc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_erfc_zero

/-- info: 'Navier.Semantics.ErfcIntegrals.ierfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.ierfc

/-- info: 'Navier.Semantics.ErfcIntegrals.hasDerivAt_ierfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.hasDerivAt_ierfc

/-- info: 'Navier.Semantics.ErfcIntegrals.continuous_ierfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.continuous_ierfc

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_mul_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_mul_erfc

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_ierfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_ierfc

/-- info: 'Navier.Semantics.ErfcIntegrals.ierfc_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.ierfc_antitone

/-- info: 'Navier.Semantics.ErfcIntegrals.ierfc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.ierfc_nonneg

/-- info: 'Navier.Semantics.ErfcIntegrals.ierfc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.ierfc_le

/-- info: 'Navier.Semantics.ErfcIntegrals.ierfc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.ierfc_zero

/-- info: 'Navier.Semantics.ErfcIntegrals.ierfc_le_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.ierfc_le_far

/-- info: 'Navier.Semantics.ErfcIntegrals.cubicDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.cubicDecay

/-- info: 'Navier.Semantics.ErfcIntegrals.exp_neg_le_cubicDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.exp_neg_le_cubicDecay

/-- info: 'Navier.Semantics.ErfcIntegrals.cubicDecay_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.cubicDecay_anti

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_le_of_super' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_le_of_super

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_ierfc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_ierfc_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_mul_ierfc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_mul_ierfc_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_sq_mul_erfc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_sq_mul_erfc_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_mul_ierfc_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_mul_ierfc_sq_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_cube_mul_erfc_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_cube_mul_erfc_sq_le

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_gaussPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_gaussPart

/-- info: 'Navier.Semantics.ErfcIntegrals.gaussPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.gaussPart_le

/-- info: 'Navier.Semantics.ErfcIntegrals.gauss_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.gauss_sqrt_two

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_ierfc_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_ierfc_sq_le

/-- info: 'Navier.Semantics.ErfcIntegrals.massSuper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.massSuper

/-- info: 'Navier.Semantics.ErfcIntegrals.hasDerivAt_massSuper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.hasDerivAt_massSuper

/-- info: 'Navier.Semantics.ErfcIntegrals.tendsto_massSuper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.tendsto_massSuper

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_sqrt_mul_ierfc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_sqrt_mul_ierfc_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_mul_gauss_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_mul_gauss_sq_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_mul_ierfc_sq_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_mul_ierfc_sq_far

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_cube_mul_erfc_sq_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_cube_mul_erfc_sq_far

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_gauss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_gauss_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_pow_gauss_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_pow_gauss_step

/-- info: 'Navier.Semantics.ErfcIntegrals.oddFactorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.oddFactorial

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_pow_gauss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_pow_gauss_le

/-- info: 'Navier.Semantics.ErfcIntegrals.integral_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ErfcIntegrals.integral_shape
