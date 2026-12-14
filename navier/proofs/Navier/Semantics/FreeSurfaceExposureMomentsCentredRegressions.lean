import Navier.Semantics.FreeSurfaceExposureMomentsTime
import Navier.Semantics.FreeSurfaceExposureCovarianceWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds

/-! A line covariance is half the double mean of
`(f x - f y)(g x - g y)`; Lipschitz constants `L`, `M` of a pair of components then bound it by
`L M (b - a)^2 / 12`, since the double mean of `(x - y)^2` is `(b - a)^2 / 6`. On `[-1, 1]` this
is the spatial constant `1/3`. On `[0, 1]` the shutter constant is `1/12`.

### Mutation table

Each row was run as a scratch mutant; the named regression, restated at the mutant, is refuted.
* `Shutter.weight` as `ν_c = dur_c`: `shutterMean_eq_mean` (one clip `[0, 1]` of duration `2`:
  `2` for `Φ 0 = 1`).
* `Shutter.weight` as `ν_c = 1 / T` or `Δθ_c / T`: `shutterMean_eq_mean` (`1/2` for `1`).
* the normalized weights `dur / Σ dur`, `1 / Σ Δθ`, `dur Δθ / T`, `dur / (Σ dur · Δθ_c)` and
  `1 / (n Δθ_c)` survive it: on one clip each is `1`. They are killed in
  `FreeSurfaceExposureMomentsRegressions` (`unequal_clip_weights`).
* `lineMean` without its normalization: `lineMean_cos_mul` (`2` for `sinc 0 = 1`);
  `lineMean_sin_mul` survives it, the integrand being odd.
* `lineCov` without its centring: `lineCov_double` and `lineCov_pair_le` (constant fields `1`:
  `2` against `0`).

`sinc_centred_le` and `shutter_centred_le` state no production definition; they use `lineCov` only
in their proofs.

The proved bounds are `sinc_centred_le` (`1/3`) and `shutter_centred_le`
(`1/12`, `a, b ≤ 0`). The counterexamples are `sinc_centred_sixth_is_not_bound`
(`A = B = 1/10`) and `shutter_centred_growing_is_not_bound` (`a = b = 2`). -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open Set
open Navier.Semantics.FreeSurfaceExposureCovariance (lineMean lineCov)

set_option autoImplicit false

noncomputable section

/-! ### Line means -/

section LineMean

variable {a b : ℝ}

theorem lineMean_combo (hab : a < b) (c₀ c₁ c₂ : ℝ) {u v w : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) :
    lineMean a b (fun y => c₀ + c₁ * u y + c₂ * v y + w y) =
      c₀ + c₁ * lineMean a b u + c₂ * lineMean a b v + lineMean a b w := by
  have i0 : IntervalIntegrable (fun _ : ℝ => c₀) MeasureTheory.volume a b := intervalIntegrable_const
  have i1 : IntervalIntegrable (fun y => c₁ * u y) MeasureTheory.volume a b :=
    (continuous_const.mul hu).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => c₂ * v y) MeasureTheory.volume a b :=
    (continuous_const.mul hv).intervalIntegrable _ _
  have i3 : IntervalIntegrable w MeasureTheory.volume a b := hw.intervalIntegrable _ _
  simp only [lineMean]
  rw [intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  field_simp [(sub_pos.mpr hab).ne']

theorem lineMean_add' (hab : a < b) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    lineMean a b (fun y => u y + v y) = lineMean a b u + lineMean a b v := by
  have := lineMean_combo hab 0 1 0 hu continuous_zero hv
  simp only [zero_add, one_mul, zero_mul, add_zero] at this
  simpa [lineMean] using this

theorem lineMean_mono (hab : a < b) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x ∈ Icc a b, u x ≤ v x) : lineMean a b u ≤ lineMean a b v := by
  unfold lineMean
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le
    (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _) h) (inv_nonneg.mpr (sub_pos.mpr hab).le)

theorem abs_lineMean_le (hab : a < b) (u : ℝ → ℝ) :
    |lineMean a b u| ≤ lineMean a b (fun x => |u x|) := by
  unfold lineMean
  rw [abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hab.le)
    (inv_nonneg.mpr (sub_pos.mpr hab).le)

theorem lineMean_param_continuous {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun x => lineMean a b (F x) := by
  unfold lineMean
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b)

theorem lineMean_sq_sub (hab : a < b) (x : ℝ) :
    lineMean a b (fun y => (x - y) ^ 2) = x ^ 2 - x * (a + b) + (a ^ 2 + a * b + b ^ 2) / 3 := by
  have e : (fun y => (x - y) ^ 2) = quadratic ![x ^ 2, -2 * x, 1] := by
    funext y
    simp [quadratic]
    ring
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [e, lineMean, integral_quadratic]
  simp [Fin.sum_univ_three, powerIntegral]
  field_simp
  ring

theorem lineMean_lineMean_sq_sub (hab : a < b) :
    lineMean a b (fun x => lineMean a b (fun y => (x - y) ^ 2)) = (b - a) ^ 2 / 6 := by
  have e : (fun x => lineMean a b (fun y => (x - y) ^ 2)) =
      quadratic ![(a ^ 2 + a * b + b ^ 2) / 3, -(a + b), 1] := by
    funext x
    rw [lineMean_sq_sub hab]
    simp [quadratic]
    ring
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [e, lineMean, integral_quadratic]
  simp [Fin.sum_univ_three, powerIntegral]
  field_simp
  ring

/-- Half the double mean of `(f x - f y)(g x - g y)` is the line covariance. -/
theorem lineMean_inner_cov (hab : a < b) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ) :
    lineMean a b (fun y => (f x - f y) * (g x - g y)) =
      f x * g x + -f x * lineMean a b g + -g x * lineMean a b f +
        lineMean a b (fun y => f y * g y) := by
  have h := lineMean_combo hab (f x * g x) (-f x) (-g x) (u := g) (v := f)
    (w := fun y => f y * g y) hg hf (hf.mul hg)
  rw [← h]
  congr 1
  funext y
  ring

theorem lineCov_double (hab : a < b) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    2 * lineCov a b f g =
      lineMean a b (fun x => lineMean a b (fun y => (f x - f y) * (g x - g y))) := by
  simp only [lineMean_inner_cov hab hf hg]
  have e : (fun x => f x * g x + -f x * lineMean a b g + -g x * lineMean a b f +
      lineMean a b (fun y => f y * g y)) = fun x => lineMean a b (fun y => f y * g y) +
        -lineMean a b g * f x + -lineMean a b f * g x + f x * g x := by
    funext x
    ring
  rw [e, lineMean_combo hab _ _ _ (u := f) (v := g) (w := fun y => f y * g y) hf hg (hf.mul hg),
    lineCov]
  ring

/-- Lipschitz covariance bound for a pair of components. -/
theorem lineCov_pair_le (hab : a < b) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (f₁ x - f₁ y) ^ 2 + (f₂ x - f₂ y) ^ 2 ≤ L ^ 2 * (x - y) ^ 2)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (g₁ x - g₁ y) ^ 2 + (g₂ x - g₂ y) ^ 2 ≤ M ^ 2 * (x - y) ^ 2) :
    |lineCov a b f₁ g₁ + lineCov a b f₂ g₂| ≤ L * M * (b - a) ^ 2 / 12 := by
  set H : ℝ → ℝ → ℝ := fun x y => (f₁ x - f₁ y) * (g₁ x - g₁ y) + (f₂ x - f₂ y) * (g₂ x - g₂ y)
  have hH : Continuous (Function.uncurry H) := by
    simp only [H]
    fun_prop
  have pointwise : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |H x y| ≤ L * M * (x - y) ^ 2 := by
    intro x hx y hy
    apply abs_le_of_sq_le_sq _ (by positivity)
    have cs : H x y ^ 2 ≤ ((f₁ x - f₁ y) ^ 2 + (f₂ x - f₂ y) ^ 2) *
        ((g₁ x - g₁ y) ^ 2 + (g₂ x - g₂ y) ^ 2) := by
      simp only [H]
      nlinarith [sq_nonneg ((f₁ x - f₁ y) * (g₂ x - g₂ y) - (f₂ x - f₂ y) * (g₁ x - g₁ y))]
    calc H x y ^ 2 ≤ _ := cs
      _ ≤ (L ^ 2 * (x - y) ^ 2) * (M ^ 2 * (x - y) ^ 2) :=
          mul_le_mul (hF x hx y hy) (hG x hx y hy) (by positivity) (by positivity)
      _ = (L * M * (x - y) ^ 2) ^ 2 := by ring
  have inner : (fun x => lineMean a b (H x)) = fun x =>
      (f₁ x * g₁ x + -f₁ x * lineMean a b g₁ + -g₁ x * lineMean a b f₁ +
        lineMean a b (fun y => f₁ y * g₁ y)) +
      (f₂ x * g₂ x + -f₂ x * lineMean a b g₂ + -g₂ x * lineMean a b f₂ +
        lineMean a b (fun y => f₂ y * g₂ y)) := by
    funext x
    simp only [H]
    rw [lineMean_add' hab (by fun_prop) (by fun_prop), lineMean_inner_cov hab hf₁ hg₁,
      lineMean_inner_cov hab hf₂ hg₂]
  have c1 : Continuous fun x => f₁ x * g₁ x + -f₁ x * lineMean a b g₁ + -g₁ x * lineMean a b f₁ +
      lineMean a b (fun y => f₁ y * g₁ y) := by fun_prop
  have c2 : Continuous fun x => f₂ x * g₂ x + -f₂ x * lineMean a b g₂ + -g₂ x * lineMean a b f₂ +
      lineMean a b (fun y => f₂ y * g₂ y) := by fun_prop
  have total : 2 * (lineCov a b f₁ g₁ + lineCov a b f₂ g₂) =
      lineMean a b (fun x => lineMean a b (H x)) := by
    rw [inner, lineMean_add' hab c1 c2, mul_add, lineCov_double hab hf₁ hg₁,
      lineCov_double hab hf₂ hg₂]
    simp only [lineMean_inner_cov hab hf₁ hg₁, lineMean_inner_cov hab hf₂ hg₂]
  have cH : Continuous fun x => lineMean a b (H x) := lineMean_param_continuous hH
  have cAbs : Continuous fun x => lineMean a b (fun y => |H x y|) :=
    lineMean_param_continuous (F := fun x y => |H x y|) (continuous_abs.comp hH)
  have cSq : Continuous fun x => lineMean a b (fun y => L * M * (x - y) ^ 2) :=
    lineMean_param_continuous (F := fun x y => L * M * (x - y) ^ 2) (by fun_prop)
  have step : |lineMean a b (fun x => lineMean a b (H x))| ≤ L * M * ((b - a) ^ 2 / 6) := by
    calc _ ≤ lineMean a b (fun x => |lineMean a b (H x)|) := abs_lineMean_le hab _
      _ ≤ lineMean a b (fun x => lineMean a b (fun y => |H x y|)) :=
          lineMean_mono hab (continuous_abs.comp cH) cAbs fun x _ => abs_lineMean_le hab _
      _ ≤ lineMean a b (fun x => lineMean a b (fun y => L * M * (x - y) ^ 2)) := by
          refine lineMean_mono hab cAbs cSq fun x hx => ?_
          exact lineMean_mono hab (by simp only [H]; fun_prop)
            (by fun_prop) fun y hy => pointwise x hx y hy
      _ = L * M * lineMean a b (fun x => lineMean a b (fun y => (x - y) ^ 2)) := by
          simp only [lineMean, intervalIntegral.integral_const_mul]
          ring
      _ = L * M * ((b - a) ^ 2 / 6) := by rw [lineMean_lineMean_sq_sub hab]
  rw [← total, abs_mul, abs_two] at step
  linarith

end LineMean

/-! ### H66 the centred spatial term -/

theorem lineMean_cos_mul (c : ℝ) : lineMean (-1) 1 (fun u => Real.cos (c * u)) = Real.sinc c := by
  by_cases hc : c = 0
  · subst hc
    simp [lineMean]
  · simp only [lineMean]
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hc, integral_cos,
      Real.sinc_of_ne_zero hc]
    simp only [mul_neg, mul_one, Real.sin_neg, smul_eq_mul]
    norm_num
    field_simp
    ring

theorem lineMean_sin_mul (c : ℝ) : lineMean (-1) 1 (fun u => Real.sin (c * u)) = 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [lineMean]
  · simp only [lineMean]
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t) hc, integral_sin]
    simp [Real.cos_neg]

theorem circle_lipschitz (A x y : ℝ) :
    (Real.cos (A * x) - Real.cos (A * y)) ^ 2 + (Real.sin (A * x) - Real.sin (A * y)) ^ 2 ≤
      |A| ^ 2 * (x - y) ^ 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := A * x - A * y)
  rw [Real.cos_sub] at h
  have e1 := Real.cos_sq_add_sin_sq (A * x)
  have e2 := Real.cos_sq_add_sin_sq (A * y)
  rw [sq_abs]
  nlinarith

/-- H66, true: `|sinc (B - A) - sinc A sinc B| ≤ |A B| / 3` for all real `A`, `B`. -/
theorem sinc_centred_le (A B : ℝ) :
    |Real.sinc (B - A) - Real.sinc A * Real.sinc B| ≤ |A * B| / 3 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have h := lineCov_pair_le hab (abs_nonneg A) (abs_nonneg B)
    (f₁ := fun u => Real.cos (A * u)) (f₂ := fun u => Real.sin (A * u))
    (g₁ := fun u => Real.cos (B * u)) (g₂ := fun u => Real.sin (B * u))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x _ y _ => circle_lipschitz A x y) (fun x _ y _ => circle_lipschitz B x y)
  have prod : lineMean (-1) 1 (fun u => Real.cos (A * u) * Real.cos (B * u)) +
      lineMean (-1) 1 (fun u => Real.sin (A * u) * Real.sin (B * u)) = Real.sinc (B - A) := by
    rw [← lineMean_add' hab (by fun_prop) (by fun_prop), ← Real.sinc_neg, neg_sub]
    rw [← lineMean_cos_mul (A - B)]
    congr 1
    funext u
    rw [sub_mul, Real.cos_sub]
  have e : lineCov (-1) 1 (fun u => Real.cos (A * u)) (fun u => Real.cos (B * u)) +
      lineCov (-1) 1 (fun u => Real.sin (A * u)) (fun u => Real.sin (B * u)) =
        Real.sinc (B - A) - Real.sinc A * Real.sinc B := by
    simp only [lineCov, lineMean_cos_mul, lineMean_sin_mul]
    linarith
  rw [e] at h
  rw [abs_mul]
  norm_num at h
  linarith

/-- H66, false: the constant `1/6`. Witness `A = B = 1/10`: `D = 1 - sinc (1/10)²`, about
`0.00333`, exceeds `1/600`; the proof bounds `sin (1/10) ≤ 1/10 - 1/6000 + 1/192000`. -/
theorem sinc_centred_sixth_is_not_bound :
    ¬ ∀ A B : ℝ, |Real.sinc (B - A) - Real.sinc A * Real.sinc B| ≤ |A * B| / 6 := by
  intro H
  have h := H (1 / 10) (1 / 10)
  rw [sub_self, Real.sinc_zero, Real.sinc_of_ne_zero (by norm_num)] at h
  have sb := Real.sin_bound (x := 1 / 10) (by norm_num [abs_of_pos])
  have up := (abs_le.mp sb).2
  have pos : 0 < Real.sin (1 / 10) := Real.sin_pos_of_pos_of_lt_pi (by norm_num)
    (by linarith [Real.pi_gt_three])
  norm_num [abs_of_pos] at up h
  have hs : Real.sin (1 / 10) ≤ 1 / 10 - 1 / 6000 + 1 / 192000 := by linarith
  have hsq : (Real.sin (1 / 10) / (1 / 10)) ^ 2 ≤ (10 * (1 / 10 - 1 / 6000 + 1 / 192000)) ^ 2 := by
    rw [div_eq_mul_inv, show ((1 : ℝ) / 10)⁻¹ = 10 by norm_num, mul_comm]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by norm_num)) 2
  rw [abs_le] at h
  nlinarith [h.1, h.2]

/-! ### H67 the centred shutter term -/

/-- The shutter mean `Φ z = ∫₀¹ e^(z t) dt`. -/
def shutterMean (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (z * t)

/-- One clip `[0, 1]` of duration `2`. -/
def exposureUnit : Shutter (Fin 1) :=
  Shutter.ofDurations (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => zero_le_one)
    (fun _ => zero_le_two) (by norm_num)

/-- `Φ` is the production shutter mean on one clip `[0, 1]`: `ν = 2 / (2 · 1) = 1`. -/
theorem shutterMean_eq_mean (z : ℝ) :
    shutterMean z = exposureUnit.mean (fun _ θ => Real.exp (z * θ)) := by
  norm_num [Shutter.mean, Shutter.weight, exposureUnit, Shutter.ofDurations, shutterMean]

theorem shutterMean_of_ne {z : ℝ} (hz : z ≠ 0) : shutterMean z = (Real.exp z - 1) / z := by
  rw [shutterMean, intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hz, integral_exp]
  simp [div_eq_inv_mul]

theorem abs_exp_sub_exp_le {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]
    exact this hv hu (le_of_not_ge huv)
  have k := Real.add_one_le_exp (u - v)
  have ev : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
  have e0 : 0 < Real.exp v := Real.exp_pos v
  have m : Real.exp v * (u - v + 1) ≤ Real.exp u := by
    rw [show Real.exp u = Real.exp v * Real.exp (u - v) by rw [← Real.exp_add]; ring_nf]
    exact mul_le_mul_of_nonneg_left k e0.le
  have mono : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  rw [abs_of_nonpos (sub_nonpos.mpr mono), abs_of_nonpos (sub_nonpos.mpr huv)]
  nlinarith

/-- H67, true for real damped modes: `|Φ (a + b) - Φ a Φ b| ≤ |a b| / 12` for `a, b ≤ 0`. -/
theorem shutter_centred_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |shutterMean (a + b) - shutterMean a * shutterMean b| ≤ |a * b| / 12 := by
  have hab : (0 : ℝ) < 1 := one_pos
  have lip (c : ℝ) (hc : c ≤ 0) : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (Real.exp (c * x) - Real.exp (c * y)) ^ 2 + (0 - 0) ^ 2 ≤ |c| ^ 2 * (x - y) ^ 2 := by
    intro x hx y hy
    have h := abs_exp_sub_exp_le (mul_nonpos_of_nonpos_of_nonneg hc hx.1)
      (mul_nonpos_of_nonpos_of_nonneg hc hy.1)
    rw [← mul_sub, abs_mul] at h
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at h2
    rw [sq_abs] at h2
    simpa using h2
  have h := lineCov_pair_le hab (abs_nonneg a) (abs_nonneg b)
    (f₁ := fun t => Real.exp (a * t)) (f₂ := fun _ => 0)
    (g₁ := fun t => Real.exp (b * t)) (g₂ := fun _ => 0)
    (by fun_prop) continuous_const (by fun_prop) continuous_const (lip a ha) (lip b hb)
  have e : lineCov 0 1 (fun t => Real.exp (a * t)) (fun t => Real.exp (b * t)) +
      lineCov 0 1 (fun _ => (0 : ℝ)) (fun _ => 0) =
        shutterMean (a + b) - shutterMean a * shutterMean b := by
    simp only [lineCov, lineMean, shutterMean, mul_zero, intervalIntegral.integral_zero,
      sub_zero, inv_one, one_mul, add_zero]
    congr 1
    congr 1
    funext t
    rw [← Real.exp_add]
    ring_nf
  rw [e] at h
  rw [abs_mul]
  norm_num at h
  linarith

/-- H67, false for growing modes. Witness `a = b = 2`: `Φ 4 - (Φ 2)^2 = (e^2 - 1)/2 > 1/3`. -/
theorem shutter_centred_growing_is_not_bound :
    ¬ ∀ a b : ℝ, |shutterMean (a + b) - shutterMean a * shutterMean b| ≤ |a * b| / 12 := by
  intro H
  have h := H 2 2
  rw [show (2 : ℝ) + 2 = 4 by norm_num, shutterMean_of_ne (by norm_num),
    shutterMean_of_ne (by norm_num)] at h
  have e4 : Real.exp 4 = Real.exp 2 ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have e2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
  rw [e4] at h
  have v : Real.exp 2 ^ 2 / 4 - 1 / 4 - (Real.exp 2 - 1) / 2 * ((Real.exp 2 - 1) / 2) =
      (Real.exp 2 - 1) / 2 := by ring
  rw [show (Real.exp 2 ^ 2 - 1) / 4 - (Real.exp 2 - 1) / 2 * ((Real.exp 2 - 1) / 2) =
    (Real.exp 2 - 1) / 2 by ring, abs_of_pos (by linarith)] at h
  norm_num at h
  linarith

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_combo

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_add'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_add'

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_mono

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.abs_lineMean_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.abs_lineMean_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_param_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_param_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_sq_sub

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_lineMean_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_lineMean_sq_sub

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_inner_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_inner_cov

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineCov_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineCov_double

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineCov_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineCov_pair_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_cos_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_cos_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_sin_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_sin_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.circle_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.circle_lipschitz

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_centred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_centred_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_centred_sixth_is_not_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_centred_sixth_is_not_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.shutterMean_eq_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.shutterMean_eq_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.shutterMean_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.shutterMean_of_ne

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.abs_exp_sub_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.abs_exp_sub_exp_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.shutter_centred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.shutter_centred_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.shutter_centred_growing_is_not_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.shutter_centred_growing_is_not_bound
