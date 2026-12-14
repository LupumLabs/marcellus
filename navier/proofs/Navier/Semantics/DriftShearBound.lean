import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Shear production bound P1 on the poloidal block of a drifting water layer.

One horizontal mode of wavenumber `q` and along-wind component `α` over depth
`y ∈ [0, h]` (`0` the surface, `h` the bottom). The drift `U`, with shear `G = -U'`,
feeds the poloidal energy through `shearProduction`. With `Φ = ∫ Vp`, so that
`w - w 0 = I q Φ`, integration by parts moves `G` onto `U`; the boundary terms
vanish since `Φ 0 = 0` and `Vp h = 0`. Pointwise Cauchy-Schwarz on `Φ`, Young with
weight `e1 μ`, the `θ` split of `Vp'` and the bottom Poincare bound on `w` close
`|main| ≤ e1 (1 + θ) D + (α ^ 2 M / (2 e1 ν) + e1 (1 + 1/θ) ν q ^ 4 h ^ 2) K`.
The profile enters only through `M = ∫ y U ^ 2`; the sign of `U` is not used.

Regularity, the class of Mathlib's `integral_eq_sub_of_hasDerivAt_of_le`: `Vp`, `w`
and `U` are continuous on `Icc 0 h` with a derivative at every point of `Ioo 0 h`;
`Vp'` is continuous on `Icc 0 h` (so `Vp` is `C¹` there), `G = -U'` only integrable. -/

namespace Navier.Semantics.DriftShearBound

open Set MeasureTheory
open Complex (I)
open scoped ComplexConjugate Real

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-! Quantities of the poloidal block. -/

/-- Kinetic part of the poloidal block energy. -/
def kinetic (ρ h : ℝ) (Vp w : ℝ → ℂ) : ℝ :=
  (ρ / 2) * ∫ y in (0 : ℝ)..h, (‖Vp y‖ ^ 2 + ‖w y‖ ^ 2)

/-- Poloidal dissipation; `Vp'` is the depth derivative of `Vp`. -/
def dissipation (μ q h : ℝ) (Vp Vp' w : ℝ → ℂ) : ℝ :=
  μ * ∫ y in (0 : ℝ)..h, (4 * q ^ 2 * ‖Vp y‖ ^ 2 + ‖Vp' y - I * q * w y‖ ^ 2)

/-- Depth moment of the drift profile. -/
def profileMoment (h : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..h, y * U y ^ 2

/-- Shear production of the drift on the poloidal block. -/
def shearProduction (ρ α q h : ℝ) (G : ℝ → ℝ) (Vp w : ℝ → ℂ) : ℝ :=
  ρ * (α / q) * (∫ y in (0 : ℝ)..h, conj (Vp y) * G y * (w 0 - w y)).re

/-- Poloidal unknowns: divergence constraint `w' = I q Vp`, no slip at the bottom. -/
structure PoloidalBlock (h q : ℝ) (Vp Vp' w : ℝ → ℂ) : Prop where
  continuous_Vp : ContinuousOn Vp (Icc 0 h)
  continuous_Vp' : ContinuousOn Vp' (Icc 0 h)
  hasDerivAt_Vp : ∀ y ∈ Ioo 0 h, HasDerivAt Vp (Vp' y) y
  continuous_w : ContinuousOn w (Icc 0 h)
  divergence : ∀ y ∈ Ioo 0 h, HasDerivAt w (I * q * Vp y) y
  bottom_Vp : Vp h = 0
  bottom_w : w h = 0

/-- Drift profile `U` with shear `G = -U'`; `G` need only be integrable. -/
structure DriftProfile (h : ℝ) (U G : ℝ → ℝ) : Prop where
  continuous_U : ContinuousOn U (Icc 0 h)
  integrable_G : IntervalIntegrable G volume 0 h
  shear : ∀ y ∈ Ioo 0 h, HasDerivAt U (-G y) y

/-! Elementary inequalities. -/

private theorem young {x y e : ℝ} (positive : 0 < e) : x * y ≤ e * y ^ 2 + x ^ 2 / (4 * e) := by
  have square : e * y ^ 2 + x ^ 2 / (4 * e) - x * y = (x - 2 * e * y) ^ 2 / (4 * e) := by
    field_simp
    ring
  have : 0 ≤ (x - 2 * e * y) ^ 2 / (4 * e) := by positivity
  linarith

private theorem sq_add_le {x y θ : ℝ} (positive : 0 < θ) :
    (x + y) ^ 2 ≤ (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 := by
  have square : (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 - (x + y) ^ 2 = (θ * x - y) ^ 2 / θ := by
    field_simp
    ring
  have : 0 ≤ (θ * x - y) ^ 2 / θ := by positivity
  linarith

private theorem norm_I_mul {q : ℝ} (nonneg : 0 ≤ q) (z : ℂ) : ‖I * q * z‖ = q * ‖z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg nonneg, one_mul]

private theorem intervalIntegrable_of_Icc {f : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ordered]
  exact continuous

/-- Cauchy-Schwarz on an interval, from the discriminant of `t ↦ ∫ (‖g‖ - t) ^ 2`. -/
theorem norm_integral_sq_le {g : ℝ → ℂ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn g (Icc a b)) :
    ‖∫ x in a..b, g x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖g x‖ ^ 2 := by
  have one : IntervalIntegrable (fun x => ‖g x‖) volume a b :=
    intervalIntegrable_of_Icc ordered continuous.norm
  have two : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume a b :=
    intervalIntegrable_of_Icc ordered (continuous.norm.pow 2)
  set B := ∫ x in a..b, ‖g x‖
  set A := ∫ x in a..b, ‖g x‖ ^ 2
  have quadratic : ∀ t : ℝ, 0 ≤ (b - a) * (t * t) + (-2 * B) * t + A := by
    intro t
    have expand : ∫ x in a..b, (‖g x‖ ^ 2 - 2 * t * ‖g x‖ + t ^ 2) =
        (b - a) * (t * t) + (-2 * B) * t + A := by
      rw [intervalIntegral.integral_add (two.sub (one.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub two (one.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← expand]
    refine intervalIntegral.integral_nonneg ordered fun x _ => ?_
    nlinarith [sq_nonneg (‖g x‖ - t)]
  have disc := discrim_le_zero quadratic
  unfold discrim at disc
  have upper : ‖∫ x in a..b, g x‖ ≤ B := intervalIntegral.norm_integral_le_integral_norm ordered
  have squared := pow_le_pow_left₀ (norm_nonneg _) upper 2
  nlinarith

/-! Traces of the divergence constraint. -/

namespace PoloidalBlock

variable {h q : ℝ} {Vp Vp' w : ℝ → ℂ}

theorem intervalIntegrable_sq (block : PoloidalBlock h q Vp Vp' w) (depth : 0 ≤ h) :
    IntervalIntegrable (fun y => ‖Vp y‖ ^ 2) volume 0 h :=
  intervalIntegrable_of_Icc depth (block.continuous_Vp.norm.pow 2)

private theorem integrable_on (block : PoloidalBlock h q Vp Vp' w) {a b : ℝ}
    (lower : 0 ≤ a) (ordered : a ≤ b) (upper : b ≤ h) :
    IntervalIntegrable (fun s => I * q * Vp s) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ordered]
  exact continuousOn_const.mul (block.continuous_Vp.mono (Icc_subset_Icc lower upper))

/-- `w y - w 0 = I q Φ y` with `Φ = ∫ Vp`. -/
theorem surface_difference (block : PoloidalBlock h q Vp Vp' w) {y : ℝ} (hy : y ∈ Icc 0 h) :
    w y - w 0 = I * q * ∫ s in (0 : ℝ)..y, Vp s := by
  rw [← intervalIntegral.integral_const_mul]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    (block.continuous_w.mono (Icc_subset_Icc_right hy.2))
    (fun x hx => block.divergence x (Ioo_subset_Ioo_right hy.2 hx))
    (block.integrable_on le_rfl hy.1 hy.2)

/-- `w y = -I q ∫ s in y..h, Vp s` from `w h = 0`. -/
theorem bottom_value (block : PoloidalBlock h q Vp Vp' w) {y : ℝ} (hy : y ∈ Icc 0 h) :
    w y = -(I * q * ∫ s in y..h, Vp s) := by
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
    (block.continuous_w.mono (Icc_subset_Icc_left hy.1))
    (fun x hx => block.divergence x (Ioo_subset_Ioo_left hy.1 hx))
    (block.integrable_on hy.1 hy.2 le_rfl)
  rw [intervalIntegral.integral_const_mul, block.bottom_w] at ftc
  rw [ftc]
  ring

/-- Pointwise Cauchy-Schwarz at the surface: `‖w y - w 0‖ ^ 2 ≤ q ^ 2 y ∫ ‖Vp‖ ^ 2`. -/
theorem surface_difference_sq_le (block : PoloidalBlock h q Vp Vp' w) (wave : 0 ≤ q) {y : ℝ}
    (hy : y ∈ Icc 0 h) :
    ‖w y - w 0‖ ^ 2 ≤ q ^ 2 * y * ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2 := by
  rw [block.surface_difference hy, norm_I_mul wave, mul_pow]
  have cs := norm_integral_sq_le hy.1 (block.continuous_Vp.mono (Icc_subset_Icc_right hy.2))
  rw [sub_zero] at cs
  have mono : ∫ s in (0 : ℝ)..y, ‖Vp s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Filter.Eventually.of_forall fun s => sq_nonneg ‖Vp s‖)
      (block.intervalIntegrable_sq (hy.1.trans hy.2))
  calc q ^ 2 * ‖∫ s in (0 : ℝ)..y, Vp s‖ ^ 2
      ≤ q ^ 2 * (y * ∫ s in (0 : ℝ)..y, ‖Vp s‖ ^ 2) := by gcongr
    _ ≤ q ^ 2 * (y * ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2) := by gcongr; exact hy.1
    _ = q ^ 2 * y * ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2 := by ring

/-- Bottom Poincare, pointwise: `‖w y‖ ^ 2 ≤ q ^ 2 (h - y) ∫ ‖Vp‖ ^ 2`. -/
theorem bottom_sq_le (block : PoloidalBlock h q Vp Vp' w) (wave : 0 ≤ q) {y : ℝ}
    (hy : y ∈ Icc 0 h) :
    ‖w y‖ ^ 2 ≤ q ^ 2 * (h - y) * ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2 := by
  rw [block.bottom_value hy, norm_neg, norm_I_mul wave, mul_pow]
  have cs := norm_integral_sq_le hy.2 (block.continuous_Vp.mono (Icc_subset_Icc_left hy.1))
  have mono : ∫ s in y..h, ‖Vp s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hy.1 hy.2 le_rfl
      (Filter.Eventually.of_forall fun s => sq_nonneg ‖Vp s‖)
      (block.intervalIntegrable_sq (hy.1.trans hy.2))
  have gap : 0 ≤ h - y := sub_nonneg.mpr hy.2
  calc q ^ 2 * ‖∫ s in y..h, Vp s‖ ^ 2
      ≤ q ^ 2 * ((h - y) * ∫ s in y..h, ‖Vp s‖ ^ 2) := by gcongr
    _ ≤ q ^ 2 * ((h - y) * ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2) := by gcongr
    _ = q ^ 2 * (h - y) * ∫ s in (0 : ℝ)..h, ‖Vp s‖ ^ 2 := by ring

/-- The `θ` split: `‖Vp'‖ ^ 2 ≤ (1 + θ) ‖Vp' - I q w‖ ^ 2 + (1 + 1/θ) q ^ 2 ‖w‖ ^ 2`. -/
theorem derivative_sq_le (wave : 0 ≤ q) {θ : ℝ} (split : 0 < θ) (a b : ℂ) :
    ‖a‖ ^ 2 ≤ (1 + θ) * ‖a - I * q * b‖ ^ 2 + (1 + 1 / θ) * (q ^ 2 * ‖b‖ ^ 2) := by
  have triangle : ‖a‖ ≤ ‖a - I * q * b‖ + ‖I * q * b‖ := by
    simpa using norm_add_le (a - I * q * b) (I * q * b)
  rw [norm_I_mul wave] at triangle
  have squared := pow_le_pow_left₀ (norm_nonneg _) triangle 2
  have young := sq_add_le (x := ‖a - I * q * b‖) (y := q * ‖b‖) split
  rw [mul_pow] at young
  linarith

end PoloidalBlock

/-! Integration by parts against the profile. -/

/-- The shear production after moving `G = -U'` onto `U`. -/
theorem shearProduction_eq {h q : ℝ} {Vp Vp' w : ℝ → ℂ} {U G : ℝ → ℝ}
    (block : PoloidalBlock h q Vp Vp' w) (profile : DriftProfile h U G) (depth : 0 ≤ h)
    (ρ α : ℝ) :
    shearProduction ρ α q h G Vp w =
      -(ρ * (α / q)) * ∫ y in (0 : ℝ)..h, U y * (conj (Vp' y) * (w y - w 0)).re := by
  set f : ℝ → ℝ := fun y => (conj (Vp y) * (w y - w 0)).re
  set f' : ℝ → ℝ := fun y => (conj (Vp' y) * (w y - w 0)).re
  have difference : ContinuousOn (fun y => w y - w 0) (Icc 0 h) :=
    block.continuous_w.sub continuousOn_const
  have cf : ContinuousOn f (Icc 0 h) :=
    Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn block.continuous_Vp).mul difference)
  have cf' : ContinuousOn f' (Icc 0 h) :=
    Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn block.continuous_Vp').mul difference)
  have df : ∀ y ∈ Ioo 0 h, HasDerivAt f (f' y) y := by
    intro y hy
    have product := (block.hasDerivAt_Vp y hy).star.fun_mul ((block.divergence y hy).sub_const (w 0))
    have real : HasDerivAt f (Complex.reCLM (star (Vp' y) * (w y - w 0) +
        star (Vp y) * (I * q * Vp y))) y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y product
    convert real using 1
    simp only [f', Complex.reCLM_apply, Complex.add_re, Complex.star_def]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have ends : (U * f) h - (U * f) 0 = 0 := by
    simp [f, block.bottom_Vp]
  have one : IntervalIntegrable (fun y => -G y * f y) volume 0 h :=
    profile.integrable_G.neg.mul_continuousOn (by rw [uIcc_of_le depth]; exact cf)
  have two : IntervalIntegrable (fun y => U y * f' y) volume 0 h :=
    intervalIntegrable_of_Icc depth (profile.continuous_U.mul cf')
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le depth
    (profile.continuous_U.mul cf) (fun y hy => (profile.shear y hy).fun_mul (df y hy))
    (one.add two)
  rw [intervalIntegral.integral_add one two, ends] at ftc
  have shear : IntervalIntegrable (fun y => (G y : ℂ)) volume 0 h :=
    ⟨profile.integrable_G.1.ofReal, profile.integrable_G.2.ofReal⟩
  have complex : IntervalIntegrable (fun y => conj (Vp y) * (G y : ℂ) * (w 0 - w y)) volume 0 h := by
    refine (shear.continuousOn_mul ?_).mul_continuousOn ?_
    · rw [uIcc_of_le depth]
      exact Complex.continuous_conj.comp_continuousOn block.continuous_Vp
    · rw [uIcc_of_le depth]
      exact continuousOn_const.sub block.continuous_w
  have real := intervalIntegral.intervalIntegral_re complex
  simp only [RCLike.re_to_complex] at real
  have pointwise : (∫ y in (0 : ℝ)..h, (conj (Vp y) * (G y : ℂ) * (w 0 - w y)).re) =
      ∫ y in (0 : ℝ)..h, -G y * f y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have factor : conj (Vp y) * (G y : ℂ) * (w 0 - w y) =
        ((-G y : ℝ) : ℂ) * (conj (Vp y) * (w y - w 0)) := by
      push_cast
      ring
    simp only [factor, Complex.re_ofReal_mul, f]
  unfold shearProduction
  rw [← real, pointwise]
  linear_combination (ρ * (α / q)) * ftc

/-! The bound. -/

private theorem production_pointwise {ρ α q μ e1 θ u F a b x z P y r : ℝ}
    (density : 0 < ρ) (wave : 0 < q) (viscosity : 0 < μ) (weight : 0 < e1) (split : 0 < θ)
    (hF : |F| ≤ a * b) (hbP : b ^ 2 ≤ q ^ 2 * y * P)
    (ha2 : a ^ 2 ≤ (1 + θ) * x + (1 + 1 / θ) * (q ^ 2 * z)) (hz : z ≤ q ^ 2 * r * P) :
    |-(ρ * (α / q)) * (u * F)| ≤
      e1 * (1 + θ) * μ * x + (e1 * (1 + 1 / θ) * μ * q ^ 4 * P * r +
        ρ ^ 2 * α ^ 2 / (4 * e1 * μ) * P * (y * u ^ 2)) := by
  have scale : |-(ρ * (α / q))| = ρ * |α| / q := by
    rw [abs_neg, abs_mul, abs_div, abs_of_pos density, abs_of_pos wave]
    ring
  have product : (ρ * |α| / q * |u| * b) ^ 2 = ρ ^ 2 * α ^ 2 * u ^ 2 * b ^ 2 / q ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, mul_pow, sq_abs, sq_abs]
    ring
  have trace : ρ ^ 2 * α ^ 2 * u ^ 2 * b ^ 2 / q ^ 2 ≤ ρ ^ 2 * α ^ 2 * u ^ 2 * (y * P) := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hbP (by positivity : 0 ≤ ρ ^ 2 * α ^ 2 * u ^ 2)
    nlinarith
  calc |-(ρ * (α / q)) * (u * F)|
      = ρ * |α| / q * (|u| * |F|) := by rw [abs_mul, abs_mul, scale]
    _ ≤ ρ * |α| / q * (|u| * (a * b)) := by gcongr
    _ = (ρ * |α| / q * |u| * b) * a := by ring
    _ ≤ e1 * μ * a ^ 2 + (ρ * |α| / q * |u| * b) ^ 2 / (4 * (e1 * μ)) :=
        young (by positivity)
    _ ≤ e1 * μ * ((1 + θ) * x + (1 + 1 / θ) * (q ^ 2 * (q ^ 2 * r * P))) +
          ρ ^ 2 * α ^ 2 * u ^ 2 * (y * P) / (4 * (e1 * μ)) := by
        rw [product]
        gcongr
        exact ha2.trans (by gcongr)
    _ = e1 * (1 + θ) * μ * x + (e1 * (1 + 1 / θ) * μ * q ^ 4 * P * r +
          ρ ^ 2 * α ^ 2 / (4 * e1 * μ) * P * (y * u ^ 2)) := by
        field_simp
        ring

/-- P1: the drift's shear production on the poloidal block, for every `e1, θ > 0`. -/
theorem poloidal_shear_le {h q α ρ μ ν e1 θ : ℝ} {Vp Vp' w : ℝ → ℂ} {U G : ℝ → ℝ}
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (weight : 0 < e1) (split : 0 < θ)
    (block : PoloidalBlock h q Vp Vp' w) (profile : DriftProfile h U G) :
    |shearProduction ρ α q h G Vp w| ≤
      e1 * (1 + θ) * dissipation μ q h Vp Vp' w +
        (α ^ 2 * profileMoment h U / (2 * e1 * ν) + e1 * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) *
          kinetic ρ h Vp w := by
  set P := ∫ y in (0 : ℝ)..h, ‖Vp y‖ ^ 2
  set X := ∫ y in (0 : ℝ)..h, ‖Vp' y - I * q * w y‖ ^ 2 with hX
  set M := profileMoment h U with hM
  have iP : IntervalIntegrable (fun y => ‖Vp y‖ ^ 2) volume 0 h :=
    block.intervalIntegrable_sq depth.le
  have cX : ContinuousOn (fun y => ‖Vp' y - I * q * w y‖ ^ 2) (Icc 0 h) :=
    (block.continuous_Vp'.sub (continuousOn_const.mul block.continuous_w)).norm.pow 2
  have iX : IntervalIntegrable (fun y => ‖Vp' y - I * q * w y‖ ^ 2) volume 0 h :=
    intervalIntegrable_of_Icc depth.le cX
  have iW : IntervalIntegrable (fun y => ‖w y‖ ^ 2) volume 0 h :=
    intervalIntegrable_of_Icc depth.le (block.continuous_w.norm.pow 2)
  have cM : ContinuousOn (fun y => y * U y ^ 2) (Icc 0 h) :=
    continuousOn_id.mul (profile.continuous_U.pow 2)
  have iM : IntervalIntegrable (fun y => y * U y ^ 2) volume 0 h := intervalIntegrable_of_Icc depth.le cM
  have P0 : 0 ≤ P := intervalIntegral.integral_nonneg depth.le fun _ _ => sq_nonneg _
  have M0 : 0 ≤ M := intervalIntegral.integral_nonneg depth.le fun y hy =>
    mul_nonneg hy.1 (sq_nonneg _)
  have W0 : 0 ≤ ∫ y in (0 : ℝ)..h, ‖w y‖ ^ 2 :=
    intervalIntegral.integral_nonneg depth.le fun _ _ => sq_nonneg _
  have hD : μ * X ≤ dissipation μ q h Vp Vp' w := by
    unfold dissipation
    rw [intervalIntegral.integral_add (iP.const_mul _) iX, intervalIntegral.integral_const_mul]
    have : 0 ≤ μ * (4 * q ^ 2 * P) := by positivity
    linarith
  have hK : ρ * P / 2 ≤ kinetic ρ h Vp w := by
    unfold kinetic
    rw [intervalIntegral.integral_add iP iW]
    nlinarith
  set c1 := e1 * (1 + θ) * μ with hc1
  set c2 := e1 * (1 + 1 / θ) * μ * q ^ 4 * P with hc2
  set c3 := ρ ^ 2 * α ^ 2 / (4 * e1 * μ) * P with hc3
  have i2 : IntervalIntegrable (fun y => c2 * (h - y)) volume 0 h :=
    (intervalIntegral.intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id).const_mul _
  have i3 : IntervalIntegrable (fun y => c3 * (y * U y ^ 2)) volume 0 h := iM.const_mul _
  have value : ∫ y in (0 : ℝ)..h, (c1 * ‖Vp' y - I * q * w y‖ ^ 2 +
      (c2 * (h - y) + c3 * (y * U y ^ 2))) = c1 * X + (c2 * (h ^ 2 / 2) + c3 * M) := by
    rw [intervalIntegral.integral_add (iX.const_mul _) (i2.add i3),
      intervalIntegral.integral_add i2 i3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul, hX, hM, profileMoment]
    ring
  have cU' : ContinuousOn (fun y => U y * (conj (Vp' y) * (w y - w 0)).re) (Icc 0 h) :=
    profile.continuous_U.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn block.continuous_Vp').mul
        (block.continuous_w.sub continuousOn_const)))
  have iAbs : IntervalIntegrable
      (fun y => |-(ρ * (α / q)) * (U y * (conj (Vp' y) * (w y - w 0)).re)|) volume 0 h :=
    intervalIntegrable_of_Icc depth.le (continuousOn_const.mul cU').abs
  have iR : IntervalIntegrable (fun y => c1 * ‖Vp' y - I * q * w y‖ ^ 2 +
      (c2 * (h - y) + c3 * (y * U y ^ 2))) volume 0 h := (iX.const_mul _).add (i2.add i3)
  have pointwise : ∀ y ∈ Icc 0 h,
      |-(ρ * (α / q)) * (U y * (conj (Vp' y) * (w y - w 0)).re)| ≤
        c1 * ‖Vp' y - I * q * w y‖ ^ 2 + (c2 * (h - y) + c3 * (y * U y ^ 2)) := by
    intro y hy
    have hF : |(conj (Vp' y) * (w y - w 0)).re| ≤ ‖Vp' y‖ * ‖w y - w 0‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    have bound := production_pointwise (α := α) (u := U y) (y := y) (r := h - y) density wave viscosity
      weight split hF
      (block.surface_difference_sq_le wave.le hy)
      (PoloidalBlock.derivative_sq_le wave.le split (Vp' y) (w y))
      (block.bottom_sq_le wave.le hy)
    rw [hc1, hc2, hc3]
    linarith
  have total : |∫ y in (0 : ℝ)..h, -(ρ * (α / q)) * (U y * (conj (Vp' y) * (w y - w 0)).re)| ≤
      c1 * X + (c2 * (h ^ 2 / 2) + c3 * M) := by
    rw [← value]
    exact (intervalIntegral.abs_integral_le_integral_abs depth.le).trans
      (intervalIntegral.integral_mono_on depth.le iAbs iR pointwise)
  rw [shearProduction_eq block profile depth.le, ← intervalIntegral.integral_const_mul]
  refine total.trans ?_
  subst kinematic
  have e2 : c2 * (h ^ 2 / 2) = e1 * (1 + 1 / θ) * (μ / ρ) * q ^ 4 * h ^ 2 * (ρ * P / 2) := by
    rw [hc2]
    field_simp
  have e3 : c3 * M = α ^ 2 * M / (2 * e1 * (μ / ρ)) * (ρ * P / 2) := by
    rw [hc3]
    field_simp
    ring
  rw [e2, e3]
  have t1 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ e1 * (1 + θ))
  have t2 := mul_le_mul_of_nonneg_left hK
    (by positivity : 0 ≤ e1 * (1 + 1 / θ) * (μ / ρ) * q ^ 4 * h ^ 2)
  have t3 := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ α ^ 2 * M / (2 * e1 * (μ / ρ)))
  rw [hc1]
  nlinarith

theorem kinetic_nonneg {ρ h : ℝ} (density : 0 ≤ ρ) (depth : 0 ≤ h) (Vp w : ℝ → ℂ) :
    0 ≤ kinetic ρ h Vp w :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg depth fun _ _ => by positivity)

/-- P1 with the profile moment replaced by any upper bound: the profile enters only here. -/
theorem poloidal_shear_le_moment {h q α ρ μ ν e1 θ Mb : ℝ} {Vp Vp' w : ℝ → ℂ} {U G : ℝ → ℝ}
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (weight : 0 < e1) (split : 0 < θ)
    (block : PoloidalBlock h q Vp Vp' w) (profile : DriftProfile h U G)
    (moment : profileMoment h U ≤ Mb) :
    |shearProduction ρ α q h G Vp w| ≤
      e1 * (1 + θ) * dissipation μ q h Vp Vp' w +
        (α ^ 2 * Mb / (2 * e1 * ν) + e1 * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) *
          kinetic ρ h Vp w := by
  refine (poloidal_shear_le depth wave density viscosity kinematic weight split block
    profile).trans ?_
  have energy := kinetic_nonneg density.le depth.le Vp w
  have positive : 0 < ν := by rw [kinematic]; positivity
  have coefficient : α ^ 2 * profileMoment h U / (2 * e1 * ν) ≤ α ^ 2 * Mb / (2 * e1 * ν) := by
    gcongr
  have := mul_le_mul_of_nonneg_right coefficient energy
  nlinarith

/-! Meaning of the kernel's main row. -/

/-- Step-stress bound on the profile moment, `((4 - π)/π) S ^ 2 ν ^ 2 t ^ 2`. Mathlib has no
`erfc`, so `profileMoment ≤ stepMoment` stays a hypothesis of every caller. -/
def stepMoment (S ν t : ℝ) : ℝ := (4 - π) / π * S ^ 2 * ν ^ 2 * t ^ 2

/-- The energy coefficient of the step moment, with `S = τ/μ` and `ν = μ/ρ`. -/
theorem stepMoment_coefficient {α τ t μ ρ ν S e1 : ℝ} (viscosity : 0 < μ) (density : 0 < ρ)
    (kinematic : ν = μ / ρ) (stress : S = τ / μ) (weight : 0 < e1) :
    α ^ 2 * stepMoment S ν t / (2 * e1 * ν) =
      (4 - π) * α ^ 2 * τ ^ 2 * t ^ 2 / (2 * π * e1 * μ * ρ) := by
  subst kinematic stress
  unfold stepMoment
  have := Real.pi_pos
  field_simp

/-- A kernel row `4 πlo e1 μ ρ k ≥ (4 - πlo) α ^ 2 τ ^ 2 t ^ 2` with `0 < πlo ≤ π` bounds the
energy coefficient by `2 k`: `k` is the radius rate. -/
theorem shear_rate_of_check {α τ t μ ρ ν S e1 k πlo : ℝ} (viscosity : 0 < μ) (density : 0 < ρ)
    (kinematic : ν = μ / ρ) (stress : S = τ / μ) (weight : 0 < e1)
    (lower : 0 < πlo) (below : πlo ≤ π)
    (check : (4 - πlo) * α ^ 2 * τ ^ 2 * t ^ 2 ≤ 4 * πlo * e1 * μ * ρ * k) :
    α ^ 2 * stepMoment S ν t / (2 * e1 * ν) ≤ 2 * k := by
  rw [stepMoment_coefficient viscosity density kinematic stress weight,
    div_le_iff₀ (by positivity)]
  have words : 0 ≤ α ^ 2 * τ ^ 2 * t ^ 2 := by positivity
  have scaled := mul_le_mul_of_nonneg_left check Real.pi_pos.le
  have gap : 0 ≤ (π - πlo) * (α ^ 2 * τ ^ 2 * t ^ 2) := mul_nonneg (by linarith) words
  have key : πlo * ((4 - π) * α ^ 2 * τ ^ 2 * t ^ 2) ≤
      πlo * (2 * k * (2 * π * e1 * μ * ρ)) := by
    nlinarith
  exact le_of_mul_le_mul_left key lower

/-- The kernel's word `πlo = 3.141592`, below `π` by `Real.pi_gt_d6`. -/
theorem shear_rate_of_check_d6 {α τ t μ ρ ν S e1 k : ℝ} (viscosity : 0 < μ) (density : 0 < ρ)
    (kinematic : ν = μ / ρ) (stress : S = τ / μ) (weight : 0 < e1)
    (check : (4 - 3.141592) * α ^ 2 * τ ^ 2 * t ^ 2 ≤ 4 * 3.141592 * e1 * μ * ρ * k) :
    α ^ 2 * stepMoment S ν t / (2 * e1 * ν) ≤ 2 * k :=
  shear_rate_of_check viscosity density kinematic stress weight (by norm_num)
    Real.pi_gt_d6.le check

/-- After `e1 (1 + θ) D` here and `e2 D` elsewhere, half of `D` remains. -/
theorem dissipation_split {e1 e2 θ D : ℝ} (budget : e1 * (1 + θ) + e2 ≤ 1 / 2)
    (nonneg : 0 ≤ D) :
    -D + e1 * (1 + θ) * D + e2 * D ≤ -(1 / 2) * D := by
  nlinarith [mul_le_mul_of_nonneg_right budget nonneg]

end

end Navier.Semantics.DriftShearBound

/-- info: 'Navier.Semantics.DriftShearBound.norm_integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.norm_integral_sq_le

/-- info: 'Navier.Semantics.DriftShearBound.PoloidalBlock.intervalIntegrable_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.PoloidalBlock.intervalIntegrable_sq

/-- info: 'Navier.Semantics.DriftShearBound.PoloidalBlock.surface_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.PoloidalBlock.surface_difference

/-- info: 'Navier.Semantics.DriftShearBound.PoloidalBlock.bottom_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.PoloidalBlock.bottom_value

/-- info: 'Navier.Semantics.DriftShearBound.PoloidalBlock.surface_difference_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.PoloidalBlock.surface_difference_sq_le

/-- info: 'Navier.Semantics.DriftShearBound.PoloidalBlock.bottom_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.PoloidalBlock.bottom_sq_le

/-- info: 'Navier.Semantics.DriftShearBound.PoloidalBlock.derivative_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.PoloidalBlock.derivative_sq_le

/-- info: 'Navier.Semantics.DriftShearBound.shearProduction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.shearProduction_eq

/-- info: 'Navier.Semantics.DriftShearBound.poloidal_shear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.poloidal_shear_le

/-- info: 'Navier.Semantics.DriftShearBound.kinetic_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.kinetic_nonneg

/-- info: 'Navier.Semantics.DriftShearBound.poloidal_shear_le_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.poloidal_shear_le_moment

/-- info: 'Navier.Semantics.DriftShearBound.stepMoment_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.stepMoment_coefficient

/-- info: 'Navier.Semantics.DriftShearBound.shear_rate_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.shear_rate_of_check

/-- info: 'Navier.Semantics.DriftShearBound.shear_rate_of_check_d6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.shear_rate_of_check_d6

/-- info: 'Navier.Semantics.DriftShearBound.dissipation_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearBound.dissipation_split
