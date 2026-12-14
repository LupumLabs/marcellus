import Navier.Semantics.FreeSurfaceFiniteFootprint
import Navier.Semantics.FreeSurfaceExposureCovariance

/-! Exposure moments on the actual rectangle window means of `FreeSurfaceFiniteFootprint`.
Fields depending on the first coordinate reduce to one-dimensional window means, and
products of sines reduce to `cosWindow`. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open MeasureTheory Set FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint

set_option autoImplicit false

noncomputable section

/-- The window mean. Lean's integral of a non-integrable field is `0`, so this is a mean only
for fields integrable on `[a, b]`. -/
def lineMean (a b : ℝ) (f : ℝ → ℝ) : ℝ := (b - a)⁻¹ * ∫ x in a..b, f x

/-- A covariance only for fields square integrable on `[a, b]`; `lineCov_admissible` takes
continuity. -/
def lineCov (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  lineMean a b (fun x => f x * g x) - lineMean a b f * lineMean a b g

/-- A variance change only for fields square integrable on `[a, b]`. -/
def lineChange (a b : ℝ) (r s : ℝ → ℝ) : ℝ := 2 * lineCov a b r s + lineCov a b s s

/-- A field varying along the first horizontal coordinate only. -/
def lift (f : ℝ → ℝ) : Horizontal → ℝ := fun x => f (x 0)

/-- A covariance only for fields square integrable on the window; `windowCov_admissible`
takes continuity, which `Rectangle.mean_add` needs for the iterated integrals. -/
def windowCov (R : Rectangle) (f g : Horizontal → ℝ) : ℝ :=
  R.mean (fun x => f x * g x) - R.mean f * R.mean g

/-- A variance change only for fields square integrable on the window (`windowChange_eq`). -/
def windowChange (R : Rectangle) (r s : Horizontal → ℝ) : ℝ :=
  2 * windowCov R r s + windowCov R s s

/-- An identity of the integrals, not of a variance. -/
theorem mean_lift (R : Rectangle) (f : ℝ → ℝ) :
    R.mean (lift f) = lineMean (R.lower 0) (R.upper 0) f := by
  have hy : R.upper 1 - R.lower 1 ≠ 0 := (sub_pos.mpr (R.positive 1)).ne'
  have inner (u : ℝ) : (R.upper 1 - R.lower 1)⁻¹ * ∫ _ in R.lower 1..R.upper 1, f u = f u := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  simp only [Rectangle.mean, lift, Matrix.cons_val_zero, inner, lineMean]

/-- An identity of the integrals, not of a variance. -/
theorem windowChange_lift (R : Rectangle) (r s : ℝ → ℝ) :
    windowChange R (lift r) (lift s) = lineChange (R.lower 0) (R.upper 0) r s := by
  have hp (f g : ℝ → ℝ) : (fun x => lift f x * lift g x) = lift (fun u => f u * g u) := rfl
  simp only [windowChange, windowCov, hp, mean_lift, lineChange, lineCov]

/-- An identity of the integrals, not of a variance. -/
theorem windowCov_lift (R : Rectangle) (f g : ℝ → ℝ) :
    windowCov R (lift f) (lift g) = lineCov (R.lower 0) (R.upper 0) f g := by
  have hp : (fun x => lift f x * lift g x) = lift (fun u => f u * g u) := rfl
  simp only [windowCov, hp, mean_lift, lineCov]

/-- On a rectangle, `V(r + s) - V(r) = 2 m + t` for continuous fields. -/
theorem windowChange_eq (R : Rectangle) {r s : Horizontal → ℝ} (hr : Continuous r)
    (hs : Continuous s) :
    windowCov R (r + s) (r + s) - windowCov R r r = windowChange R r s := by
  have hsq : (fun x => (r + s) x * (r + s) x) =
      ((fun x => r x * r x) + (2 : ℝ) • (fun x => r x * s x)) + (fun x => s x * s x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have crr : Continuous (fun x => r x * r x) := hr.mul hr
  have crs : Continuous (fun x => r x * s x) := hr.mul hs
  have css : Continuous (fun x => s x * s x) := hs.mul hs
  have crs2 : Continuous ((2 : ℝ) • fun x => r x * s x) := crs.const_smul (2 : ℝ)
  rw [windowCov, windowCov, windowChange, windowCov, windowCov, hsq,
    R.mean_add (f := (fun x => r x * r x) + (2 : ℝ) • fun x => r x * s x)
      (g := fun x => s x * s x) (crr.add crs2) css,
    R.mean_add (f := fun x => r x * r x) (g := (2 : ℝ) • fun x => r x * s x) crr crs2,
    R.mean_smul, R.mean_add hr hs]
  ring

/-! ### Window moments of continuous fields are admissible -/

theorem window_mean_nonneg (R : Rectangle) {f : Horizontal → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ R.mean f := by
  have h0 : 0 ≤ (R.upper 0 - R.lower 0)⁻¹ := inv_nonneg.mpr (sub_pos.mpr (R.positive 0)).le
  have h1 : 0 ≤ (R.upper 1 - R.lower 1)⁻¹ := inv_nonneg.mpr (sub_pos.mpr (R.positive 1)).le
  unfold Rectangle.mean
  refine mul_nonneg h0 (intervalIntegral.integral_nonneg (R.positive 0).le fun u _ => ?_)
  exact mul_nonneg h1 (intervalIntegral.integral_nonneg (R.positive 1).le fun v _ => h _)

theorem window_mean_combo (R : Rectangle) {f g k : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : Continuous k) (a b c : ℝ) :
    R.mean (fun x => a * f x + b * g x + c * k x) = a * R.mean f + b * R.mean g + c * R.mean k := by
  have hfun : (fun x => a * f x + b * g x + c * k x) = (a • f + b • g) + c • k := by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha : Continuous (a • f) := hf.const_smul a
  have hb : Continuous (b • g) := hg.const_smul b
  have hc : Continuous (c • k) := hk.const_smul c
  rw [hfun, R.mean_add (f := a • f + b • g) (g := c • k) (ha.add hb) hc,
    R.mean_add (f := a • f) (g := b • g) ha hb, R.mean_smul, R.mean_smul, R.mean_smul]

theorem windowCov_self_eq (R : Rectangle) {f : Horizontal → ℝ} (hf : Continuous f) :
    windowCov R f f = R.mean (fun x => (f x - R.mean f) ^ 2) := by
  have hfun : (fun x => (f x - R.mean f) ^ 2) =
      fun x => 1 * (f x * f x) + (-2 * R.mean f) * f x + R.mean f ^ 2 * (fun _ => (1 : ℝ)) x := by
    funext x; ring
  rw [hfun, window_mean_combo R (f := fun x => f x * f x) (hf.mul hf) hf continuous_const,
    R.mean_const, windowCov]
  ring

theorem windowCov_self_nonneg (R : Rectangle) {f : Horizontal → ℝ} (hf : Continuous f) :
    0 ≤ windowCov R f f := by
  rw [windowCov_self_eq R hf]
  exact window_mean_nonneg R fun x => sq_nonneg _

theorem windowCov_combo (R : Rectangle) {r s : Horizontal → ℝ} (hr : Continuous r)
    (hs : Continuous s) (c : ℝ) :
    windowCov R (fun x => c * r x + s x) (fun x => c * r x + s x) =
      c ^ 2 * windowCov R r r + 2 * c * windowCov R r s + windowCov R s s := by
  have hsq : (fun x => (c * r x + s x) * (c * r x + s x)) =
      fun x => c ^ 2 * (r x * r x) + (2 * c) * (r x * s x) + 1 * (s x * s x) := by
    funext x; ring
  have hlin : (fun x => c * r x + s x) = fun x => c * r x + 1 * s x + 0 * (fun _ => (0 : ℝ)) x := by
    funext x; ring
  have hm : R.mean (fun x => c * r x + s x) = c * R.mean r + R.mean s := by
    rw [hlin, window_mean_combo R hr hs continuous_const]; ring
  rw [windowCov, hsq, window_mean_combo R (f := fun x => r x * r x) (g := fun x => r x * s x)
    (k := fun x => s x * s x) (hr.mul hr) (hr.mul hs) (hs.mul hs), hm, windowCov,
    windowCov, windowCov]
  ring

/-- Continuous fields give an admissible triple, so window moments are a source. -/
theorem windowCov_admissible (R : Rectangle) {r s : Horizontal → ℝ} (hr : Continuous r)
    (hs : Continuous s) :
    Admissible (windowCov R r r) (windowCov R s s) (windowCov R r s) := by
  refine ⟨windowCov_self_nonneg R hr, windowCov_self_nonneg R hs, ?_⟩
  have quadratic : ∀ x : ℝ,
      0 ≤ windowCov R r r * (x * x) + 2 * windowCov R r s * x + windowCov R s s := by
    intro x
    have h := windowCov_self_nonneg R ((continuous_const.mul hr).add hs) (f := fun y => x * r y + s y)
    rw [windowCov_combo R hr hs] at h
    linarith
  have hd := discrim_le_zero quadratic
  rw [discrim] at hd
  nlinarith

/-- The unit-height rectangle over `[a, b]`. -/
def lineRectangle {a b : ℝ} (hab : a < b) : Rectangle where
  lower := ![a, 0]
  upper := ![b, 1]
  positive i := by fin_cases i <;> simp [hab]

theorem lineCov_admissible {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Admissible (lineCov a b f f) (lineCov a b g g) (lineCov a b f g) := by
  have h := windowCov_admissible (lineRectangle hab) (r := lift f) (s := lift g)
    (hf.comp (continuous_apply 0)) (hg.comp (continuous_apply 0))
  simp only [windowCov_lift] at h
  exact h

/-! ### One-dimensional trigonometric window means -/

theorem lineMean_cos (k : ℤ) (a b : ℝ) :
    lineMean a b (fun x => Real.cos ((k : ℝ) * x)) = cosWindow k a b := rfl

theorem lineMean_sin_mul (c : ℝ) (k : ℤ) (a b : ℝ) :
    lineMean a b (fun x => c * Real.sin ((k : ℝ) * x)) = c * sinWindow k a b := by
  simp only [lineMean, sinWindow, intervalIntegral.integral_const_mul]
  ring

/-- Window mean of `c₀ + c₁ cos(k₁ x) + c₂ cos(k₂ x)`. -/
theorem lineMean_cos_combo {a b : ℝ} (hab : a < b) (c₀ c₁ c₂ : ℝ) (k₁ k₂ : ℤ) :
    lineMean a b (fun x => c₀ + c₁ * Real.cos ((k₁ : ℝ) * x) + c₂ * Real.cos ((k₂ : ℝ) * x)) =
      c₀ + c₁ * cosWindow k₁ a b + c₂ * cosWindow k₂ a b := by
  have hc (c : ℝ) (k : ℤ) : IntervalIntegrable (fun x => c * Real.cos ((k : ℝ) * x)) volume a b :=
    (by fun_prop : Continuous fun x => c * Real.cos ((k : ℝ) * x)).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : ℝ => c₀) volume a b := intervalIntegrable_const
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [lineMean, cosWindow]
  rw [intervalIntegral.integral_add (h0.add (hc c₁ k₁)) (hc c₂ k₂),
    intervalIntegral.integral_add h0 (hc c₁ k₁), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, smul_eq_mul]
  field_simp

theorem sin_mul_sin (p q : ℝ) :
    Real.sin p * Real.sin q = Real.cos (p - q) / 2 - Real.cos (p + q) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem sinWindow_symm (n : ℤ) (a : ℝ) : sinWindow n (-a) a = 0 := by
  by_cases hn : n = 0
  · rw [hn, sinWindow_zero]
  · rw [sinWindow_nonzero n hn, mul_neg, Real.cos_neg, sub_self, zero_div]

theorem cosWindow_period (n : ℤ) (hn : n ≠ 0) : cosWindow n 0 (2 * Real.pi) = 0 := by
  rw [cosWindow_nonzero n hn, mul_zero, Real.sin_zero, sub_zero,
    show (n : ℝ) * (2 * Real.pi) = (2 * n : ℤ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi, zero_div]

theorem sinWindow_period (n : ℤ) : sinWindow n 0 (2 * Real.pi) = 0 := by
  by_cases hn : n = 0
  · rw [hn, sinWindow_zero]
  · rw [sinWindow_nonzero n hn, mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi, sub_self,
      zero_div]

theorem cosWindow_neg (n : ℤ) (a b : ℝ) : cosWindow (-n) a b = cosWindow n a b := by
  simp only [cosWindow, Int.cast_neg, neg_mul, Real.cos_neg]

/-- The single-wave profile `c sin(k u)`. -/
def sinProfile (c : ℝ) (k : ℤ) : ℝ → ℝ := fun u => c * Real.sin ((k : ℝ) * u)

theorem sinProfile_continuous (c : ℝ) (k : ℤ) : Continuous (sinProfile c k) := by
  unfold sinProfile
  fun_prop

theorem lineMean_sinProfile (c : ℝ) (k : ℤ) (a b : ℝ) :
    lineMean a b (sinProfile c k) = c * sinWindow k a b :=
  lineMean_sin_mul c k a b

theorem lineMean_sinProfile_mul {a b : ℝ} (hab : a < b) (c d : ℝ) (j k : ℤ) :
    lineMean a b (fun u => sinProfile c j u * sinProfile d k u) =
      c * d / 2 * cosWindow (j - k) a b - c * d / 2 * cosWindow (j + k) a b := by
  have h : (fun u => sinProfile c j u * sinProfile d k u) = fun u =>
      0 + c * d / 2 * Real.cos (((j - k : ℤ) : ℝ) * u) +
        -(c * d / 2) * Real.cos (((j + k : ℤ) : ℝ) * u) := by
    funext u
    have hm : ((j - k : ℤ) : ℝ) * u = (j : ℝ) * u - (k : ℝ) * u := by push_cast; ring
    have hp : ((j + k : ℤ) : ℝ) * u = (j : ℝ) * u + (k : ℝ) * u := by push_cast; ring
    simp only [sinProfile]
    rw [hm, hp, show c * Real.sin ((j : ℝ) * u) * (d * Real.sin ((k : ℝ) * u)) =
      c * d * (Real.sin ((j : ℝ) * u) * Real.sin ((k : ℝ) * u)) by ring, sin_mul_sin]
    ring
  rw [h, lineMean_cos_combo hab]
  ring

theorem lineCov_sinProfile {a b : ℝ} (hab : a < b) (c d : ℝ) (j k : ℤ) :
    lineCov a b (sinProfile c j) (sinProfile d k) =
      c * d / 2 * cosWindow (j - k) a b - c * d / 2 * cosWindow (j + k) a b -
        c * d * (sinWindow j a b * sinWindow k a b) := by
  rw [lineCov, lineMean_sinProfile_mul hab, lineMean_sinProfile, lineMean_sinProfile]
  ring

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.mean_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.mean_lift

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.windowChange_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.windowChange_lift

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_lift

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.windowChange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.windowChange_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.window_mean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.window_mean_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.window_mean_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.window_mean_combo

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_self_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_self_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_self_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_combo

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.windowCov_admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lineCov_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lineCov_admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_cos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_sin_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_sin_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_cos_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_cos_combo

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sin_mul_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sin_mul_sin

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sinWindow_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sinWindow_symm

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cosWindow_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cosWindow_period

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sinWindow_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sinWindow_period

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cosWindow_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cosWindow_neg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sinProfile_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sinProfile_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_sinProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_sinProfile

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_sinProfile_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lineMean_sinProfile_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lineCov_sinProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lineCov_sinProfile
