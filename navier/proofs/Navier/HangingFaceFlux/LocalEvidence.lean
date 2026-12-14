import Navier.HangingFaceFlux.Counterexamples
import Navier.HangingFaceFlux.RowVolume
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Polynomial.Fourier

/-! A displaced harmonic quartic with five zero true means and zero ancestor cubic.
The pressure field is expressed in physical coordinates relative to the leaf face. -/

namespace Navier.HangingFaceFlux.LocalEvidence

noncomputable section

open scoped ContDiff

abbrev Field := ℝ → ℝ → ℝ

/-- Physical five-mean observation on the five-cell patch for a general field. -/
def observedMeans (p : Field) : FiveMeans ℝ :=
  onFiveSquares (1/8) fun a b c d =>
    (∫ y in c..d, ∫ x in a..b, p x y) / ((b-a)*(d-c))

/-- Face-average flux at unit conductivity on the actual upper segment. -/
def sharp (p : Field) : ℝ :=
  (∫ y in (0:ℝ)..(1/8), -deriv (fun x => p x y) 0) / (1/8)

/-- Third Taylor coefficients of the cosine and sine cubics for a harmonic germ.
The sine cubic is 3x²y-y³, hence the minus sign on the vertical slice. -/
def cubicAt (p : Field) (a b : ℝ) : ℝ × ℝ :=
  (deriv (deriv (deriv (fun x => p x b))) a / 6,
    -deriv (deriv (deriv (fun y => p a y))) b / 6)

def load (p : Field) (x y : ℝ) : ℝ :=
  -(deriv (deriv (fun s => p s y)) x + deriv (deriv (fun s => p x s)) y)

private def cpoly (a b c d x : ℝ) : ℝ := a + b*x + c*x^2 + d*x^3

private def pint (a b c d l r : ℝ) : ℝ :=
  a*(r-l) + b*((r^2-l^2)/2) + c*((r^3-l^3)/3) + d*((r^4-l^4)/4)

private theorem int_cpoly (a b c d l r : ℝ) :
    (∫ x in l..r, cpoly a b c d x) = pint a b c d l r := by
  unfold cpoly pint
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  norm_num
  ring

private theorem deriv_cpoly (t a b c d : ℝ) :
    deriv (fun x => t * cpoly a b c d x) = fun x => t * cpoly b (2*c) (3*d) 0 x := by
  funext x
  have hd := (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)
  have hs := ((hd.add (((hasDerivAt_id x).pow 2).const_mul c)).add
    (((hasDerivAt_id x).pow 3).const_mul d)).const_mul t
  exact hs.deriv.trans (by norm_num [cpoly, id]; left; ring)

private theorem deriv_cpoly' (a b c d : ℝ) :
    deriv (cpoly a b c d) = cpoly b (2*c) (3*d) 0 := by
  simpa using deriv_cpoly 1 a b c d

/-- The two mean-null harmonic cubics and the sine quartic on the physical
leaf of spacing 1/8. The parameters are their homogeneous coefficients at the
leaf face origin. The lower terms annul the five true means. -/
def profile (A B T : ℝ) (x y : ℝ) : ℝ :=
  cpoly (cpoly (3*A/2048) (5*B/128 + 3*T/256) (3*A/32) (-B) y)
    (cpoly (-A/64) (-3*B/4 - 3*T/16) (-3*A) (-4*T) y)
    (cpoly (-3*A/32) (3*B) 0 0 y) (cpoly A (4*T) 0 0 y) x

private theorem profile_y (A B T x : ℝ) :
    profile A B T x = fun y => cpoly
      (cpoly (3*A/2048) (-A/64) (-3*A/32) A x)
      (cpoly (5*B/128 + 3*T/256) (-3*B/4 - 3*T/16) (3*B) (4*T) x)
      (cpoly (3*A/32) (-3*A) 0 0 x) (cpoly (-B) (-4*T) 0 0 x) y := by
  funext y
  unfold profile cpoly
  ring

private theorem profile_box (A B T a b c d : ℝ) :
    (∫ y in c..d, ∫ x in a..b, profile A B T x y) =
      pint (3*A/2048) (5*B/128 + 3*T/256) (3*A/32) (-B) c d * (b-a) +
      pint (-A/64) (-3*B/4 - 3*T/16) (-3*A) (-4*T) c d * ((b^2-a^2)/2) +
      pint (-3*A/32) (3*B) 0 0 c d * ((b^3-a^3)/3) +
      pint A (4*T) 0 0 c d * ((b^4-a^4)/4) := by
  simp only [profile, int_cpoly]
  unfold pint
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by unfold cpoly; fun_prop) _ _
  simp only [intervalIntegral.integral_mul_const, int_cpoly, pint]

theorem profile_means (A B T : ℝ) : observedMeans (profile A B T) = zeroMeans := by
  unfold observedMeans onFiveSquares zeroMeans
  congr 1 <;> norm_num [profile_box, pint] <;> ring

theorem profile_sharp (A B T : ℝ) :
    sharp (profile A B T) = (1/8:ℝ)^2 * (2*A+3*B) + 7*(1/8:ℝ)^3*T := by
  unfold sharp profile
  have atZero (a b c d : ℝ) : cpoly a b c d 0 = a := by simp [cpoly]
  simp only [deriv_cpoly', atZero, intervalIntegral.integral_neg, int_cpoly]
  unfold pint
  ring

theorem profile_cubic (A B T a b : ℝ) :
    cubicAt (profile A B T) a b = (A + 4*T*b, B + 4*T*a) := by
  unfold cubicAt
  rw [show (fun y => profile A B T a y) = _ from profile_y A B T a]
  simp only [profile, deriv_cpoly']
  congr 1 <;> unfold cpoly <;> ring

theorem profile_load (A B T x y : ℝ) : load (profile A B T) x y = 0 := by
  unfold load
  rw [show (fun s => profile A B T x s) = _ from profile_y A B T x]
  simp only [profile, deriv_cpoly']
  unfold cpoly
  ring

/-- Im((x+1/4+i(y+3/8))⁴) minus its harmonic quadratic interpolant. -/
def quartic (t : ℝ) : Field := profile (3*t/2) t t

/-- The root square has side one. Two northeast children, followed by the west
midpoint of the second child (side 1/4), give this leaf displacement. -/
theorem depthTwo_geometry :
    ((1:ℝ)/4 + (1/2:ℝ)/4 - (1/4:ℝ)/2, (1:ℝ)/4 + (1/2:ℝ)/4) =
      (1/4, 3/8) ∧ (1/4:ℝ)/2 = 1/8 := by
  norm_num

private def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 3/2, by norm_num, by norm_num⟩

/-- Multiply by smooth cutoffs equal to one for `|x|, |y| ≤ 1` and zero when
either coordinate has magnitude at least `3/2`. -/
def localize (p : Field) (x y : ℝ) : ℝ := cutoff x * cutoff y * p x y

def localized (t : ℝ) : Field := localize (quartic t)

private theorem cutoff_one {x : ℝ} (hx : |x| < 1) : cutoff x = 1 :=
  cutoff.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, cutoff] using hx.le)

private theorem cutoff_one_near {x : ℝ} (hx : |x| < 1) :
    cutoff.toFun =ᶠ[nhds x] (fun _ => 1) :=
  cutoff.eventuallyEq_one_of_mem_ball (by simpa [Metric.mem_ball, Real.dist_eq, cutoff] using hx)

private theorem localize_x (p : Field) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    (fun s => localize p s y) =ᶠ[nhds x] (fun s => p s y) := by
  filter_upwards [cutoff_one_near hx] with s hs
  change cutoff s = 1 at hs
  simp [localize, hs, cutoff_one hy]

private theorem localize_y (p : Field) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    localize p x =ᶠ[nhds y] p x := by
  filter_upwards [cutoff_one_near hy] with s hs
  change cutoff s = 1 at hs
  simp [localize, cutoff_one hx, hs]

private theorem patch_box (p : Field) (a b c d : ℝ) (ha : -1 < a) (hab : a ≤ b) (hb : b < 1)
    (hc : -1 < c) (hcd : c ≤ d) (hd : d < 1) :
    (∫ y in c..d, ∫ x in a..b, localize p x y) =
      ∫ y in c..d, ∫ x in a..b, p x y := by
  apply intervalIntegral.integral_congr
  intro y hy
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  rw [Set.uIcc_of_le hcd] at hy
  exact (localize_x p (abs_lt.mpr ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩)
    (abs_lt.mpr ⟨hc.trans_le hy.1, hy.2.trans_lt hd⟩)).eq_of_nhds

theorem localize_means (p : Field) : observedMeans (localize p) = observedMeans p := by
  unfold observedMeans onFiveSquares
  congr 1 <;> dsimp only <;> congr 1 <;> apply patch_box <;> norm_num

theorem localize_sharp (p : Field) : sharp (localize p) = sharp p := by
  unfold sharp
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (by norm_num)] at hy
  dsimp only
  rw [(localize_x p (by norm_num : |(0:ℝ)| < 1)
    (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).deriv_eq]

theorem localize_cubic (p : Field) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    cubicAt (localize p) x y = cubicAt p x y := by
  unfold cubicAt
  rw [(localize_x p hx hy).deriv.deriv.deriv_eq, (localize_y p hx hy).deriv.deriv.deriv_eq]

theorem localize_load (p : Field) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    load (localize p) x y = load p x y := by
  unfold load
  rw [(localize_x p hx hy).deriv.deriv_eq, (localize_y p hx hy).deriv.deriv_eq]

/-- The verifier receives five actual means and the local zero source with
a fixed exterior trace. No remote source values are included. -/
structure ZeroLocalData (p : Field) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => p z.1 z.2)
  exterior : ∀ x y, 3/2 ≤ |x| ∨ 3/2 ≤ |y| → p x y = 0
  localSource : ∀ x y, |x| < 1 → |y| < 1 → load p x y = 0
  means : observedMeans p = zeroMeans

/-- Additional observations at the displaced ancestor center. -/
structure ZeroReceipt (p : Field) : Prop extends ZeroLocalData p where
  ancestorCubic : cubicAt p (-1/4) (-3/8) = (0, 0)

private theorem localize_data (p : Field)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => p z.1 z.2))
    (hl : ∀ x y, load p x y = 0) (hm : observedMeans p = zeroMeans) : ZeroLocalData (localize p) where
  smooth := by
    have hc : ContDiff ℝ ∞ (fun x : ℝ => cutoff x) := cutoff.contDiff
    exact ((hc.comp contDiff_fst).mul (hc.comp contDiff_snd)).mul hs
  exterior := by
    intro x y hp
    have hz {s : ℝ} (h : 3/2 ≤ |s|) : cutoff s = 0 :=
      cutoff.zero_of_le_dist (by simpa [Real.dist_eq, cutoff] using h)
    rcases hp with hx | hy
    · simp [localize, hz hx]
    · simp [localize, hz hy]
  localSource := fun x y hx hy => (localize_load p hx hy).trans (hl x y)
  means := (localize_means p).trans hm

theorem localized_receipt (t : ℝ) : ZeroReceipt (localized t) where
  toZeroLocalData := localize_data _ (by unfold quartic profile cpoly; fun_prop) (profile_load _ _ _) (profile_means ..)
  ancestorCubic := by
    rw [localized, localize_cubic _ (by norm_num) (by norm_num), quartic, profile_cubic]
    congr 1 <;> ring

/-- Both signs occur under the same receipt. The magnitude is (55/8) h² at
h = 1/8. The two germs have opposite, nonzero cubic data at the leaf itself. -/
theorem displaced_ancestor_opposite :
    ∃ p q : Field, ZeroReceipt p ∧ ZeroReceipt q ∧
      sharp p = -(55/512) ∧ sharp q = 55/512 ∧
      cubicAt p 0 0 = (-3/2, -1) ∧ cubicAt q 0 0 = (3/2, 1) := by
  refine ⟨localized (-1), localized 1, localized_receipt _, localized_receipt _, ?_⟩
  simp only [localized, localize_sharp, quartic, profile_sharp, localize_cubic _ (by norm_num : |(0:ℝ)| < 1)
    (by norm_num : |(0:ℝ)| < 1), profile_cubic]
  norm_num

/-- Every real-valued target is compatible in this information class. Scaling
is unrestricted because the receipt includes no numerical energy budget. -/
theorem zeroReceipt_realizes (target : ℝ) : ∃ p, ZeroReceipt p ∧ sharp p = target := by
  refine ⟨localized (target * (512/55)), localized_receipt _, ?_⟩
  rw [localized, localize_sharp, quartic, profile_sharp]
  ring

/-- A correctly centered exact cubic alone still leaves opposite signs, with
identical true means, local zero source and homogeneous exterior trace. -/
theorem centered_cubic_opposite :
    ∃ p q : Field, ZeroLocalData p ∧ ZeroLocalData q ∧
      cubicAt p 0 0 = (0,0) ∧ cubicAt q 0 0 = (0,0) ∧
      sharp p = -(7/512) ∧ sharp q = 7/512 := by
  have data (t : ℝ) := localize_data (profile 0 0 t) (by unfold profile cpoly; fun_prop)
    (profile_load _ _ _) (profile_means ..)
  refine ⟨localize (profile 0 0 (-1)), localize (profile 0 0 1), data _, data _, ?_⟩
  simp only [localize_sharp, profile_sharp, localize_cubic _ (by norm_num : |(0:ℝ)| < 1)
    (by norm_num : |(0:ℝ)| < 1), profile_cubic]
  norm_num

/-- Exact signed correction for this three-parameter class. Translation from
the ancestor uses the quartic coefficient twice, and the sharp row has its own
quartic remainder even after the two leaf cubics are known. -/
theorem translated_cubic_quartic_readout (A B T : ℝ) :
    let p := localize (profile A B T)
    let c := cubicAt p (-1/4) (-3/8)
    sharp p = (1/8:ℝ)^2 * (2*(c.1+3*T/2) + 3*(c.2+T)) + 7*(1/8:ℝ)^3*T := by
  dsimp only
  rw [localize_sharp, profile_sharp, localize_cubic _ (by norm_num) (by norm_num), profile_cubic]
  ring


section Fourier

open scoped Real ComplexConjugate Polynomial
open MeasureTheory AddCircle

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem realTrace_third (P : ℂ[X]) :
    fourierCoeff (fun θ : AddCircle (2*Real.pi) => ((P.toAddCircle θ).re : ℂ)) 3 =
      P.coeff 3 / 2 := by
  let f : AddCircle (2*Real.pi) → ℂ := P.toAddCircle
  have hf : Integrable f haarAddCircle := Polynomial.toAddCircle.integrable P
  have hc : Continuous (fun θ => conj (f θ)) := by dsimp [f]; fun_prop
  have hi : Integrable (fun θ => conj (f θ)) haarAddCircle := by
    simpa using hc.continuousOn.integrableOn_compact (μ := haarAddCircle) isCompact_univ
  have split : (fun θ => ((f θ).re : ℂ)) = (1/2:ℂ) • (f + fun θ => conj (f θ)) := by
    funext θ
    change _ = (1/2:ℂ)*(f θ + conj (f θ))
    rw [Complex.add_conj]
    push_cast
    ring
  have conjCoeff : fourierCoeff (fun θ => conj (f θ)) 3 = conj (fourierCoeff f (-3)) := by
    rw [fourierCoeff, fourierCoeff, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with θ
    simp only [smul_eq_mul, neg_neg, map_mul, ← fourier_neg]
  change fourierCoeff (fun θ => ((f θ).re : ℂ)) 3 = _
  rw [split, fourierCoeff.const_smul, fourierCoeff.add hf hi, Pi.add_apply, conjCoeff]
  change (1/2:ℂ) * (fourierCoeff P.toAddCircle 3 + conj (fourierCoeff P.toAddCircle (-3))) = _
  rw [P.fourierCoeff_toAddCircle_eq_zero_of_lt_zero (-3) (by decide),
    show fourierCoeff P.toAddCircle (3:ℤ) = P.coeff 3 from P.fourierCoeff_toAddCircle_natCast 3]
  simp
  ring

/-- Actual normalized third Fourier coefficient of the real pressure on a circle. -/
def circleThird (p : Field) (a b r : ℝ) : ℂ :=
  fourierCoeff (fun θ : AddCircle (2*Real.pi) =>
    (p (a + r*(θ.toCircle : ℂ).re) (b + r*(θ.toCircle : ℂ).im) : ℂ)) 3

private theorem noThird (p : Field) (a b r : ℝ) (c₁ c₂ c₄ : ℂ)
    (representation : ∀ θ : AddCircle (2*Real.pi), let z : ℂ := θ.toCircle
      p (a+r*z.re) (b+r*z.im) = (c₁*z + c₂*z^2 + c₄*z^4).re) :
    circleThird p a b r = 0 := by
  let P : ℂ[X] := Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₂ * Polynomial.X^2 + Polynomial.C c₄ * Polynomial.X^4
  have value (θ : AddCircle (2*Real.pi)) : P.toAddCircle θ =
      c₁*(θ.toCircle:ℂ) + c₂*(θ.toCircle:ℂ)^2 + c₄*(θ.toCircle:ℂ)^4 := by
    simp [P, Polynomial.toAddCircle]
  have agreement : (fun θ : AddCircle (2*Real.pi) =>
      (p (a+r*(θ.toCircle:ℂ).re) (b+r*(θ.toCircle:ℂ).im) : ℂ)) =
        fun θ => ((P.toAddCircle θ).re : ℂ) := by
    funext θ
    rw [value, representation θ]
  rw [circleThird, agreement, realTrace_third]
  norm_num [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private theorem coord_inside {a r v : ℝ} (ha : |a| + |r| < 1) (hv : |v| ≤ 1) :
    |a+r*v| < 1 := by
  calc
    _ ≤ |a| + |r*v| := abs_add_le _ _
    _ ≤ |a| + |r| := by rw [abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hv
    _ < 1 := ha

theorem displaced_circleThird_zero (t r : ℝ) (hr : |r| ≤ 1/2) :
    circleThird (localized t) (-1/4) (-3/8) r = 0 := by
  apply noThird _ _ _ _ ⟨69*t*r/128, 69*t*r/128⟩ ⟨-81*t*r^2/64, 0⟩ ⟨0, -t*r^4⟩
  intro θ
  let z : ℂ := θ.toCircle
  have hx : |(-1/4:ℝ)+r*z.re| < 1 := coord_inside (by norm_num; linarith)
    (by simpa [z] using Complex.abs_re_le_norm z)
  have hy : |(-3/8:ℝ)+r*z.im| < 1 := coord_inside (by norm_num; linarith)
    (by simpa [z] using Complex.abs_im_le_norm z)
  change localize (quartic t) _ _ = _
  rw [(localize_x _ hx hy).eq_of_nhds]
  norm_num [quartic, profile, cpoly, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem centered_circleThird_zero (t r : ℝ) (hr : |r| ≤ 1/2) :
    circleThird (localize (profile 0 0 t)) 0 0 r = 0 := by
  apply noThird _ _ _ _ ⟨0, -3*t*r/256⟩ ⟨0, 3*t*r^2/32⟩ ⟨0, -t*r^4⟩
  intro θ
  let z : ℂ := θ.toCircle
  have hx : |0+r*z.re| < 1 := coord_inside (by simpa using hr.trans_lt (by norm_num))
    (by simpa [z] using Complex.abs_re_le_norm z)
  have hy : |0+r*z.im| < 1 := coord_inside (by simpa using hr.trans_lt (by norm_num))
    (by simpa [z] using Complex.abs_im_le_norm z)
  change localize (profile 0 0 t) _ _ = _
  rw [(localize_x _ hx hy).eq_of_nhds]
  norm_num [profile, cpoly, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- Even an exact circular Fourier measurement on every concentric radius up
to 1/2 leaves every sharp value compatible with this ancestor receipt. -/
theorem ancestor_angular_realizes (target : ℝ) :
    ∃ p, ZeroReceipt p ∧
      (∀ r : ℝ, |r| ≤ 1/2 → circleThird p (-1/4) (-3/8) r = 0) ∧ sharp p = target := by
  let t := target * (512/55)
  refine ⟨localized t, localized_receipt t, displaced_circleThird_zero t, ?_⟩
  rw [localized, localize_sharp, quartic, profile_sharp]
  dsimp [t]
  ring

/-- At the leaf the unmeasured quartic also permits every sharp value.
Both Taylor and actual circular Fourier cubic coefficients are supplied. -/
theorem centered_angular_realizes (target : ℝ) :
    ∃ p, ZeroLocalData p ∧ cubicAt p 0 0 = (0,0) ∧
      (∀ r : ℝ, |r| ≤ 1/2 → circleThird p 0 0 r = 0) ∧ sharp p = target := by
  let t := target * (512/7)
  refine ⟨localize (profile 0 0 t), localize_data _ (by unfold profile cpoly; fun_prop)
    (profile_load _ _ _) (profile_means ..), ?_, centered_circleThird_zero t, ?_⟩
  · rw [localize_cubic _ (by norm_num) (by norm_num), profile_cubic]
    simp
  · rw [localize_sharp, profile_sharp]
    dsimp [t]
    ring

end Fourier


/-- The complex-plane coordinate representation used by the volume theorem. -/
def plane (p : Field) (z : ℂ) : ℝ := p z.re z.im

theorem observedMeans_eq_pressureMeans (p : Field) :
    observedMeans p = pressureMeans (plane p) (1/8) := rfl

theorem sharp_eq_upperSharpMean {p : Field}
    (smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => p z.1 z.2)) :
    sharp p = upperSharpMean (1/8) (horizontalFlux 1 (plane p)) := by
  have dp : Differentiable ℝ (plane p) :=
    (smooth.differentiable (by simp)).comp Complex.equivRealProdCLM.differentiable
  unfold sharp upperSharpMean
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  change -deriv (fun x => p x y) 0 = -1 * fderiv ℝ (plane p) ⟨0,y⟩ 1
  rw [show deriv (fun x => p x y) 0 = _ from (hasDerivAt_horizontal (dp ⟨0,y⟩)).deriv]
  ring

/-- Shared ancestor evidence leaves any upper sharp flux compatible,
even with the five volume-module pressure means and the actual Fourier traces. -/
theorem shared_volume_observations_realize (target : ℝ) :
    ∃ p, ZeroReceipt p ∧ pressureMeans (plane p) (1/8) = zeroMeans ∧
      (∀ r : ℝ, |r| ≤ 1/2 → circleThird p (-1/4) (-3/8) r = 0) ∧
      upperSharpMean (1/8) (horizontalFlux 1 (plane p)) = target := by
  obtain ⟨p, data, angular, value⟩ := ancestor_angular_realizes target
  exact ⟨p, data, (observedMeans_eq_pressureMeans p).symm.trans data.means, angular,
    (sharp_eq_upperSharpMean data.smooth).symm.trans value⟩

end
end Navier.HangingFaceFlux.LocalEvidence
