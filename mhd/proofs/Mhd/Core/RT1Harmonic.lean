import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normal RT1 interpolant of a Fourier harmonic

The reference interval is `[-1/2, 1/2]`, and `z` is half the phase change across it.
The endpoint values and the mean determine the normal quadratic. Its squared norm
on a harmonic can be bounded by differentiating a scaled norm deficit three times.
An exact polynomial counterexample tests general smooth inputs. In three dimensions
the principal-amplitude estimate transfers to a rate bound under explicit variational
and physical witness hypotheses.
-/

noncomputable section

namespace Mhd.RT1Harmonic

open Real
open scoped BigOperators

/-- Squared norm of the normal endpoint-and-mean quadratic on a harmonic. -/
def normalNormSq (z : ℝ) : ℝ :=
  sinc z ^ 2 + sin z ^ 2 / 3 + (cos z - sinc z) ^ 2 / 5

private def gap (z : ℝ) : ℝ :=
  z ^ 2 * (11 + cos (2 * z)) + 3 * z * sin (2 * z) - 9 + 9 * cos (2 * z)

private def gapFirst (z : ℝ) : ℝ :=
  22 * z + 8 * z * cos (2 * z) - (2 * z ^ 2 + 15) * sin (2 * z)

private def gapSecond (z : ℝ) : ℝ :=
  22 - (4 * z ^ 2 + 22) * cos (2 * z) - 20 * z * sin (2 * z)

private def gapThird (z : ℝ) : ℝ :=
  8 * (3 * (sin (2 * z) - 2 * z * cos (2 * z)) + z ^ 2 * sin (2 * z))

private theorem hasDerivAt_gap (z : ℝ) : HasDerivAt gap (gapFirst z) z := by
  have d : HasDerivAt (fun x : ℝ => 2 * x) 2 z := hasDerivAt_const_mul 2
  unfold gap gapFirst
  convert! ((((hasDerivAt_pow 2 z).mul (d.cos.const_add 11)).add
    ((hasDerivAt_const_mul (x := z) 3).mul d.sin)).sub_const 9).add
    (d.cos.const_mul 9) using 1
  norm_num
  ring

private theorem hasDerivAt_gapFirst (z : ℝ) : HasDerivAt gapFirst (gapSecond z) z := by
  have d : HasDerivAt (fun x : ℝ => 2 * x) 2 z := hasDerivAt_const_mul 2
  unfold gapFirst gapSecond
  convert! ((hasDerivAt_const_mul (x := z) 22).add
    ((hasDerivAt_const_mul (x := z) 8).mul d.cos)).sub
    ((((hasDerivAt_pow 2 z).const_mul 2).add_const 15).mul d.sin) using 1
  norm_num
  ring

private theorem hasDerivAt_gapSecond (z : ℝ) : HasDerivAt gapSecond (gapThird z) z := by
  have d : HasDerivAt (fun x : ℝ => 2 * x) 2 z := hasDerivAt_const_mul 2
  unfold gapSecond gapThird
  convert! (((((hasDerivAt_pow 2 z).const_mul 4).add_const 22).mul d.cos).const_sub 22).sub
    ((hasDerivAt_const_mul (x := z) 20).mul d.sin) using 1
  norm_num
  ring

private theorem nonneg_from_derivative {f d : ℝ → ℝ} {b : ℝ}
    (derivative : ∀ x, HasDerivAt f (d x) x) (initial : f 0 = 0)
    (nonnegative : ∀ x ∈ Set.Icc 0 b, 0 ≤ d x) {x : ℝ} (hx : x ∈ Set.Icc 0 b) : 0 ≤ f x := by
  have continuous : Continuous f := continuous_iff_continuousAt.mpr fun y => (derivative y).continuousAt
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) continuous.continuousOn
    (fun y _ => (derivative y).hasDerivWithinAt)
    (fun y hy => nonnegative y (interior_subset hy))
  exact initial ▸ mono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1

private theorem sin_sub_mul_cos_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 π) :
    0 ≤ sin x - x * cos x := by
  apply nonneg_from_derivative (f := fun y => sin y - y * cos y) (d := fun y => y * sin y)
      (b := π) _ (by simp) _ hx
  · intro y
    convert! (hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul (hasDerivAt_cos y)) using 1
    ring
  · exact fun y hy => mul_nonneg hy.1 (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)

private theorem gap_nonneg {z : ℝ} (hz : z ∈ Set.Icc 0 (π / 2)) : 0 ≤ gap z := by
  apply nonneg_from_derivative hasDerivAt_gap (by norm_num [gap]) _ hz
  intro x hx
  apply nonneg_from_derivative hasDerivAt_gapFirst (by norm_num [gapFirst]) _ hx
  intro y hy
  apply nonneg_from_derivative hasDerivAt_gapSecond (by norm_num [gapSecond]) _ hy
  intro t ht
  have ht' : 2 * t ∈ Set.Icc 0 π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (by norm_num) (sin_sub_mul_cos_nonneg ht'))
      (mul_nonneg (sq_nonneg t) (sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2)))

private theorem mul_sinc (z : ℝ) : z * sinc z = sin z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sinc_of_ne_zero hz]
    field_simp

private theorem scaled_gap (z : ℝ) : 15 * z ^ 2 * (1 - normalNormSq z) = gap z := by
  calc
    _ = 15 * z ^ 2 - 18 * (z * sinc z) ^ 2 - 5 * z ^ 2 * sin z ^ 2 -
        3 * z ^ 2 * cos z ^ 2 + 6 * z * cos z * (z * sinc z) := by unfold normalNormSq; ring
    _ = gap z := by rw [mul_sinc, gap, cos_two_mul, sin_two_mul, sin_sq]; ring

/-- Endpoint-and-mean interpolation is contractive on the principal half-angle interval. -/
theorem normalNormSq_le_one {z : ℝ} (hz : z ∈ Set.Icc 0 (π / 2)) : normalNormSq z ≤ 1 := by
  rcases eq_or_lt_of_le hz.1 with h | h
  · simp [← h, normalNormSq]
  · have nonnegative := gap_nonneg hz
    rw [← scaled_gap] at nonnegative
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nonnegative
      (mul_pos (by norm_num) (sq_pos_of_pos h)))

/-- The unit-amplitude complex harmonic on the centered reference interval. -/
def harmonic (z t : ℝ) : ℂ := Complex.exp (↑(2 * z * t) * Complex.I)

/-- The normal RT1 quadratic, written in the mutually orthogonal basis
`1`, `t`, `t² − 1/12`. The two traces and the mean of the input fix its coefficients. -/
def interpolate (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  let m := ∫ u in (-1 / 2 : ℝ)..1 / 2, f u
  m + (t : ℂ) * (f (1 / 2) - f (-1 / 2)) +
    Complex.ofReal (6 * (t ^ 2 - 1 / 12)) * ((f (-1 / 2) + f (1 / 2)) / 2 - m)

/-- Squared L² norm on the unit reference interval. -/
def cellNormSq (f : ℝ → ℂ) : ℝ := ∫ t in (-1 / 2 : ℝ)..1 / 2, ‖f t‖ ^ 2

theorem interpolate_traces (f : ℝ → ℂ) :
    interpolate f (-1 / 2) = f (-1 / 2) ∧ interpolate f (1 / 2) = f (1 / 2) := by
  constructor <;> unfold interpolate <;> push_cast <;> ring

theorem interpolate_mean (f : ℝ → ℂ) :
    (∫ t in (-1 / 2 : ℝ)..1 / 2, interpolate f t) = ∫ t in (-1 / 2 : ℝ)..1 / 2, f t := by
  have odd : (∫ t in (-1 / 2 : ℝ)..1 / 2, (t : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal (f := fun t => t)]
    norm_num [integral_id]
  unfold interpolate
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub, intervalIntegral.integral_const, integral_pow, odd,
      smul_eq_mul]
  norm_num

private theorem interpolate_const_mul (c : ℂ) (f : ℝ → ℂ) :
    interpolate (fun t => c * f t) = fun t => c * interpolate f t := by
  funext t
  unfold interpolate
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem cellNormSq_const_mul (c : ℂ) (f : ℝ → ℂ) :
    cellNormSq (fun t => c * f t) = ‖c‖ ^ 2 * cellNormSq f := by
  simp only [cellNormSq, norm_mul, mul_pow, intervalIntegral.integral_const_mul]

theorem harmonic_mean (z : ℝ) : (∫ t in (-1 / 2 : ℝ)..1 / 2, harmonic z t) = ↑(sinc z) := by
  by_cases hz : z = 0
  · norm_num [hz, harmonic, intervalIntegral.integral_const]
  have hfreq : 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  have bounds : 2 * z * (-1 / 2) = -z ∧ 2 * z * (1 / 2) = z := ⟨by ring, by ring⟩
  have hint : IntervalIntegrable (harmonic z) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    Continuous.intervalIntegrable (by unfold harmonic; fun_prop) _ _
  apply Complex.ext
  · change RCLike.re (∫ t in (-1 / 2 : ℝ)..1 / 2, harmonic z t) = sinc z
    rw [← intervalIntegral.intervalIntegral_re hint]
    change (∫ t in (-1 / 2 : ℝ)..1 / 2, (harmonic z t).re) = sinc z
    simp only [harmonic, Complex.exp_ofReal_mul_I_re, intervalIntegral.integral_comp_mul_left _ hfreq,
      integral_cos, bounds.1, bounds.2, sin_neg, smul_eq_mul, sinc_of_ne_zero hz]
    field_simp
    ring
  · change RCLike.im (∫ t in (-1 / 2 : ℝ)..1 / 2, harmonic z t) = 0
    rw [← intervalIntegral.intervalIntegral_im hint]
    change (∫ t in (-1 / 2 : ℝ)..1 / 2, (harmonic z t).im) = 0
    simp only [harmonic, Complex.exp_ofReal_mul_I_im, intervalIntegral.integral_comp_mul_left _ hfreq,
      integral_sin, bounds.1, bounds.2, cos_neg, sub_self, smul_zero]

/-- The affine normal reconstruction of the two staggered face values of a harmonic. -/
def endpointLinear (z t : ℝ) : ℂ := ↑(cos z) + Complex.ofReal (2 * sin z * t) * Complex.I

private theorem endpointLinear_traces (z : ℝ) :
    endpointLinear z (1 / 2) = harmonic z (1 / 2) ∧
      endpointLinear z (-1 / 2) = harmonic z (-1 / 2) := by
  constructor
  · rw [endpointLinear, harmonic, show 2 * z * (1 / 2) = z by ring, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  · rw [endpointLinear, harmonic, show 2 * z * (-1 / 2) = -z by ring, Complex.exp_ofReal_mul_I,
      cos_neg, sin_neg]
    push_cast
    ring

private theorem harmonic_mul_opposite (z t : ℝ) : harmonic z t * harmonic (-z) t = 1 := by
  unfold harmonic
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

private theorem hasDerivAt_harmonic (z t : ℝ) :
    HasDerivAt (harmonic z) (harmonic z t * (Complex.ofReal (2 * z) * Complex.I)) t :=
  ((hasDerivAt_const_mul (x := t) (2 * z)).ofReal_comp.mul_const Complex.I).cexp

/-- Normal reconstruction contributes a squared sinc to the principal Fourier coefficient.
The transverse constant reconstruction contributes one sinc by `harmonic_mean`. -/
theorem principal_normal_coefficient (z : ℝ) :
    (∫ t in (-1 / 2 : ℝ)..1 / 2, endpointLinear z t * harmonic (-z) t) =
      Complex.ofReal (sinc z ^ 2) := by
  by_cases hz : z = 0
  · norm_num [hz, endpointLinear, harmonic, intervalIntegral.integral_const]
  let slope : ℂ := Complex.ofReal (2 * sin z) * Complex.I
  let freq : ℂ := Complex.ofReal (2 * z) * Complex.I
  have product_derivative (t : ℝ) : HasDerivAt (fun x => endpointLinear z x * harmonic (-z) x)
      (slope * harmonic (-z) t - freq * (endpointLinear z t * harmonic (-z) t)) t := by
    have linear_derivative : HasDerivAt (endpointLinear z) slope t :=
      ((hasDerivAt_const_mul (x := t) (2 * sin z)).ofReal_comp.mul_const Complex.I).const_add _
    convert! linear_derivative.fun_mul (hasDerivAt_harmonic (-z) t) using 1
    unfold freq
    push_cast
    ring
  have increment := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1 / 2 : ℝ)) (b := 1 / 2) (fun t _ => product_derivative t)
    (Continuous.intervalIntegrable (by unfold endpointLinear harmonic; fun_prop) _ _)
  have traces := endpointLinear_traces z
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by unfold harmonic; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold endpointLinear harmonic; fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    harmonic_mean, sinc_neg, traces.1, traces.2, harmonic_mul_opposite, harmonic_mul_opposite,
    sub_self] at increment
  have freq_ne : freq ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hz)) Complex.I_ne_zero
  apply mul_left_cancel₀ freq_ne
  rw [← sub_eq_zero.mp increment]
  have symbol : (z : ℂ) * (sinc z : ℂ) = (sin z : ℂ) := by exact_mod_cast mul_sinc z
  unfold freq slope
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← symbol]
  ring

theorem interpolate_harmonic (z t : ℝ) :
    interpolate (harmonic z) t =
      Complex.ofReal (sinc z + 6 * (cos z - sinc z) * (t ^ 2 - 1 / 12)) +
        Complex.ofReal (2 * sin z * t) * Complex.I := by
  unfold interpolate
  rw [harmonic_mean]
  simp only [harmonic, show 2 * z * (-1 / 2) = -z by ring, show 2 * z * (1 / 2) = z by ring,
    Complex.exp_ofReal_mul_I, cos_neg, sin_neg]
  push_cast
  ring

private theorem even_quartic_mean (a b c : ℝ) :
    (∫ t in (-1 / 2 : ℝ)..1 / 2, a + b * t ^ 2 + c * t ^ 4) = a + b / 12 + c / 80 := by
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_pow, smul_eq_mul]
  norm_num
  ring

private theorem quadratic_norm (m d q : ℝ) :
    (∫ t in (-1 / 2 : ℝ)..1 / 2, (m + q * (t ^ 2 - 1 / 12)) ^ 2 + (d * t) ^ 2) =
      m ^ 2 + d ^ 2 / 12 + q ^ 2 / 180 := by
  calc
    _ = ∫ t in (-1 / 2 : ℝ)..1 / 2, (m - q / 12) ^ 2 +
        (2 * (m - q / 12) * q + d ^ 2) * t ^ 2 + q ^ 2 * t ^ 4 :=
      intervalIntegral.integral_congr (fun _ _ => by ring)
    _ = _ := by rw [even_quartic_mean]; ring

theorem cellNormSq_interpolate_harmonic (z : ℝ) :
    cellNormSq (interpolate (harmonic z)) = normalNormSq z := by
  unfold cellNormSq
  simp only [interpolate_harmonic, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
    neg_zero, add_zero, zero_add, ← sq]
  rw [quadratic_norm]
  unfold normalNormSq
  ring

theorem cellNormSq_harmonic (z : ℝ) : cellNormSq (harmonic z) = 1 := by
  simp only [cellNormSq, harmonic, Complex.norm_exp_ofReal_mul_I, one_pow]
  norm_num

/-- The actual squared L² norms of the normal quadratic and its input harmonic,
including both ends of the signed principal half-angle band. -/
theorem interpolate_harmonic_contraction {z : ℝ} (hz : |z| ≤ π / 2) :
    cellNormSq (interpolate (harmonic z)) ≤ cellNormSq (harmonic z) := by
  rw [cellNormSq_interpolate_harmonic, cellNormSq_harmonic]
  have bound := normalNormSq_le_one (z := |z|) ⟨abs_nonneg _, hz⟩
  rcases le_or_gt 0 z with pos | neg
  · simpa only [abs_of_nonneg pos] using bound
  · simpa [abs_of_neg neg, normalNormSq] using bound

theorem interpolate_scaled_harmonic_contraction (c : ℂ) {z : ℝ} (hz : |z| ≤ π / 2) :
    cellNormSq (interpolate (fun t => c * harmonic z t)) ≤ cellNormSq (fun t => c * harmonic z t) := by
  rw [interpolate_const_mul, cellNormSq_const_mul, cellNormSq_const_mul]
  exact mul_le_mul_of_nonneg_left (interpolate_harmonic_contraction hz) (sq_nonneg _)

/-- A smooth polynomial input for which the endpoint-and-mean quadratic amplifies L² norm. -/
def quartic (t : ℝ) : ℂ := ↑(t ^ 4)

theorem interpolate_quartic (t : ℝ) :
    interpolate quartic t = Complex.ofReal (-1 / 80 + (3 / 10) * t ^ 2) := by
  unfold interpolate quartic
  rw [intervalIntegral.integral_ofReal, integral_pow]
  push_cast
  ring

/-- Exact norms for the smooth counterexample to unrestricted L² contractivity. -/
theorem quartic_amplified :
    cellNormSq quartic = 1 / 2304 ∧ cellNormSq (interpolate quartic) = 21 / 32000 ∧
      cellNormSq quartic < cellNormSq (interpolate quartic) := by
  have input : cellNormSq quartic = 1 / 2304 := by
    simp only [cellNormSq, quartic, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul]
    norm_num [integral_pow]
  have output : cellNormSq (interpolate quartic) = 21 / 32000 := by
    simp only [cellNormSq, interpolate_quartic, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      _ = ∫ t in (-1 / 2 : ℝ)..1 / 2, 1 / 6400 + (-3 / 400) * t ^ 2 + (9 / 100) * t ^ 4 :=
        intervalIntegral.integral_congr (fun _ _ => by ring)
      _ = _ := by rw [even_quartic_mean]; norm_num
  exact ⟨input, output, by rw [input, output]; norm_num⟩

theorem not_contractive_on_smooth :
    ¬ ∀ f : ℝ → ℂ, ContDiff ℝ ⊤ f → cellNormSq (interpolate f) ≤ cellNormSq f := by
  intro all_contract
  have smooth : ContDiff ℝ ⊤ quartic :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.pow 4)
  exact (not_le_of_gt quartic_amplified.2.2) (all_contract quartic smooth)

private theorem hasDerivAt_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinc ((cos x * x - sin x) / x ^ 2) x := by
  have derivative : HasDerivAt (fun y => sin y / y) ((cos x * x - sin x) / x ^ 2) x := by
    simpa only [mul_one] using! (hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hx
  exact derivative.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono fun _ hy => sinc_of_ne_zero hy)

/-- Monotonicity includes the removable value at zero. -/
theorem sinc_antitoneOn : AntitoneOn sinc (Set.Icc 0 π) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (cos x * x - sin x) / x ^ 2)
    (convex_Icc 0 π) continuous_sinc.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_sinc_of_ne_zero hx.1.ne').hasDerivWithinAt
  · intro x hx
    have sign := sin_sub_mul_cos_nonneg (interior_subset hx)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [sign]) (sq_nonneg _)

theorem sinc_pos_principal {b : ℝ} (hb : b ∈ Set.Icc 0 (π / 2)) : 0 < sinc b := by
  rcases eq_or_lt_of_le hb.1 with h | h
  · simp [← h]
  · rw [sinc_of_ne_zero h.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi h (by linarith [hb.2, pi_pos])) h

/-- The coefficient of the principal physical harmonic in the three-component reconstruction. -/
def principalAmplitude (z : Fin 3 → ℝ) (u : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  Complex.ofReal ((∏ j, sinc (z j)) * sinc (z i)) * u i

/-- Sum of the three squared Hermitian component norms. -/
def amplitudeNormSq (u : Fin 3 → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

theorem amplitudeNormSq_pos {u : Fin 3 → ℂ} (hu : u ≠ 0) : 0 < amplitudeNormSq u := by
  have exists_component : ∃ i, u i ≠ 0 := by
    by_contra! all_zero
    exact hu (funext all_zero)
  obtain ⟨i, hi⟩ := exists_component
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖u j‖)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- At half-angle `z` and spacing `h`, multiplying the physical wave number
by sinc gives the centered staggered difference symbol. -/
theorem derivative_symbol (z h : ℝ) : (2 * z / h) * sinc z = 2 * sin z / h := by
  rw [← mul_sinc]
  ring

/-- The relation between physical and discrete derivative symbols transports solenoidality. -/
theorem principal_solenoidal (z k d : Fin 3 → ℝ) (u : Fin 3 → ℂ)
    (symbol : ∀ i, k i * sinc (z i) = d i) (solenoidal : ∑ i, (d i : ℂ) * u i = 0) :
    ∑ i, (k i : ℂ) * principalAmplitude z u i = 0 := by
  calc
    _ = (↑(∏ j, sinc (z j)) : ℂ) * ∑ i, (d i : ℂ) * u i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← symbol i]
      simp only [principalAmplitude, Complex.ofReal_mul]
      ring
    _ = 0 := by rw [solenoidal, mul_zero]

/-- Each squared diagonal coefficient contains four squared sinc factors. -/
theorem sinc_eighth_component {b : ℝ} (hb : b ∈ Set.Icc 0 (π / 2))
    (z : Fin 3 → ℝ) (band : ∀ j, |z j| ≤ b) (i : Fin 3) :
    sinc b ^ 8 ≤ ((∏ j, sinc (z j)) * sinc (z i)) ^ 2 := by
  have base := (sinc_pos_principal hb).le
  have hbπ : b ≤ π := by linarith [hb.2, pi_pos]
  have each (j : Fin 3) : sinc b ≤ sinc (z j) := by
    have h := sinc_antitoneOn ⟨abs_nonneg (z j), (band j).trans hbπ⟩ ⟨hb.1, hbπ⟩ (band j)
    rcases le_or_gt 0 (z j) with pos | neg
    · simpa only [abs_of_nonneg pos] using h
    · simpa only [abs_of_neg neg, sinc_neg] using h
  have three : sinc b ^ 3 ≤ ∏ j, sinc (z j) := by
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 3)))
      (fun _ _ => base) (fun j _ => each j)
  have four : sinc b ^ 4 ≤ (∏ j, sinc (z j)) * sinc (z i) := by
    calc
      sinc b ^ 4 = sinc b ^ 3 * sinc b := pow_succ _ _
      _ ≤ _ := mul_le_mul three (each i) base ((pow_nonneg base 3).trans three)
  simpa only [← pow_mul] using pow_le_pow_left₀ (pow_nonneg base 4) four 2

theorem sinc_eighth_amplitude {b : ℝ} (hb : b ∈ Set.Icc 0 (π / 2))
    (z : Fin 3 → ℝ) (band : ∀ j, |z j| ≤ b) (u : Fin 3 → ℂ) :
    sinc b ^ 8 * amplitudeNormSq u ≤ amplitudeNormSq (principalAmplitude z u) := by
  unfold amplitudeNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [principalAmplitude, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (sinc_eighth_component hb z band i) (sq_nonneg _)

/-- If the witness preserves its pairing `work` and its squared norm is at most
`work`, the variational inequality yields a power bound even when the witness vanishes. -/
theorem power_of_contractive_witness {conductivity power work witnessNormSq : ℝ}
    (power_nonneg : 0 ≤ power) (work_nonneg : 0 ≤ work)
    (contractive : witnessNormSq ≤ work)
    (variational : conductivity * work ^ 2 ≤ power * witnessNormSq) :
    conductivity * work ≤ power := by
  rcases eq_or_lt_of_le work_nonneg with h | h
  · simpa only [← h, mul_zero] using power_nonneg
  · apply le_of_mul_le_mul_right _ h
    calc
      conductivity * work * work = conductivity * work ^ 2 := by ring
      _ ≤ power * witnessNormSq := variational
      _ ≤ power * work := mul_le_mul_of_nonneg_left contractive power_nonneg

/-- The conditional transfer from a physical harmonic witness to the uniform rate.
Here `mass` is density times volume and `b` is the admitted half-angle.
The variational comparison, interpolated norm, and physical work identity are explicit inputs. -/
theorem sinc_eighth_rate_of_witness {b : ℝ} (hb : b ∈ Set.Icc 0 (π / 2))
    (z : Fin 3 → ℝ) (band : ∀ j, |z j| ≤ b) (u : Fin 3 → ℂ) (hu : u ≠ 0)
    {conductivity mass power physicalRate work witnessNormSq : ℝ} (mass_pos : 0 < mass)
    (rate_nonneg : 0 ≤ physicalRate) (power_nonneg : 0 ≤ power) (work_nonneg : 0 ≤ work)
    (contractive : witnessNormSq ≤ work)
    (variational : conductivity * work ^ 2 ≤ power * witnessNormSq)
    (physical : conductivity * work = physicalRate * mass * amplitudeNormSq (principalAmplitude z u)) :
    sinc b ^ 8 * physicalRate ≤ power / (mass * amplitudeNormSq u) := by
  apply (le_div_iff₀ (mul_pos mass_pos (amplitudeNormSq_pos hu))).mpr
  calc
    _ = (physicalRate * mass) * (sinc b ^ 8 * amplitudeNormSq u) := by ring
    _ ≤ (physicalRate * mass) * amplitudeNormSq (principalAmplitude z u) :=
      mul_le_mul_of_nonneg_left (sinc_eighth_amplitude hb z band u) (mul_nonneg rate_nonneg mass_pos.le)
    _ = conductivity * work := physical.symm
    _ ≤ power := power_of_contractive_witness power_nonneg work_nonneg contractive variational

/-- info: 'Mhd.RT1Harmonic.interpolate_scaled_harmonic_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interpolate_scaled_harmonic_contraction

/-- info: 'Mhd.RT1Harmonic.quartic_amplified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartic_amplified

/-- info: 'Mhd.RT1Harmonic.principal_normal_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principal_normal_coefficient

/-- info: 'Mhd.RT1Harmonic.not_contractive_on_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_contractive_on_smooth

/-- info: 'Mhd.RT1Harmonic.sinc_eighth_rate_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_eighth_rate_of_witness

end Mhd.RT1Harmonic
