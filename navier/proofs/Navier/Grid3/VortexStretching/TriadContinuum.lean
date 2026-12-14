import Navier.Grid3.VortexStretching
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact instantaneous stretching mean of the smooth periodic triad on `[0,6]^3`.
The gradient and curl are formed from the coordinate derivatives of the velocity. -/

namespace Navier.Grid3.VortexStretching.TriadContinuum

open MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Point := Fin 3 → ℝ

def theta : ℝ := Real.pi / 3

def phaseM (p : Point) : ℝ := theta * (p 0 + p 1 - 1 / 2)

def phaseN (p : Point) : ℝ := theta * (p 2 + 1 / 2)

def phaseL (p : Point) : ℝ := phaseM p + phaseN p - theta

/-- Modes are ordered L, M, N, with Cartesian component order X, Y, Z. -/
def polarization (a b : ℝ) (mode : Fin 3) : Fin 3 → ℝ :=
  ![![a + b, -a, -b], ![1, -1, 0], ![1, 0, 0]] mode

def wavevector (mode : Fin 3) : Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, 1, 0], ![0, 0, 1]] mode

def phase (p : Point) (mode : Fin 3) : ℝ := ![phaseL p, phaseM p, phaseN p] mode

def velocity (a b : ℝ) (p : Point) (i : Fin 3) : ℝ :=
  2 * ∑ mode, polarization a b mode i * Real.cos (phase p mode)

theorem velocity_apply (a b : ℝ) (p : Point) (i : Fin 3) :
    velocity a b p i = 2 * (polarization a b 0 i * Real.cos (phaseL p) +
      polarization a b 1 i * Real.cos (phaseM p) +
      polarization a b 2 i * Real.cos (phaseN p)) := by
  simp [velocity, phase, Fin.sum_univ_three, add_assoc]

theorem velocity_contDiff (a b : ℝ) : ContDiff ℝ ∞ (velocity a b) := by
  rw [contDiff_pi]
  intro i
  simp only [velocity_apply, phaseL, phaseM, phaseN]
  fun_prop

private theorem phase_line (p : Point) (mode j : Fin 3) (t : ℝ) :
    phase (p + t • Pi.single j (1 : ℝ)) mode =
      phase p mode + t * (theta * wavevector mode j) := by
  fin_cases mode <;> fin_cases j <;>
    simp [phase, phaseL, phaseM, phaseN, wavevector] <;> ring

theorem velocity_periodic (a b : ℝ) (p : Point) (j : Fin 3) :
    velocity a b (p + (6 : ℝ) • Pi.single j (1 : ℝ)) = velocity a b p := by
  have mode_periodic (mode : Fin 3) :
      Real.cos (phase (p + (6 : ℝ) • Pi.single j (1 : ℝ)) mode) = Real.cos (phase p mode) := by
    rw [phase_line, show 6 * (theta * wavevector mode j) = wavevector mode j * (2 * Real.pi) by
      unfold theta
      ring]
    fin_cases mode <;> fin_cases j <;> simp [wavevector, Real.cos_add_two_pi]
  funext i
  simp only [velocity, mode_periodic]

/-- Index `i` selects the velocity component and `j` the Cartesian derivative. -/
def gradient (a b : ℝ) (p : Point) (i j : Fin 3) : ℝ :=
  deriv (fun t : ℝ => velocity a b (p + t • Pi.single j (1 : ℝ)) i) 0

theorem gradient_eq_fderiv (a b : ℝ) (p : Point) (i j : Fin 3) :
    gradient a b p i j = fderiv ℝ (fun q => velocity a b q i) p (Pi.single j 1) := by
  have smooth := contDiff_pi.mp (velocity_contDiff a b) i
  have h := (smooth.differentiable (by simp) p).hasFDerivAt
  have line := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add p
  have hline := h.comp_hasDerivAt_of_eq 0 line (by simp)
  simpa only [gradient, one_smul, Function.comp_def, id_eq] using hline.deriv

private def sineGradient (a b : ℝ) (s : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ mode, polarization a b mode i * wavevector mode j * s mode

private theorem velocity_line_hasDerivAt (a b : ℝ) (p : Point) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => velocity a b (p + t • Pi.single j (1 : ℝ)) i)
      ((-2 * theta) * sineGradient a b (fun mode => Real.sin (phase p mode)) i j) 0 := by
  have term (mode : Fin 3) :
      HasDerivAt (fun t : ℝ => polarization a b mode i *
        Real.cos (phase (p + t • Pi.single j (1 : ℝ)) mode))
        ((-theta) * (polarization a b mode i * wavevector mode j *
          Real.sin (phase p mode))) 0 := by
    have affine := (((hasDerivAt_id (0 : ℝ)).mul_const (theta * wavevector mode j)).const_add
      (phase p mode)).cos.const_mul (polarization a b mode i)
    simp only [id_eq, zero_mul, add_zero] at affine
    rw [show (-theta) * (polarization a b mode i * wavevector mode j *
      Real.sin (phase p mode)) = polarization a b mode i *
      (-Real.sin (phase p mode) * (1 * (theta * wavevector mode j))) by ring]
    simpa only [phase_line] using affine
  have hs := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
    (fun mode _ => term mode)).const_mul (2 : ℝ)
  have hCoeff : 2 * (∑ mode, (-theta) * (polarization a b mode i * wavevector mode j *
      Real.sin (phase p mode))) =
      (-2 * theta) * sineGradient a b (fun mode => Real.sin (phase p mode)) i j := by
    rw [sineGradient, ← Finset.mul_sum]
    ring
  rw [← hCoeff]
  exact hs

theorem gradient_eq (a b : ℝ) (p : Point) (i j : Fin 3) :
    gradient a b p i j = (-2 * theta) * (∑ mode,
      polarization a b mode i * wavevector mode j * Real.sin (phase p mode)) :=
  (velocity_line_hasDerivAt a b p i j).deriv

theorem divergence_zero (a b : ℝ) (p : Point) :
    (∑ i, gradient a b p i i) = 0 := by
  simp [gradient_eq, Fin.sum_univ_three, polarization, wavevector]
  ring

private def curlOfGradient (G : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1]

/-- The right-handed Cartesian curl of the physical velocity. -/
def curl (a b : ℝ) (p : Point) : Fin 3 → ℝ := curlOfGradient (gradient a b p)

/-- The instantaneous stretching density `ωᵀ(∇U)ω`. -/
def density (a b : ℝ) (p : Point) : ℝ :=
  VortexStretching.contraction (curl a b p) (gradient a b p)

/-- The scaled contraction with the three phase sines kept as independent scalars. -/
private def sinePolynomial (a b l m n : ℝ) : ℝ :=
  (-4 * b) * (l * m ^ 2) + (-a) * (l * n ^ 2) +
  (-3 * b * (2 * a + b)) * (l ^ 2 * m) + (-1) * (m * n ^ 2) +
  (-(a - b) * (2 * a + b)) * (l ^ 2 * n) + (-2 * a) * (l * m * n)

private theorem sine_contraction (a b l m n : ℝ) :
    let G := fun i j => (-2 * theta) * sineGradient a b ![l, m, n] i j
    VortexStretching.contraction (curlOfGradient G) G =
      (-2 * theta) ^ 3 * sinePolynomial a b l m n := by
  simp [VortexStretching.contraction, curlOfGradient, sineGradient, Fin.sum_univ_three,
    polarization, wavevector, sinePolynomial]
  ring

private def phasePolynomial (a b m n : ℝ) : ℝ :=
  sinePolynomial a b (Real.sin (m + n - theta)) (Real.sin m) (Real.sin n)

private theorem density_eq (a b : ℝ) (p : Point) :
    density a b p = (-2 * theta) ^ 3 * phasePolynomial a b (phaseM p) (phaseN p) := by
  have hG : gradient a b p = fun i j => (-2 * theta) *
      sineGradient a b ![Real.sin (phaseL p), Real.sin (phaseM p), Real.sin (phaseN p)] i j := by
    funext i j
    simp [gradient_eq, sineGradient, phase, Fin.sum_univ_three]
  simp only [density, curl, hG, sine_contraction, phasePolynomial, phaseL]

private def period : ℝ := 2 * Real.pi

private def phaseIntegral (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..period, f t

private theorem phaseIntegral_translate {f : ℝ → ℝ} (hf : Function.Periodic f period) (d : ℝ) :
    phaseIntegral (fun t => f (t + d)) = phaseIntegral f := by
  unfold phaseIntegral
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm period d] using hf.intervalIntegral_add_eq d 0

/-- A sign reversal under a half-period shift gives zero full-period integral. -/
private theorem phaseIntegral_anti {f : ℝ → ℝ} (hf : ∀ t, f (t + Real.pi) = -f t) :
    phaseIntegral f = 0 := by
  have hp : Function.Periodic f period := by
    intro t
    rw [show t + period = (t + Real.pi) + Real.pi by unfold period; ring, hf, hf, neg_neg]
  have h := phaseIntegral_translate hp Real.pi
  simp only [phaseIntegral, hf, intervalIntegral.integral_neg] at h
  unfold phaseIntegral
  linarith

private theorem phaseIntegral_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    phaseIntegral (fun t => f t + g t) = phaseIntegral f + phaseIntegral g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private theorem phaseIntegral_scale (c : ℝ) (f : ℝ → ℝ) :
    phaseIntegral (fun t => c * f t) = c * phaseIntegral f :=
  intervalIntegral.integral_const_mul c f

private theorem phaseIntegral_sin : phaseIntegral Real.sin = 0 := by
  simp [phaseIntegral, integral_sin, period]

private theorem phaseIntegral_sin_sq (d : ℝ) :
    phaseIntegral (fun t => Real.sin (t + d) ^ 2) = Real.pi := by
  have h : Function.Periodic (fun t => Real.sin t ^ 2) period := by
    intro t
    simp [period]
  rw [phaseIntegral_translate h]
  simp only [phaseIntegral, integral_sin_sq, period, Real.sin_zero, Real.sin_two_pi,
    zero_mul, sub_zero]
  ring

private theorem phaseIntegral_sin_sq_zero : phaseIntegral (fun t => Real.sin t ^ 2) = Real.pi := by
  simpa only [add_zero] using phaseIntegral_sin_sq 0

private theorem phaseIntegral_sin_cos : phaseIntegral (fun t => Real.sin t * Real.cos t) = 0 := by
  rw [phaseIntegral, integral_sin_mul_cos₁]
  simp [period]

private theorem phaseIntegral_sin_mul_cos (d : ℝ) :
    phaseIntegral (fun t => Real.sin t * Real.cos (t - d)) = Real.pi * Real.sin d := by
  have expansion (t : ℝ) : Real.sin t * Real.cos (t - d) =
      Real.cos d * (Real.sin t * Real.cos t) + Real.sin d * Real.sin t ^ 2 := by
    rw [Real.cos_sub]
    ring
  simp_rw [expansion]
  rw [phaseIntegral_add (by fun_prop) (by fun_prop), phaseIntegral_scale, phaseIntegral_scale]
  rw [phaseIntegral_sin_cos, phaseIntegral_sin_sq_zero, mul_zero, zero_add, mul_comm]

private theorem phaseIntegral_triad (m : ℝ) :
    phaseIntegral (fun n => Real.sin (m + n - theta) * Real.sin m * Real.sin n) =
      Real.pi * (Real.sin m * Real.cos (m - theta)) := by
  have expansion (n : ℝ) : Real.sin (m + n - theta) * Real.sin m * Real.sin n =
      (Real.sin m * Real.cos (m - theta)) * Real.sin n ^ 2 +
      (Real.sin m * Real.sin (m - theta)) * (Real.sin n * Real.cos n) := by
    rw [show m + n - theta = n + (m - theta) by ring, Real.sin_add]
    ring
  simp_rw [expansion]
  rw [phaseIntegral_add (by fun_prop) (by fun_prop), phaseIntegral_scale, phaseIntegral_scale]
  rw [phaseIntegral_sin_sq_zero, phaseIntegral_sin_cos, mul_zero, add_zero, mul_comm]

/-- The N integral leaves a first harmonic and the mixed product's contribution. -/
private theorem phaseIntegral_polynomial (a b m : ℝ) :
    phaseIntegral (phasePolynomial a b m) =
      ((-3 * b * (2 * a + b) - 1) * Real.pi) * Real.sin m +
      ((-2 * a) * Real.pi) * (Real.sin m * Real.cos (m - theta)) := by
  have translate (n : ℝ) : m + (n + Real.pi) - theta = (m + n - theta) + Real.pi := by ring
  have h₁ : phaseIntegral (fun n => Real.sin (m + n - theta) * Real.sin m ^ 2) = 0 := by
    apply phaseIntegral_anti
    intro n
    rw [translate, Real.sin_add_pi, neg_mul]
  have h₂ : phaseIntegral (fun n => Real.sin (m + n - theta) * Real.sin n ^ 2) = 0 := by
    apply phaseIntegral_anti
    intro n
    rw [translate, Real.sin_add_pi, Real.sin_add_pi]
    ring
  have h₃ : phaseIntegral (fun n => Real.sin (m + n - theta) ^ 2 * Real.sin m) =
      Real.sin m * Real.pi := by
    simp_rw [show ∀ n : ℝ, m + n - theta = n + (m - theta) by intro n; ring,
      mul_comm _ (Real.sin m)]
    rw [phaseIntegral_scale, phaseIntegral_sin_sq]
  have h₄ : phaseIntegral (fun n => Real.sin m * Real.sin n ^ 2) = Real.sin m * Real.pi := by
    rw [phaseIntegral_scale, phaseIntegral_sin_sq_zero]
  have h₅ : phaseIntegral (fun n => Real.sin (m + n - theta) ^ 2 * Real.sin n) = 0 := by
    apply phaseIntegral_anti
    intro n
    rw [translate, Real.sin_add_pi, Real.sin_add_pi]
    ring
  change phaseIntegral (fun n => phasePolynomial a b m n) = _
  simp only [phasePolynomial, sinePolynomial]
  repeat rw [phaseIntegral_add (by fun_prop) (by fun_prop)]
  simp only [phaseIntegral_scale, h₁, h₂, h₃, h₄, h₅, phaseIntegral_triad]
  ring

private theorem phaseIntegral_polynomial_twice (a b : ℝ) :
    phaseIntegral (fun m => phaseIntegral (phasePolynomial a b m)) =
      (-2 * a) * Real.pi ^ 2 * Real.sin theta := by
  simp_rw [phaseIntegral_polynomial]
  rw [phaseIntegral_add (by fun_prop) (by fun_prop), phaseIntegral_scale, phaseIntegral_scale,
      phaseIntegral_sin, phaseIntegral_sin_mul_cos]
  ring

private theorem phasePolynomial_periodic_left (a b n : ℝ) :
    Function.Periodic (fun m => phasePolynomial a b m n) period := by
  intro m
  change phasePolynomial a b (m + period) n = phasePolynomial a b m n
  unfold phasePolynomial
  rw [show m + period + n - theta = (m + n - theta) + period by ring]
  simp only [period, Real.sin_add_two_pi]

private theorem phasePolynomial_periodic_right (a b m : ℝ) :
    Function.Periodic (phasePolynomial a b m) period := by
  intro n
  unfold phasePolynomial
  rw [show m + (n + period) - theta = (m + n - theta) + period by ring]
  simp only [period, Real.sin_add_two_pi]

/-- The physical cube in Cartesian product coordinates, with the product Lebesgue measure. -/
def cube : Set (ℝ × ℝ × ℝ) := Set.Icc 0 6 ×ˢ (Set.Icc 0 6 ×ˢ Set.Icc 0 6)

private theorem cubeIntegral_eq_iterated (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ p in cube, f p) =
      ∫ x in (0 : ℝ)..6, ∫ y in (0 : ℝ)..6, ∫ z in (0 : ℝ)..6, f (x, y, z) := by
  let I := Set.Icc (0 : ℝ) 6
  have hI : IsCompact I := isCompact_Icc
  have hfI : IntegrableOn f (I ×ˢ (I ×ˢ I)) :=
    hf.continuousOn.integrableOn_compact (hI.prod (hI.prod hI))
  have fiber (x : ℝ) : (∫ p in I ×ˢ I, f (x, p)) = ∫ y in I, ∫ z in I, f (x, y, z) := by
    have h : Continuous (fun p : ℝ × ℝ => f (x, p)) := hf.comp (by fun_prop)
    exact setIntegral_prod _ (h.continuousOn.integrableOn_compact (hI.prod hI))
  calc
    (∫ p in cube, f p) = ∫ x in I, ∫ p in I ×ˢ I, f (x, p) := setIntegral_prod f hfI
    _ = _ := by
      simp_rw [fiber, I, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]

private theorem theta_pos : 0 < theta := div_pos Real.pi_pos (by norm_num)

private theorem coordinateIntegral {f : ℝ → ℝ} (hf : Function.Periodic f period) (d : ℝ) :
    (∫ t in (0 : ℝ)..6, f (theta * t + d)) = theta⁻¹ * phaseIntegral f := by
  have h : theta * 6 = period := by unfold theta period; ring
  rw [intervalIntegral.integral_comp_mul_add f theta_pos.ne' d, h]
  simp only [mul_zero, zero_add, smul_eq_mul, phaseIntegral]
  rw [show period + d = d + period by ring]
  congr 1
  simpa only [zero_add] using hf.intervalIntegral_add_eq d 0

/-- For each fixed X, the Y and Z intervals cover one full M and N period. -/
private theorem cube_phase_integral (a b : ℝ) :
    (∫ p in cube, phasePolynomial a b (phaseM ![p.1, p.2.1, p.2.2])
      (phaseN ![p.1, p.2.1, p.2.2])) =
      6 * (theta⁻¹) ^ 2 * phaseIntegral (fun m => phaseIntegral (phasePolynomial a b m)) := by
  rw [cubeIntegral_eq_iterated _ (by
    change Continuous (fun p : ℝ × ℝ × ℝ =>
      phasePolynomial a b (theta * (p.1 + p.2.1 - 1 / 2)) (theta * (p.2.2 + 1 / 2)))
    unfold phasePolynomial sinePolynomial
    fun_prop)]
  change (∫ x in (0 : ℝ)..6, ∫ y in (0 : ℝ)..6, ∫ z in (0 : ℝ)..6,
    phasePolynomial a b (theta * (x + y - 1 / 2)) (theta * (z + 1 / 2))) = _
  have inner (m : ℝ) :
      (∫ z in (0 : ℝ)..6, phasePolynomial a b m (theta * (z + 1 / 2))) =
        theta⁻¹ * phaseIntegral (phasePolynomial a b m) := by
    simp_rw [show ∀ z : ℝ, theta * (z + 1 / 2) = theta * z + theta / 2 by intro z; ring]
    exact coordinateIntegral (phasePolynomial_periodic_right a b m) (theta / 2)
  have hperiod : Function.Periodic (fun m => phaseIntegral (phasePolynomial a b m)) period := by
    intro m
    exact congrArg phaseIntegral (funext fun n => phasePolynomial_periodic_left a b n m)
  have middle (x : ℝ) :
      (∫ y in (0 : ℝ)..6, phaseIntegral (phasePolynomial a b (theta * (x + y - 1 / 2)))) =
        theta⁻¹ * phaseIntegral (fun m => phaseIntegral (phasePolynomial a b m)) := by
    simp_rw [show ∀ y : ℝ, theta * (x + y - 1 / 2) = theta * y + theta * (x - 1 / 2) by
      intro y; ring]
    exact coordinateIntegral hperiod (theta * (x - 1 / 2))
  simp_rw [inner, intervalIntegral.integral_const_mul, middle]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The physical volume mean of the stretching density on `[0,6]^3`. -/
def continuumMean (a b : ℝ) : ℝ :=
  (∫ p in cube, density a b ![p.1, p.2.1, p.2.2]) / (6 : ℝ) ^ 3

theorem continuumMean_eq (a b : ℝ) :
    continuumMean a b = 4 * a * theta ^ 3 * Real.sin theta := by
  simp only [continuumMean, density_eq, integral_const_mul, cube_phase_integral,
    phaseIntegral_polynomial_twice]
  unfold theta
  field_simp [Real.pi_ne_zero]
  ring

/-- In particular the continuum sign is positive for both coarse-grid fixtures at `a = 1`. -/
theorem continuumMean_positive (b : ℝ) : 0 < continuumMean 1 b := by
  rw [continuumMean_eq]
  have hs : 0 < Real.sin theta := Real.sin_pos_of_pos_of_lt_pi theta_pos (by
    unfold theta
    linarith [Real.pi_pos])
  exact mul_pos (mul_pos (by norm_num) (pow_pos theta_pos 3)) hs

end

end Navier.Grid3.VortexStretching.TriadContinuum

/-- info: 'Navier.Grid3.VortexStretching.TriadContinuum.divergence_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadContinuum.divergence_zero

/-- info: 'Navier.Grid3.VortexStretching.TriadContinuum.continuumMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadContinuum.continuumMean_eq

/-- info: 'Navier.Grid3.VortexStretching.TriadContinuum.continuumMean_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadContinuum.continuumMean_positive
