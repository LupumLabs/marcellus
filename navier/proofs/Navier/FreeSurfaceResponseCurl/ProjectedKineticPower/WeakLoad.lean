import Navier.FreeSurfaceResponseCurl.WetVolume.Assembly
import Navier.FreeSurfaceResponseCurl.WetVolume.Matrix
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Law

/-! The weak convective load on the frozen wet column. The test and
advective profiles keep all signed modes until the final zero coefficient. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open Aeneas.Std (U32)
open Polynomial
open GraphFlux (ExactSpectrum GaussianRadical Radical)
open GraphFlux.ExactSpectrum (pair rational realRadical value value_pair phases)
open GraphKinetic (DepthSpectrum depthValue horizontalRotation constantCoefficient columnSpectrum columnMean)
open ReciprocalGraph (Coordinates)
open ResidualPolynomial (RationalParameters)
open Stretching (cartesianGradient quarterTurn)
open Transport (SlabVelocity SmoothVelocity)
open WetVolume (VelocityProfiles GradientProfiles VelocityMatch GradientMatch phaseProfile oppositeModes)
open scoped BigOperators RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

private def unitPhase (ph : Fin 2) : Fin 2 → ℚ := fun i => if i = ph then 1 else 0

/-- The rational Cartesian shapes from one native trial column. Each column
has one wave, with a separate polynomial for each component and real phase. -/
structure CartesianBasis (ν : Type) where
  wave : ν → Wavevector
  shape : ν → Fin 3 → Fin 2 → Polynomial ℚ

private def phaseSynthesis (k : Wavevector) (f : Fin 2 → Polynomial ℚ) : DepthSpectrum :=
  ∑ ph, phaseProfile (pair k (unitPhase ph)) (f ph)

private def phaseField (p : Parameters) (k : Wavevector) (f : Fin 2 → Polynomial ℚ)
    (z : ℝ) (x : Horizontal) : ℝ :=
  height k (WithLp.toLp 2 (fun ph => Projection.evalQ (depthCoordinate p z) (f ph)))
    (p.fundamental • x)

private theorem phaseSynthesis_value (p : Parameters) (k : Wavevector) (f : Fin 2 → Polynomial ℚ)
    (z : ℝ) (x : Horizontal) :
    depthValue p z x (phaseSynthesis k f) = (phaseField p k f z x : ℂ) := by
  rw [phaseSynthesis, map_sum]
  simp [WetVolume.phaseProfile_value, value_pair, Fin.sum_univ_two, phaseField,
    height_apply, phases, unitPhase]
  ring

private theorem phaseField_smooth (p : Parameters) (k : Wavevector) (f : Fin 2 → Polynomial ℚ) :
    ContDiff ℝ ∞ (Transport.packed (phaseField p k f)) := by
  have jet (ph : Fin 2) : ContDiff ℝ ∞ (fun q : Transport.SlabPoint =>
      Projection.evalQ (depthCoordinate p q.2) (f ph)) := by
    simp_rw [← Projection.evaluateDepth_realProfiles (fun _ => f) _ 0 ph]
    change ContDiff ℝ ∞ (fun q : Transport.SlabPoint =>
      ((Projection.realProfiles (fun _ => f)) 0 ph).eval (depthCoordinate p q.2))
    exact (((Projection.realProfiles (fun _ => f)) 0 ph).contDiff_aeval (𝕜 := ℝ) ∞).comp
      (by unfold depthCoordinate; fun_prop)
  have phase : ContDiff ℝ ∞ (fun q : Transport.SlabPoint =>
      angle k (p.fundamental • (![q.1.1, q.1.2] : Horizontal))) := by
    simp only [angle, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  unfold Transport.packed phaseField
  simp only [height_apply]
  exact contDiff_const.mul (((jet 0).mul phase.cos).add ((jet 1).mul phase.sin))

private def derivativeShape (p : RationalParameters) (k : Wavevector) (f : Fin 2 → Polynomial ℚ)
    (j : Fin 3) : Fin 2 → Polynomial ℚ :=
  Fin.lastCases (fun ph => C p.depth⁻¹ * (f ph).derivative)
    (fun axis ph => C (p.fundamental * (k axis : ℚ)) * quarterTurn f ph) j

private theorem phaseSynthesis_vertical_coeff (p : RationalParameters) (k : Wavevector)
    (f : Fin 2 → Polynomial ℚ) (n : ℕ) :
    (phaseSynthesis k (derivativeShape p k f (Fin.last 2))).coeff n =
      rational ((n + 1 : ℚ) / p.depth) * (phaseSynthesis k f).coeff (n + 1) := by
  simp only [phaseSynthesis, phaseProfile, finsetSum_coeff, coeff_mul_C, coeff_map,
    derivativeShape, Fin.lastCases_last, coeff_C_mul, coeff_derivative, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ph _
  simp only [div_eq_mul_inv, map_mul]
  ring

private theorem phasePair_linear (k : Wavevector) (a : Fin 2 → ℚ) :
    rational (a 0) * pair k (unitPhase 0) + rational (a 1) * pair k (unitPhase 1) = pair k a := by
  have equalValues (x : Horizontal) :
      value x (rational (a 0) * pair k (unitPhase 0) + rational (a 1) * pair k (unitPhase 1)) =
        value x (pair k a) := by
    simp [value_pair, height_apply, phases, unitPhase]
    ring
  have lifted := GraphFlux.Spectrum.evaluate_ext equalValues
  apply AddMonoidAlgebra.ext
  intro l
  apply GraphFlux.ExactSpectrum.complexRadical_injective
  simpa only [GraphFlux.ExactSpectrum.lift_coeff] using
    congrArg (fun s : GraphFlux.Spectrum => s l) lifted

private theorem phaseSynthesis_coeff (k : Wavevector) (f : Fin 2 → Polynomial ℚ) (n : ℕ) :
    (phaseSynthesis k f).coeff n = pair k (fun ph => (f ph).coeff n) := by
  simp only [phaseSynthesis, phaseProfile, Fin.sum_univ_two, coeff_add, coeff_mul_C, coeff_map]
  exact phasePair_linear k (fun ph => (f ph).coeff n)

private theorem phasePair_coeff (k l : Wavevector) (a : Fin 2 → ℚ) :
    pair k a l =
      (if k = l then (⟨⟨0, a 0 / 2⟩, ⟨0, -(a 1 / 2)⟩⟩ : GaussianRadical) else 0) +
      (if -k = l then (⟨⟨0, a 0 / 2⟩, ⟨0, a 1 / 2⟩⟩ : GaussianRadical) else 0) := by
  have add (a b : ExactSpectrum) : (a + b) l = a l + b l := rfl
  simp only [pair, add, AddMonoidAlgebra.single_apply]

private theorem phasePair_rotate (k₀ : ℚ) (j : Fin 2) (k l : Wavevector) (a : Fin 2 → ℚ)
    (nonzero : k ≠ -k) :
    pair k (fun ph => k₀ * (k j : ℚ) * quarterTurn a ph) l = horizontalRotation k₀ j l * pair k a l := by
  classical
  simp only [phasePair_coeff]
  by_cases positive : k = l
  · subst l
    simp only [if_neg nonzero.symm, add_zero]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp [horizontalRotation, quarterTurn] <;> ring
  · by_cases negative : -k = l
    · subst l
      simp only [if_neg nonzero, zero_add]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [horizontalRotation, quarterTurn, Pi.neg_apply] <;> ring
    · simp only [if_neg positive, if_neg negative, add_zero, mul_zero]

private theorem phaseSynthesis_horizontal_coeff (p : RationalParameters) (k l : Wavevector)
    (nonzero : k ≠ -k) (f : Fin 2 → Polynomial ℚ) (n : ℕ) (j : Fin 2) :
    (phaseSynthesis k (derivativeShape p k f j.castSucc)).coeff n l =
      horizontalRotation p.fundamental j l * (phaseSynthesis k f).coeff n l := by
  simp only [phaseSynthesis_coeff]
  have turn (ph : Fin 2) : (derivativeShape p k f j.castSucc ph).coeff n =
      p.fundamental * (k j : ℚ) * quarterTurn (fun ps => (f ps).coeff n) ph := by
    simp only [derivativeShape, Fin.lastCases_castSucc, coeff_C_mul]
    fin_cases ph <;> simp [quarterTurn]
  simp_rw [turn]
  exact phasePair_rotate _ _ _ _ _ nonzero

private theorem phaseField_vertical (p : RationalParameters) (k : Wavevector)
    (f : Fin 2 → Polynomial ℚ) (z : ℝ) (x : Horizontal) :
    deriv (fun t => phaseField p.parameters k f t x) z =
      phaseField p.parameters k (derivativeShape p k f (Fin.last 2)) z x := by
  let a : Projection.RatModes := fun _ => f
  have shapeDer (ph : Fin 2) :
      HasDerivAt (fun t => Projection.evalQ (depthCoordinate p.parameters t) (f ph))
        (Projection.evalQ (depthCoordinate p.parameters z) (C p.depth⁻¹ * (f ph).derivative)) z := by
    have h := evaluated_derivative p.parameters (Projection.realProfiles a) z 0 ph
    rw [Projection.differentiateDepth_realProfiles] at h
    simpa only [Projection.evaluateDepth_realProfiles, a, map_mul, Projection.evalQ_C, Rat.cast_inv,
      show (p.depth : ℝ) = p.parameters.physical.1.depth from rfl] using h
  have h := (((shapeDer 0).mul_const (Real.cos (angle k (p.parameters.fundamental • x)))).add
    ((shapeDer 1).mul_const (Real.sin (angle k (p.parameters.fundamental • x))))).const_mul (Real.sqrt 2)
  simpa only [phaseField, height_apply, Pi.add_apply, derivativeShape, Fin.lastCases_last] using h.deriv

private theorem phaseField_horizontal (p : RationalParameters) (k : Wavevector)
    (f : Fin 2 → Polynomial ℚ) (z : ℝ) (x : Horizontal) (j : Fin 2) :
    horizontalPartial (phaseField p.parameters k f z) x j =
      phaseField p.parameters k (derivativeShape p k f j.castSucc) z x := by
  let q := p.parameters.fundamental
  let a : PhaseVector := WithLp.toLp 2 (fun ph => Projection.evalQ (depthCoordinate p.parameters z) (f ph))
  have direction : directionFactor k (q • Pi.single j (1 : ℝ)) = q * (k j : ℝ) := by
    fin_cases j <;> simp [directionFactor, angle] <;> ring
  have h := height_hasDerivAt k a (q • Pi.single j 1) (q • x)
  rw [slope_eq_height, direction] at h
  unfold horizontalPartial
  have shift (t : ℝ) : q • (x + t • Pi.single j 1) = q • x + t • (q • Pi.single j 1) := by
    rw [smul_add, smul_comm q]
  change deriv (fun t : ℝ => height k a (q • (x + t • Pi.single j 1))) 0 = _
  simp_rw [shift]
  rw [h.deriv]
  simp [phaseField, height_apply, rotate, a, q, derivativeShape, quarterTurn,
    show (p.fundamental : ℝ) = p.parameters.fundamental from rfl]
  ring

namespace CartesianBasis

variable {ν : Type} (basis : CartesianBasis ν)

def field (p : Parameters) (n : ν) : SlabVelocity := fun z x i =>
  phaseField p (basis.wave n) (basis.shape n i) z x

def spectrum (n : ν) : VelocityProfiles := fun i => phaseSynthesis (basis.wave n) (basis.shape n i)

theorem spectrum_match (p : Parameters) (n : ν) : VelocityMatch p (basis.spectrum n) (basis.field p n) :=
  fun z x i => phaseSynthesis_value p (basis.wave n) (basis.shape n i) z x

theorem field_smooth (p : Parameters) (n : ν) : SmoothVelocity (basis.field p n) :=
  fun i => phaseField_smooth p (basis.wave n) (basis.shape n i)

def gradient (p : RationalParameters) (n : ν) : GradientProfiles := fun i j =>
  phaseSynthesis (basis.wave n) (derivativeShape p (basis.wave n) (basis.shape n i) j)

/-- The native depth derivative uses `1/H`, and the horizontal derivative
uses the real-phase rotation corresponding to multiplication by `i k`. -/
theorem gradient_match (p : RationalParameters) (n : ν) :
    GradientMatch p.parameters (basis.gradient p n) (basis.field p.parameters n) := by
  intro z x i j
  rw [gradient, phaseSynthesis_value]
  apply congrArg Complex.ofReal
  refine Fin.lastCases ?_ (fun axis => ?_) j
  · simp only [cartesianGradient, Fin.lastCases_last, field]
    exact (phaseField_vertical p (basis.wave n) (basis.shape n i) z x).symm
  · simp only [cartesianGradient, Fin.lastCases_castSucc, field]
    exact (phaseField_horizontal p (basis.wave n) (basis.shape n i) z x axis).symm

end CartesianBasis

variable {ν : Type} [Fintype ν]

/-- Exact synthesis of the stored rational velocity coefficients. -/
def velocityWords (a : ν → ℚ) : Coordinates ν := WithLp.toLp 2 (fun n => (a n : ℝ))

def velocitySpectrum (basis : CartesianBasis ν) (a : ν → ℚ) : VelocityProfiles :=
  fun i => ∑ n, C (rational (a n)) * basis.spectrum n i

theorem velocitySpectrum_match (p : Parameters) (basis : CartesianBasis ν) (a : ν → ℚ) :
    VelocityMatch p (velocitySpectrum basis a) (WetVolume.velocity (basis.field p) (velocityWords a)) := by
  intro z x i
  have constant (q : ℚ) : depthValue p z x (C (rational q)) = ((q : ℝ) : ℂ) :=
    (eval₂_C _ _).trans (GraphFlux.ExactSpectrum.value_rational _ _)
  simp only [velocitySpectrum, map_sum, map_mul, constant, basis.spectrum_match p _ z x i,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rfl

def gradientSpectrum (p : RationalParameters) (basis : CartesianBasis ν) (a : ν → ℚ) : GradientProfiles :=
  fun i j => ∑ n, C (rational (a n)) * basis.gradient p n i j

theorem gradientSpectrum_match (p : RationalParameters) (basis : CartesianBasis ν) (a : ν → ℚ) :
    GradientMatch p.parameters (gradientSpectrum p basis a)
      (WetVolume.velocity (basis.field p.parameters) (velocityWords a)) := by
  intro z x i j
  have constant (q : ℚ) : depthValue p.parameters z x (C (rational q)) = ((q : ℝ) : ℂ) :=
    (eval₂_C _ _).trans (GraphFlux.ExactSpectrum.value_rational _ _)
  simp only [gradientSpectrum, map_sum, map_mul, constant, basis.gradient_match p _ z x i j,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    WetVolume.gradient_velocity _ (basis.field_smooth p.parameters)]
  rfl

/-- The native vertical depth loop reads slot `d + 1` at output slot `d`. -/
theorem gradientSpectrum_vertical_coeff (p : RationalParameters) (basis : CartesianBasis ν)
    (a : ν → ℚ) (i : Fin 3) (d : ℕ) :
    (gradientSpectrum p basis a i (Fin.last 2)).coeff d =
      rational ((d + 1 : ℚ) / p.depth) * (velocitySpectrum basis a i).coeff (d + 1) := by
  simp only [gradientSpectrum, velocitySpectrum, CartesianBasis.gradient, CartesianBasis.spectrum,
    finsetSum_coeff, coeff_C_mul, phaseSynthesis_vertical_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Each signed horizontal Fourier slot is multiplied by the physical
integer-wave rotation, including every added velocity pair. -/
theorem gradientSpectrum_horizontal_coeff (p : RationalParameters) (basis : CartesianBasis ν)
    (nonzero : ∀ n, basis.wave n ≠ -basis.wave n) (a : ν → ℚ)
    (i : Fin 3) (j : Fin 2) (d : ℕ) (k : Wavevector) :
    (gradientSpectrum p basis a i j.castSucc).coeff d k =
      horizontalRotation p.fundamental j k * (velocitySpectrum basis a i).coeff d k := by
  have coeffScale (w : ℚ) (s : ExactSpectrum) : (rational w * s) k = (⟨⟨w, 0⟩, 0⟩ : GaussianRadical) * s k :=
    AddMonoidAlgebra.single_zero_mul_apply s _ k
  have sumEval (f : ν → ExactSpectrum) : (∑ n, f n) k = ∑ n, f n k := by
    change (∑ n, f n).coeff k = _
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rfl
  have row (n : ν) := phaseSynthesis_horizontal_coeff p (basis.wave n) k (nonzero n) (basis.shape n i) d j
  simp only [gradientSpectrum, velocitySpectrum, CartesianBasis.gradient, CartesianBasis.spectrum,
    finsetSum_coeff, coeff_C_mul, sumEval, coeffScale, row, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Convolve all Cartesian advection components before changing the depth
coordinate. Both inputs are the same stored stage's velocity and derivative. -/
def accelerationSpectrum (U : VelocityProfiles) (derivative : GradientProfiles) : VelocityProfiles :=
  fun i => ∑ j, U j * derivative i j

def acceleration (u : SlabVelocity) : SlabVelocity := fun z x i =>
  ∑ j, u z x j * cartesianGradient u z x i j

theorem accelerationSpectrum_match (p : Parameters) (U : VelocityProfiles) (dU : GradientProfiles)
    (u : SlabVelocity) (u_match : VelocityMatch p U u) (derivative_match : GradientMatch p dU u) :
    VelocityMatch p (accelerationSpectrum U dU) (acceleration u) := by
  intro z x i
  simp only [accelerationSpectrum, acceleration, map_sum, map_mul, u_match z x,
    derivative_match z x, Complex.ofReal_sum, Complex.ofReal_mul]

private def realCoefficient : ExactSpectrum →+ Radical where
  toFun := constantCoefficient
  map_zero' := rfl
  map_add' _ _ := rfl

private def columnPrimitive (h : ℚ) (r : ExactSpectrum) : DepthSpectrum →+ ExactSpectrum where
  toFun := columnSpectrum h r
  map_zero' := by simp [columnSpectrum]
  map_add' a b :=
    Polynomial.sum_add_index a b (fun i f => rational (h / (i + 1 : ℚ)) * f * r ^ (i + 1))
      (fun _ => by simp) (fun _ _ _ => by rw [mul_add, add_mul])

private def columnCoefficient (h : ℚ) (r : ExactSpectrum) : DepthSpectrum →+ Radical :=
  realCoefficient.comp (columnPrimitive h r)

private theorem realCoefficient_scale (w : ℚ) (a : ExactSpectrum) :
    realCoefficient (rational w * a) = algebraMap ℚ Radical w * realCoefficient a := by
  change (((AddMonoidAlgebra.single 0 ⟨⟨w, 0⟩, 0⟩ : ExactSpectrum) * a) 0).re = _
  rw [AddMonoidAlgebra.single_zero_mul_apply]
  change (⟨⟨w, 0⟩, 0⟩ * a 0 : GraphFlux.GaussianRadical).re = _
  simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero]
  rfl

private theorem columnCoefficient_monomial (h : ℚ) (r a : ExactSpectrum) (n : ℕ) :
    columnCoefficient h r (monomial n a) = realCoefficient (rational (h / (n + 1 : ℚ)) * a * r ^ (n + 1)) :=
  congrArg realCoefficient
    (Polynomial.sum_monomial_index a (fun i f => rational (h / (i + 1 : ℚ)) * f * r ^ (i + 1)) (by simp))

private theorem columnCoefficient_scale (h w : ℚ) (r : ExactSpectrum) (a : DepthSpectrum) :
    columnCoefficient h r (C (rational w) * a) = algebraMap ℚ Radical w * columnCoefficient h r a := by
  conv_lhs => rw [← Polynomial.sum_monomial_eq a, Polynomial.sum]
  conv_rhs => rw [← Polynomial.sum_monomial_eq a, Polynomial.sum]
  simp only [Finset.mul_sum, map_sum, C_mul_monomial, columnCoefficient_monomial]
  apply Finset.sum_congr rfl
  intro n _
  rw [show rational (h / (n + 1 : ℚ)) * (rational w * a.coeff n) * r ^ (n + 1) =
    rational w * (rational (h / (n + 1 : ℚ)) * a.coeff n * r ^ (n + 1)) by ring,
    realCoefficient_scale]

/-- One entry of the cached native weak test moment at the test degree
`i`, including the frozen depth primitive but excluding `rho * H`. -/
def weakMoment (r phase : ExactSpectrum) (A : DepthSpectrum) (i : ℕ) : Radical :=
  ∑ j ∈ A.support, algebraMap ℚ Radical (1 / (((i + j : ℕ) : ℚ) + 1)) *
    oppositeModes (phase * A.coeff j) (r ^ (i + j + 1))

/-- The exponent and divisor in each cached moment use the same successful
native depth-primitive word at the sum of the two polynomial indices. -/
theorem weakMoment_words (r phase : ExactSpectrum) (A : DepthSpectrum) (i : ℕ)
    (degree primitive : ℕ → U32)
    (input : ∀ j ∈ A.support, (degree (i + j)).val = i + j)
    (called : ∀ j ∈ A.support, NavierWetVolumeSource.column_primitive (degree (i + j)) =
      .ok (some (primitive (i + j)))) :
    weakMoment r phase A i =
      ∑ j ∈ A.support, algebraMap ℚ Radical (1 / ((primitive (i + j)).val : ℚ)) *
        oppositeModes (phase * A.coeff j) (r ^ (primitive (i + j)).val) := by
  unfold weakMoment
  apply Finset.sum_congr rfl
  intro j hj
  simp only [NavierWetVolumeSource.column_primitive_words (called j hj), input j hj, Nat.cast_add, Nat.cast_one]

private theorem phaseColumn_eq (h : ℚ) (r phase : ExactSpectrum) (f : Polynomial ℚ) (A : DepthSpectrum) :
    columnCoefficient h r (phaseProfile phase f * A) =
      ∑ i ∈ f.support, algebraMap ℚ Radical (h * f.coeff i) * weakMoment r phase A i := by
  conv_lhs => rw [phaseProfile, ← Polynomial.sum_monomial_eq f, Polynomial.sum,
    ← Polynomial.sum_monomial_eq A, Polynomial.sum]
  simp only [Polynomial.map_sum, Polynomial.map_monomial, Finset.sum_mul, Finset.mul_sum,
    monomial_mul_C, monomial_mul_monomial, map_sum, columnCoefficient_monomial, weakMoment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have factor : rational (h / (((i + j : ℕ) : ℚ) + 1)) * (rational (f.coeff i) * phase * A.coeff j) *
      r ^ (i + j + 1) = rational ((h * f.coeff i) * (1 / (((i + j : ℕ) : ℚ) + 1))) *
        (phase * A.coeff j * r ^ (i + j + 1)) := by
    simp only [div_eq_mul_inv, one_mul, map_mul]
    ring
  rw [factor, realCoefficient_scale, WetVolume.oppositeModes_eq, ← mul_assoc, ← map_mul]
  rfl

/-- The actual normalized phase contraction, scaled by the mass per
projected area. Summands with zero Fourier or depth support are absent. -/
def weakLoadWord (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (A : VelocityProfiles) (n : ν) : Radical :=
  algebraMap ℚ Radical (p.density * p.depth) * ∑ i, ∑ ph, ∑ d ∈ (basis.shape n i ph).support,
    algebraMap ℚ Radical ((basis.shape n i ph).coeff d) * weakMoment r (pair (basis.wave n) (unitPhase ph)) (A i) d

omit [Fintype ν] in
theorem weakLoadWord_eq_column (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (A : VelocityProfiles) (n : ν) : weakLoadWord p r basis A n =
      constantCoefficient (columnSpectrum p.depth r (C (rational p.density) *
        ∑ i, basis.spectrum n i * A i)) := by
  change _ = columnCoefficient p.depth r (C (rational p.density) * ∑ i, basis.spectrum n i * A i)
  simp only [weakLoadWord, columnCoefficient_scale, map_sum, CartesianBasis.spectrum, phaseSynthesis,
    Finset.sum_mul, phaseColumn_eq]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro ph _
  apply Finset.sum_congr rfl
  intro d _
  simp only [map_mul]
  ring

def weakLoad (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (A : VelocityProfiles) : Coordinates ν := WithLp.toLp 2 (fun n => realRadical (weakLoadWord p r basis A n))

omit [Fintype ν] in
/-- Each returned weak force is the physical, density-weighted test row
integrated from the bed through the original frozen top. -/
theorem weakLoad_physical (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (top : ∀ x, value (p.parameters.fundamental • x) r = (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : CartesianBasis ν) (U : VelocityProfiles) (dU : GradientProfiles) (u : SlabVelocity)
    (u_match : VelocityMatch p.parameters U u) (derivative_match : GradientMatch p.parameters dU u)
    (n : ν) : weakLoad p r basis (accelerationSpectrum U dU) n = columnMean p.parameters eta (fun z x =>
      p.parameters.physical.1.density * ∑ i, basis.field p.parameters n z x i * acceleration u z x i) := by
  change realRadical (weakLoadWord p r basis _ n) = _
  rw [weakLoadWord_eq_column]
  apply WetVolume.columnMoment_eq _ _ rfl _ _ top
  intro z x
  rw [map_mul, map_sum, show depthValue p.parameters z x (C (rational p.density)) =
    ((p.density : ℝ) : ℂ) from (eval₂_C _ _).trans (GraphFlux.ExactSpectrum.value_rational _ _)]
  simp only [map_mul, basis.spectrum_match p.parameters n z x,
    accelerationSpectrum_match p.parameters U dU u u_match derivative_match z x,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  rfl

/-- The contraction uses the same decoded rational field as the load table.
The finite sums of exact test columns give the Cartesian convective power. -/
theorem weakLoad_own_power (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (top : ∀ x, value (p.parameters.fundamental • x) r = (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : CartesianBasis ν) (a : ν → ℚ) (dU : GradientProfiles)
    (derivative_match : GradientMatch p.parameters dU (WetVolume.velocity (basis.field p.parameters) (velocityWords a))) :
    let u := WetVolume.velocity (basis.field p.parameters) (velocityWords a)
    inner ℝ (velocityWords a) (weakLoad p r basis (accelerationSpectrum (velocitySpectrum basis a) dU)) =
      GraphKinetic.advectiveBulk p.parameters u eta := by
  dsimp only
  let U := velocitySpectrum basis a
  let A := accelerationSpectrum U dU
  let u := WetVolume.velocity (basis.field p.parameters) (velocityWords a)
  have collect : C (rational p.density) * (∑ i, U i * A i) =
      ∑ n, C (rational (a n)) * (C (rational p.density) * ∑ i, basis.spectrum n i * A i) := by
    simp_rw [U, velocitySpectrum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have castScale (q : ℚ) (w : Radical) : realRadical (algebraMap ℚ Radical q * w) = (q : ℝ) * realRadical w := by
    change realRadical ((⟨q, 0⟩ : Radical) * w) = _
    rw [map_mul]
    simp [GraphFlux.ExactSpectrum.realRadical_apply]
  calc
    _ = ∑ n, realRadical (weakLoadWord p r basis A n) * (a n : ℝ) := by
      rw [PiLp.inner_apply]
      rfl
    _ = realRadical (columnCoefficient p.depth r (C (rational p.density) * ∑ i, U i * A i)) := by
      rw [collect]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [columnCoefficient_scale, castScale, weakLoadWord_eq_column]
      exact mul_comm _ _
    _ = GraphKinetic.advectiveBulk p.parameters u eta := by
      apply WetVolume.columnMoment_eq _ _ rfl _ _ top
      intro z x
      rw [map_mul, map_sum, show depthValue p.parameters z x (C (rational p.density)) =
        ((p.density : ℝ) : ℂ) from (eval₂_C _ _).trans (GraphFlux.ExactSpectrum.value_rational _ _)]
      have u_value (i : Fin 3) : depthValue p.parameters z x (U i) = (u z x i : ℂ) :=
        velocitySpectrum_match p.parameters basis a z x i
      have a_value (i : Fin 3) : depthValue p.parameters z x (A i) = (acceleration u z x i : ℂ) :=
        accelerationSpectrum_match p.parameters U dU u
          (velocitySpectrum_match p.parameters basis a) derivative_match z x i
      simp only [map_mul, u_value, a_value, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
      rfl

/-- Solenoidality and the impermeable bed identify that same cubic weak
contraction with the outward kinetic flux through the frozen graph. -/
theorem weakLoad_own_power_eq_flux (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (top : ∀ x, value (p.parameters.fundamental • x) r = (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : CartesianBasis ν) (a : ν → ℚ) (dU : GradientProfiles)
    (derivative_match : GradientMatch p.parameters dU (WetVolume.velocity (basis.field p.parameters) (velocityWords a)))
    (smooth : SmoothVelocity (WetVolume.velocity (basis.field p.parameters) (velocityWords a)))
    (heta : ContDiff ℝ ∞ eta)
    (periodic : GraphKinetic.PeriodicVelocity p.parameters (WetVolume.velocity (basis.field p.parameters) (velocityWords a)))
    (eta_periodic : ∀ x j, eta (x + p.parameters.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient (WetVolume.velocity (basis.field p.parameters) (velocityWords a)) z x j j = 0)
    (bed : ∀ x, WetVolume.velocity (basis.field p.parameters) (velocityWords a) (-p.parameters.physical.1.depth) x 2 = 0) :
    let u := WetVolume.velocity (basis.field p.parameters) (velocityWords a)
    inner ℝ (velocityWords a) (weakLoad p r basis (accelerationSpectrum (velocitySpectrum basis a) dU)) =
      normalizedMean p.parameters (fun x => GraphKinetic.kineticDensity p.parameters.physical.1.density u (eta x) x *
        GraphFlux.graphFlux u eta x) := by
  rw [weakLoad_own_power p r eta top basis a dU derivative_match]
  exact GraphKinetic.advectiveBulk_eq_top_flux p.parameters smooth heta periodic eta_periodic divergence bed

/-- The same stage velocity words supply all three Cartesian trial profiles
and the nine derivatives in the convection table. -/
def stageWeakLoad (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (a : ν → ℚ) : Coordinates ν :=
  weakLoad p r basis (accelerationSpectrum (velocitySpectrum basis a) (gradientSpectrum p basis a))

theorem stageWeakLoad_physical (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (top : ∀ x, value (p.parameters.fundamental • x) r = (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : CartesianBasis ν) (a : ν → ℚ) (n : ν) :
    let u := WetVolume.velocity (basis.field p.parameters) (velocityWords a)
    stageWeakLoad p r basis a n = columnMean p.parameters eta (fun z x =>
      p.parameters.physical.1.density * ∑ i, basis.field p.parameters n z x i * acceleration u z x i) :=
  weakLoad_physical p r eta top basis _ _ _ (velocitySpectrum_match p.parameters basis a)
    (gradientSpectrum_match p basis a) n

theorem stageWeakLoad_own_power (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (top : ∀ x, value (p.parameters.fundamental • x) r = (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : CartesianBasis ν) (a : ν → ℚ) :
    inner ℝ (velocityWords a) (stageWeakLoad p r basis a) =
      GraphKinetic.advectiveBulk p.parameters (WetVolume.velocity (basis.field p.parameters) (velocityWords a)) eta :=
  weakLoad_own_power p r eta top basis a _ (gradientSpectrum_match p basis a)

theorem stageWeakLoad_own_power_eq_flux (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (top : ∀ x, value (p.parameters.fundamental • x) r = (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : CartesianBasis ν) (a : ν → ℚ)
    (heta : ContDiff ℝ ∞ eta)
    (periodic : GraphKinetic.PeriodicVelocity p.parameters (WetVolume.velocity (basis.field p.parameters) (velocityWords a)))
    (eta_periodic : ∀ x j, eta (x + p.parameters.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient (WetVolume.velocity (basis.field p.parameters) (velocityWords a)) z x j j = 0)
    (bed : ∀ x, WetVolume.velocity (basis.field p.parameters) (velocityWords a) (-p.parameters.physical.1.depth) x 2 = 0) :
    let u := WetVolume.velocity (basis.field p.parameters) (velocityWords a)
    inner ℝ (velocityWords a) (stageWeakLoad p r basis a) =
      normalizedMean p.parameters (fun x => GraphKinetic.kineticDensity p.parameters.physical.1.density u (eta x) x *
        GraphFlux.graphFlux u eta x) :=
  weakLoad_own_power_eq_flux p r eta top basis a _ (gradientSpectrum_match p basis a)
    (WetVolume.velocity_smooth _ (basis.field_smooth p.parameters) _) heta periodic eta_periodic divergence bed

end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower
