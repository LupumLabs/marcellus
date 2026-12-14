import Navier.FreeSurfaceResponseCurl.GraphKinetic.Operands

/-! Keep the vertical polynomial and horizontal convolution independent
until substituting the moving upper limit. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open ResidualPolynomial (RationalParameters)
open GraphFlux (ExactSpectrum Radical)
open GraphFlux.ExactSpectrum (value rational pair modalAt realRadical)
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev DepthSpectrum := Polynomial ExactSpectrum

def modePolynomial (f : Projection.RatModes) : DepthSpectrum :=
  ∑ m : Fin 3,
    ((f m 0).map rational * C (pair (responseBand.frequency m).wavevector ![1, 0]) +
      (f m 1).map rational * C (pair (responseBand.frequency m).wavevector ![0, 1]))

theorem eval_modePolynomial (f : Projection.RatModes) (r : ExactSpectrum) :
    (modePolynomial f).eval r = modalAt (fun m _ ph => f m ph) r 0 := by
  simp only [modePolynomial, modalAt, eval_finsetSum, eval_add, eval_mul, eval_C, eval_map]

def depthValue (p : Parameters) (z : ℝ) (x : Horizontal) : DepthSpectrum →+* ℂ :=
  Polynomial.eval₂RingHom (value (p.fundamental • x)) (depthCoordinate p z : ℂ)

theorem value_eval (p : Parameters) (z : ℝ) (x : Horizontal) (a : DepthSpectrum)
    (r : ExactSpectrum) (hr : value (p.fundamental • x) r = (depthCoordinate p z : ℂ)) :
    value (p.fundamental • x) (a.eval r) = depthValue p z x a := by
  change value (p.fundamental • x) (a.eval₂ (RingHom.id _) r) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id, hr]
  rfl

def modeField (p : Parameters) (a : Projection.RatModes) (z : ℝ)
    (x : Horizontal) : ℝ :=
  physicalHeight p (fun m => Projection.evaluateModal (fun n _ ph => a n ph)
    (depthCoordinate p z) m 0) x

theorem depthValue_modePolynomial (p : Parameters) (a : Projection.RatModes) (z : ℝ)
    (x : Horizontal) :
    depthValue p z x (modePolynomial a) = (modeField p a z x : ℂ) := by
  have comp : (value (p.fundamental • x)).comp rational =
      Complex.ofRealHom.comp (algebraMap ℚ ℝ) :=
    RingHom.ext (GraphFlux.ExactSpectrum.value_rational _)
  have poly (m : Fin 3) (ph : Fin 2) :
      depthValue p z x ((a m ph).map rational) =
        (Projection.evalQ (depthCoordinate p z) (a m ph) : ℂ) := by
    change ((a m ph).map rational).eval₂ (value (p.fundamental • x)) _ = _
    rw [eval₂_map, comp]
    exact (Polynomial.hom_eval₂ _ (algebraMap ℚ ℝ) Complex.ofRealHom _).symm
  rw [modePolynomial, map_sum]
  unfold modeField physicalHeight bandHeight
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [map_add, map_mul, poly]
  simp only [depthValue, coe_eval₂RingHom, eval₂_C,
    GraphFlux.ExactSpectrum.value_pair, height_apply, GraphFlux.ExactSpectrum.phases,
    Projection.evaluateModal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Rat.cast_zero, Rat.cast_one]
  norm_cast
  ring

theorem modeField_smooth (p : Parameters) (a : Projection.RatModes) :
    ContDiff ℝ ∞ (Transport.packed (modeField p a)) := by
  unfold Transport.packed
  simp only [modeField, physicalHeight, bandHeight, height_apply,
    Projection.evaluateModal]
  apply ContDiff.sum
  intro m _
  have jet (ph : Fin 2) : ContDiff ℝ ∞ (fun q : Transport.SlabPoint =>
      Projection.evalQ (depthCoordinate p q.2) (a m ph)) := by
    simp_rw [← Projection.evaluateDepth_realProfiles a _ m ph]
    change ContDiff ℝ ∞ (fun q : Transport.SlabPoint =>
      ((Projection.realProfiles a) m ph).eval (depthCoordinate p q.2))
    exact (((Projection.realProfiles a) m ph).contDiff_aeval (𝕜 := ℝ) ∞).comp
      (by unfold depthCoordinate; fun_prop)
  have phase : ContDiff ℝ ∞ (fun q : Transport.SlabPoint =>
      angle (responseBand.frequency m).wavevector
        (p.fundamental • (![q.1.1, q.1.2] : Horizontal))) := by
    simp only [angle, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  exact contDiff_const.mul (((jet 0).mul phase.cos).add ((jet 1).mul phase.sin))

theorem modeField_periodic (p : Parameters) (a : Projection.RatModes) (z : ℝ)
    (x : Horizontal) (j : Fin 2) :
    modeField p a z (x + p.period • Pi.single j 1) = modeField p a z x :=
  Transport.physicalHeight_periodic p _ x j

/-- Differentiate the fixed Eulerian field in the indicated Cartesian
direction before substituting any graph coordinate. -/
def modeDerivative (p : RationalParameters) (a : Projection.RatModes) (j : Fin 3) :
    Projection.RatModes := fun m ph =>
  Fin.lastCases (C p.depth⁻¹ * (a m ph).derivative)
    (fun k => C (Projection.waveQ p.fundamental m k) * Stretching.quarterTurn (a m) ph) j

theorem modeField_derivative (p : RationalParameters) (a : Projection.RatModes) (j : Fin 3)
    (z : ℝ) (x : Horizontal) :
    modeField p.parameters (modeDerivative p a j) z x =
      Transport.derivative (modeField p.parameters a) j z x := by
  rw [← Transport.gradient_eq_derivative (fun z x _ => modeField p.parameters a z x) 2 j z x
    ((modeField_smooth _ _).differentiable (by simp))]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change modeField p.parameters (modeDerivative p a (Fin.last 2)) z x =
      deriv (fun t => modeField p.parameters a t x) z
    symm
    apply HasDerivAt.deriv
    unfold modeField
    apply physicalHeight_depth_derivative
    intro m ph
    simp only [Projection.evaluateModal, PiLp.toLp_apply, modeDerivative, Fin.lastCases_last,
      map_mul, Projection.evalQ_C, Rat.cast_inv]
    simp_rw [← Projection.evaluateDepth_realProfiles a]
    rw [← Projection.evaluateDepth_realProfiles (fun m ph => (a m ph).derivative),
      ← Projection.differentiateDepth_realProfiles]
    exact evaluated_derivative p.parameters (Projection.realProfiles a) z m ph
  · simp only [Stretching.cartesianGradient, Fin.lastCases_castSucc]
    change modeField p.parameters (modeDerivative p a k.castSucc) z x =
      horizontalPartial (modeField p.parameters a z) x k
    unfold modeField
    rw [physicalHeight_horizontalPartial]
    congr 1
    funext m
    apply PiLp.ext
    intro ph
    simp only [Projection.evaluateModal, PiLp.toLp_apply, modeDerivative, Fin.lastCases_castSucc,
      map_mul, Projection.evalQ_C, Projection.waveQ_cast p.parameters p.fundamental rfl,
      PiLp.smul_apply, smul_eq_mul, phaseTurn_apply]
    fin_cases ph <;> simp [Stretching.quarterTurn]

/-- Native depth iteration multiplies each coefficient by one succeeding
power of the graph chart and the analytic primitive factor h / (n + 1). -/
def columnSpectrum (h : ℚ) (chart : ExactSpectrum) (a : DepthSpectrum) : ExactSpectrum :=
  ∑ n ∈ a.support, rational (h / (n + 1 : ℚ)) * a.coeff n * chart ^ (n + 1)

/-- A dense native coefficient array can include zero slots. Its loop still
sums the same supported polynomial. -/
theorem columnSpectrum_eq_range (h : ℚ) (chart : ExactSpectrum) (a : DepthSpectrum) (n : ℕ)
    (covers : a.support ⊆ Finset.range n) :
    columnSpectrum h chart a =
      ∑ j ∈ Finset.range n, rational (h / (j + 1 : ℚ)) * a.coeff j * chart ^ (j + 1) := by
  unfold columnSpectrum
  apply Finset.sum_subset covers
  intro j _ absent
  simp [Polynomial.notMem_support_iff.mp absent]

/-- Dense evaluation uses the same chart powers, with the zeroth power
included and no primitive factor. -/
theorem eval_eq_range (chart : ExactSpectrum) (a : DepthSpectrum) (n : ℕ)
    (covers : a.support ⊆ Finset.range n) :
    a.eval chart = ∑ j ∈ Finset.range n, a.coeff j * chart ^ j := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  apply Finset.sum_subset covers
  intro j _ absent
  simp [Polynomial.notMem_support_iff.mp absent]

theorem chartPower_eq {chart : ExactSpectrum} {powers : ℕ → ExactSpectrum}
    (initial : powers 0 = 1) (step : ∀ j, powers (j + 1) = powers j * chart) (j : ℕ) :
    powers j = chart ^ j := by
  induction j with
  | zero => simpa using initial
  | succ j ih => rw [step, ih, pow_succ]

private theorem depthCoordinate_bed (p : Parameters) :
    depthCoordinate p (-p.physical.1.depth) = 0 := by
  simp [depthCoordinate]

private theorem depthMonomial_integral (p : Parameters) (n : ℕ) (top : ℝ) :
    (∫ z in -p.physical.1.depth..top, (depthCoordinate p z) ^ n) =
      p.physical.1.depth / (n + 1 : ℝ) * (depthCoordinate p top) ^ (n + 1) := by
  have h := p.physical.2.depth.ne'
  have dn : (n + 1 : ℝ) ≠ 0 := by positivity
  have chartDeriv (z : ℝ) : HasDerivAt (depthCoordinate p) (1 / p.physical.1.depth) z :=
    ((hasDerivAt_id z).add_const _).div_const _
  have primitive (z : ℝ) : HasDerivAt
      (fun t => p.physical.1.depth / (n + 1 : ℝ) * (depthCoordinate p t) ^ (n + 1))
      ((depthCoordinate p z) ^ n) z := by
    have derivative := ((chartDeriv z).pow (n + 1)).const_mul
      (p.physical.1.depth / (n + 1 : ℝ))
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at derivative
    have scale : p.physical.1.depth / (n + 1 : ℝ) *
        ((n + 1 : ℝ) * (depthCoordinate p z) ^ n * (1 / p.physical.1.depth)) =
          (depthCoordinate p z) ^ n := by field_simp
    rwa [scale] at derivative
  have hc : Continuous (fun z => (depthCoordinate p z) ^ n) := by unfold depthCoordinate; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primitive z)
      (hc.intervalIntegrable _ _), depthCoordinate_bed, zero_pow (Nat.succ_ne_zero _),
      mul_zero, sub_zero]

theorem columnSpectrum_value (p : Parameters) (h : ℚ) (hh : (h : ℝ) = p.physical.1.depth)
    (a : DepthSpectrum) (r : ExactSpectrum) (top : ℝ) (x : Horizontal)
    (hr : value (p.fundamental • x) r = (depthCoordinate p top : ℂ)) :
    (value (p.fundamental • x) (columnSpectrum h r a)).re =
      ∫ z in -p.physical.1.depth..top, (depthValue p z x a).re := by
  let c (n : ℕ) := (value (p.fundamental • x) (a.coeff n)).re
  have terms (z : ℝ) : (depthValue p z x a).re =
      ∑ n ∈ a.support, c n * (depthCoordinate p z) ^ n := by
    change Complex.reAddGroupHom (a.eval₂ (value (p.fundamental • x)) (depthCoordinate p z : ℂ)) = _
    rw [Polynomial.eval₂_eq_sum]
    simp only [Polynomial.sum, map_sum, Complex.coe_reAddGroupHom, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, c]
  simp_rw [terms]
  rw [intervalIntegral.integral_finsetSum]
  · unfold columnSpectrum
    change Complex.reAddGroupHom (value (p.fundamental • x) (∑ n ∈ a.support,
      rational (h / (n + 1 : ℚ)) * a.coeff n * r ^ (n + 1))) = _
    simp only [map_sum, map_mul, map_pow, GraphFlux.ExactSpectrum.value_rational, hr,
      ← Complex.ofReal_pow, Complex.coe_reAddGroupHom, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, hh,
      intervalIntegral.integral_const_mul, depthMonomial_integral, c]
    exact Finset.sum_congr rfl fun n _ => by ring
  · intro n _
    have hc : Continuous (fun z => c n * (depthCoordinate p z) ^ n) := by
      unfold depthCoordinate
      fun_prop
    exact hc.intervalIntegrable _ _

def constantCoefficient (a : ExactSpectrum) : Radical := (a 0).re

theorem constantCoefficient_mean (p : Parameters) (a : ExactSpectrum) (f : Horizontal → ℝ)
    (pointwise : ∀ x, (value (p.fundamental • x) a).re = f x) :
    realRadical (constantCoefficient a) = normalizedMean p f := by
  have field : GraphFlux.Spectrum.physical p (GraphFlux.ExactSpectrum.lift a) = f := funext pointwise
  rw [← field, GraphFlux.Spectrum.normalizedMean_physical]
  simp [constantCoefficient]

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
