import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Quadrature

/-! The independent native column primitive and the signed physical
horizontal divergence of its coefficients. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ResidualPolynomial (RationalParameters)
open GraphFlux (ExactSpectrum Spectrum)
open GraphFlux.ExactSpectrum (band lift rational value value_band value_rational complexRadical)
open GraphKinetic (DepthSpectrum depthValue horizontalRotation)
open GraphWindImpulse (Trajectory)
open scoped BigOperators ComplexConjugate Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

private def sampledDepth (c : Trajectory) (θ : ℚ) (a : Fin 3) : DepthSpectrum :=
  ∑ j : Fin 3, C (rational (θ ^ j.val)) * sourceDepth c j a

private theorem sampledDepth_coeff (c : Trajectory) (θ : ℚ) (a : Fin 3) (n : ℕ) :
    (sampledDepth c θ a).coeff n = sampleProfile c θ a n := by
  simp only [sampledDepth, finsetSum_coeff, coeff_C_mul, sampleProfile, sourceDepth,
    GraphKinetic.coeff_modePolynomial]

private theorem sampledDepth_degree (c : Trajectory) (θ : ℚ) (a : Fin 3) :
    (sampledDepth c θ a).natDegree ≤ profileDegree c a := by
  unfold sampledDepth
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (sourceDepth_degree c j a)

private theorem depthValue_sampledDepth (c : Trajectory) (θ : ℚ) (a : Fin 3) (z : ℝ) (x : Horizontal) :
    depthValue c.parameters z x (sampledDepth c θ a) = (c.velocity (θ : ℝ) z x a : ℂ) := by
  have constant (u : ExactSpectrum) :
      depthValue c.parameters z x (C u) = value (c.parameters.fundamental • x) u := eval₂_C _ _
  simp only [sampledDepth, map_sum, map_mul, constant, value_rational, depthValue_sourceDepth,
    GraphWindImpulse.velocity_time_sum, Complex.ofReal_sum, Complex.ofReal_mul, Rat.cast_pow, Complex.ofReal_pow]

/-- Primitive from the impermeable bed through the indicated chart, with
the physical depth Jacobian included. -/
def sampleColumn (c : Trajectory) (θ : ℚ) (j : Fin 2) (r : ExactSpectrum) : ExactSpectrum :=
  ∑ n ∈ Finset.range (profileDegree c j.castSucc + 1),
    rational (c.parametersQ.depth / (n + 1 : ℚ)) * sampleProfile c θ j.castSucc n * r ^ (n + 1)

private theorem sampleColumn_value (c : Trajectory) (θ : ℚ) (j : Fin 2) (r : ExactSpectrum)
    (x : Horizontal) (top : ℝ)
    (chart : value (c.parameters.fundamental • x) r = (depthCoordinate c.parameters top : ℂ)) :
    value (c.parameters.fundamental • x) (sampleColumn c θ j r) =
      Complex.ofReal (∫ z in -c.parameters.physical.1.depth..top, c.velocity (θ : ℝ) z x j.castSucc) := by
  have cover :
      (sampledDepth c θ j.castSucc).support ⊆ Finset.range (profileDegree c j.castSucc + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp n hn).trans
      (sampledDepth_degree c θ j.castSucc)))
  have real := GraphKinetic.columnSpectrum_value c.parameters c.parametersQ.depth rfl
    (sampledDepth c θ j.castSucc) r top x chart
  rw [GraphKinetic.columnSpectrum_eq_range _ _ _ _ cover] at real
  simp_rw [sampledDepth_coeff, depthValue_sampledDepth, Complex.ofReal_re] at real
  have profile (n : ℕ) : conj (value (c.parameters.fundamental • x) (sampleProfile c θ j.castSucc n)) =
      value (c.parameters.fundamental • x) (sampleProfile c θ j.castSucc n) := by
    simp only [sampleProfile, map_sum, map_mul, value_rational, value_band, Complex.conj_ofReal]
  have realSpectrum : conj (value (c.parameters.fundamental • x) (sampleColumn c θ j r)) =
      value (c.parameters.fundamental • x) (sampleColumn c θ j r) := by
    simp only [sampleColumn, map_sum, map_mul, map_pow, value_rational, chart, Complex.conj_ofReal, profile]
  rw [← Complex.conj_eq_iff_re.mp realSpectrum]
  exact congrArg Complex.ofReal real

def sampleExcessColumn (c : Trajectory) (θ : ℚ) (j : Fin 2) : ExactSpectrum :=
  ∑ n ∈ Finset.range (profileDegree c j.castSucc + 1),
    rational (c.parametersQ.depth / (n + 1 : ℚ)) *
      (sampleProfile c θ j.castSucc n * (sampleChart c θ ^ (n + 1) - 1))

private theorem sampleExcessColumn_eq (c : Trajectory) (θ : ℚ) (j : Fin 2) :
    sampleExcessColumn c θ j = sampleColumn c θ j (sampleChart c θ) - sampleColumn c θ j 1 := by
  unfold sampleExcessColumn sampleColumn
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [one_pow]; ring

theorem value_sampleExcessColumn (c : Trajectory) (θ : ℚ) (j : Fin 2) (x : Horizontal) :
    value (c.parameters.fundamental • x) (sampleExcessColumn c θ j) =
      (excessColumn c (θ : ℝ) x j : ℂ) := by
  have wetChart : value (c.parameters.fundamental • x) (sampleChart c θ) =
      (depthCoordinate c.parameters (c.graph (θ : ℝ) x) : ℂ) := by
    rw [sampleChart_eq, GraphWindImpulse.value_atTime, GraphWindImpulse.timeValue_depthTime]
  have flatChart : value (c.parameters.fundamental • x) (1 : ExactSpectrum) =
      (depthCoordinate c.parameters 0 : ℂ) := by
    simp [depthCoordinate, c.parameters.physical.2.depth.ne']
  change _ = Complex.ofReal ((∫ z in -c.parameters.physical.1.depth..c.graph (θ : ℝ) x,
      c.velocity (θ : ℝ) z x j.castSucc) -
    (∫ z in -c.parameters.physical.1.depth..(0 : ℝ), c.velocity (θ : ℝ) z x j.castSucc))
  simp only [sampleExcessColumn_eq, map_sub, sampleColumn_value _ _ _ _ _ _ wetChart,
    sampleColumn_value _ _ _ _ _ _ flatChart, Complex.ofReal_sub]

private theorem rotation_value (p : RationalParameters) (j : Fin 2) (k : Wavevector) :
    complexRadical (horizontalRotation p.fundamental j k) =
      ⟨0, p.parameters.fundamental * (k j : ℝ)⟩ := by
  apply Complex.ext <;> simp [horizontalRotation, show (p.fundamental : ℝ) = p.parameters.fundamental from rfl]

private theorem physical_single_derivative (p : RationalParameters) (a : ExactSpectrum)
    (k : Wavevector) (x : Horizontal) (j : Fin 2) :
    let v := a k
    HasDerivAt
      (fun s : ℝ => (value (p.parameters.fundamental • (x + s • Pi.single j 1))
        (AddMonoidAlgebra.single k v)).re)
      ((value (p.parameters.fundamental • x)
        (AddMonoidAlgebra.single k (horizontalRotation p.fundamental j k * v))).re) 0 := by
  let z := complexRadical (a k)
  let q := p.parameters.fundamental
  let u := WithLp.toLp 2 ![z.re / Real.sqrt 2, -z.im / Real.sqrt 2]
  have sqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have trace (y : Horizontal) : (value y (AddMonoidAlgebra.single k (a k))).re = height k u y := by
    simp [value, height_apply, u, z, Complex.mul_re]
    field_simp
    ring
  have direction : directionFactor k (q • Pi.single j (1 : ℝ)) = q * (k j : ℝ) := by
    fin_cases j <;> simp [directionFactor, angle] <;> ring
  have power (s : ℝ) : q • (x + s • Pi.single j 1) = q • x + s • (q • Pi.single j 1) := by
    rw [smul_add, smul_comm q]
  have field : (fun s : ℝ => (value (q • (x + s • Pi.single j 1))
        (AddMonoidAlgebra.single k (a k))).re) =
      (fun s : ℝ => height k u (q • x + s • (q • Pi.single j 1))) := by
    funext s
    rw [trace, power]
  have rate : (value (q • x)
      (AddMonoidAlgebra.single k (horizontalRotation p.fundamental j k * a k))).re =
      slope k u (q • Pi.single j 1) (q • x) := by
    rw [FreeSurfaceHorizontalRealization.slope, direction]
    simp [value, map_mul, rotation_value, u, z, q, Complex.mul_re]
    field_simp
    ring
  change HasDerivAt (fun s : ℝ => (value (q • (x + s • Pi.single j 1))
    (AddMonoidAlgebra.single k (a k))).re) _ 0
  rw [field, rate]
  exact height_hasDerivAt k u (q • Pi.single j 1) (q • x)

/-- Differentiating in physical horizontal metres multiplies each signed
coefficient by the native rotation (i k_0 k_j). -/
theorem physical_signedDerivative (p : RationalParameters) (a : ExactSpectrum) (x : Horizontal)
    (j : Fin 2) :
    horizontalPartial (Spectrum.physical p.parameters (lift a)) x j =
      Spectrum.physical p.parameters (lift (signedDerivative p.fundamental j a)) x := by
  have expand (y : Horizontal) : (value (p.parameters.fundamental • y) a).re =
      ∑ k ∈ a.coeff.support, (value (p.parameters.fundamental • y) (AddMonoidAlgebra.single k (a k))).re := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_single a]
    change Complex.reAddGroupHom (value (p.parameters.fundamental • y)
      (∑ k ∈ a.coeff.support, AddMonoidAlgebra.single k (a k))) = _
    simp only [map_sum, Complex.coe_reAddGroupHom]
  change deriv (fun s : ℝ => (value _ a).re) 0 = (value _ _).re
  simp_rw [expand]
  have derivatives := (HasDerivAt.fun_sum (u := a.coeff.support) fun k _ =>
    physical_single_derivative p a k x j).deriv
  rw [derivatives]
  change _ = Complex.reAddGroupHom (value _ (signedDerivative p.fundamental j a))
  simp only [signedDerivative, map_sum, Complex.coe_reAddGroupHom]

private theorem signedDerivative_hermitian (p : RationalParameters) (j : Fin 2)
    {a : ExactSpectrum} (real : Spectrum.Hermitian (lift a)) :
    Spectrum.Hermitian (lift (signedDerivative p.fundamental j a)) := by
  rw [Spectrum.hermitian_iff] at real ⊢
  intro k
  have negative : complexRadical (horizontalRotation p.fundamental j (-k)) =
      conj (complexRadical (horizontalRotation p.fundamental j k)) := by
    rw [rotation_value, rotation_value]
    apply Complex.ext <;> simp
  have coefficient (l : Wavevector) :
      lift (signedDerivative p.fundamental j a) l =
        complexRadical (horizontalRotation p.fundamental j l) * lift a l := by
    simp only [GraphFlux.ExactSpectrum.lift_coeff, signedDerivative_coeff, map_mul]
  rw [coefficient, coefficient, negative, real k, map_mul]

def sampleColumnRate (c : Trajectory) (θ : ℚ) : ExactSpectrum :=
  -∑ j : Fin 2, signedDerivative c.parametersQ.fundamental j (sampleExcessColumn c θ j)

/-- The Cartesian native sample agrees coefficientwise with the divergence
of the independently integrated column at every rational time. -/
theorem sampleRate_eq_sampleColumnRate (c : Trajectory) (θ : ℚ) :
    sampleRate c θ = sampleColumnRate c θ := by
  have hermitian (j : Fin 2) : Spectrum.Hermitian (lift (sampleExcessColumn c θ j)) := by
    apply Spectrum.Hermitian.of_real (f := fun y => excessColumn c θ (c.parameters.fundamental⁻¹ • y) j)
    intro x
    simpa only [value, RingHom.comp_apply, smul_smul, mul_inv_cancel₀ c.parameters.fundamental_pos.ne',
      one_smul] using value_sampleExcessColumn c θ j (c.parameters.fundamental⁻¹ • x)
  have synthesis (x : Horizontal) :
      value (c.parameters.fundamental • x) (sampleColumnRate c θ) = (rate c θ x : ℂ) := by
    rw [rate_eq_neg_divergence, sampleColumnRate, map_neg, map_sum, Complex.ofReal_neg, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have field : Spectrum.physical c.parameters (lift (sampleExcessColumn c θ j)) =
        fun y => excessColumn c θ y j := funext fun y => congrArg Complex.re (value_sampleExcessColumn c θ j y)
    have derivative := physical_signedDerivative c.parametersQ (sampleExcessColumn c θ j) x j
    change horizontalPartial (Spectrum.physical c.parameters (lift (sampleExcessColumn c θ j))) x j =
      Spectrum.physical c.parameters (lift (signedDerivative c.parametersQ.fundamental j (sampleExcessColumn c θ j))) x
      at derivative
    rw [← field, derivative]
    exact ((signedDerivative_hermitian c.parametersQ j (hermitian j)).ofReal_denote _).symm
  have equality : lift (sampleRate c θ) = lift (sampleColumnRate c θ) := by
    apply Spectrum.evaluate_ext
    intro x
    have hv := (value_sampleRate c θ (c.parameters.fundamental⁻¹ • x)).trans
      (synthesis (c.parameters.fundamental⁻¹ • x)).symm
    simpa only [value, RingHom.comp_apply, smul_smul, mul_inv_cancel₀ c.parameters.fundamental_pos.ne',
      one_smul] using hv
  apply AddMonoidAlgebra.ext
  intro k
  apply GraphFlux.ExactSpectrum.complexRadical_injective
  simpa only [GraphFlux.ExactSpectrum.lift_coeff] using congrArg (fun a : Spectrum => a k) equality

/-- The original physical duration scales every independently accumulated
column coefficient, giving square metres before taking divergence. -/
def integratedColumnSpectrum (c : Trajectory) (j : Fin 2) : ExactSpectrum :=
  ∑ i : Node c, rational (c.duration * weight c i) * sampleExcessColumn c (node c i) j

private theorem signedDerivative_weightedSum {ι : Type*} [Fintype ι] (fundamental : ℚ)
    (j : Fin 2) (a : ι → ℚ) (v : ι → ExactSpectrum) :
    signedDerivative fundamental j (∑ i, rational (a i) * v i) =
      ∑ i, rational (a i) * signedDerivative fundamental j (v i) := by
  have scale (u : ExactSpectrum) (q : ℚ) (k : Wavevector) :
      (rational q * u) k = rational q 0 * u k := by
    let z := algebraMap GraphFlux.Radical GraphFlux.GaussianRadical (algebraMap ℚ GraphFlux.Radical q)
    change ((AddMonoidAlgebra.single 0 z : ExactSpectrum) * u) k =
      (AddMonoidAlgebra.single 0 z : ExactSpectrum) 0 * u k
    simp only [AddMonoidAlgebra.single_zero_mul_apply, AddMonoidAlgebra.single_apply, if_true]
  apply AddMonoidAlgebra.ext
  intro k
  have sumCoeff (u : ι → ExactSpectrum) : (∑ i, u i) k = ∑ i, u i k := by
    change (∑ i, u i).coeff k = _
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rfl
  simp only [signedDerivative_coeff, sumCoeff, scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The final full-field native height also equals the signed divergence
after accumulating both independent Cartesian discharge components. -/
theorem spectrum_eq_integratedColumnDivergence (c : Trajectory) :
    spectrum c = -∑ j : Fin 2,
      signedDerivative c.parametersQ.fundamental j (integratedColumnSpectrum c j) := by
  simp only [spectrum, integratedColumnSpectrum, sampleRate_eq_sampleColumnRate, sampleColumnRate,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, signedDerivative_weightedSum]
  rw [Finset.sum_comm]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
