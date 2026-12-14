import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Source
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.SourceCartesian
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.SourceSamples
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.ProjectionNative

/-! Exact time and depth polynomials for the signed Cartesian graph rate. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Sector)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (band rational value value_rational)
open GraphKinetic (DepthSpectrum modePolynomial depthValue)
open GraphWindImpulse (Trajectory TimeSpectrum atTime timeValue)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

/-- The vertical component and both horizontal components have different
dense depth lengths. In the longitudinal contribution one derivative has
already been taken before sampling either horizontal component. -/
def profileDegree (c : Trajectory) (a : Fin 3) : ℕ :=
  Fin.lastCases (c.order .poloidal + 1)
    (fun _ => max (c.order .poloidal) (c.order .transverse)) a

private theorem activeProfile_degree (c : Trajectory) (rows : Projection.Rate)
    (s : Sector) (m : Fin 3) (ph : Fin 2) :
    (Projection.activeProfile c.order rows s m ph).natDegree ≤
      c.order s + if s = .poloidal then 1 else 0 := by
  unfold Projection.activeProfile
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases active : i.val < c.order s
  · apply (natDegree_C_mul_le _ _).trans ((GraphWindImpulse.shape_degree s i).trans ?_)
    split <;> omega
  · simp [active]

private theorem modal_degree (c : Trajectory) (j m a : Fin 3) (ph : Fin 2) :
    (GraphWindImpulse.sourceModal c j m a ph).natDegree ≤ profileDegree c a := by
  let w := Projection.activeProfile c.order (GraphWindImpulse.sourceRate c j) .poloidal
  let b := Projection.activeProfile c.order (GraphWindImpulse.sourceRate c j) .transverse
  have hw (i : Fin 2) : (w m i).natDegree ≤ c.order .poloidal + 1 :=
    activeProfile_degree c _ .poloidal m i
  have hb : (b m ph).natDegree ≤ c.order .transverse := activeProfile_degree c _ .transverse m ph
  change (Projection.velocityPolynomials c.parametersQ.depth c.parametersQ.fundamental w b m a ph).natDegree ≤ _
  rw [profileDegree]
  refine Fin.lastCases ?_ (fun k => ?_) a
  · exact hw ph
  · simp only [Fin.lastCases_castSucc, Projection.velocityPolynomials, Stretching.scaledVelocityEntry]
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_C_mul_le _ _).trans
      have derivative (i : Fin 2) : (w m i).derivative.natDegree ≤ max (c.order .poloidal) (c.order .transverse) :=
        (natDegree_derivative_le _).trans (by have h := hw i; omega)
      fin_cases ph
      · exact derivative 1
      · change (-(w m 0).derivative).natDegree ≤ _
        rw [natDegree_neg]
        exact derivative 0
    · have h := hb.trans (le_max_right (c.order .poloidal) (c.order .transverse))
      fin_cases k
      · change (-C (Projection.waveQ c.parametersQ.fundamental m 1) * _).natDegree ≤ _
        rw [← map_neg]
        exact (natDegree_C_mul_le _ _).trans h
      · exact (natDegree_C_mul_le _ _).trans h

/-- The signed carrier waves of the original Cartesian velocity at one
power of normalized time, with depth kept as a polynomial variable. -/
def sourceDepth (c : Trajectory) (j a : Fin 3) : DepthSpectrum :=
  modePolynomial (fun m ph => GraphWindImpulse.sourceModal c j m a ph)

theorem sourceDepth_degree (c : Trajectory) (j a : Fin 3) :
    (sourceDepth c j a).natDegree ≤ profileDegree c a := by
  unfold sourceDepth modePolynomial
  apply natDegree_sum_le_of_forall_le
  intro m _
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_le.trans (by rw [natDegree_C, add_zero])).trans
      (natDegree_map_le.trans (modal_degree c j m a 0))
  · exact (natDegree_mul_le.trans (by rw [natDegree_C, add_zero])).trans
      (natDegree_map_le.trans (modal_degree c j m a 1))

private theorem sourceDepth_zero (c : Trajectory) (j a : Fin 3) (outside : c.temporalDegree < j.val) :
    sourceDepth c j a = 0 := by
  simp [sourceDepth, modePolynomial, GraphWindImpulse.sourceModal_zero c j outside]

theorem depthValue_sourceDepth (c : Trajectory) (j a : Fin 3) (z : ℝ) (x : Horizontal) :
    depthValue c.parameters z x (sourceDepth c j a) =
      (GraphWindImpulse.velocityPower c j z x a : ℂ) := by
  rw [sourceDepth, GraphKinetic.depthValue_modePolynomial, GraphWindImpulse.velocityPower_modal]
  rfl

def profileTime (c : Trajectory) (a : Fin 3) (n : ℕ) : TimeSpectrum :=
  ∑ j : Fin 3, monomial j.val ((sourceDepth c j a).coeff n)

theorem profileTime_degree (c : Trajectory) (a : Fin 3) (n : ℕ) :
    (profileTime c a n).natDegree ≤ c.temporalDegree := by
  unfold profileTime
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases inside : j.val ≤ c.temporalDegree
  · exact (natDegree_monomial_le _).trans inside
  · simp [sourceDepth_zero c j a (Nat.lt_of_not_ge inside)]

def traceTime (c : Trajectory) (a : Fin 3) (r : TimeSpectrum) : TimeSpectrum :=
  ∑ n ∈ Finset.range (profileDegree c a + 1), profileTime c a n * r ^ n

theorem traceTime_degree (c : Trajectory) (a : Fin 3) (r : TimeSpectrum) :
    (traceTime c a r).natDegree ≤ c.temporalDegree + profileDegree c a * r.natDegree := by
  unfold traceTime
  apply natDegree_sum_le_of_forall_le
  intro n hn
  apply natDegree_mul_le_of_le (profileTime_degree c a n)
  exact natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))

theorem timeValue_traceTime (c : Trajectory) (a : Fin 3) (r : TimeSpectrum) (θ z : ℝ) (x : Horizontal)
    (hr : timeValue c.parameters θ x r = (depthCoordinate c.parameters z : ℂ)) :
    timeValue c.parameters θ x (traceTime c a r) = (c.velocity θ z x a : ℂ) := by
  have depthTerms (j : Fin 3) : depthValue c.parameters z x (sourceDepth c j a) =
      ∑ n ∈ Finset.range (profileDegree c a + 1),
        value (c.parameters.fundamental • x) ((sourceDepth c j a).coeff n) *
          (depthCoordinate c.parameters z : ℂ) ^ n :=
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (sourceDepth_degree c j a)) _
  have monomialValue (n : ℕ) (v : ExactSpectrum) :
      timeValue c.parameters θ x (monomial n v) = value (c.parameters.fundamental • x) v * (θ : ℂ) ^ n :=
    eval₂_monomial _ _
  simp only [traceTime, profileTime, map_sum, map_mul, map_pow, hr, monomialValue,
    Finset.sum_mul, GraphWindImpulse.velocity_time_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, ← depthValue_sourceDepth, depthTerms, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => by ring

/-- Native Cartesian array entry at one time and one depth power. Both
normalized phases enter each carrier, including the velocity sine phases. -/
def sampleProfile (c : Trajectory) (θ : ℚ) (a : Fin 3) (n : ℕ) : ExactSpectrum :=
  ∑ j : Fin 3, rational (θ ^ j.val) *
    band (fun m ph => (GraphWindImpulse.sourceModal c j m a ph).coeff n)

theorem sampleProfile_eq (c : Trajectory) (θ : ℚ) (a : Fin 3) (n : ℕ) :
    sampleProfile c θ a n = atTime θ (profileTime c a n) := by
  simp only [sampleProfile, profileTime, map_sum, sourceDepth, GraphKinetic.coeff_modePolynomial]
  apply Finset.sum_congr rfl
  intro j _
  change _ = (monomial j.val _).eval (rational θ)
  rw [eval_monomial, map_pow, mul_comm]

/-- The zero depth slot is exactly zero in the native Cartesian vertical
profile, the same bed condition used by the physical column proof. -/
theorem sampleProfile_bed_zero (c : Trajectory) (θ : ℚ) :
    sampleProfile c θ 2 0 = 0 := by
  have bed (j m : Fin 3) (ph : Fin 2) : (GraphWindImpulse.sourceModal c j m 2 ph).coeff 0 = 0 := by
    change (Projection.activeProfile c.order (GraphWindImpulse.sourceRate c j) .poloidal m ph).coeff 0 = 0
    rw [coeff_zero_eq_eval_zero, Projection.activeProfile, Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases active : i.val < c.order .poloidal
    · rw [if_pos active, Polynomial.eval_mul, show Stretching.shapeQ .poloidal i = (poloidal i).polynomial from rfl,
        (poloidal i).bottom, mul_zero]
    · simp [active]
  have zeroBand : band 0 = 0 := by
    unfold band
    apply Finset.sum_eq_zero
    intro m _
    simp only [Pi.zero_apply, GraphFlux.ExactSpectrum.pair, zero_div, neg_zero,
      show (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : GraphFlux.GaussianRadical) = 0 from rfl,
      AddMonoidAlgebra.single_zero, add_zero]
  simp [sampleProfile, bed, show (fun _m : Fin 3 => fun _ph : Fin 2 => (0 : ℚ)) = 0 from rfl, zeroBand]

def sampleHeight (c : Trajectory) (θ : ℚ) : ExactSpectrum :=
  band (GraphWindImpulse.Feedback.phaseAt (fun j m ph => c.heightCoefficient m ph j) θ)

theorem sampleHeight_eq (c : Trajectory) (θ : ℚ) :
    sampleHeight c θ = atTime θ (GraphWindImpulse.heightTime c) :=
  (GraphWindImpulse.Feedback.atTime_timeBand _ _).symm

def sampleChart (c : Trajectory) (θ : ℚ) : ExactSpectrum :=
  1 + rational c.parametersQ.depth⁻¹ * sampleHeight c θ

theorem sampleChart_eq (c : Trajectory) (θ : ℚ) :
    sampleChart c θ = atTime θ (GraphWindImpulse.depthTime c) := by
  rw [sampleChart, sampleHeight_eq]
  simp [GraphWindImpulse.depthTime, show ∀ a, atTime θ (C a) = a from fun _ => eval_C]

/-- The native horizontal derivative acts independently on every signed wave. -/
def signedDerivative (fundamental : ℚ) (j : Fin 2) (v : ExactSpectrum) : ExactSpectrum :=
  ∑ k ∈ v.coeff.support, AddMonoidAlgebra.single k (GraphKinetic.horizontalRotation fundamental j k * v k)

@[simp] theorem signedDerivative_coeff (fundamental : ℚ) (j : Fin 2) (v : ExactSpectrum) (k : Wavevector) :
    signedDerivative fundamental j v k = GraphKinetic.horizontalRotation fundamental j k * v k := by
  classical
  have single (l : Wavevector) (z : GraphFlux.GaussianRadical) :
      (AddMonoidAlgebra.single l z : ExactSpectrum).coeff k = if l = k then z else 0 :=
    AddMonoidAlgebra.single_apply
  change (signedDerivative fundamental j v).coeff k = _
  simp only [signedDerivative, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, single]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i absent
    have zero : v k = 0 := Finsupp.notMem_support_iff.mp absent
    rw [zero, mul_zero]

private theorem band_derivative (c : Trajectory) (a : Fin 3 → Fin 2 → ℚ) (j : Fin 2) (k : Wavevector) :
    band (fun m ph => Projection.waveQ c.parametersQ.fundamental m j * Stretching.quarterTurn (a m) ph) k =
      GraphKinetic.horizontalRotation c.parametersQ.fundamental j k * band a k := by
  have rotate := GraphKinetic.coeff_modeDerivative_horizontal c.parametersQ (fun m ph => C (a m ph)) 0 j k
  simp only [GraphKinetic.coeff_modePolynomial, GraphKinetic.modeDerivative, Fin.lastCases_castSucc,
    coeff_C_mul, coeff_C_zero] at rotate
  convert rotate using 2
  congr 1
  funext m ph
  fin_cases ph <;> simp [Stretching.quarterTurn]

def sampleSlope (c : Trajectory) (θ : ℚ) (j : Fin 2) : ExactSpectrum :=
  signedDerivative c.parametersQ.fundamental j (sampleHeight c θ)

theorem sampleSlope_eq (c : Trajectory) (θ : ℚ) (j : Fin 2) :
    sampleSlope c θ j = atTime θ (GraphWindImpulse.slopeTime c j) := by
  apply AddMonoidAlgebra.ext
  rw [GraphWindImpulse.slopeTime, GraphWindImpulse.Feedback.atTime_timeBand]
  intro k
  rw [sampleSlope, signedDerivative_coeff, sampleHeight, ← band_derivative c]
  congr 2
  funext m ph
  fin_cases ph <;>
    simp [GraphWindImpulse.Feedback.phaseAt, GraphWindImpulse.slopePhase, Stretching.quarterTurn,
      Finset.mul_sum, ← Finset.sum_neg_distrib] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

def sampleTrace (c : Trajectory) (θ : ℚ) (a : Fin 3) (r : ExactSpectrum) : ExactSpectrum :=
  ∑ n ∈ Finset.range (profileDegree c a + 1), sampleProfile c θ a n * r ^ n

theorem sampleTrace_eq (c : Trajectory) (θ : ℚ) (a : Fin 3) (r : TimeSpectrum) :
    sampleTrace c θ a (atTime θ r) = atTime θ (traceTime c a r) := by
  simp only [sampleTrace, traceTime, map_sum, map_mul, map_pow, sampleProfile_eq]

def rateTime (c : Trajectory) : TimeSpectrum :=
  let r := GraphWindImpulse.depthTime c
  (traceTime c 2 r - ∑ j : Fin 2, traceTime c j.castSucc r * GraphWindImpulse.slopeTime c j) -
    traceTime c 2 1

def sampleRate (c : Trajectory) (θ : ℚ) : ExactSpectrum :=
  let r := sampleChart c θ
  (sampleTrace c θ 2 r - ∑ j : Fin 2, sampleTrace c θ j.castSucc r * sampleSlope c θ j) -
    sampleTrace c θ 2 1

theorem sampleRate_eq (c : Trajectory) (θ : ℚ) :
    sampleRate c θ = atTime θ (rateTime c) := by
  unfold sampleRate rateTime
  dsimp only
  rw [map_sub (atTime θ), map_sub (atTime θ), map_sum (atTime θ)]
  simp only [map_mul, sampleChart_eq, sampleTrace_eq,
    sampleSlope_eq, map_one (atTime θ) ▸ sampleTrace_eq c θ 2 1]

theorem timeValue_rateTime (c : Trajectory) (θ : ℝ) (x : Horizontal) :
    timeValue c.parameters θ x (rateTime c) = (rate c θ x : ℂ) := by
  have lid : timeValue c.parameters θ x 1 = (depthCoordinate c.parameters 0 : ℂ) := by
    simp [depthCoordinate, c.parameters.physical.2.depth.ne']
  unfold rateTime
  dsimp only
  rw [map_sub (timeValue c.parameters θ x), map_sub (timeValue c.parameters θ x),
    map_sum (timeValue c.parameters θ x)]
  simp only [rate, GraphFlux.graphFlux, map_mul,
    timeValue_traceTime _ _ _ _ _ _ (GraphWindImpulse.timeValue_depthTime c θ x),
    timeValue_traceTime _ _ _ _ _ _ lid, GraphWindImpulse.timeValue_slopeTime,
    GraphStress.heightGradient, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]

theorem value_sampleRate (c : Trajectory) (θ : ℚ) (x : Horizontal) :
    value (c.parameters.fundamental • x) (sampleRate c θ) = (rate c (θ : ℝ) x : ℂ) := by
  rw [sampleRate_eq, GraphWindImpulse.value_atTime, timeValue_rateTime]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
