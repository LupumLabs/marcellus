import Navier.Semantics.FreeSurfaceSourceCell

/-! Concrete meanings of the source forcing, kinematic and chart-jump charges.

The affine forcing denotes the admitted packet. The jump is at the cell start,
before its affine evolution, and uses both represented velocity components.
No physical Fourier carrier, external load or PDE state identification is made.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceCharges

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePhysical
  FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceSourceCell

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

local instance : DecidableEq free_surface.Chart := Classical.decEq _

def forcingAmplitudeCap : ℝ := 23 / 8192
def forcingTraceCap : ℝ := 1759 / 5000
def forcingActionCap : ℝ := forcingAmplitudeCap * forcingTraceCap

def kinematicWord (chart : free_surface.Chart) : ℕ :=
  match chart with
  | .Cubic => 829518518227
  | .Quintic => 830572410819

def oppositeChart : free_surface.Chart → free_surface.Chart
  | .Cubic => .Quintic
  | .Quintic => .Cubic

theorem receipt_charge_words (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (meaning : Success.ReceiptMeaning owner bytes receipt) :
    receipt.charge.forcing_squared.val = 36877368136023967 ∧
      receipt.charge.kinematic.val = kinematicWord receipt.reconstruction.chart ∧
      receipt.charge.jump.val = (if Success.swap bytes then 32753539334144 else 0) := by
  obtain ⟨piece, _, _, pieceMeaning, _, _, _, _, _, _, _, _, _, _, _, chargeCall, _⟩ := meaning
  have words := Meaning.charge_words_of_success chargeCall
  have event : piece.swap = Success.swap bytes := pieceMeaning.2.2
  exact ⟨words.1, words.2.2.1, by simpa only [event] using words.2.2.2.1⟩

theorem receipt_chart_transition (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (meaning : Success.ReceiptMeaning owner bytes receipt) :
    receipt.reconstruction.chart =
      if Success.swap bytes then oppositeChart receipt.reconstruction.old_chart
      else receipt.reconstruction.old_chart := by
  obtain ⟨piece, _, _, pieceMeaning, _, _, _, _, _, oldChart, _, chartCall, _⟩ := meaning
  have actualEvent : piece.swap = Success.swap bytes := pieceMeaning.2.2
  rw [actualEvent, ← oldChart] at chartCall
  cases old : receipt.reconstruction.old_chart <;> cases event : Success.swap bytes <;>
    simp only [old, event, free_surface.evolution.chart_after,
      free_surface.profile.Chart.swapped] at chartCall <;>
    simpa only [old, event, oppositeChart, Bool.false_eq_true, ↓reduceIte] using Result.ok.inj chartCall.symm

theorem decoded_forcing_bound (phase : free_surface.Q44Phase)
    (amplitude : Admission.AmplitudeAdmitted phase) : ‖decode phase‖ ≤ forcingAmplitudeCap := by
  have bound := (Success.amplitude_norm phase).mp amplitude
  rw [decode, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 44)]
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 44)).trans_eq
    (by norm_num [forcingAmplitudeCap])

theorem receipt_forcing_bound (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) {t : ℝ}
    (inside : t ∈ Icc start (start + step)) :
    ‖forcing receipt.reconstruction start t‖ ≤ forcingAmplitudeCap := by
  obtain ⟨piece, _, _, pieceMeaning, _, _, _, forceStart, forceEnd, _⟩ := meaning
  have checks := admitted
  simp only [Admission.PacketAdmitted, Admission.PacketChecks, Admission.ChecksPass] at checks
  obtain ⟨_, _, _, _, _, _, first, last, _, _⟩ := checks
  apply affine_bound
  · apply decoded_forcing_bound
    simpa only [forceStart, pieceMeaning.1] using first
  · apply decoded_forcing_bound
    simpa only [forceEnd, pieceMeaning.2.1] using last
  · exact inside

theorem physical_top_bound {p : Parameters} (box : InBox p) (phi : Profile) :
    |phi.top| ≤ forcingTraceCap * energyNorm p phi := by
  have mobilityPositive : 0 ≤ FreeSurfaceRiesz.mobility :=
    le_trans (by norm_num) FreeSurfaceRiesz.mobility_bounds.1
  have scalar : FreeSurfaceRiesz.mobility ≤ forcingTraceCap ^ 2 * cMinus := by
    apply FreeSurfaceRiesz.mobility_bounds.2.trans
    norm_num [forcingTraceCap, cMinus, weightFloor, lower, upper, valueConstant, depthError]
  have rootBound : Real.sqrt FreeSurfaceRiesz.mobility ≤ forcingTraceCap * Real.sqrt cMinus := by
    have root := Real.sq_sqrt mobilityPositive
    have coercive := Real.sq_sqrt cMinus_pos.le
    have positive : 0 ≤ forcingTraceCap * Real.sqrt cMinus :=
      mul_nonneg (by norm_num [forcingTraceCap]) (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) positive).mp
    rw [mul_pow, root, coercive]
    exact scalar
  have nominal : ∀ v : Profile, |v.top| ≤ Real.sqrt FreeSurfaceRiesz.mobility * v.energyNorm := by
    intro v
    have responseSquare : FreeSurfaceRiesz.responseProfile.energyNorm ^ 2 = FreeSurfaceRiesz.mobility := by
      rw [← Profile.form_self, FreeSurfaceRiesz.response_represents_top, FreeSurfaceRiesz.response_top]
    have responsePositive : 0 ≤ FreeSurfaceRiesz.responseProfile.energyNorm :=
      norm_nonneg FreeSurfaceRiesz.responseProfile.strain
    have responseNorm : FreeSurfaceRiesz.responseProfile.energyNorm = Real.sqrt FreeSurfaceRiesz.mobility := by
      rw [← responseSquare, Real.sqrt_sq_eq_abs, abs_of_nonneg responsePositive]
    rw [← FreeSurfaceRiesz.response_represents_top v, ← responseNorm]
    exact Profile.form_cauchy _ _
  have transported := transport_functional box Profile.top (Real.sqrt_nonneg _) nominal phi
  have quotient : Real.sqrt FreeSurfaceRiesz.mobility / Real.sqrt cMinus ≤ forcingTraceCap :=
    (div_le_iff₀ (Real.sqrt_pos.2 cMinus_pos)).2 rootBound
  exact transported.trans (mul_le_mul_of_nonneg_right quotient (Real.sqrt_nonneg _))

def forcingAction (r : free_surface.CellReconstruction) (start t : ℝ) (phi : PhaseTest) : ℝ :=
  ∑ i, forcing r start t i * (phi i).top

theorem joint_forcing_action_bound {p : Parameters} (box : InBox p)
    (force : PhaseVector) (phi : PhaseTest) :
    |∑ i, force i * (phi i).top| ≤
      ‖force‖ * (forcingTraceCap * phaseEnergyNorm p phi) := by
  let values : PhaseVector := WithLp.toLp 2 (fun i => (phi i).top)
  let energies : PhaseVector := WithLp.toLp 2 (fun i => energyNorm p (phi i))
  have squares : ∀ i, (phi i).top ^ 2 ≤ forcingTraceCap ^ 2 * energyNorm p (phi i) ^ 2 := by
    intro i
    have positive : 0 ≤ forcingTraceCap * energyNorm p (phi i) :=
      mul_nonneg (by norm_num [forcingTraceCap]) (Real.sqrt_nonneg _)
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg _) positive).2
        (physical_top_bound box (phi i))
  have square : ‖values‖ ^ 2 ≤ forcingTraceCap ^ 2 * ‖energies‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simpa only [values, energies, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mul_add]
      using add_le_add (squares 0) (squares 1)
  have normBound : ‖values‖ ≤ forcingTraceCap * phaseEnergyNorm p phi := by
    change ‖values‖ ≤ forcingTraceCap * ‖energies‖
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num [forcingTraceCap]) (norm_nonneg _))).mp
      (by simpa only [mul_pow] using square)
  have sumEq : (∑ i, force i * (phi i).top) = inner ℝ force values := by
    simp [values, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [sumEq]
  exact (show |inner ℝ force values| ≤ ‖force‖ * ‖values‖ by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) force values).trans
    (mul_le_mul_of_nonneg_left normBound (norm_nonneg _))

private theorem l2_inner {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t, f t * g t ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht hu
  rw [ht, hu]
  change g t * f t = f t * g t
  ring

private theorem l2_norm_sq {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, f t ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_inner]
  simp only [pow_two]

private theorem constant_action_bound {Test : Type*} {start B charge : ℝ}
    (energy : Test → ℝ) (action : ℝ → Test → ℝ)
    (majorant : ∀ᵐ t ∂cellMeasure start, ∀ v, |action t v| ≤ B * energy v)
    (scalar : step * B ^ 2 ≤ charge) : SquaredActionBound start energy action charge := by
  intro test hE hR
  have hB : MemLp (fun _ : ℝ => B) 2 (cellMeasure start) := memLp_const B
  have productIntegrable := hB.integrable_mul hE
  have dominated : ∀ᵐ t ∂cellMeasure start, ‖action t (test t)‖ ≤ B * energy (test t) := by
    filter_upwards [majorant] with t ht
    simpa only [Real.norm_eq_abs] using ht (test t)
  have integrable : Integrable (fun t => action t (test t)) (cellMeasure start) :=
    productIntegrable.mono' hR dominated
  have actionBound : |∫ t, action t (test t) ∂cellMeasure start| ≤
      ‖hB.toLp (fun _ => B)‖ * ‖hE.toLp (fun t => energy (test t))‖ := by
    calc
      _ ≤ ∫ t, ‖action t (test t)‖ ∂cellMeasure start := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => action t (test t))
      _ ≤ ∫ t, B * energy (test t) ∂cellMeasure start :=
        integral_mono_ae integrable.norm productIntegrable dominated
      _ ≤ |∫ t, B * energy (test t) ∂cellMeasure start| := le_abs_self _
      _ = |inner ℝ (hB.toLp (fun _ => B)) (hE.toLp (fun t => energy (test t)))| := by
        rw [l2_inner]
      _ ≤ _ := by simpa only [Real.norm_eq_abs] using
        norm_inner_le_norm (𝕜 := ℝ) (hB.toLp (fun _ => B)) (hE.toLp (fun t => energy (test t)))
  have square := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 actionBound
  have constantSquare : ‖hB.toLp (fun _ => B)‖ ^ 2 = step * B ^ 2 := by
    rw [l2_norm_sq, integral_const, cellMeasure_real, smul_eq_mul]
  refine ⟨integrable, square.trans ?_⟩
  rw [mul_pow, constantSquare, l2_norm_sq]
  exact mul_le_mul_of_nonneg_right scalar (integral_nonneg (fun t => sq_nonneg (energy (test t))))

theorem forcing_scalar_charge : step * forcingActionCap ^ 2 ≤ 36877368136023967 / 2 ^ 80 := by
  norm_num [step, forcingActionCap, forcingAmplitudeCap, forcingTraceCap]

theorem receipt_forcing_action (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    SquaredActionBound start (phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters))
      (forcingAction receipt.reconstruction start)
      ((receipt.charge.forcing_squared.val : ℝ) / 2 ^ 80) := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  have words := receipt_charge_words owner bytes receipt meaning
  apply constant_action_bound (B := forcingActionCap)
  · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t inside
    intro phi
    have joint := joint_forcing_action_bound (parameters_inBox bounds.parameters)
      (forcing receipt.reconstruction start t) phi
    have amplitude := receipt_forcing_bound owner bytes receipt admitted meaning start inside
    exact joint.trans ((mul_le_mul_of_nonneg_right amplitude
      (mul_nonneg (by norm_num [forcingTraceCap]) (norm_nonneg _))).trans_eq (by
        unfold forcingActionCap phaseEnergyNorm
        ring))
  · simpa only [words.1, Nat.cast_ofNat] using forcing_scalar_charge

def heightRate (r : free_surface.CellReconstruction) : PhaseVector :=
  (1 / step : ℝ) • (decode r.eta_end - decode r.eta_start)

def kinematicDiscrepancy (r : free_surface.CellReconstruction) (start t : ℝ) : PhaseVector :=
  heightRate r - (beta (Meaning.semanticWords r.chart) : ℝ) • q r start t

theorem kinematic_uses_height_derivative (r : free_surface.CellReconstruction) (start t : ℝ) :
    HasDerivAt (height r start) (heightRate r) t := height_deriv r start t

theorem kinematic_decomposition (r : free_surface.CellReconstruction) (start t : ℝ) :
    kinematicDiscrepancy r start t = (1 / step : ℝ) • roundingError r -
      ((beta (Meaning.semanticWords r.chart) : ℝ) * (t - start)) • qDot r := by
  ext i
  simp only [kinematicDiscrepancy, heightRate, roundingError, q, forcing, height,
    affine, endpointQ, qDot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num [step]
  ring

def kinematicDensity (r : free_surface.CellReconstruction) (start t : ℝ) : ℝ :=
  Real.sqrt (kappa (physicalParameters r.parameters)) * ‖kinematicDiscrepancy r start t‖

def kinematicEnvelope (chart : free_surface.Chart) (start t : ℝ) : ℝ :=
  Real.sqrt kappaCap * (roundingRadiusCap / step +
    (beta (Meaning.semanticWords chart) : ℝ) * (t - start) * velocityCap (Meaning.semanticWords chart))

theorem receipt_kinematic_density_bound (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) {t : ℝ}
    (inside : t ∈ Icc start (start + step)) :
    kinematicDensity receipt.reconstruction start t ≤ kinematicEnvelope receipt.reconstruction.chart start t := by
  let r := receipt.reconstruction
  let b : ℝ := beta (Meaning.semanticWords r.chart)
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  have betaPositive : 0 ≤ b := beta_nonneg r.chart
  have elapsedPositive : 0 ≤ t - start := sub_nonneg.mpr inside.1
  have radius := (receipt_rounding owner bytes receipt invariant meaning).trans roundingRadius_le
  have velocity := receipt_qDot_bound owner bytes receipt invariant admitted meaning
  have discrepancy : ‖kinematicDiscrepancy r start t‖ ≤
      roundingRadiusCap / step + b * (t - start) * velocityCap (Meaning.semanticWords r.chart) := by
    rw [kinematic_decomposition]
    calc
      _ ≤ ‖(1 / step : ℝ) • roundingError r‖ + ‖(b * (t - start)) • qDot r‖ := norm_sub_le _ _
      _ = (1 / step : ℝ) * ‖roundingError r‖ + (b * (t - start)) * ‖qDot r‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by norm_num [step]), abs_of_nonneg (mul_nonneg betaPositive elapsedPositive)]
      _ ≤ (1 / step : ℝ) * roundingRadiusCap +
          (b * (t - start)) * velocityCap (Meaning.semanticWords r.chart) :=
        add_le_add (mul_le_mul_of_nonneg_left radius (by norm_num [step]))
          (mul_le_mul_of_nonneg_left velocity (mul_nonneg betaPositive elapsedPositive))
      _ = _ := by ring
  have root := Real.sqrt_le_sqrt (kappa_bounds (parameters_inBox bounds.parameters)).2
  exact mul_le_mul root discrepancy (norm_nonneg _) (Real.sqrt_nonneg _)

private theorem cell_linear_integral (start : ℝ) :
    (∫ t, (t - start) ∂cellMeasure start) = step ^ 2 / 2 := by
  have ordered : start ≤ start + step := by norm_num [step]
  rw [cellMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered]
  change (∫ t in start..start + step, id t - (fun _ : ℝ => start) t) = _
  rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  simp only [id_eq]
  rw [integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem kinematic_envelope_integral (chart : free_surface.Chart) (start : ℝ) :
    (∫ t, kinematicEnvelope chart start t ∂cellMeasure start) =
      Real.sqrt kappaCap * (roundingRadiusCap +
        (beta (Meaning.semanticWords chart) : ℝ) * step ^ 2 / 2 * velocityCap (Meaning.semanticWords chart)) := by
  have linear : Integrable (fun t => t - start) (cellMeasure start) :=
    (continuous_id.sub continuous_const).integrableOn_Icc
  unfold kinematicEnvelope
  rw [integral_const_mul, integral_add (integrable_const _) ((linear.const_mul _).mul_const _),
    integral_const, cellMeasure_real, smul_eq_mul, integral_mul_const, integral_const_mul,
    cell_linear_integral]
  norm_num only [step]
  ring

theorem kinematic_scalar_charge (chart : free_surface.Chart) :
    Real.sqrt kappaCap * (roundingRadiusCap +
      (beta (Meaning.semanticWords chart) : ℝ) * step ^ 2 / 2 * velocityCap (Meaning.semanticWords chart)) ≤
      (kinematicWord chart : ℝ) / 2 ^ 64 := by
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ kappaCap by norm_num [kappaCap, upper])
  cases chart
  all_goals
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by
      norm_num [roundingRadiusCap, Meaning.semanticWords, cubic_beta, quintic_beta, step,
        velocityCap, sourceSlewCap, kappaCap, amplitudeCap, upper]))
      (by norm_num [kinematicWord])).mp
    rw [mul_pow, root]
    norm_num [roundingRadiusCap, Meaning.semanticWords, cubic_beta, quintic_beta, step,
      velocityCap, sourceSlewCap, kappaCap, amplitudeCap, upper, kinematicWord]

theorem receipt_kinematic_charge (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    Integrable (kinematicDensity receipt.reconstruction start) (cellMeasure start) ∧
      (∫ t, kinematicDensity receipt.reconstruction start t ∂cellMeasure start) ≤
        (receipt.charge.kinematic.val : ℝ) / 2 ^ 64 := by
  have continuous : Continuous (kinematicDensity receipt.reconstruction start) := by
    unfold kinematicDensity kinematicDiscrepancy q
    exact continuous_const.mul
      ((continuous_const.sub (continuous_const.smul
        ((affine_continuous _ _ _).sub (continuous_const.smul (affine_continuous _ _ _))))).norm)
  have integrable : Integrable (kinematicDensity receipt.reconstruction start) (cellMeasure start) :=
    continuous.integrableOn_Icc
  have envelope : Integrable (kinematicEnvelope receipt.reconstruction.chart start) (cellMeasure start) := by
    apply Continuous.integrableOn_Icc
    unfold kinematicEnvelope
    fun_prop
  refine ⟨integrable, (integral_mono_ae integrable envelope ?_).trans ?_⟩
  · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t inside
    exact receipt_kinematic_density_bound owner bytes receipt invariant admitted meaning start inside
  · rw [kinematic_envelope_integral, (receipt_charge_words owner bytes receipt meaning).2.1]
    exact kinematic_scalar_charge _

structure BoundaryState where
  height : PhaseVector
  forcing : PhaseVector
  coefficient : PhaseVector
  chart : free_surface.Chart

def boundaryState (r : free_surface.CellReconstruction) (chart : free_surface.Chart) : BoundaryState :=
  ⟨decode r.eta_start, decode r.force_start, endpointQ r.parameters r.force_start r.eta_start, chart⟩

def boundaryVelocity (state : BoundaryState) (y : ℝ) : PhaseVector :=
  value (Meaning.semanticWords state.chart) y • state.coefficient

def boundaryVelocitySlope (state : BoundaryState) (y : ℝ) : PhaseVector :=
  slope (Meaning.semanticWords state.chart) y • state.coefficient

theorem boundary_velocity_derivative (state : BoundaryState) (y : ℝ) :
    HasDerivAt (boundaryVelocity state) (boundaryVelocitySlope state y) y :=
  (value_hasDerivAt (Meaning.semanticWords state.chart) y).smul_const state.coefficient

/-- The inverse-depth term includes the represented horizontal velocity. -/
def stateJumpNorm (p : Parameters) (before after : BoundaryState) : ℝ :=
  Real.sqrt (kappa p * ‖after.height - before.height‖ ^ 2 + p.density *
    (p.depth * (∫ y in (0 : ℝ)..1, ‖boundaryVelocity after y - boundaryVelocity before y‖ ^ 2) +
      p.depth⁻¹ * (∫ y in (0 : ℝ)..1,
        ‖boundaryVelocitySlope after y - boundaryVelocitySlope before y‖ ^ 2)))

def chartJumpNorm (r : free_surface.CellReconstruction) : ℝ :=
  stateJumpNorm (physicalParameters r.parameters) (boundaryState r r.old_chart) (boundaryState r r.chart)

theorem boundary_state_preserved (r : free_surface.CellReconstruction) :
    (boundaryState r r.chart).height = (boundaryState r r.old_chart).height ∧
      (boundaryState r r.chart).forcing = (boundaryState r r.old_chart).forcing ∧
      (boundaryState r r.chart).coefficient = (boundaryState r r.old_chart).coefficient ∧
      (boundaryState r r.chart).coefficient = endpointQ r.parameters r.force_start r.eta_start := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def chartDifference (old new : free_surface.Chart) : Profile :=
  (profile (Meaning.semanticWords new)).sub (profile (Meaning.semanticWords old))

theorem chart_difference_of_accessors {old new : free_surface.Chart}
    {before after : Meaning.Coefficients}
    (actualOld : free_surface.profile.Chart.coefficients_q48 old = ok before)
    (actualNew : free_surface.profile.Chart.coefficients_q48 new = ok after) :
    chartDifference old new =
      (profile (Meaning.coefficientWords after)).sub (profile (Meaning.coefficientWords before)) := by
  rw [Meaning.coefficient_words_of_success actualOld, Meaning.coefficient_words_of_success actualNew]
  rfl

def differenceValueSquare (old new : free_surface.Chart) : ℚ :=
  moment ((storedPolynomial (Meaning.semanticWords new) - storedPolynomial (Meaning.semanticWords old)) ^ 2)

def differenceSlopeSquare (old new : free_surface.Chart) : ℚ :=
  moment ((storedPolynomial (Meaning.semanticWords new) - storedPolynomial (Meaning.semanticWords old)).derivative ^ 2)

theorem difference_value_integral (old new : free_surface.Chart) :
    (∫ y in (0 : ℝ)..1, (chartDifference old new).value y ^ 2) = (differenceValueSquare old new : ℝ) := by
  convert integral_eval
    ((storedPolynomial (Meaning.semanticWords new) - storedPolynomial (Meaning.semanticWords old)) ^ 2) using 1 <;>
    simp [chartDifference, Profile.sub, profile, value, realPolynomial, differenceValueSquare]

theorem difference_slope_integral (old new : free_surface.Chart) :
    (∫ y in (0 : ℝ)..1, (chartDifference old new).slope y ^ 2) = (differenceSlopeSquare old new : ℝ) := by
  convert integral_eval
    ((storedPolynomial (Meaning.semanticWords new) - storedPolynomial (Meaning.semanticWords old)).derivative ^ 2) using 1 <;>
    simp [chartDifference, Profile.sub, profile, FreeSurfacePolynomial.slope, realPolynomial,
      differenceSlopeSquare, Polynomial.derivative_map]

theorem chart_difference_mass (p : Parameters) (old new : free_surface.Chart) :
    mass p (chartDifference old new) (chartDifference old new) = p.density *
      (p.depth * (differenceValueSquare old new : ℝ) + p.depth⁻¹ * (differenceSlopeSquare old new : ℝ)) := by
  rw [mass_integral]
  simp only [← pow_two, difference_value_integral, difference_slope_integral]

theorem chart_difference_moments (old new : free_surface.Chart) :
    differenceValueSquare old new =
      (if old = new then 0 else 3072951756914988704274971 / 17430195753138154270579669073920) ∧
      differenceSlopeSquare old new =
      (if old = new then 0 else 23938204560836174920320403 / 12478435595996633170983172177920) := by
  cases old <;> cases new <;> constructor
  all_goals norm_num [differenceValueSquare, differenceSlopeSquare, storedPolynomial,
    Meaning.semanticWords, cubicWords, quinticWords, Fin.sum_univ_succ]
  all_goals rw [moment, Polynomial.sum_over_range' _ (by simp) 11 (by compute_degree!)]
  all_goals norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul, sub_eq_add_neg,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]
  all_goals intro impossible; cases impossible

private theorem joint_profile_integral (f : ℝ → ℝ) (q : PhaseVector) :
    (∫ y in (0 : ℝ)..1, ‖f y • q‖ ^ 2) = ‖q‖ ^ 2 * (∫ y in (0 : ℝ)..1, f y ^ 2) := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [intervalIntegral.integral_mul_const]
  ring

theorem chart_jump_identity (r : free_surface.CellReconstruction) :
    chartJumpNorm r = ‖endpointQ r.parameters r.force_start r.eta_start‖ *
      Real.sqrt (mass (physicalParameters r.parameters)
        (chartDifference r.old_chart r.chart) (chartDifference r.old_chart r.chart)) := by
  have velocity : ∀ y, boundaryVelocity (boundaryState r r.chart) y -
      boundaryVelocity (boundaryState r r.old_chart) y =
      (chartDifference r.old_chart r.chart).value y • endpointQ r.parameters r.force_start r.eta_start := by
    intro y
    simp only [boundaryVelocity, boundaryState, chartDifference, Profile.sub, profile, ← sub_smul]
    rfl
  have slopeVelocity : ∀ y, boundaryVelocitySlope (boundaryState r r.chart) y -
      boundaryVelocitySlope (boundaryState r r.old_chart) y =
      (chartDifference r.old_chart r.chart).slope y • endpointQ r.parameters r.force_start r.eta_start := by
    intro y
    simp only [boundaryVelocitySlope, boundaryState, chartDifference, Profile.sub, profile, ← sub_smul]
    rfl
  unfold chartJumpNorm stateJumpNorm
  simp only [boundary_state_preserved r, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, velocity, slopeVelocity, joint_profile_integral]
  have square : (physicalParameters r.parameters).density *
      ((physicalParameters r.parameters).depth *
          (‖endpointQ r.parameters r.force_start r.eta_start‖ ^ 2 *
            (∫ y in (0 : ℝ)..1, (chartDifference r.old_chart r.chart).value y ^ 2)) +
        (physicalParameters r.parameters).depth⁻¹ *
          (‖endpointQ r.parameters r.force_start r.eta_start‖ ^ 2 *
            (∫ y in (0 : ℝ)..1, (chartDifference r.old_chart r.chart).slope y ^ 2))) =
      ‖endpointQ r.parameters r.force_start r.eta_start‖ ^ 2 *
        mass (physicalParameters r.parameters) (chartDifference r.old_chart r.chart)
          (chartDifference r.old_chart r.chart) := by
    rw [mass_integral]
    simp only [← pow_two]
    ring
  rw [square, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

def jumpMassSquareCap : ℝ := upper *
  (upper * (3072951756914988704274971 / 17430195753138154270579669073920) +
    lower⁻¹ * (23938204560836174920320403 / 12478435595996633170983172177920))

theorem chart_difference_mass_bound {p : Parameters} (box : InBox p) (old new : free_surface.Chart) :
    mass p (chartDifference old new) (chartDifference old new) ≤ jumpMassSquareCap := by
  have moments := chart_difference_moments old new
  have values : 0 ≤ (differenceValueSquare old new : ℝ) ∧
      (differenceValueSquare old new : ℝ) ≤
        3072951756914988704274971 / 17430195753138154270579669073920 := by
    rw [moments.1]
    split_ifs <;> norm_num
  have slopes : 0 ≤ (differenceSlopeSquare old new : ℝ) ∧
      (differenceSlopeSquare old new : ℝ) ≤
        23938204560836174920320403 / 12478435595996633170983172177920 := by
    rw [moments.2]
    split_ifs <;> norm_num
  have inverse : p.depth⁻¹ ≤ lower⁻¹ :=
    (inv_le_inv₀ (a := p.depth) (b := lower) (depth_pos box) (by norm_num [lower])).2 box.depth.1
  have valueBound := mul_le_mul box.depth.2 values.2 values.1 (by norm_num [upper])
  have slopeBound := mul_le_mul inverse slopes.2 slopes.1 (by norm_num [lower])
  rw [chart_difference_mass]
  exact mul_le_mul box.density.2 (add_le_add valueBound slopeBound)
    (add_nonneg (mul_nonneg (depth_pos box).le values.1) (mul_nonneg (inv_nonneg.mpr (depth_pos box).le) slopes.1))
    (by norm_num [upper])

theorem jump_scalar_charge : amplitudeCap * Real.sqrt jumpMassSquareCap ≤ 32753539334144 / 2 ^ 64 := by
  apply (sq_le_sq₀ (mul_nonneg (by norm_num [amplitudeCap]) (Real.sqrt_nonneg _)) (by norm_num)).mp
  rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ jumpMassSquareCap by norm_num [jumpMassSquareCap, lower, upper])]
  norm_num [amplitudeCap, jumpMassSquareCap, lower, upper]

theorem chart_jump_same (r : free_surface.CellReconstruction) (same : r.chart = r.old_chart) :
    chartJumpNorm r = 0 := by
  rw [chart_jump_identity, chart_difference_mass, same]
  have moments := chart_difference_moments r.old_chart r.old_chart
  simp only [↓reduceIte] at moments
  simp [moments.1, moments.2]

theorem receipt_chart_jump_charge (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) :
    chartJumpNorm receipt.reconstruction ≤ (receipt.charge.jump.val : ℝ) / 2 ^ 64 := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  have words := receipt_charge_words owner bytes receipt meaning
  have transition := receipt_chart_transition owner bytes receipt meaning
  rw [words.2.2]
  cases event : Success.swap bytes
  · simp only [event, Bool.false_eq_true, ↓reduceIte] at transition ⊢
    rw [chart_jump_same _ transition]
    norm_num
  · simp only [↓reduceIte, Nat.cast_ofNat]
    rw [chart_jump_identity]
    have qBound := endpointQ_bound bounds.parameters _ _ bounds.initial
    have massBound := Real.sqrt_le_sqrt (chart_difference_mass_bound (parameters_inBox bounds.parameters)
      receipt.reconstruction.old_chart receipt.reconstruction.chart)
    exact (mul_le_mul qBound massBound (Real.sqrt_nonneg _) (by norm_num [amplitudeCap])).trans jump_scalar_charge

end
end Navier.Semantics.FreeSurfaceSourceCharges
