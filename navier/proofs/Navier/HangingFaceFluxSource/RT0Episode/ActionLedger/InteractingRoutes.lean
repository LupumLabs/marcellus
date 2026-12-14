import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseLift

/-! Two unit transfers share a middle cell. Advancing both by the same
fraction leaves that cell's amount constant and forces a costly throughflow.
Staging the transfers uses the same ledger and first contact. -/

open MeasureTheory Set
open Navier.HangingFaceFlux Navier.HangingFaceFlux.RepairContract
open Navier.HangingFaceFlux.FrozenTrace (Square)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces Side)

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.InteractingRoutes

open FiniteAction

noncomputable section

private def square (left : ℝ) : Square := ⟨left, 0, 1, zero_lt_one⟩

/-- Spatial measure of the unit buffer square. -/
abbrev bufferArea : Measure ℂ := volume.restrict (square 1).cell

private theorem buffer_integral_const (c : ℝ) : (∫ _ : ℂ, c ∂bufferArea) = c := by
  rw [show (fun _ : ℂ => c) = fun _ => c * 1 by simp,
    integral_const_mul, (square 1).integral_one]
  simp [square]

private def emit : Faces := ⟨0, 1, 0, 0⟩
private def receive : Faces := ⟨1, 0, 0, 0⟩

/-- A shared rate on both interior faces has zero net outflow in the buffer. -/
def throughFaces (rate : ℝ) : Faces := ⟨rate, rate, 0, 0⟩

theorem throughflow_net (rate : ℝ) : (throughFaces rate).net = 0 := by
  simp [throughFaces, Faces.net]

theorem throughflow_quadratic (rate : ℝ) :
    PhaseLift.cellQuadratic (square 1) (throughFaces rate) = rate ^ 2 := by
  norm_num [PhaseLift.cellQuadratic, square, throughFaces, Faces.meanSq]
  ring

theorem dry_buffer_no_shared_rate {rate : ℝ} {density : ℂ → ℝ} {velocity : ℂ → ℂ}
    (realized : RealizesCell (square 1) (throughFaces rate) 0 density velocity) : rate = 0 :=
  congrArg Faces.west (rt0_faces_eq_zero_of_mass_zero (square 1)
    realized.integrable realized.nonneg realized.total realized.momentum)

private theorem throughflow_field (rate : ℝ) (z : ℂ) :
    (throughFaces rate).onSquare (square 1) z = (rate : ℂ) := by
  apply Complex.ext <;> simp [throughFaces, Faces.onSquare, Faces.parent,
    PhysicalRT0.ParentRT0.eval]

/-- A uniform, positive buffer amount prices an actual time slice of throughflow.
The zero divergence of the field does not enter this price. -/
theorem throughflow_slice_action {mass rate : ℝ} (wet : 0 < mass)
    (velocity : ℂ → ℂ)
    (realized : RealizesCell (square 1) (throughFaces rate) mass (fun _ => mass) velocity) :
    (∫ z in (square 1).cell, mass * ‖velocity z‖ ^ 2) = rate ^ 2 / mass := by
  have pointwise : (fun z => mass * ‖velocity z‖ ^ 2) =ᵐ[volume.restrict (square 1).cell]
      (fun _ => rate ^ 2 / mass) := by
    filter_upwards [realized.momentum] with z momentum
    change mass • velocity z = (throughFaces rate).onSquare (square 1) z at momentum
    rw [throughflow_field] at momentum
    have sizes := congrArg (fun u : ℂ => ‖u‖) momentum
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos wet, Complex.norm_real] at sizes
    have powers := congrArg (fun a : ℝ => a ^ 2) sizes
    rw [sq_abs, mul_pow] at powers
    apply (eq_div_iff wet.ne').mpr
    calc
      mass * ‖velocity z‖ ^ 2 * mass = mass ^ 2 * ‖velocity z‖ ^ 2 := by ring
      _ = rate ^ 2 := powers
  rw [integral_congr_ae pointwise, buffer_integral_const]

/-- Every realized buffer slice costs at least the uniform-density value,
including when its density varies within the square. -/
theorem throughflow_slice_lower {mass rate : ℝ} (wet : 0 < mass)
    {density : ℂ → ℝ} {velocity : ℂ → ℂ}
    (realized : RealizesCell (square 1) (throughFaces rate) mass density velocity)
    (energy : Integrable (fun z => density z * ‖velocity z‖ ^ 2) bufferArea) :
    rate ^ 2 / mass ≤ ∫ z, density z * ‖velocity z‖ ^ 2 ∂bufferArea := by
  let k := rate / mass
  have pointwise : (fun z => 2 * k * rate - k ^ 2 * density z) ≤ᵐ[bufferArea]
      (fun z => density z * ‖velocity z‖ ^ 2) := by
    filter_upwards [realized.nonneg, realized.momentum] with z hρ hj
    rw [throughflow_field] at hj
    have re_eq := congrArg Complex.re hj
    rw [Complex.smul_re, smul_eq_mul, Complex.ofReal_re] at re_eq
    change 2 * k * rate - k ^ 2 * density z ≤ density z * ‖velocity z‖ ^ 2
    rw [← re_eq, Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [mul_nonneg hρ (sq_nonneg ((velocity z).re - k)),
      mul_nonneg hρ (sq_nonneg (velocity z).im)]
  have constant : Integrable (fun _ : ℂ => 2 * k * rate) bufferArea :=
    (square 1).integrable_cell continuousOn_const
  have bound := integral_mono_ae (constant.sub (realized.integrable.const_mul (k ^ 2)))
    energy pointwise
  simp only [Pi.sub_apply] at bound
  rw [integral_sub constant (realized.integrable.const_mul (k ^ 2)),
    buffer_integral_const, integral_const_mul, realized.total] at bound
  have completed : 2 * k * rate - k ^ 2 * mass = rate ^ 2 / mass := by
    dsimp only [k]
    field_simp [wet.ne']
    ring
  rwa [completed] at bound

private theorem unitMeasure : slabTime univ = 1 := by
  norm_num [slabTime, Measure.restrict_apply_univ, Real.volume_Ioo]

/-- The middle-cell action of every square-integrable clock on the common
route is at least the inverse buffer amount, even when the speed is optimized. -/
theorem commonRoute_lower {mass : ℝ} (wet : 0 < mass) (rate : ℝ → ℝ)
    (integrable : Integrable rate slabTime)
    (square_integrable : Integrable (fun t => rate t ^ 2) slabTime)
    (transfer : (∫ t, rate t ∂slabTime) = 1) :
    1 / mass ≤ ∫ t, PhaseLift.cellQuadratic (square 1) (throughFaces (rate t)) / mass ∂slabTime := by
  letI : IsFiniteMeasure slabTime := ⟨by rw [unitMeasure]; exact ENNReal.one_lt_top⟩
  have one : (∫ _ : ℝ, (1 : ℝ) ∂slabTime) = 1 := by
    simp [integral_const, measureReal_def]
  have doubled : Integrable (fun t => 2 * rate t) slabTime := integrable.const_mul 2
  have nonneg : 0 ≤ ∫ t, ((rate t ^ 2 - 2 * rate t) + 1) ∂slabTime := by
    apply integral_nonneg
    intro t
    change 0 ≤ rate t ^ 2 - 2 * rate t + 1
    nlinarith only [sq_nonneg (rate t - 1)]
  have splitIntegral :
      (∫ t, ((rate t ^ 2 - 2 * rate t) + 1) ∂slabTime) =
        (∫ t, rate t ^ 2 ∂slabTime) - (∫ t, 2 * rate t ∂slabTime) + 1 := by
    calc
      _ = (∫ t, (rate t ^ 2 - 2 * rate t) ∂slabTime) +
            (∫ _ : ℝ, (1 : ℝ) ∂slabTime) := by
        simpa only [Pi.add_apply, Pi.sub_apply] using
          integral_add (square_integrable.sub doubled) (integrable_const (1 : ℝ))
      _ = _ := congrArg₂ (· + ·) (integral_sub square_integrable doubled) one
  rw [splitIntegral, integral_const_mul, transfer] at nonneg
  simp_rw [throughflow_quadratic]
  rw [integral_div]
  exact div_le_div_of_nonneg_right (by linarith) wet.le

/-- Finite space-time kinetic action controls the square of the common rate.
The lower bound integrates the actual buffer slices. -/
theorem commonRoute_buffer_action_lower {mass : ℝ} (wet : 0 < mass)
    {rate : ℝ → ℝ} {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (rate_measurable : AEMeasurable rate slabTime)
    (realized : ∀ᵐ t ∂slabTime,
      RealizesCell (square 1) (throughFaces (rate t)) mass (density t) (velocity t))
    (energy : Integrable (actionDensity density velocity) (slabTime.prod bufferArea)) :
    Integrable (fun t => rate t ^ 2) slabTime ∧
      (∫ t, rate t ^ 2 / mass ∂slabTime) ≤
        ∫ tz, actionDensity density velocity tz ∂slabTime.prod bufferArea := by
  have bound : (fun t => rate t ^ 2 / mass) ≤ᵐ[slabTime]
      (fun t => ∫ z, actionDensity density velocity (t, z) ∂bufferArea) := by
    filter_upwards [realized, energy.prod_right_ae] with t ht hi
    exact throughflow_slice_lower wet ht hi
  have scaled : Integrable (fun t => rate t ^ 2 / mass) slabTime := by
    apply energy.integral_prod_left.mono'
      ((rate_measurable.pow_const 2).div_const mass).aestronglyMeasurable
    filter_upwards [bound] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg (rate t)) wet.le)] using ht
  constructor
  · refine (scaled.mul_const mass).congr (.of_forall fun t => ?_)
    exact div_mul_cancel₀ _ wet.ne'
  · rw [integral_prod _ energy]
    exact integral_mono_ae scaled energy.integral_prod_left bound

/-- A unit common transfer costs at least the inverse buffer amount in
physical kinetic action. The finite-action premise supplies the square
integrability used by the scalar clock estimate. -/
theorem commonRoute_kinetic_lower {mass : ℝ} (wet : 0 < mass)
    {rate : ℝ → ℝ} {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (realized : ∀ᵐ t ∂slabTime,
      RealizesCell (square 1) (throughFaces (rate t)) mass (density t) (velocity t))
    (transfer : (∫ t, rate t ∂slabTime) = 1)
    (energy : Integrable (actionDensity density velocity) (slabTime.prod bufferArea)) :
    1 / mass ≤ ∫ tz, actionDensity density velocity tz ∂slabTime.prod bufferArea := by
  have rate_integrable : Integrable rate slabTime := by
    by_contra h
    rw [integral_undef h] at transfer
    exact zero_ne_one transfer
  obtain ⟨square_integrable, spatial⟩ :=
    commonRoute_buffer_action_lower wet rate_integrable.aemeasurable realized energy
  have temporal := commonRoute_lower wet rate rate_integrable square_integrable transfer
  simp_rw [throughflow_quadratic] at temporal
  exact temporal.trans spatial

private theorem buffer_action_nonneg {mass : ℝ}
    {rate : ℝ → ℝ} {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (realized : ∀ᵐ t ∂slabTime,
      RealizesCell (square 1) (throughFaces (rate t)) mass (density t) (velocity t))
    (meas : AEStronglyMeasurable (actionDensity density velocity) (slabTime.prod bufferArea)) :
    0 ≤ᵐ[slabTime.prod bufferArea] actionDensity density velocity := by
  have mk_nonneg : ∀ᵐ tz ∂slabTime.prod bufferArea, 0 ≤ meas.mk _ tz := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const meas.measurable_mk)).2
    filter_upwards [realized, Measure.ae_ae_of_ae_prod meas.ae_eq_mk] with t ht ht_mk
    filter_upwards [ht.nonneg, ht_mk] with z hz hz_mk
    rw [← hz_mk]
    exact mul_nonneg hz (sq_nonneg _)
  filter_upwards [mk_nonneg, meas.ae_eq_mk] with tz htz htz_mk
  exact htz_mk.symm ▸ htz

/-- A measurable realized buffer with nonintegrable kinetic density has
infinite nonnegative action. -/
theorem commonRoute_kinetic_infinite_of_not_integrable {mass : ℝ}
    {rate : ℝ → ℝ} {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (realized : ∀ᵐ t ∂slabTime,
      RealizesCell (square 1) (throughFaces (rate t)) mass (density t) (velocity t))
    (meas : AEStronglyMeasurable (actionDensity density velocity) (slabTime.prod bufferArea))
    (nonintegrable : ¬ Integrable (actionDensity density velocity) (slabTime.prod bufferArea)) :
    (∫⁻ tz, ENNReal.ofReal (actionDensity density velocity tz) ∂slabTime.prod bufferArea) = ⊤ := by
  rw [← lintegral_enorm_of_ae_nonneg (buffer_action_nonneg realized meas)]
  by_contra finite
  exact nonintegrable ⟨meas, lt_top_iff_ne_top.mpr finite⟩

/-- The inverse-mass lower bound holds for the extended physical action,
covering both finite and infinite action. -/
theorem commonRoute_kinetic_extended_lower {mass : ℝ} (wet : 0 < mass)
    {rate : ℝ → ℝ} {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (realized : ∀ᵐ t ∂slabTime,
      RealizesCell (square 1) (throughFaces (rate t)) mass (density t) (velocity t))
    (transfer : (∫ t, rate t ∂slabTime) = 1)
    (meas : AEStronglyMeasurable (actionDensity density velocity) (slabTime.prod bufferArea)) :
    ENNReal.ofReal (1 / mass) ≤
      ∫⁻ tz, ENNReal.ofReal (actionDensity density velocity tz) ∂slabTime.prod bufferArea := by
  by_cases energy : Integrable (actionDensity density velocity) (slabTime.prod bufferArea)
  · rw [← ofReal_integral_eq_lintegral_ofReal energy (buffer_action_nonneg realized meas)]
    exact ENNReal.ofReal_le_ofReal (commonRoute_kinetic_lower wet realized transfer energy)
  · rw [commonRoute_kinetic_infinite_of_not_integrable realized meas energy]
    exact le_top

private def halfPhaseAction (cell : Square) (faces : Faces) (a b : ℝ) : ℝ :=
  ∫ tz, actionDensity (PhaseLift.density cell a b (1 / 2))
    (PhaseLift.velocity cell faces a b (1 / 2)) tz ∂
      (PhaseLift.phaseTime (1 / 2)).prod (volume.restrict cell.cell)

private theorem halfPhase_le (cell : Square) (faces : Faces) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : 1 ≤ a + b)
    (quadratic : PhaseLift.cellQuadratic cell faces = 1 / 3) :
    halfPhaseAction cell faces a b ≤ 10 / 3 := by
  have wet : 0 < a + b := by linarith
  have bound := PhaseLift.physical_action_le cell faces ha hb wet (by norm_num : 0 < (1 / 2 : ℝ))
  dsimp only at bound
  have reciprocal : 5 / (a + b) ≤ 5 := (div_le_iff₀ wet).2 (by linarith)
  have factor :
      (if 0 < min a b then min (5 / (a + b)) (6 / (5 * min a b)) else 5 / (a + b)) ≤ 5 := by
    split_ifs
    · exact (min_le_left _ _).trans reciprocal
    · exact reciprocal
  rw [halfPhaseAction]
  refine bound.trans ?_
  rw [quadratic]
  calc
    _ ≤ (1 / 3 : ℝ) / (1 / 2) * 5 := mul_le_mul_of_nonneg_left factor (by positivity)
    _ = _ := by norm_num

/-- The first half transfers one unit into the buffer. The second half
transfers one unit out of it. Unchanged cells carry zero current. -/
def stagedAction (edgeMass bufferMass : ℝ) : ℝ :=
  halfPhaseAction (square 0) emit (edgeMass + 1) edgeMass +
  halfPhaseAction (square 1) receive bufferMass (bufferMass + 1) +
  halfPhaseAction (square 1) emit (bufferMass + 1) bufferMass +
  halfPhaseAction (square 2) receive edgeMass (edgeMass + 1)

/-- A staged unit transfer uses one active face in each adjacent square, contributing
one third of the corresponding scalar time density per square. Each integral here uses
elapsed time within its own half of the unit slab. -/
theorem stagedAction_eq_half_integrals (e b : ℝ) (he : 0 ≤ e) (hb : 0 ≤ b) :
    stagedAction e b =
      (∫ t in (0 : ℝ)..1 / 2, timedPhaseActionDensity (e + 1) e (1 / 2) t / 3 +
        timedPhaseActionDensity b (b + 1) (1 / 2) t / 3) +
      (∫ t in (0 : ℝ)..1 / 2, timedPhaseActionDensity (b + 1) b (1 / 2) t / 3 +
        timedPhaseActionDensity e (e + 1) (1 / 2) t / 3) := by
  have half := show (0 : ℝ) < 1 / 2 by norm_num
  have single (c : Square) (f : Faces) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x + y)
      (q : PhaseLift.cellQuadratic c f = 1 / 3) :
      halfPhaseAction c f x y = ∫ t in (0 : ℝ)..1 / 2, timedPhaseActionDensity x y (1 / 2) t / 3 := by
    rw [halfPhaseAction, (PhaseLift.physical_action c f hx hy (.inl h) half).2, q,
      intervalIntegral.integral_div, (phaseAction_duration hx hy h half).2]
    ring
  have hi (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x + y) :=
    (phaseAction_duration hx hy h half).1.div_const 3
  have emitQ (l : ℝ) : PhaseLift.cellQuadratic (square l) emit = 1 / 3 := by
    norm_num [PhaseLift.cellQuadratic, square, emit, Faces.meanSq]
  have receiveQ (l : ℝ) : PhaseLift.cellQuadratic (square l) receive = 1 / 3 := by
    norm_num [PhaseLift.cellQuadratic, square, receive, Faces.meanSq]
  rw [stagedAction, single _ _ _ _ (by positivity) he (by linarith) (emitQ 0),
    single _ _ _ _ hb (by positivity) (by linarith) (receiveQ 1),
    single _ _ _ _ (by positivity) hb (by linarith) (emitQ 1),
    single _ _ _ _ he (by positivity) (by linarith) (receiveQ 2),
    intervalIntegral.integral_add (hi _ _ (by positivity) he (by linarith)) (hi _ _ hb (by positivity) (by linarith)),
    intervalIntegral.integral_add (hi _ _ (by positivity) hb (by linarith)) (hi _ _ he (by positivity) (by linarith))]
  ring

theorem stagedAction_le (edgeMass bufferMass : ℝ) (edge : 0 ≤ edgeMass) (buffer : 0 ≤ bufferMass) :
    stagedAction edgeMass bufferMass ≤ 40 / 3 := by
  have emitQuadratic (left : ℝ) : PhaseLift.cellQuadratic (square left) emit = 1 / 3 := by
    norm_num [PhaseLift.cellQuadratic, square, emit, Faces.meanSq]
  have receiveQuadratic (left : ℝ) : PhaseLift.cellQuadratic (square left) receive = 1 / 3 := by
    norm_num [PhaseLift.cellQuadratic, square, receive, Faces.meanSq]
  have a := halfPhase_le (square 0) emit (a := edgeMass + 1) (b := edgeMass)
    (by positivity) edge (by linarith) (emitQuadratic 0)
  have b := halfPhase_le (square 1) receive (a := bufferMass) (b := bufferMass + 1)
    buffer (by positivity) (by linarith) (receiveQuadratic 1)
  have c := halfPhase_le (square 1) emit (a := bufferMass + 1) (b := bufferMass)
    (by positivity) buffer (by linarith) (emitQuadratic 1)
  have d := halfPhase_le (square 2) receive (a := edgeMass) (b := edgeMass + 1)
    edge (by positivity) (by linarith) (receiveQuadratic 2)
  unfold stagedAction
  linarith only [a, b, c, d]

/-- Both active interfaces have matching outward traces whenever their two
cells are evaluated at the same elapsed phase time. The other sides are zero. -/
theorem staged_traces (left elapsed tangential : ℝ) :
    PhaseLift.outwardTrace (square left) .east
      (PhaseLift.current (square left) emit (1 / 2) elapsed) tangential =
    -PhaseLift.outwardTrace (square (left + 1)) .west
      (PhaseLift.current (square (left + 1)) receive (1 / 2) elapsed) tangential := by
  rw [PhaseLift.current_trace, PhaseLift.current_trace]
  simp [Side.normal, emit, receive]

/-- The shared side carries one unit, with opposite outward signs. -/
theorem staged_phase_transfers (left : ℝ) :
    (∫ t in (0 : ℝ)..1 / 2, ∫ r in (0 : ℝ)..1,
      PhaseLift.outwardTrace (square left) .east (PhaseLift.current (square left) emit (1 / 2) t) r) = 1 ∧
    (∫ t in (0 : ℝ)..1 / 2, ∫ r in (0 : ℝ)..1,
      PhaseLift.outwardTrace (square (left + 1)) .west
        (PhaseLift.current (square (left + 1)) receive (1 / 2) t) r) = -1 := by
  constructor
  · simpa [emit, Side.normal] using
      PhaseLift.face_transfer (square left) emit .east (by norm_num : (0 : ℝ) < 1 / 2) 0 1
  · simpa [receive, Side.normal] using
      PhaseLift.face_transfer (square (left + 1)) receive .west (by norm_num : (0 : ℝ) < 1 / 2) 0 1

/-- The four active local phases satisfy the affine incidence balance used
by the physical continuity theorem. -/
theorem staged_incidence (edgeMass bufferMass : ℝ) :
    edgeMass - (edgeMass + 1) = -(square 0).side * emit.net ∧
    bufferMass + 1 - bufferMass = -(square 1).side * receive.net ∧
    bufferMass - (bufferMass + 1) = -(square 1).side * emit.net ∧
    edgeMass + 1 - edgeMass = -(square 2).side * receive.net := by
  norm_num [square, emit, receive, Faces.net]

private def stagedReceiver (edgeMass t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then edgeMass else edgeMass + clock (2 * t - 1)

/-- The observed receiver first reaches its half-unit increase at three quarters
of the slab. The staged route and the lower bound use the same observation. -/
theorem staged_first_contact (edgeMass : ℝ) :
    stagedReceiver edgeMass (3 / 4) = edgeMass + 1 / 2 ∧
      ∀ t ∈ Ico (0 : ℝ) (3 / 4), stagedReceiver edgeMass t < edgeMass + 1 / 2 := by
  have mid : clock (1 / 2) = 1 / 2 := by norm_num [clock]
  constructor
  · norm_num [stagedReceiver, clock]
  · intro t ht
    unfold stagedReceiver
    split_ifs with early
    · linarith
    · have before_half : 2 * t - 1 < 1 / 2 := by linarith [ht.2]
      have at_parameter : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h := clock_increasing at_parameter (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
        before_half
      linarith only [h, mid]

/-- The common route can also attain the prescribed first contact. Positive
edge and buffer amounts keep its polynomial traversal wet. -/
def commonFraction (t : ℝ) : ℝ := (5 / 9) * t ^ 2 + (4 / 9) * t ^ 3

private def commonRate (t : ℝ) : ℝ := (10 / 9) * t + (4 / 3) * t ^ 2

private theorem commonFraction_derivative (t : ℝ) : HasDerivAt commonFraction (commonRate t) t := by
  unfold commonFraction commonRate
  apply (((hasDerivAt_pow 2 t).const_mul (5 / 9)).add
    ((hasDerivAt_pow 3 t).const_mul (4 / 9))).congr_deriv
  ring

theorem commonFraction_admitted :
    commonFraction 0 = 0 ∧ commonFraction 1 = 1 ∧ StrictMonoOn commonFraction (Icc 0 1) ∧
      commonFraction (3 / 4) = 1 / 2 := by
  refine ⟨by norm_num [commonFraction], by norm_num [commonFraction], ?_, by norm_num [commonFraction]⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by unfold commonFraction; fun_prop)
  intro t ht
  rw [interior_Icc] at ht
  rw [(commonFraction_derivative t).deriv, commonRate]
  exact add_pos_of_pos_of_nonneg (by linarith [ht.1]) (by positivity)

theorem common_first_contact (edgeMass : ℝ) :
    edgeMass + commonFraction (3 / 4) = edgeMass + 1 / 2 ∧
      ∀ t ∈ Ico (0 : ℝ) (3 / 4), edgeMass + commonFraction t < edgeMass + 1 / 2 := by
  obtain ⟨_, _, strict, at_contact⟩ := commonFraction_admitted
  rw [at_contact]
  refine ⟨rfl, ?_⟩
  intro t ht
  have earlier := strict (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, by linarith [ht.2]⟩)
    (show (3 / 4 : ℝ) ∈ Icc 0 1 by norm_num) ht.2
  rw [at_contact] at earlier
  linarith

theorem common_all_wet {edgeMass bufferMass t : ℝ} (edge : 0 < edgeMass)
    (buffer : 0 < bufferMass) (ht : t ∈ Icc 0 1) :
    0 < edgeMass + 1 - commonFraction t ∧ 0 < bufferMass ∧ 0 < edgeMass + commonFraction t := by
  obtain ⟨start, finish, strict, _⟩ := commonFraction_admitted
  have lo := strict.monotoneOn (show (0 : ℝ) ∈ Icc 0 1 by simp) ht ht.1
  have hi := strict.monotoneOn ht (show (1 : ℝ) ∈ Icc 0 1 by simp) ht.2
  rw [start] at lo
  rw [finish] at hi
  exact ⟨by linarith, buffer, by linarith⟩

/-- A concrete common traversal has finite scalar action in all three wet
cells and moves a unit on each face. The lower bound concerns every traversal. -/
theorem common_finite_action {edgeMass bufferMass : ℝ} (edge : 0 < edgeMass) (buffer : 0 < bufferMass) :
    (∫ t, commonRate t ∂slabTime) = 1 ∧
      Integrable (fun t => commonRate t ^ 2 / (3 * (edgeMass + 1 - commonFraction t)) +
        commonRate t ^ 2 / bufferMass + commonRate t ^ 2 / (3 * (edgeMass + commonFraction t)))
        slabTime := by
  have rate_cont : Continuous commonRate := by unfold commonRate; fun_prop
  have profile_cont : Continuous commonFraction := by unfold commonFraction; fun_prop
  constructor
  · rw [((intervalIntegral.integral_of_le zero_le_one).trans integral_Ioc_eq_integral_Ioo).symm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => commonFraction_derivative t)
      (rate_cont.intervalIntegrable ..), commonFraction_admitted.1, commonFraction_admitted.2.1]
    norm_num
  · have numerator := (rate_cont.pow 2).continuousOn (s := Icc (0 : ℝ) 1)
    have leftDenom : ContinuousOn (fun t => 3 * (edgeMass + 1 - commonFraction t)) (Icc 0 1) :=
      continuous_const.continuousOn.mul (continuous_const.continuousOn.sub profile_cont.continuousOn)
    have rightDenom : ContinuousOn (fun t => 3 * (edgeMass + commonFraction t)) (Icc 0 1) :=
      continuous_const.continuousOn.mul (continuous_const.continuousOn.add profile_cont.continuousOn)
    have leftNonzero (t : ℝ) (ht : t ∈ Icc 0 1) : 3 * (edgeMass + 1 - commonFraction t) ≠ 0 :=
      (mul_pos (by norm_num) (common_all_wet edge buffer ht).1).ne'
    have rightNonzero (t : ℝ) (ht : t ∈ Icc 0 1) : 3 * (edgeMass + commonFraction t) ≠ 0 :=
      (mul_pos (by norm_num) (common_all_wet edge buffer ht).2.2).ne'
    exact (((numerator.div leftDenom leftNonzero).add
      (numerator.div continuous_const.continuousOn (fun _ _ => buffer.ne'))).add
      (numerator.div rightDenom rightNonzero)).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- All cells may be wet, and a staged ledger beats budget 16 with slack 1.
Every finite-action, physically realized common-rate traversal spends at
least 32 in the buffer alone. -/
theorem all_wet_counterexample :
    stagedAction 1 (1 / 32) ≤ 16 - 1 ∧
      ∀ (rate : ℝ → ℝ) (density : ℝ → ℂ → ℝ) (velocity : ℝ → ℂ → ℂ),
        (∀ᵐ t ∂slabTime, RealizesCell (square 1) (throughFaces (rate t))
          (1 / 32) (density t) (velocity t)) →
        (∫ t, rate t ∂slabTime) = 1 →
        Integrable (actionDensity density velocity) (slabTime.prod bufferArea) →
        32 ≤ ∫ tz, actionDensity density velocity tz ∂slabTime.prod bufferArea := by
  constructor
  · exact (stagedAction_le 1 (1 / 32) (by norm_num) (by norm_num)).trans (by norm_num)
  · intro rate density velocity realized total energy
    simpa using commonRoute_kinetic_lower (by norm_num : 0 < (1 / 32 : ℝ)) realized total energy

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.InteractingRoutes
