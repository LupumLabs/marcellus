import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.NormalTail
import Navier.FreeSurfaceResponseCurl.NonlinearWetEnergyBounds
import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Physical

/-! Source contact and physical bounds for the native local check. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierKineticPowerSource
open ReciprocalGraph WetVolume ProjectedKineticPower
open GraphKinetic (movingBoundaryPower advectiveBulk PeriodicVelocity)
open Stretching (cartesianGradient)
open scoped BigOperators ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "V" => Coordinates (Fin n)
local notation "Z" => EnergyState V (HeightEnergy ι)

variable (c : FrozenCell n ι) (b : c.Branch)

/-- The source contact names the original receipt words and the affine
load at each node in the same original duration. -/
theorem original_source_contact (matched : c.Matches) :
    c.rows.duration = wordValue c.receipt.receipt.duration.bits.val ∧
    c.rows.frozenGraph = Continuation.resetGraph c.receipt.parameters (GraphHeightUpdate.originalVertex c.receipt 0) ∧
    c.velocity c.rows.source.decode.fst = Projection.activeVelocity c.receipt.parameters c.receipt.order
      (fun s m ph i => ((GraphHeightUpdate.originalVertex c.receipt 0).velocity s m ph i : ℝ)) ∧
    ∀ j i, c.rows.wind j i = normalizedMean c.receipt.parameters (fun x =>
      ∑ a, c.basis.field c.receipt.parameters i 0 x a *
        ((1 - timeNode j) * c.receipt.applied 0 x a + timeNode j * c.receipt.applied 1 x a)) := by
  obtain ⟨graph, velocity⟩ := b4_original_source c.receipt matched.method
  refine ⟨matched.duration.trans c.receipt.duration_word, matched.sourceGraph.trans graph,
    matched.sourceVelocity.trans velocity, ?_⟩
  intro j i
  rw [matched.wind j i]
  simp only [c.receipt.applied_affine (timeNode j)]

theorem mass_norm_physical (matched : c.Matches) (a : V) :
    ‖(b.metric c.rows).velocity a‖ ^ 2 =
      massPair c.receipt.parameters c.rows.frozenGraph (c.velocity a) (c.velocity a) := by
  have mass : (b.metric c.rows).mass = rowMap c.mass :=
    b.massFactor.mass_eq _ (phaseStiffness_pos c.rows.parameters c.rows.band)
  rw [← matched.parameters, ← (c.forms_match matched a a).1, ← mass, Metric.mass,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rfl

/-- The scalar cutoff for continuous verification. The polynomial hull
and wet gradient caps concern this exact Cartesian basis and graph. -/
abbrev CellCaps (theta gamma : ℝ) (speed gradient : Fin 2 → ℝ) :=
  CartesianCaps (b.metric c.rows) c.receipt.parameters c.rows.frozenGraph
    (c.basis.field c.receipt.parameters) (fun j => (b.stages j).decode.fst) theta gamma speed gradient

variable [DecidableEq ι]

/-- The exact gain before Q48 rounding uses the duration interval's upper
endpoint and the largest of the two stage scales. -/
def gainBound (ball : c.Ball b) (theta gamma : ℝ) (speed gradient : Fin 2 → ℝ) : ℝ :=
  let duration := (Interval.exact c.rows.duration).upper
  let jacobian := fun j => speed j * gamma + gradient j
  duration * max (jacobian 0) (jacobian 1) +
    duration * (gamma * theta) * max (stageScale 0) (stageScale 1) * 2 * ball.radius

/-- Derive the contraction constants from the Cartesian velocity and
gradient estimates and the physical wet mass identity. -/
theorem physical_certifies_root (matched : c.Matches) (ball : c.Ball b)
    (centerChecked : c.ForwardChecked b b.stages b.forward)
    (wet : ∀ x, -c.receipt.parameters.physical.1.depth ≤ c.rows.frozenGraph x)
    {theta gamma : ℝ} {speed gradient : Fin 2 → ℝ} (caps : c.CellCaps b theta gamma speed gradient)
    (gain : (ball.gain : ℝ) = c.gainBound b ball theta gamma speed gradient) :
    ∃ root, c.LocalRoot b ball root ∧ c.PhysicalStages b root := by
  let J : Fin 2 → ℝ := fun j => speed j * gamma + gradient j
  have jPos (j : Fin 2) : 0 ≤ J j :=
    add_nonneg (mul_nonneg (caps.center_speed_nonneg j) caps.gradient_nonneg) (caps.center_gradient_nonneg j)
  obtain ⟨nonnegative, bilinear, jacobian⟩ := energy_caps (b.metric c.rows) c.receipt.parameters
    c.frozen_smooth.continuous wet (c.basis.field c.receipt.parameters)
    (c.basis.field_smooth c.receipt.parameters) (c.mass_norm_physical b matched)
    (fun j => (b.stages j).decode.fst) caps
  have uniform : c.rows.duration * (max (J 0) (J 1) + 4 * (theta * gamma) * ball.radius) ≤ (ball.gain : ℝ) := by
    rw [gain, gainBound, stageScale_max]
    calc
      _ ≤ (Interval.exact c.rows.duration).upper * (max (J 0) (J 1) + 4 * (theta * gamma) * ball.radius) :=
        mul_le_mul_of_nonneg_right (Interval.exact_contains c.rows.duration).2
          (add_nonneg ((jPos 0).trans (le_max_left _ _))
            (mul_nonneg (mul_nonneg (by norm_num) nonnegative) ball.radiusPositive.le))
      _ = _ := by change _ = _ * max (J 0) (J 1) + _; ring
  obtain ⟨root, verified⟩ := c.native_certifies_root b matched ball centerChecked nonnegative J bilinear jacobian uniform
  exact ⟨root, verified, c.physical_stages_at_root b matched verified.solves⟩

omit [DecidableEq ι] in
/-- The physical moving-boundary term and Cartesian convection term
have the signed defect used by the root classifier. -/
theorem defect_eq_boundary_balance {μ : Type} [Fintype μ] (mask : Band μ) (a : V)
    (periodic : PeriodicVelocity c.rows.parameters (c.velocity a))
    (etaPeriodic : ∀ x j, c.rows.frozenGraph (x + c.rows.parameters.period • Pi.single j 1) = c.rows.frozenGraph x)
    (divergence : ∀ z x, ∑ j, cartesianGradient (c.velocity a) z x j j = 0)
    (bed : ∀ x, c.velocity a (-c.rows.parameters.physical.1.depth) x 2 = 0) :
    movingBoundaryPower c.rows.parameters (c.velocity a) c.rows.frozenGraph
      (projectField c.rows.parameters mask (c.normal a)) -
      advectiveBulk c.rows.parameters (c.velocity a) c.rows.frozenGraph = c.defect mask a := by
  exact (projected_boundary_gap c.rows.parameters mask (c.velocity_smooth a) c.frozen_smooth
    periodic etaPeriodic divergence bed).1

/-- The original three stored waves are selected from the full native
height band by their signed wave pairs. -/
def originalModes : Finset ι := by
  classical
  exact Finset.univ.filter (fun m => GraphFlux.Spectrum.InCatalogue (c.rows.band.frequency m).wavevector)

def originalMask : Band c.originalModes := subBand c.rows.band c.originalModes

omit [DecidableEq ι] in
private theorem topVelocity_length (a : V) (x : Horizontal) :
    ‖c.topVelocity a x‖ = velocityLength (c.velocity a) (c.rows.frozenGraph x) x := by
  unfold velocityLength
  rw [← Real.sqrt_sq (norm_nonneg (c.topVelocity a x)), PiLp.norm_sq_eq_of_L2]
  simp [topVelocity, Real.norm_eq_abs, sq_abs]

/-- The same point-evaluation estimate used in the contraction controls
the top Cartesian trace. The normal omission uses independently checked
flat dual rows and the wet mass comparison. -/
theorem original_trace_caps
    (wet : ∀ x, -c.receipt.parameters.physical.1.depth ≤ c.rows.frozenGraph x)
    {theta gamma : ℝ} {speed gradient : Fin 2 → ℝ} (caps : c.CellCaps b theta gamma speed gradient)
    (complete : c.CompleteNormal) (tail : c.NormalTailCheck b)
    (checked : tail.ForwardChecked c.originalModes) : c.TraceCaps b c.originalMask theta (tail.tailGain c.originalModes) speed := by
  refine ⟨caps.evaluation_nonneg, tail.tailGain_nonnegative c.originalModes, ?_, tail.tailGain_sound checked complete, ?_⟩
  · intro a x
    rw [c.topVelocity_length]
    exact caps.evaluation a (c.rows.frozenGraph x) x ⟨wet x, le_rfl⟩
  · intro j x
    rw [c.topVelocity_length]
    exact caps.center_speed j (c.rows.frozenGraph x) x ⟨wet x, le_rfl⟩


/-- The native stage readout supplies the signed Fourier operands at its
own later words and the integer words for each of the two masks. -/
structure StagePowerReport (ball : c.Ball b) (candidate : c.StoredCandidate b ball)
    (theta tail : ℝ) (speed : Fin 2 → ℝ) (j : Fin 2) where
  sample : c.PowerSample (candidate.words j).decode.fst
  admitted : PowerWords (Bounds.exact 0) 0 0
  original : sample.ReportWords c.originalMask (c.energyChange b candidate theta speed j)
    (c.normalChange b candidate tail j)

/-- Accepted native words give a unique physical root in the first replay
ball. Its signed power interval and independent RMS cap hold at both
stages and at both executed masks. -/
theorem checked_b4_root_and_power (matched : c.Matches) (ball : c.Ball b)
    (centerChecked : c.ForwardChecked b b.stages b.forward)
    (candidate : c.StoredCandidate b ball)
    (wet : ∀ x, -c.receipt.parameters.physical.1.depth ≤ c.rows.frozenGraph x)
    {theta gamma : ℝ} {speed gradient : Fin 2 → ℝ} (caps : c.CellCaps b theta gamma speed gradient)
    (gain : (ball.gain : ℝ) = c.gainBound b ball theta gamma speed gradient)
    (column : ∀ i, ∃ h : Heights ι,
      GraphFlux.graphFlux (c.basis.field c.receipt.parameters i) c.rows.frozenGraph =
        surface c.rows.parameters c.rows.band h)
    (tail : c.NormalTailCheck b) (tailChecked : tail.ForwardChecked c.originalModes)
    (reports : ∀ j, c.StagePowerReport b ball candidate theta (tail.tailGain c.originalModes) speed j) :
    ∃ root, c.LocalRoot b ball root ∧ c.PhysicalStages b root ∧
      stageNorm ((fun j => c.energy b (candidate.words j)) - root) ≤
        c.beta b candidate.words candidate.forward / (1 - (ball.gain : ℝ)) ∧
      ∀ j, let a := ((b.metric c.rows).unscale (root j)).fst
        (reports j).admitted.Classifies (c.defect c.rows.band a) (c.omissionProduct c.rows.band a) ∧
        (reports j).original.Classifies (c.defect c.originalMask a) (c.omissionProduct c.originalMask a) ∧
        |c.defect c.originalMask a - c.defect c.originalMask (candidate.words j).decode.fst| ≤
          wattsPerSquareMetre (reports j).original.perturbation.val := by
  obtain ⟨root, verified, physical⟩ := c.physical_certifies_root b matched ball centerChecked wet caps gain
  have complete := c.complete_normal_of_columns matched column
  have trace := c.original_trace_caps b wet caps complete tail tailChecked
  refine ⟨root, verified, physical, c.later_error b verified candidate, ?_⟩
  intro j a
  obtain ⟨admitted, admittedDecision⟩ := c.admitted_root_decision complete a (reports j).admitted
  obtain ⟨original, perturbation, rms, originalDecision⟩ :=
    c.projected_root_decision b verified candidate trace j (reports j).sample (reports j).original
  have admittedRms := c.admitted_omission_zero complete a
  have zeroCap : (0 : ℝ) ≤ wattsPerSquareMetre (reports j).admitted.rmsCap.val :=
    PowerWords.ceiling_bound _ (reports j).admitted.capWord
  exact ⟨⟨admitted, admittedRms.trans_le zeroCap, admittedDecision⟩,
    ⟨original, rms, originalDecision⟩, perturbation⟩

end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell
