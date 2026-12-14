import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Rows

/-! The first replay certifies a ball and its unique wet solution. A later
candidate must supply its own membership and recomputed residual. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open Aeneas.Std
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierNonlinearWetSource
open NavierReciprocalGraphDecisionSource (weight weight_words)
open ReciprocalGraph WetVolume
open GraphKinetic (columnMean)
open Transport (SlabVelocity)
open Stretching (cartesianGradient)
open scoped BigOperators ContDiff NNReal RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section


/-- The native scale rounds the square root of each weight downward
before taking the reciprocal. -/
def stageScale (j : Fin 2) : ℝ := ((Interval.sqrt (Interval.exact (weight j))).lower)⁻¹

private theorem heightWeightGrid_lower (j : Fin 2) : (1 / 4 : ℝ) ≤ (Interval.exact (weight j)).lower := by
  have w : (1 / 4 : ℝ) ≤ weight j := by
    fin_cases j <;> norm_num [weight_words.1, weight_words.2]
  have scalePositive : (0 : ℝ) < 2 ^ (160 : ℕ) := by norm_num
  have dyadic : (((2 : ℤ) ^ (158 : ℕ) : ℤ) : ℝ) = (1 / 4 : ℝ) * 2 ^ (160 : ℕ) := by norm_num
  change (1 / 4 : ℝ) ≤ (⌊weight j * 2 ^ (160 : ℕ)⌋ : ℝ) / 2 ^ (160 : ℕ)
  apply (le_div_iff₀ scalePositive).2
  rw [← dyadic]
  exact Int.cast_le.mpr (Int.le_floor.mpr (dyadic.trans_le (mul_le_mul_of_nonneg_right w scalePositive.le)))

private theorem stageRootLower (j : Fin 2) : (1 / 2 : ℝ) ≤ (Interval.sqrt (Interval.exact (weight j))).lower := by
  have scalePositive : (0 : ℝ) < 2 ^ (160 : ℕ) := by norm_num
  have dyadic : (((2 : ℤ) ^ (159 : ℕ) : ℤ) : ℝ) = (1 / 2 : ℝ) * 2 ^ (160 : ℕ) := by norm_num
  have rootBound := Real.sqrt_le_sqrt (heightWeightGrid_lower j)
  have quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [quarter] at rootBound
  change (1 / 2 : ℝ) ≤ (⌊Real.sqrt (Interval.exact (weight j)).lower * 2 ^ (160 : ℕ)⌋ : ℝ) / 2 ^ (160 : ℕ)
  apply (le_div_iff₀ scalePositive).2
  rw [← dyadic]
  exact Int.cast_le.mpr (Int.le_floor.mpr (dyadic.trans_le (mul_le_mul_of_nonneg_right rootBound scalePositive.le)))

theorem stageScale_sound (j : Fin 2) : (weightRoot j)⁻¹ ≤ stageScale j := by
  apply (inv_le_inv₀ (weightRoot_pos j) ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (stageRootLower j))).2
  exact (Interval.sqrt_contains (Interval.exact_contains (weight j))).1

theorem stageScale_nonnegative (j : Fin 2) : 0 ≤ stageScale j :=
  (inv_nonneg.mpr (weightRoot_pos j).le).trans (stageScale_sound j)

theorem stageScale_le_two (j : Fin 2) : stageScale j ≤ 2 := by
  have h := stageRootLower j
  have positive : 0 < (Interval.sqrt (Interval.exact (weight j))).lower :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le h
  have estimate := (inv_le_inv₀ positive (by norm_num : (0 : ℝ) < 1 / 2)).2 h
  simpa only [stageScale, inv_div, div_one] using estimate

theorem stageScale_max : max (stageScale 0) (stageScale 1) = 2 := by
  have lo := stageScale_sound 1
  rw [weightRoot_last, inv_div, div_one] at lo
  exact le_antisymm (max_le (stageScale_le_two 0) (stageScale_le_two 1)) (lo.trans (le_max_right _ _))

section Observers

variable {V H Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "Z" => EnergyState V H

/-- Every stage can be read in energy coordinates at its own Radau weight. -/
theorem observer_error {x y : Fin 2 → Z} {delta : ℝ} (bound : stageNorm (x - y) ≤ delta)
    (j : Fin 2) (observer : Z →L[ℝ] Y) :
    ‖observer (x j) - observer (y j)‖ ≤ ‖observer‖ * (delta / weightRoot j) := by
  rw [← map_sub]
  exact (observer.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((stage_le_norm (x - y) j).trans (div_le_div_of_nonneg_right bound (weightRoot_pos j).le))
    (norm_nonneg observer))

/-- The first posterior norm controls all velocity perturbations entering
the signed stage power calculation. -/
theorem stage_velocity_error {x y : Fin 2 → Z} {delta : ℝ} (bound : stageNorm (x - y) ≤ delta) (j : Fin 2) :
    ‖(x j).fst - (y j).fst‖ ≤ delta / weightRoot j :=
  (WithLp.norm_fst_le (p := 2) V ((x - y) j)).trans
    ((stage_le_norm (x - y) j).trans (div_le_div_of_nonneg_right bound (weightRoot_pos j).le))

end Observers

namespace FrozenCell

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "Words" => StateWords (Fin n) (PhaseIndex ι)

variable (c : FrozenCell n ι) (b : c.Branch)

/-- The exact gain used in the posterior division is recorded alongside
its upward-rounded Q48 operand. -/
structure Ball where
  radius : ℝ
  gain : ℝ≥0
  gainWord : U64
  defectWord : U64
  radiusPositive : 0 < radius
  roundedGain : (gainWord.val : ℤ) = ⌈(gain : ℝ) * 2 ^ 48⌉
  roundedDefect : (defectWord.val : ℤ) = ⌈(c.beta b b.stages b.forward / radius) * 2 ^ 48⌉
  called : admit gainWord defectWord 0#u64 = Aeneas.Std.Result.ok true

/-- The center and the returned candidate share the coefficient arrays,
frozen surface, wind and duration of `c`. The rounded membership operand
is separate from both nonlinear residual budgets. -/
structure StoredCandidate (ball : c.Ball b) where
  words : Fin 2 → Words
  forward : Fin 2 → Fin n → Bounds
  distanceWord : U64
  roundedDistance : (distanceWord.val : ℤ) = ⌈c.relativeDistance b words ball.radius * 2 ^ 48⌉
  called : admit ball.gainWord ball.defectWord distanceWord = Aeneas.Std.Result.ok true
  forwardChecked : c.ForwardChecked b words forward

/-- The certified solution is local to the first replay's ball. The
posterior statement applies to any decoded candidate checked in that ball. -/
structure LocalRoot (ball : c.Ball b) (x : Fin 2 → Z) : Prop where
  solves : c.selfConsistent b x
  gain_lt_one : (ball.gain : ℝ) < 1
  inside : stageNorm (x - (fun j => c.energy b (b.stages j))) ≤ ball.radius
  unique : ∀ y, stageNorm (y - (fun j => c.energy b (b.stages j))) ≤ ball.radius →
    c.selfConsistent b y → y = x
  centerError : stageNorm (x - (fun j => c.energy b (b.stages j))) ≤
    min ball.radius (c.beta b b.stages b.forward / (1 - (ball.gain : ℝ)))
  posterior : ∀ (words : Fin 2 → Words) (forward : Fin 2 → Fin n → Bounds),
    stageNorm ((fun j => c.energy b (words j)) - (fun j => c.energy b (b.stages j))) ≤ ball.radius →
    c.ForwardChecked b words forward →
    stageNorm ((fun j => c.energy b (words j)) - x) ≤ c.beta b words forward / (1 - (ball.gain : ℝ))

/-- The extracted admission test checks the contraction margin using the
first replay's own wet residual. The native uniform gain covers both
stage-local velocity Jacobians. -/
theorem native_certifies_root (matched : c.Matches) (ball : c.Ball b)
    (centerChecked : c.ForwardChecked b b.stages b.forward)
    {A : ℝ} (A_nonnegative : 0 ≤ A) (J : Fin 2 → ℝ)
    (quadratic : ∀ u v, ‖energyBilinear (b.metric c.rows) c.convection u v‖ ≤ A * ‖u‖ * ‖v‖)
    (jacobianBound : ∀ j v, ‖jacobian (energyBilinear (b.metric c.rows) c.convection)
      (c.energy b (b.stages j)).fst v‖ ≤ J j * ‖v‖)
    (gain : c.rows.duration * (max (J 0) (J 1) + 4 * A * ball.radius) ≤ (ball.gain : ℝ)) :
    ∃ x, c.LocalRoot b ball x := by
  have duration : 0 < c.rows.duration := matched.duration.symm ▸ c.receipt.duration_pos
  obtain ⟨gainLt, invariant, _⟩ := admit_sound ball.radiusPositive
    (q48_upper_of_ceil _ _ ball.roundedGain) (q48_upper_of_ceil _ _ ball.roundedDefect)
    (show (0 : ℝ) / ball.radius ≤ q48 0#u64 by simp [q48]) ball.called
  obtain ⟨betaNonnegative, budget⟩ := c.beta_sound b matched b.stages b.forward centerChecked
  have kLt : ball.gain < 1 := by exact_mod_cast gainLt
  obtain ⟨x, solves, inside, rootError, _, _, unique, posterior⟩ :=
    certify_wet_local_step (b.metric c.rows) (rowMap c.strain) b.strainFactor.nonnegative
      (rowMap c.rows.trace.matrix) duration c.rows.source.decode c.rows.wind c.convection
      (fun j => (b.stages j).decode) J ball.radiusPositive.le betaNonnegative budget A_nonnegative
      quadratic jacobianBound (stage_gains_of_uniform duration.le A_nonnegative ball.radiusPositive.le J gain)
      kLt invariant
  refine ⟨x, solves, gainLt, inside, unique, le_min inside rootError, ?_⟩
  intro words forward contained checked
  obtain ⟨nonnegative, measured⟩ := c.beta_sound b matched words forward checked
  exact (posterior (fun j => (words j).decode) contained nonnegative measured).1

omit [DecidableEq ι] in
theorem later_membership (ball : c.Ball b) (candidate : c.StoredCandidate b ball) :
    stageNorm ((fun j => c.energy b (candidate.words j)) - (fun j => c.energy b (b.stages j))) ≤ ball.radius := by
  have checked := admit_sound ball.radiusPositive (q48_upper_of_ceil _ _ ball.roundedGain)
    (q48_upper_of_ceil _ _ ball.roundedDefect)
    ((c.relativeDistance_sound b candidate.words ball.radiusPositive).trans
      (q48_upper_of_ceil _ _ candidate.roundedDistance)) candidate.called
  exact checked.2.2

omit [DecidableEq ι] in
theorem later_error {ball : c.Ball b} {x : Fin 2 → Z} (root : c.LocalRoot b ball x)
    (candidate : c.StoredCandidate b ball) :
    stageNorm ((fun j => c.energy b (candidate.words j)) - x) ≤
      c.beta b candidate.words candidate.forward / (1 - (ball.gain : ℝ)) :=
  root.posterior candidate.words candidate.forward (c.later_membership b ball candidate) candidate.forwardChecked

omit [DecidableEq ι] in
/-- The later weighted residual radius gives the endpoint energy error. -/
theorem later_endpoint_error {ball : c.Ball b} {x : Fin 2 → Z} (root : c.LocalRoot b ball x)
    (candidate : c.StoredCandidate b ball) :
    ‖c.energy b (candidate.words 1) - x 1‖ ≤
      2 * (c.beta b candidate.words candidate.forward / (1 - (ball.gain : ℝ))) :=
  (endpoint_readout_bound (c.later_error b root candidate)).1

omit [DecidableEq ι] in
/-- The stiffly accurate endpoint is stage two. In addition to all bounded
linear observations, the existing physical point and square height
observations can be read using their restoring-energy dual. -/
theorem height_observer_error {x : Fin 2 → Z} {words : Fin 2 → Words} {delta : ℝ}
    (error : stageNorm ((fun j => c.energy b (words j)) - x) ≤ delta) (obs : HeightObserver) :
    let p := c.rows.parameters
    let band := c.rows.band
    let read := fun z : H => obs.measure p band (heightPhases z)
    |read (words 1).decode.snd - read ((b.metric c.rows).unscale (x 1)).snd| ≤
      2 * ‖observerDual p band (obs.weights band)‖ * delta := by
  dsimp only
  let p := c.rows.parameters
  let band := c.rows.band
  let s := b.metric c.rows
  have heightScale (z : H) : s.height z = heightCoordinates p band (heightPhases z) :=
    heightCoordinates_phase z s p band
      (finiteMetric_height b.massFactor.upper b.massFactor.pivot _ b.massFactor.pivot_pos
        (phaseStiffness_pos p band))
  have read (z : H) : obs.measure p band (heightPhases z) =
      inner ℝ (observerDual p band (obs.weights band)) (s.height z) := by
    rw [← obs.observe p band, ← heightScale]
  rw [read, read, ← inner_sub_right]
  have contact : s.height (words 1).decode.snd - s.height (s.unscale (x 1)).snd =
      (c.energy b (words 1) - x 1).snd := by
    simp [s, energy, Metric.state, Metric.unscale]
  rw [contact]
  exact (endpoint_readout_bound error).2 _

/-- The original wind supplies the right-hand side. The Cartesian
convection, wet inertia and strain are evaluated on the same root, on
the original frozen graph and with the complete reciprocal restoring row. -/
def PhysicalStages (x : Fin 2 → Z) : Prop :=
  let s := b.metric c.rows
  let p := c.rows.parameters
  let band := c.rows.band
  let eta := c.rows.frozenGraph
  let D := c.rows.duration
  ∀ j,
    let z := s.unscale (x j)
    let d := inverseTableau (fun k => s.unscale (x k) - c.rows.source.decode) j
    heightPhases d.snd = (fun m ph => D * projectedFlux p band eta (c.velocity z.fst) m ph) ∧
    ∀ test : V,
      massPair p eta (c.velocity test) (c.velocity d.fst) + D *
        (viscousPair p eta (c.velocity test) (c.velocity z.fst) + columnMean p eta (fun z₀ x₀ =>
          p.physical.1.density * ∑ i, c.velocity test z₀ x₀ i *
            (∑ l, c.velocity z.fst z₀ x₀ l * cartesianGradient (c.velocity z.fst) z₀ x₀ i l))) =
      D * (inner ℝ test (c.rows.wind j) + restoringWork p band eta (heightPhases z.snd) (c.velocity test))

omit [DecidableEq ι] in
theorem physical_stages_at_root (matched : c.Matches) {x : Fin 2 → Z} (solves : c.selfConsistent b x) :
    c.PhysicalStages b x := by
  intro j
  dsimp only
  let s := b.metric c.rows
  let p := c.rows.parameters
  let band := c.rows.band
  let eta := c.rows.frozenGraph
  let D := c.rows.duration
  let z := s.unscale (x j)
  let d := inverseTableau (fun k => s.unscale (x k) - c.rows.source.decode) j
  have raw := solves j
  constructor
  · have row := congrArg (fun r : Z => r.snd) raw
    change d.snd - D • rowMap c.rows.trace.matrix z.fst = 0 at row
    rw [sub_eq_zero.mp row]
    funext m ph
    change D * heightPhases (rowMap c.rows.trace.matrix z.fst) m ph = _
    rw [matched.trace z.fst]
  · intro test
    have row := congrArg (fun r : Z => r.fst) raw
    change s.mass d.fst + D • (rowMap c.strain z.fst +
      (rowMap c.rows.trace.matrix).adjoint (s.stiffness z.snd) -
        (c.rows.wind j - c.convection z.fst z.fst)) = 0 at row
    have work := congrArg (inner ℝ test) row
    simp only [inner_add_right, real_inner_smul_right, inner_sub_right, inner_zero_right] at work
    have pressure := graph_trace_pressure p band c.rows.trace eta c.frozen_smooth c.velocity c.velocity_smooth
      matched.trace s (finiteMetric_stiffness _ _ _ b.massFactor.pivot_pos (phaseStiffness_pos p band)) z.snd test
    rw [inner_neg_right, neg_eq_iff_eq_neg] at pressure
    change inner ℝ test ((rowMap c.rows.trace.matrix).adjoint (s.stiffness z.snd)) = _ at pressure
    have massEq : s.mass = rowMap c.mass := b.massFactor.mass_eq _ (phaseStiffness_pos p band)
    have convection : inner ℝ test (c.convection z.fst z.fst) = columnMean p eta (fun z₀ x₀ =>
        p.physical.1.density * ∑ i, c.velocity test z₀ x₀ i *
          (∑ l, c.velocity z.fst z₀ x₀ l * cartesianGradient (c.velocity z.fst) z₀ x₀ i l)) := by
      simp only [p, matched.parameters]
      exact weakBilinear_pair c.receipt.parameters c.frozen_smooth.continuous _
        (c.basis.field_smooth c.receipt.parameters) test z.fst z.fst
    rw [massEq, (c.forms_match matched test d.fst).1, (c.forms_match matched test z.fst).2, pressure, convection] at work
    change massPair p eta (c.velocity test) (c.velocity d.fst) + D *
        (viscousPair p eta (c.velocity test) (c.velocity z.fst) + columnMean p eta (fun z₀ x₀ =>
          p.physical.1.density * ∑ i, c.velocity test z₀ x₀ i *
            (∑ l, c.velocity z.fst z₀ x₀ l * cartesianGradient (c.velocity z.fst) z₀ x₀ i l))) =
      D * (inner ℝ test (c.rows.wind j) + restoringWork p band eta (heightPhases z.snd) (c.velocity test))
    linarith only [work]

end FrozenCell
end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
