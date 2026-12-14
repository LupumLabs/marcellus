import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Rows
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Enclosure

/-! Whole-ball admission for both wet Radau solves with an uncertain source. -/

namespace Navier.FreeSurfaceResponseCurl.WetSourceFamily

open MovingWetStage
open NonlinearWetStage (WeightedStages)
open ReciprocalGraph (EnergyState Metric)
open NavierNonlinearWetSource (q48 q48_upper_of_ceil)
open Aeneas.Std (U64)
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

noncomputable section

inductive Chart
  | moving
  | incoming

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z

omit [CompleteSpace V] [CompleteSpace H] in
def Chart.cell (chart : Chart) (s : System V H) : System V H :=
  match chart with
  | .moving => s
  | .incoming => s.freezeIncoming

omit [CompleteSpace V] [CompleteSpace H] in
@[simp] theorem shiftSource_zero (s : System V H) : s.shiftSource 0 = s := by
  cases s
  simp [System.shiftSource]

omit [CompleteSpace V] [CompleteSpace H] in
def Chart.shiftedShape (chart : Chart) (s : System V H) (d : Z) {h : H}
    (shape : (chart.cell s).ShapeAt h) : (chart.cell (s.shiftSource d)).ShapeAt h :=
  match chart with
  | .moving => shape.shiftSource s d
  | .incoming => (s.shiftSource d).freezeShape (s.shiftSource d).source.snd h

/-- The three operands are exactly the upward-rounded Q48 values
handed to the executed comparison. -/
def roundedAdmission {r beta mu delta : ℝ} (centerWord variationWord defectWord : U64)
    (center : (centerWord.val : ℤ) = ⌈mu * 2 ^ 48⌉)
    (variation : (variationWord.val : ℤ) = ⌈delta * 2 ^ 48⌉)
    (defect : (defectWord.val : ℤ) = ⌈(beta / r) * 2 ^ 48⌉)
    (called : NavierMovingWetSource.admit centerWord variationWord defectWord = .ok true) :
    Admission r beta mu delta :=
  ⟨centerWord, variationWord, defectWord, q48_upper_of_ceil _ _ center,
    q48_upper_of_ceil _ _ variation, q48_upper_of_ceil _ _ defect, called⟩

/-- One reference state factor, dual factor and preconditioner are used
throughout this branch. For the incoming chart, the nominal whole-ball
gain can supply the first operand with zero additional nominal variation. -/
structure Replay (chart : Chart) (s : System V H) (σ : StageMetric V H)
    (center : X) (input : Metric V H) (epsilon : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  preconditioner : X →L[ℝ] X
  defect : ℝ
  centerGain : ℝ
  variationGain : ℝ
  sourceDefect : ℝ
  sourceGain : ℝ
  nominalGain : ℝ
  nominalLower : centerGain + variationGain ≤ nominalGain
  nominalStrict : nominalGain < 1
  shape : ∀ x ∈ Metric.closedBall center radius, ∀ j, (chart.cell s).ShapeAt (System.heightAt σ j x)
  nominalDerivative : ∀ x (inside : x ∈ Metric.closedBall center radius),
    ‖ContinuousLinearMap.id ℝ X - preconditioner.comp ((chart.cell s).jacobian σ x (shape x inside))‖ ≤
      centerGain + variationGain
  nominalDefect : ‖preconditioner ((chart.cell s).residual σ center)‖ ≤ defect
  sourceAnchor : ∀ d, ‖input.state d‖ ≤ epsilon →
    ‖preconditioner ((chart.cell (s.shiftSource d)).residual σ center -
      (chart.cell s).residual σ center)‖ ≤ sourceDefect
  sourceDerivative : ∀ d, ‖input.state d‖ ≤ epsilon →
    ∀ x (inside : x ∈ Metric.closedBall center radius),
      ‖preconditioner.comp ((chart.cell (s.shiftSource d)).jacobian σ x
        (fun j => chart.shiftedShape s d (shape x inside j)) -
          (chart.cell s).jacobian σ x (shape x inside))‖ ≤ sourceGain
  admission : Admission radius (defect + sourceDefect) centerGain (variationGain + sourceGain)

namespace Replay

variable {chart : Chart} {s : System V H} {σ : StageMetric V H}
  {center : WeightedStages (EnergyState V H)}
  {input : Metric V H} {epsilon : ℝ} (replay : Replay chart s σ center input epsilon)

def centerError : ℝ :=
  (replay.defect + replay.sourceDefect) / (1 - replay.admission.gain)

structure Root (d : Z) (x : X) : Prop where
  inside : x ∈ Metric.closedBall center replay.radius
  solves : ∀ j, (chart.cell (s.shiftSource d)).rawRow (System.rawStages σ x) j = 0
  centerError : ‖x - center‖ ≤ replay.centerError
  unique : ∀ y ∈ Metric.closedBall center replay.radius,
    (∀ j, (chart.cell (s.shiftSource d)).rawRow (System.rawStages σ y) j = 0) → y = x

/-- The word check certifies existence and uniqueness in the same ball
for each admissible source, including its nominal value. -/
theorem root [FiniteDimensional ℝ X] (d : Z) (small : ‖input.state d‖ ≤ epsilon) :
    ∃ x, replay.Root d x := by
  classical
  let t := chart.cell (s.shiftSource d)
  let t0 := chart.cell s
  let Q := replay.preconditioner
  let J (x : X) : X →L[ℝ] X :=
    if inside : x ∈ Metric.closedBall center replay.radius then
      t.jacobian σ x (fun j => chart.shiftedShape s d (replay.shape x inside j))
    else 0
  have derivative (x : X) (inside : x ∈ Metric.closedBall center replay.radius) :
      HasFDerivAt (t.residual σ) (J x) x := by
    simpa only [J, dif_pos inside] using
      t.residual_hasFDerivAt σ x (fun j => chart.shiftedShape s d (replay.shape x inside j))
  obtain ⟨strict, invariant⟩ := NavierMovingWetSource.admit_sound replay.radius_pos
    (le_refl (q48 replay.admission.centerWord)) (le_refl (q48 replay.admission.variationWord))
    replay.admission.defectUpper replay.admission.accepted
  let q : ℝ≥0 := ⟨replay.admission.gain, by unfold Admission.gain q48; positivity⟩
  have qLt : q < 1 := by exact_mod_cast strict
  have gain (x : X) (inside : x ∈ Metric.closedBall center replay.radius) :
      ‖ContinuousLinearMap.id ℝ X - Q.comp (J x)‖ ≤ q := by
    have bound := derivative_gain Q (t0.jacobian σ x (replay.shape x inside))
      (t.jacobian σ x (fun j => chart.shiftedShape s d (replay.shape x inside j)))
      (replay.nominalDerivative x inside) (replay.sourceDerivative d small x inside)
    simp only [J, dif_pos inside]
    exact bound.trans (by
      rw [add_assoc]
      exact add_le_add replay.admission.centerUpper replay.admission.variationUpper)
  have centerIn := Metric.mem_closedBall_self (x := center) replay.radius_pos.le
  have inj := inverse_injective (J center) Q ((gain center centerIn).trans_lt strict)
  have anchor : ‖Q (t.residual σ center)‖ ≤ replay.defect + replay.sourceDefect := by
    rw [show t.residual σ center = t0.residual σ center +
      (t.residual σ center - t0.residual σ center) by abel, map_add]
    exact (norm_add_le _ _).trans (add_le_add replay.nominalDefect (replay.sourceAnchor d small))
  obtain ⟨x, inside, zero, error, unique, _⟩ :=
    newton_enclosure (t.residual σ) Q J center replay.radius_pos.le qLt inj anchor invariant derivative gain
  refine ⟨x, ⟨inside, (t.residual_zero_iff σ x).mp zero, error, ?_⟩⟩
  intro y yIn solves
  exact unique y yIn ((t.residual_zero_iff σ y).mpr solves)

/-- Integrate the source Jacobian difference from the stored center to
any stage state in the certified ball. -/
theorem source_difference (d : Z) (small : ‖input.state d‖ ≤ epsilon)
    {x : X} (inside : x ∈ Metric.closedBall center replay.radius) :
    ‖replay.preconditioner ((chart.cell (s.shiftSource d)).residual σ x -
      (chart.cell s).residual σ x)‖ ≤ replay.sourceDefect + replay.sourceGain * ‖x - center‖ := by
  classical
  let t := chart.cell (s.shiftSource d)
  let t0 := chart.cell s
  let Q := replay.preconditioner
  let F := fun z => Q (t.residual σ z - t0.residual σ z)
  have change : ‖F x - F center‖ ≤ replay.sourceGain * ‖x - center‖ := by
    apply (convex_closedBall center replay.radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun y => if within : y ∈ Metric.closedBall center replay.radius then
        Q.comp (t.jacobian σ y (fun j => chart.shiftedShape s d (replay.shape y within j)) -
          t0.jacobian σ y (replay.shape y within)) else 0)
    · intro y within
      have deriv := (t.residual_hasFDerivAt σ y
        (fun j => chart.shiftedShape s d (replay.shape y within j))).sub
          (t0.residual_hasFDerivAt σ y (replay.shape y within))
      simpa only [F, Function.comp_def, Pi.sub_apply, dif_pos within] using
        (Q.hasFDerivAt.comp y deriv).hasFDerivWithinAt
    · intro y within
      simpa only [dif_pos within] using replay.sourceDerivative d small y within
    · exact Metric.mem_closedBall_self replay.radius_pos.le
    · exact inside
  change ‖F x‖ ≤ _
  rw [show F x = F center + (F x - F center) by abel]
  exact (norm_add_le _ _).trans (add_le_add (replay.sourceAnchor d small) change)

/-- Compare the exact perturbed root with the nominal root using the
nominal gain. The residual shift can use either a uniform bound or the
smaller bound integrated only as far as the perturbed root. -/
theorem source_shift (d : Z) {x nominal : X}
    (xIn : x ∈ Metric.closedBall center replay.radius)
    (nominalIn : nominal ∈ Metric.closedBall center replay.radius)
    (solves : ∀ j, (chart.cell (s.shiftSource d)).rawRow (System.rawStages σ x) j = 0)
    (nominalSolves : ∀ j, (chart.cell s).rawRow (System.rawStages σ nominal) j = 0)
    {bound : ℝ}
    (force : ‖replay.preconditioner ((chart.cell (s.shiftSource d)).residual σ x -
      (chart.cell s).residual σ x)‖ ≤ bound) :
    ‖x - nominal‖ ≤ bound / (1 - replay.nominalGain) := by
  classical
  let t0 := chart.cell s
  let Q := replay.preconditioner
  let T := fun y => y - Q (t0.residual σ y)
  have nomZero := (t0.residual_zero_iff σ nominal).mpr nominalSolves
  have zero := ((chart.cell (s.shiftSource d)).residual_zero_iff σ x).mpr solves
  have fixed : T nominal = nominal := by simp [T, nomZero]
  have lip : ‖T x - T nominal‖ ≤ replay.nominalGain * ‖x - nominal‖ := by
    apply (convex_closedBall center replay.radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun y => if within : y ∈ Metric.closedBall center replay.radius then
        ContinuousLinearMap.id ℝ X - Q.comp (t0.jacobian σ y (replay.shape y within)) else 0)
    · intro y within
      have deriv := (hasFDerivAt_id y).fun_sub
        (Q.hasFDerivAt.comp y (t0.residual_hasFDerivAt σ y (replay.shape y within)))
      simpa only [T, Function.comp_def, id_eq, dif_pos within] using deriv.hasFDerivWithinAt
    · intro y within
      simpa only [dif_pos within] using (replay.nominalDerivative y within).trans replay.nominalLower
    · exact nominalIn
    · exact xIn
  have step : x - nominal = (T x - T nominal) + Q (t0.residual σ x) := by
    rw [fixed]
    dsimp only [T]
    abel
  rw [zero, zero_sub, map_neg, norm_neg] at force
  apply (le_div_iff₀ (sub_pos.mpr replay.nominalStrict)).2
  have triangle := (norm_add_le (T x - T nominal) (Q (t0.residual σ x))).trans (add_le_add lip force)
  rw [← step] at triangle
  nlinarith only [triangle]

/-- The source gain is integrated only over the perturbed root's certified
distance from the stored center. The denominator uses the nominal gain. -/
theorem source_shift_from_center (d : Z) (small : ‖input.state d‖ ≤ epsilon) {x nominal : X}
    (root : replay.Root d x) (nominalIn : nominal ∈ Metric.closedBall center replay.radius)
    (nominalSolves : ∀ j, (chart.cell s).rawRow (System.rawStages σ nominal) j = 0) :
    ‖x - nominal‖ ≤
      (replay.sourceDefect + replay.sourceGain * replay.centerError) / (1 - replay.nominalGain) := by
  have sourceGainNonnegative := (norm_nonneg _).trans
    (replay.sourceDerivative d small x root.inside)
  exact replay.source_shift d root.inside nominalIn root.solves nominalSolves
    ((replay.source_difference d small root.inside).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left root.centerError sourceGainNonnegative)))

end Replay

end
end Navier.FreeSurfaceResponseCurl.WetSourceFamily
