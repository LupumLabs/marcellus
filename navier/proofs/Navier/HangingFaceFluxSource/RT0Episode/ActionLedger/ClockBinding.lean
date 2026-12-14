import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.AffinePricing
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ChordTiming
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.InteractingRoutes

/-! Exact controls for pricing one ordered route on a shared physical clock. -/

open MeasureTheory Set
open scoped Polynomial Topology
open Navier.HangingFaceFlux.FrozenTrace (Square)
open Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation (faceSmul)

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ClockBinding

open FiniteAction (actionDensity slabTime)
open InteractingRoutes (bufferArea throughFaces throughflow_quadratic throughflow_slice_lower)
open PhaseLift (cellQuadratic phaseTime)

noncomputable section

private def unitCell : Square := ⟨1, 0, 1, zero_lt_one⟩

private theorem time_measure (duration : ℝ) : phaseTime duration univ = ENNReal.ofReal duration := by
  simp [phaseTime, Real.volume_Ioo]

private theorem time_const (duration c : ℝ) (nonneg : 0 ≤ duration) :
    (∫ _ : ℝ, c ∂phaseTime duration) = duration * c := by
  simp [integral_const, measureReal_def, ENNReal.toReal_ofReal nonneg]

/-- An active leg carries one signed unit in each horizontal coordinate-normal
value of the canonical wet unit cell. -/
structure UnitThroughflow (duration : ℝ) where
  positive : 0 < duration
  rate : ℝ → ℝ
  density : ℝ → ℂ → ℝ
  velocity : ℝ → ℂ → ℂ
  forward : ∀ᵐ t ∂phaseTime duration, 0 ≤ rate t
  amount : (∫ t, rate t ∂phaseTime duration) = 1
  realizes : ∀ᵐ t ∂phaseTime duration,
    RealizesCell unitCell (throughFaces (rate t)) 1 (density t) (velocity t)
  finiteAction : Integrable (actionDensity density velocity) ((phaseTime duration).prod bufferArea)

def UnitThroughflow.action {duration : ℝ} (leg : UnitThroughflow duration) : ℝ :=
  ∫ tz, actionDensity leg.density leg.velocity tz ∂(phaseTime duration).prod bufferArea

/-- Every realized timing uses at least the constant-rate action, even when
the density varies within the cell. -/
theorem UnitThroughflow.action_lower {duration : ℝ} (leg : UnitThroughflow duration) :
    1 / duration ≤ leg.action := by
  let μ := phaseTime duration
  let energy := actionDensity leg.density leg.velocity
  have intEnergy : Integrable energy (μ.prod bufferArea) := leg.finiteAction
  letI : IsFiniteMeasure μ := ⟨by rw [time_measure]; exact ENNReal.ofReal_lt_top⟩
  have intRate : Integrable leg.rate μ := by
    by_contra bad
    have total := leg.amount
    rw [integral_undef bad] at total
    exact zero_ne_one total
  have atTime : (fun t => leg.rate t ^ 2) ≤ᵐ[μ] (fun t => ∫ z, energy (t, z) ∂bufferArea) := by
    filter_upwards [leg.realizes, intEnergy.prod_right_ae] with t witness hi
    simpa only [div_one, energy, actionDensity] using
      throughflow_slice_lower (by norm_num : (0 : ℝ) < 1) witness hi
  have intSquare : Integrable (fun t => leg.rate t ^ 2) μ := by
    apply intEnergy.integral_prod_left.mono'
      (intRate.aemeasurable.pow_const 2).aestronglyMeasurable
    filter_upwards [atTime] with t bound
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (leg.rate t))] using bound
  have physical : (∫ t, leg.rate t ^ 2 ∂μ) ≤ leg.action := by
    change (∫ t, leg.rate t ^ 2 ∂μ) ≤ ∫ tz, energy tz ∂μ.prod bufferArea
    rw [integral_prod _ intEnergy]
    exact integral_mono_ae intSquare intEnergy.integral_prod_left atTime
  let c := 1 / duration
  have linear : Integrable (fun t => (2 * c) * leg.rate t) μ := intRate.const_mul _
  have constant : Integrable (fun _ : ℝ => c ^ 2) μ := integrable_const _
  have completeSquare : (fun t => (2 * c) * leg.rate t - c ^ 2) ≤ᵐ[μ]
      (fun t => leg.rate t ^ 2) := .of_forall fun t => by
    change (2 * c) * leg.rate t - c ^ 2 ≤ leg.rate t ^ 2
    nlinarith only [sq_nonneg (leg.rate t - c)]
  have lower := integral_mono_ae (linear.sub constant) intSquare completeSquare
  simp only [Pi.sub_apply] at lower
  rw [integral_sub linear constant, integral_const_mul, leg.amount,
    time_const duration _ leg.positive.le] at lower
  have coefficient : (2 * c) * 1 - duration * c ^ 2 = 1 / duration := by
    dsimp [c]
    field_simp [leg.positive.ne']
    ring
  rw [coefficient] at lower
  exact lower.trans physical

private theorem equalAmounts (s : ℝ) : AffinePricing.affineMass 1 1 s = 1 := by
  unfold AffinePricing.affineMass
  ring

private theorem scaleThroughflow (v : ℝ) : faceSmul v (throughFaces 1) = throughFaces v := by
  simp [faceSmul, throughFaces]

private def constantLeg (duration : ℝ) (positive : 0 < duration) : UnitThroughflow duration where
  positive := positive
  rate := fun _ => 1 / duration
  density := AffinePricing.density unitCell 1 1 duration
  velocity := AffinePricing.velocity unitCell (throughFaces 1) 1 1 duration
  forward := .of_forall fun _ => one_div_nonneg.mpr positive.le
  amount := by
    rw [time_const duration _ positive.le]
    field_simp [positive.ne']
  realizes := by
    have inside : ∀ᵐ t : ℝ ∂phaseTime duration, t ∈ Ioo 0 duration := ae_restrict_mem measurableSet_Ioo
    filter_upwards [inside] with t ht
    have realized := AffinePricing.realizes_cell unitCell (throughFaces 1) one_pos one_pos positive
      (Ioo_subset_Icc_self ht)
    simpa only [scaleThroughflow, equalAmounts] using realized
  finiteAction := (AffinePricing.physical_action unitCell (throughFaces 1) one_pos one_pos positive).1

private theorem constantLeg_action (duration : ℝ) (positive : 0 < duration) :
    (constantLeg duration positive).action = 1 / duration := by
  have quadratic : cellQuadratic unitCell (throughFaces 1) = (1 : ℝ) ^ 2 := throughflow_quadratic 1
  have unitIntegral : (∫ _ : ℝ, (1 : ℝ) ∂slabTime) = 1 := by
    simpa only [one_mul] using time_const 1 1 zero_le_one
  have priced := (AffinePricing.physical_action unitCell (throughFaces 1) one_pos one_pos positive).2
  have unitArea : bufferArea = volume.restrict unitCell.cell := rfl
  simpa only [UnitThroughflow.action, constantLeg, unitArea, quadratic, equalAmounts, one_pow, div_self one_ne_zero,
    unitIntegral, mul_one] using priced

/-- Two consecutive local throughflow legs over one unit of physical time.
Each field is expressed relative to its leg start. -/
structure TwoLegClock where
  firstDuration : ℝ
  secondDuration : ℝ
  first : UnitThroughflow firstDuration
  second : UnitThroughflow secondDuration
  totalDuration : firstDuration + secondDuration = 1

def TwoLegClock.action (clock : TwoLegClock) : ℝ := clock.first.action + clock.second.action

theorem TwoLegClock.four_le_action (clock : TwoLegClock) : 4 ≤ clock.action := by
  have ha := clock.first.positive
  have hb := clock.second.positive
  have total := clock.totalDuration
  have combined : 1 / clock.firstDuration + 1 / clock.secondDuration =
      1 / (clock.firstDuration * clock.secondDuration) := by
    field_simp [ha.ne', hb.ne']
    linarith
  have multiplied : 4 * (clock.firstDuration * clock.secondDuration) ≤ 1 := by
    nlinarith only [sq_nonneg (clock.firstDuration - clock.secondDuration), congrArg (fun x : ℝ => x ^ 2) total]
  have lower := (le_div_iff₀ (mul_pos ha hb)).mpr multiplied
  rw [← combined] at lower
  exact lower.trans (add_le_add clock.first.action_lower clock.second.action_lower)

private def constantClock (split : ℝ) (positive : 0 < split) (interior : split < 1) : TwoLegClock where
  firstDuration := split
  secondDuration := 1 - split
  first := constantLeg split positive
  second := constantLeg (1 - split) (sub_pos.mpr interior)
  totalDuration := by ring

private theorem constantClock_action (split : ℝ) (positive : 0 < split) (interior : split < 1) :
    (constantClock split positive interior).action = 1 / split + 1 / (1 - split) := by
  simp only [TwoLegClock.action, constantClock, constantLeg_action]

theorem shared_clock_attains_four : ∃ clock : TwoLegClock, clock.action = 4 := by
  refine ⟨constantClock (1 / 2) (by norm_num) (by norm_num), ?_⟩
  rw [constantClock_action]
  norm_num

/-- Each quoted cell receipt comes from a legal full clock for the same two
legs. Mixing those quotes gives a number below every legal shared price. -/
theorem independent_receipts_underprice :
    ∃ (firstClock secondClock : TwoLegClock),
      firstClock.first.action + secondClock.second.action = 5 / 2 ∧
      ∀ common : TwoLegClock, 3 < common.action := by
  refine ⟨constantClock (4 / 5) (by norm_num) (by norm_num),
    constantClock (1 / 5) (by norm_num) (by norm_num), ?_, ?_⟩
  · simp only [constantClock, constantLeg_action]
    norm_num
  · exact fun common => lt_of_lt_of_le (by norm_num) common.four_le_action

/-- Unit geometry and unit speed majorant for an active leg. -/
def linearPanel : ChordTiming.Panel := ⟨Polynomial.X, 1⟩

private theorem linear_value : ChordTiming.value linearPanel.route = id := by
  ext s
  simp [linearPanel, ChordTiming.value]

private theorem linear_admitted : linearPanel.Admitted (fun _ => 1) := by
  constructor
  · intro s _
    simp [linearPanel, ChordTiming.value]
  · intro s _
    simp [ChordTiming.Panel.density, linear_value]
  · intro s _
    rw [ChordTiming.Panel.density, linear_value]
    simp [linearPanel, ChordTiming.value]

theorem linear_clock (duration normalizer previous s : ℝ) :
    linearPanel.clock duration normalizer previous s = (duration / normalizer) * (previous + s) := by
  simp [ChordTiming.Panel.clock, linearPanel, ChordTiming.value]

/-- The observable is the first cumulative transfer coordinate. At its hit
the first leg ends, and the second leg holds that coordinate fixed. -/
def firstCoordinate (duration normalizer time : ℝ) : ℝ :=
  if time ≤ duration / normalizer then linearPanel.physicalRoute duration normalizer 0 time else 1

/-- The active leg reaches its unit amount at a positive physical time. -/
structure FirstContact (observe : ℝ → ℝ) (contact : ℝ) : Prop where
  positive : 0 < contact
  before : ∀ t ∈ Ico 0 contact, observe t < 1
  hit : observe contact = 1

theorem pre_start_contact_refused : ¬ FirstContact (fun _ => 1) (-1) := by
  intro contact
  have positive := contact.positive
  norm_num at positive

theorem firstCoordinate_on_prefix {duration normalizer t : ℝ} (hd : 0 < duration) (hn : 0 < normalizer)
    (inside : t ∈ Icc 0 (duration / normalizer)) :
    firstCoordinate duration normalizer t = t / (duration / normalizer) := by
  have within : t ∈ Icc (linearPanel.clock duration normalizer 0 0) (linearPanel.clock duration normalizer 0 1) :=
    by simpa only [linear_clock, add_zero, mul_zero, zero_add, mul_one] using inside
  obtain ⟨_, clocked⟩ := ChordTiming.Panel.parameterAt_spec linear_admitted hd hn 0 within
  rw [firstCoordinate, if_pos inside.2]
  change ChordTiming.value linearPanel.route (linearPanel.parameterAt duration normalizer 0 t) = _
  rw [linear_value, id_eq, eq_div_iff (div_pos hd hn).ne']
  simpa only [linear_clock, zero_add, mul_comm] using clocked

theorem firstCoordinate_matches_uniform_rate {split t : ℝ} (positive : 0 < split) (interior : split < 1)
    (inside : t ∈ Ioo 0 split) :
    HasDerivAt (firstCoordinate split 1) ((constantClock split positive interior).first.rate t) t := by
  change HasDerivAt (firstCoordinate split 1) (1 / split) t
  have derivative : HasDerivAt (fun s : ℝ => s / split) (1 / split) t :=
    (hasDerivAt_id t).div_const split
  apply derivative.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds inside.1 inside.2] with s hs
  have onPrefix : s ∈ Icc 0 (split / 1) := by simpa only [div_one] using Ioo_subset_Icc_self hs
  simpa only [div_one] using firstCoordinate_on_prefix positive one_pos onPrefix

theorem linear_panel_contact {duration normalizer : ℝ} (hd : 0 < duration) (hn : 0 < normalizer) :
    FirstContact (firstCoordinate duration normalizer) (duration / normalizer) := by
  have contact := ChordTiming.Panel.first_contact linear_admitted hd hn 0 id 1
    (by intro s hs; simpa [linear_value] using hs.2) (by simp [linear_value])
  simp only [linear_clock, add_zero, mul_zero, zero_add, mul_one, id_eq] at contact
  exact ⟨div_pos hd hn, fun t ht => by simpa only [firstCoordinate, if_pos ht.2.le] using contact.1 t ht,
    by simpa only [firstCoordinate, if_pos le_rfl] using contact.2⟩

/-- A common length normalization moves an exact contact. Separate prefix
and suffix durations recover it at their actual action price. -/
theorem equal_length_clock_moves_contact :
    FirstContact (firstCoordinate 1 2) (1 / 2) ∧
    ¬ FirstContact (firstCoordinate 1 2) (3 / 4) ∧
    FirstContact (firstCoordinate (3 / 4) 1) (3 / 4) ∧
    (constantClock (3 / 4) (by norm_num) (by norm_num)).action = 16 / 3 := by
  have half := linear_panel_contact (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  refine ⟨half, ?_, ?_, ?_⟩
  · intro wrong
    have earlier := wrong.before (1 / 2) (by constructor <;> norm_num)
    exact earlier.ne half.hit
  · simpa only [div_one] using linear_panel_contact
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1)
  · rw [constantClock_action]
    norm_num

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ClockBinding
