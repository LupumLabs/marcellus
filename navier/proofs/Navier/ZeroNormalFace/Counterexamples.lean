import Navier.ZeroNormalFace.Fixtures
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual named outcomes and exact equality controls for the local model. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.ZeroNormalFace

open Navier.FirstGateTransferSource (AffineFlow)

namespace Fixtures

noncomputable section

def zeroSlopes : Mode → ℝ
  | .a => 0
  | .b => -1

/-- One actual trace realizes the reference when its coupled slope vanishes. -/
def zeroSlopeFamily : Family := { returnedFamily with
  slope := zeroSlopes
  normalSlope := fun i => -(3 / 2) * zeroSlopes i }

theorem zeroSlope_named_hit :
    ∃ path : Trace zeroSlopeFamily.field, path.Named ∧ path.Hits returnedProblem ∧
      path.stop = returnedProblem.deadline ∧ path.y path.stop = returnedProblem.gateLo := by
  have hit := zeroSlopeFamily.reference_hits_at_critical returnedProblem
    (by norm_num [zeroSlopeFamily, returnedFamily])
    (by norm_num [zeroSlopeFamily, returnedFamily]) (by norm_num [returnedProblem])
    (by norm_num [zeroSlopeFamily, returnedFamily, returnedProblem, Family.ratio])
    (by norm_num [returnedProblem])
    (by norm_num [zeroSlopeFamily, returnedFamily, returnedProblem, Family.criticalY, Family.ratio])
    (by norm_num [zeroSlopeFamily, returnedFamily, returnedProblem, Family.criticalY, Family.ratio,
      mem_Icc])
    (by norm_num [zeroSlopeFamily, returnedFamily, returnedProblem, Family.criticalTime])
    (by norm_num [zeroSlopeFamily, returnedFamily, returnedProblem, Family.criticalTime]) 1
    (by norm_num [mem_Icc]) (by simp [Family.mixedSlope, zeroSlopeFamily, zeroSlopes])
  refine ⟨_, Family.referenceTrace_named (.inl rfl), hit.1, ?_, ?_⟩
  · rw [hit.2.1]
    norm_num [zeroSlopeFamily, returnedFamily, returnedProblem, Family.criticalTime]
  · rw [hit.2.2]
    norm_num [zeroSlopeFamily, returnedFamily, returnedProblem, Family.criticalY, Family.ratio]

/-- Constant A reaches the finish before the binding clock, strictly below the gate. -/
theorem prompt_named_finish_low :
    ∃ path : Trace promptFamily.field, path.Named ∧ path.FirstFinish promptProblem ∧
      path.stop < promptProblem.deadline ∧ path.y path.stop < promptProblem.gateLo := by
  let stop := Real.log (13 / 12)
  have nonneg : 0 ≤ stop := (Real.log_pos (by norm_num)).le
  let path := Trace.constantMode promptFamily.field .a 0 0 0 stop nonneg
  have x_at (t : ℝ) : path.x t = 3 * (Real.exp t - 1) := by
    norm_num [path, Trace.constantMode, promptFamily, returnedFamily, Family.field,
      AffineFlow.evolve, AffineFlow.rate, oppositeSlopes]
  have y_at (t : ℝ) : path.y t = (5 / 4) * (Real.exp (t / 2) - 1) := by
    norm_num [path, Trace.constantMode, promptFamily, returnedFamily, Family.field,
      AffineFlow.evolve, AffineFlow.rate, oppositeSlopes]
    ring_nf
  have stop_lt : path.stop < promptProblem.deadline := by
    change Real.log (13 / 12) < 1 / 8
    have bound := Real.log_lt_sub_one_of_pos (x := 13 / 12) (by norm_num) (by norm_num)
    linarith
  have stop_exp : Real.exp stop = 13 / 12 := Real.exp_log (by norm_num)
  have finish : path.FirstFinish promptProblem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [x_at, promptProblem]
    · simp [y_at, promptProblem]
    · simp [path, Trace.constantMode]
    · change path.x stop = 1 / 4
      rw [x_at stop, stop_exp]
      norm_num
    · intro t ht
      have early : Real.exp t < Real.exp stop := Real.exp_lt_exp.mpr ht.2
      rw [stop_exp] at early
      rw [x_at]
      norm_num [promptProblem]
      linarith
    · intro t ht
      have lower : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith [ht.1])
      have endTime : t ≤ stop := ht.2
      have upper : Real.exp (t / 2) ≤ Real.exp stop :=
        Real.exp_le_exp.mpr (by linarith [ht.1, endTime])
      rw [stop_exp] at upper
      rw [mem_Ioo, y_at]
      norm_num [promptProblem]
      constructor <;> linarith
    · exact stop_lt.le.trans (by norm_num [promptProblem])
  refine ⟨path, Trace.constantMode_named _ _ _ _ _ _ _, finish, stop_lt, ?_⟩
  by_contra! in_or_above
  have criticalY : promptFamily.criticalY promptProblem = promptProblem.gateLo := by
    norm_num [promptFamily, returnedFamily, promptProblem, Family.criticalY, Family.ratio]
  have bound := promptFamily.calibrated_bound promptProblem
    (by norm_num [promptFamily, returnedFamily]) (by norm_num [promptFamily])
    (by norm_num [promptProblem]) prompt_start_forward
    (by norm_num [promptFamily, promptProblem])
    (by norm_num [promptFamily, returnedFamily, promptProblem, Family.ratio]) finish
    (by rw [criticalY]; exact in_or_above)
  have critical : promptFamily.criticalTime promptProblem = promptProblem.deadline := by
    norm_num [promptFamily, returnedFamily, promptProblem, Family.criticalTime]
  exact stop_lt.not_ge (critical ▸ bound.1)

/-- In that same field, constant B remains strictly before finish and clear at the deadline. -/
theorem prompt_named_reaches_deadline :
    ∃ path : Trace promptFamily.field, path.Named ∧
      path.x 0 = promptProblem.x0 ∧ path.y 0 = promptProblem.y0 ∧ path.z 0 = 0 ∧
      path.stop = promptProblem.deadline ∧ path.stop ≤ promptProblem.hold ∧
      ∀ t ∈ Icc 0 path.stop, path.x t ∈ Ico promptProblem.x0 promptProblem.xf ∧
        path.y t ∈ Ioo promptProblem.sideLo promptProblem.sideHi ∧ path.z t = 0 := by
  let path := Trace.constantMode promptFamily.field .b 0 0 0 promptProblem.deadline
    (by norm_num [promptProblem])
  have x_at (t : ℝ) : path.x t = 1 - Real.exp (-t) := by
    norm_num [path, Trace.constantMode, promptFamily, returnedFamily, Family.field,
      AffineFlow.evolve, AffineFlow.rate, oppositeSlopes]
    ring
  have y_at (t : ℝ) : path.y t = (3 / 4) * (1 - Real.exp (-t / 2)) := by
    norm_num [path, Trace.constantMode, promptFamily, returnedFamily, Family.field,
      AffineFlow.evolve, AffineFlow.rate, oppositeSlopes]
    ring_nf
  have launchZ : path.z 0 = 0 := by simp [path, Trace.constantMode]
  refine ⟨path, Trace.constantMode_named _ _ _ _ _ _ _, ?_, ?_, launchZ, rfl, ?_, ?_⟩
  · simp [x_at, promptProblem]
  · simp [y_at, promptProblem]
  · norm_num [path, Trace.constantMode, promptProblem]
  · intro t ht
    have before : t ≤ 1 / 8 := ht.2
    have x_lower : Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr ht.1)
    have y_lower : Real.exp (-t / 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [ht.1])
    have x_upper := Real.add_one_le_exp (-t)
    have y_upper := Real.add_one_le_exp (-t / 2)
    refine ⟨?_, ?_, path.on_face launchZ t ht⟩
    · rw [mem_Ico, x_at]
      norm_num [promptProblem]
      constructor <;> linarith
    · rw [mem_Ioo, y_at]
      norm_num [promptProblem]
      constructor <;> linarith

/-- The returned guard control has the same axial clock in both modes. -/
def sideGuardField : Field where
  axial _ := ⟨1, 0⟩
  lateral
    | .a => ⟨0, 0⟩
    | .b => ⟨1, 0⟩
  normalSlope _ := 0

def sideGuardProblem : Problem where
  x0 := 1 / 4
  y0 := 1 / 4
  xf := 3 / 4
  sideLo := -1 / 2
  sideHi := 1 / 2
  gateLo := 1 / 2
  gateHi := 1 / 2
  deadline := 1 / 2
  hold := 1

private theorem waiting_y_ac (switch : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => 1 / 4 + max 0 (t - switch)) 0 (1 / 2) := by
  have wait : LipschitzWith 1 (fun t : ℝ => t - switch) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp [Real.dist_eq]
  have rise := wait.const_max 0
  have translate : LipschitzWith 1 (fun q : ℝ => 1 / 4 + q) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp [Real.dist_eq]
  have path := translate.comp rise
  simpa only [one_mul, Function.comp_def] using path.lipschitzOnWith.absolutelyContinuousOnInterval
    (a := 0) (b := 1 / 2)

private def waitingTrace (switch : ℝ) : Trace sideGuardField where
  stop := 1 / 2
  x := fun t => 1 / 4 + t
  y := fun t => 1 / 4 + max 0 (t - switch)
  z := fun _ => 0
  weight := fun t => if t < switch then 1 else 0
  stop_nonneg := by norm_num
  acX := by
    have smooth : ContDiff ℝ 1 (fun t : ℝ => 1 / 4 + t) := by fun_prop
    exact smooth.contDiffOn.absolutelyContinuousOnInterval
  acY := waiting_y_ac switch
  acZ := contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  measurableWeight := Measurable.ite measurableSet_Iio measurable_const measurable_const
  dynamics := by
    filter_upwards [(volume.restrict (Ioo 0 (1 / 2 : ℝ))).ae_ne switch] with t away
    have xDeriv := (hasDerivAt_id t).const_add (1 / 4 : ℝ)
    have zDeriv := hasDerivAt_const t (0 : ℝ)
    rcases lt_or_gt_of_ne away with before | after
    · have yDeriv : HasDerivAt (fun u : ℝ => 1 / 4 + max 0 (u - switch)) 0 t := by
        refine (hasDerivAt_const t (1 / 4 : ℝ)).congr_of_eventuallyEq ?_
        exact (eventually_lt_nhds before).mono fun u hu => by
          simp [max_eq_left (sub_nonpos.mpr hu.le)]
      simpa [sideGuardField, AffineFlow.rate, before] using
        And.intro (show (1 : ℝ) ∈ Icc 0 1 from by simp) (And.intro xDeriv (And.intro yDeriv zDeriv))
    · have yDeriv : HasDerivAt (fun u : ℝ => 1 / 4 + max 0 (u - switch)) 1 t := by
        refine ((hasDerivAt_id t).sub_const switch).const_add (1 / 4 : ℝ) |>.congr_of_eventuallyEq ?_
        exact (eventually_gt_nhds after).mono fun u hu => by
          simp [max_eq_right (sub_nonneg.mpr hu.le)]
      simpa [sideGuardField, AffineFlow.rate, after.not_gt] using
        And.intro (show (0 : ℝ) ∈ Icc 0 1 from by simp) (And.intro xDeriv (And.intro yDeriv zDeriv))

private theorem waiting_named (switch : ℝ) : (waitingTrace switch).Named :=
  Filter.Eventually.of_forall fun t => by by_cases h : t < switch <;> simp [waitingTrace, h]

theorem side_guard_rejects_tie {path : Trace sideGuardField} : ¬ path.Hits sideGuardProblem := by
  intro hit
  exact (hit.first.clearance _ ⟨path.stop_nonneg, le_rfl⟩).2.not_ge hit.inGate.1

theorem side_guard_exact_tie :
    ∃ path : Trace sideGuardField, path.Named ∧
      path.x 0 = sideGuardProblem.x0 ∧ path.y 0 = sideGuardProblem.y0 ∧ path.z 0 = 0 ∧
      path.stop = sideGuardProblem.deadline ∧ path.stop ≤ sideGuardProblem.hold ∧
      path.x path.stop = sideGuardProblem.xf ∧ path.y path.stop = sideGuardProblem.sideHi ∧
      (∀ t ∈ Ico 0 path.stop, path.x t < sideGuardProblem.xf ∧
        path.y t ∈ Ioo sideGuardProblem.sideLo sideGuardProblem.sideHi) ∧
      ¬ path.FirstFinish sideGuardProblem := by
  let path := waitingTrace (1 / 4)
  have terminalY : path.y path.stop = sideGuardProblem.sideHi := by
    norm_num [path, waitingTrace, sideGuardProblem, max_def]
  refine ⟨path, waiting_named _, by norm_num [path, waitingTrace, sideGuardProblem],
    by norm_num [path, waitingTrace, sideGuardProblem, max_def], rfl, rfl,
    by norm_num [path, waitingTrace, sideGuardProblem],
    by norm_num [path, waitingTrace, sideGuardProblem], terminalY, ?_, ?_⟩
  · intro t ht
    have before : t < 1 / 2 := ht.2
    have high : max 0 (t - 1 / 4) < 1 / 4 := max_lt (by norm_num) (by linarith)
    have low : 0 ≤ max 0 (t - 1 / 4) := le_max_left _ _
    norm_num [path, waitingTrace, sideGuardProblem, mem_Ioo]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro finish
    exact (finish.clearance _ ⟨path.stop_nonneg, le_rfl⟩).2.ne terminalY

/-- Clear named finishes at the exact deadline approach the rejected contact endpoint. -/
theorem side_guard_endpoint_limit (ε : ℝ) (εpos : 0 < ε) :
    ∃ path : Trace sideGuardField, path.Named ∧ path.FirstFinish sideGuardProblem ∧
      path.stop = sideGuardProblem.deadline ∧
      0 < sideGuardProblem.sideHi - path.y path.stop ∧
      sideGuardProblem.sideHi - path.y path.stop < ε := by
  let gap := min (ε / 2) (1 / 8)
  have gapPos : 0 < gap := lt_min (by linarith) (by norm_num)
  have gapSmall : gap ≤ 1 / 8 := min_le_right _ _
  have gapLt : gap < ε := (min_le_left (ε / 2) (1 / 8)).trans_lt (by linarith)
  let switch := 1 / 4 + gap
  let path := waitingTrace switch
  have finish : path.FirstFinish sideGuardProblem := by
    refine ⟨by norm_num [path, waitingTrace, sideGuardProblem], ?_, rfl,
      by norm_num [path, waitingTrace, sideGuardProblem], ?_, ?_,
      by norm_num [path, waitingTrace, sideGuardProblem]⟩
    · have positive : 0 ≤ switch := by dsimp [switch]; linarith
      norm_num [path, waitingTrace, sideGuardProblem, max_eq_left (neg_nonpos.mpr positive)]
    · intro t ht
      have bound : t < 1 / 2 := ht.2
      norm_num [path, waitingTrace, sideGuardProblem]
      linarith
    · intro t ht
      have bound : t ≤ 1 / 2 := ht.2
      have margin : t - switch < 1 / 4 := by dsimp [switch]; linarith
      have high : max 0 (t - switch) < 1 / 4 := max_lt (by norm_num) margin
      have low : 0 ≤ max 0 (t - switch) := le_max_left _ _
      norm_num [path, waitingTrace, sideGuardProblem, mem_Ioo]
      exact ⟨by linarith, by linarith⟩
  have bound : 0 ≤ 1 / 2 - switch := by dsimp [switch]; linarith
  have terminalGap : sideGuardProblem.sideHi - path.y path.stop = gap := by
    simp only [sideGuardProblem, path, waitingTrace, max_eq_right bound, switch]
    ring
  exact ⟨path, waiting_named _, finish, rfl, terminalGap ▸ gapPos, terminalGap ▸ gapLt⟩

end

end Fixtures

end Navier.ZeroNormalFace
