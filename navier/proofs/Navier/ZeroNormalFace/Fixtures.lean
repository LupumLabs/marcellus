import Navier.ZeroNormalFace.AffineFrontier

/-! Exact fixtures for the local zero-normal face model. -/

open Set

namespace Navier.ZeroNormalFace

open Navier.FirstGateTransferSource (AffineFlow)

namespace Fixtures

noncomputable section

def oppositeSlopes : Mode → ℝ
  | .a => 1
  | .b => -1

/-- The all-dyadic singular star in the returned report. -/
def returnedFamily : Family where
  v := 2
  w := 1
  xShift := 0
  yShift := 0
  slope := oppositeSlopes
  normalSlope := fun i => -(3 / 2) * oppositeSlopes i

def returnedProblem : Problem where
  x0 := 1 / 4
  y0 := 1 / 8
  xf := 3 / 4
  sideLo := 0
  sideHi := 1
  gateLo := 3 / 8
  gateHi := 1 / 2
  deadline := 1 / 4
  hold := 1

/-- The distinct dyadic star in the current prompt. -/
def promptFamily : Family := { returnedFamily with
  w := 1 / 2
  xShift := 1
  yShift := 1 / 4 }

def promptProblem : Problem where
  x0 := 0
  y0 := 0
  xf := 1 / 4
  sideLo := -1 / 2
  sideHi := 1 / 2
  gateLo := 1 / 16
  gateHi := 1 / 8
  deadline := 1 / 8
  hold := 1

theorem returned_rates (x y : ℝ) :
    (returnedFamily.field.axial .a).rate x = 2 + x ∧
    (returnedFamily.field.axial .b).rate x = 2 - x ∧
    (returnedFamily.field.lateral .a).rate y = 1 + y / 2 ∧
    (returnedFamily.field.lateral .b).rate y = 1 - y / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [returnedFamily, Family.field, AffineFlow.rate, oppositeSlopes] <;> ring

theorem prompt_rates (x y : ℝ) :
    (promptFamily.field.axial .a).rate x = 3 + x ∧
    (promptFamily.field.axial .b).rate x = 1 - x ∧
    (promptFamily.field.lateral .a).rate y = 5 / 8 + y / 2 ∧
    (promptFamily.field.lateral .b).rate y = 3 / 8 - y / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [promptFamily, returnedFamily, Family.field, AffineFlow.rate, oppositeSlopes] <;> ring

theorem returned_conservative (i : Mode) :
    (returnedFamily.field.axial i).slope + (returnedFamily.field.lateral i).slope +
      returnedFamily.field.normalSlope i = 0 := by
  simp only [returnedFamily, Family.field]
  ring

theorem prompt_conservative (i : Mode) :
    (promptFamily.field.axial i).slope + (promptFamily.field.lateral i).slope +
      promptFamily.field.normalSlope i = 0 := returned_conservative i

theorem prompt_start_forward (i : Mode) :
    0 < (promptFamily.field.axial i).rate promptProblem.x0 := by
  cases i <;> norm_num [promptFamily, promptProblem, returnedFamily, Family.field,
    AffineFlow.rate, oppositeSlopes]

theorem returned_start_forward (i : Mode) :
    0 < (returnedFamily.field.axial i).rate returnedProblem.x0 := by
  cases i <;> norm_num [returnedFamily, returnedProblem, Family.field,
    AffineFlow.rate, oppositeSlopes]

theorem returned_relaxed_hit :
    ∃ path : Trace returnedFamily.field, path.Hits returnedProblem ∧
      path.stop = 1 / 4 ∧ path.y path.stop = 3 / 8 := by
  have hit := returnedFamily.relaxed_hit_at_critical returnedProblem
    (by norm_num [returnedFamily]) (by norm_num [returnedFamily])
    (by norm_num [returnedProblem])
    (by norm_num [returnedFamily, returnedProblem, Family.ratio])
    (by norm_num [returnedProblem])
    (by norm_num [returnedFamily, returnedProblem, Family.criticalY, Family.ratio])
    (by norm_num [returnedFamily, returnedProblem, Family.criticalY, Family.ratio, mem_Icc])
    (by norm_num [returnedFamily, returnedProblem, Family.criticalTime])
    (by norm_num [returnedFamily, returnedProblem, Family.criticalTime]) (1 / 2)
    (by norm_num [mem_Icc]) (by norm_num [Family.mixedSlope, returnedFamily, oppositeSlopes, mix])
  obtain ⟨path, accepted, stop, lateral⟩ := hit
  refine ⟨path, accepted, ?_, ?_⟩
  · rw [stop]
    norm_num [returnedFamily, returnedProblem, Family.criticalTime]
  · rw [lateral]
    norm_num [returnedFamily, returnedProblem, Family.criticalY, Family.ratio]

theorem returned_no_named_hit {path : Trace returnedFamily.field} (named : path.Named) :
    ¬ path.Hits returnedProblem := by
  apply returnedFamily.no_named_hit_of_calibration returnedProblem _ _ _ returned_start_forward
    _ _ _ _ _ named <;>
    norm_num [returnedFamily, returnedProblem, Family.criticalTime, Family.criticalY, Family.ratio,
      oppositeSlopes]

theorem prompt_relaxed_hit :
    ∃ path : Trace promptFamily.field, path.Hits promptProblem ∧
      path.stop = 1 / 8 ∧ path.y path.stop = 1 / 16 := by
  have hit := promptFamily.relaxed_hit_at_critical promptProblem
    (by norm_num [promptFamily, returnedFamily]) (by norm_num [promptFamily])
    (by norm_num [promptProblem])
    (by norm_num [promptFamily, promptProblem, returnedFamily, Family.ratio])
    (by norm_num [promptProblem])
    (by norm_num [promptFamily, promptProblem, returnedFamily, Family.criticalY, Family.ratio])
    (by norm_num [promptFamily, promptProblem, returnedFamily, Family.criticalY, Family.ratio, mem_Icc])
    (by norm_num [promptFamily, promptProblem, returnedFamily, Family.criticalTime])
    (by norm_num [promptFamily, promptProblem, returnedFamily, Family.criticalTime]) (1 / 2)
    (by norm_num [mem_Icc])
    (by norm_num [Family.mixedSlope, promptFamily, returnedFamily, oppositeSlopes, mix])
  obtain ⟨path, accepted, stop, lateral⟩ := hit
  refine ⟨path, accepted, ?_, ?_⟩
  · rw [stop]
    norm_num [promptFamily, promptProblem, returnedFamily, Family.criticalTime]
  · rw [lateral]
    norm_num [promptFamily, promptProblem, returnedFamily, Family.criticalY, Family.ratio]

theorem prompt_no_named_hit {path : Trace promptFamily.field} (named : path.Named) :
    ¬ path.Hits promptProblem := by
  apply promptFamily.no_named_hit_of_calibration promptProblem _ _ _ prompt_start_forward
    _ _ _ _ _ named <;>
    norm_num [promptFamily, promptProblem, returnedFamily, Family.criticalTime, Family.criticalY,
      Family.ratio, oppositeSlopes]

end

end Fixtures

end Navier.ZeroNormalFace
