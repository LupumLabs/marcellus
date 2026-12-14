import Max.Fracture.CollectiveFractureDirichlet
import Mathlib.Data.Fin.VecNotation
/-! Exact forced-edge equilibrium and gauge controls. -/


namespace Max.CollectiveFracture.DirichletControls

open Instance


private def rig : Instance (Fin 4) (Fin 4) where
  source := ![0, 1, 0, 0]
  target := ![1, 2, 1, 2]
  stiffness := fun _ => 1
  cost := fun e => if e = 3 then 3 / 8 else 1 / 2
  stiffness_pos := by decide +kernel
  cost_pos := by decide +kernel
  current := Finset.univ
  anchor v := if v = 0 then some 0 else if v = 2 then some 1 else none

private def ctx : Context (Fin 4) := ⟨{3}, {0, 1}⟩
private def good : Fin 4 → ℚ := ![0, 1 / 2, 1, 7]
private def gauge : Fin 4 → ℚ := ![0, 1 / 2, 1, -9]
private def wrongForce : Fin 4 → ℚ := ![0, 1 / 4, 1, 7]
private def wrongAnchor : Fin 4 → ℚ := ![1, 1 / 2, 1, 7]

theorem independentGauge :
    rig.checkDirichlet ctx good = some (5 / 8) ∧
      rig.checkDirichlet ctx gauge = some (5 / 8) := by decide +kernel

theorem exactlyForcedIntact :
    rig.checkEquilibrium ctx.intact good = true ∧ rig.checkEquilibrium rig.current good = false := by
  decide +kernel

theorem rejectInvalidWitnesses :
    rig.checkFeasible wrongForce = true ∧
    rig.checkFeasible wrongAnchor = false ∧
    rig.checkDirichlet ctx wrongForce = none ∧
    rig.checkDirichlet ⟨{3}, {0, 1, 3}⟩ good = none := by decide +kernel

theorem leafLowerBound : rig.LowerBound ctx (((5 / 8 : ℚ)) : ℝ) :=
  rig.checkDirichlet_sound ctx good _ independentGauge.1


end Max.CollectiveFracture.DirichletControls
