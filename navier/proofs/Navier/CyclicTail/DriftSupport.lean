import Navier.CyclicTail.Parity
import Navier.CyclicTail.CubeProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The directed stencil and its adjoint ignore the deleted cube on both axes. -/

namespace Navier.CyclicTail.Lattice

open ContinuousLinearMap

set_option autoImplicit false

theorem drift_action (x : Lattice) (k : Wave) :
    drift x k = ∑ j, ∑ s, block k j s (x (neighbor k j s)) := by
  change operator x k - x k = _
  exact sub_eq_iff_eq_add.mpr ((realization.action x k).trans (add_comm _ _))

theorem drift_exterior_two (x : Lattice) : drift (exterior 2 x) = drift x := by
  refine lp.ext (funext fun k => ?_)
  rw [drift_action, drift_action]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  rw [exterior_apply]
  split
  · rfl
  · rename_i h
    have ht : ¬tail (neighbor k j s) := h
    simp [block, ht]

theorem exterior_two_drift (x : Lattice) : exterior 2 (drift x) = drift x := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  split
  · rfl
  · rename_i h
    have ht : ¬tail k := h
    simp [drift_action, block, ht]

theorem adjoint_drift_exterior_two (x : Lattice) :
    adjoint drift (exterior 2 x) = adjoint drift x := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, exterior_inner, exterior_two_drift, adjoint_inner_left]

theorem exterior_two_adjoint_drift (x : Lattice) :
    exterior 2 (adjoint drift x) = adjoint drift x := by
  apply ext_inner_right ℝ
  intro y
  rw [exterior_inner, adjoint_inner_left, drift_exterior_two, adjoint_inner_left]

end Navier.CyclicTail.Lattice
