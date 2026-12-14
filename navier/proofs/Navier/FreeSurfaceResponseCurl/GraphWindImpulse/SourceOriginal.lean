import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Trajectory
import Navier.FreeSurfaceResponseSource.Meaning

/-! Original word and order contact for the whole-cell reconstruction. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open Navier.FreeSurfaceResponseSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem depthDegree_le_nine (c : Trajectory) (admitted : Meaning.Domain c.receipt) : c.depthDegree ≤ 9 := by
  unfold Trajectory.depthDegree Trajectory.order Continuation.receiptOrder
  exact max_le (Nat.add_le_add_right (Meaning.Domain.poloidal_upper (self := c.receipt) admitted) 1)
    ((Meaning.Domain.transverse_upper (self := c.receipt) admitted).trans (by decide))

theorem applied_original (c : Trajectory) (θ : ℝ) (x : Horizontal) (a : Fin 3) :
    c.applied θ x a = physicalHeight c.parameters (fun m =>
      let τ := OriginalLoad.affine (Data.originalLoad (entry c.receipt.start_load m))
        (Data.originalLoad (entry c.receipt.end_load m)) θ
      Fin.lastCases τ.normal τ.shear a) x := by
  unfold Trajectory.applied
  congr 2
  funext m
  apply PiLp.ext
  intro ph
  change Trajectory.powerValue θ (c.loadCoefficient m a ph) = (Fin.lastCases _ _ a : PhaseVector) ph
  rw [← Continuation.sourceTraction_denotes, ← Continuation.sourceTraction_denotes]
  refine Fin.lastCases ?_ (fun i => ?_) a
  all_goals
    simp only [Trajectory.powerValue, Trajectory.loadCoefficient, Trajectory.cartesianPhase,
      Trajectory.startLoad, Trajectory.endLoad, Continuation.TractionQ.realLoad,
      Continuation.realPhase, OriginalLoad.affine, Fin.lastCases_last, Fin.lastCases_castSucc]
    simp [Fin.sum_univ_two]
    ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
