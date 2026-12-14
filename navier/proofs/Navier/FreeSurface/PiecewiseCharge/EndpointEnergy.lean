import Navier.FreeSurface.PiecewiseCharge.TrajectoryEndpoints
import Navier.FreeSurface.PiecewiseCharge.ModalBounds

/-! The returned endpoint energy is the decoded endpoint state's physical
energy, with its factor one half. -/

namespace Navier.FreeSurface.PiecewiseCharge.EndpointEnergy

open Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceCellCertificate
open ModalCandidate ModalBounds TrajectoryEndpoints

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem curvature_primitive (a : Primal) : K (curvature a)=denote (primalLocal a) :=
  primal_canonical a

theorem curvature_second_primitive (a : Primal) :
    K (K (curvature a))=denote (forwardPieces (primalLocal a)) := by
  rw [curvature_primitive,K_denote]

theorem snapshot_energy (c : CellData) (hc : c.Valid) (m : Fin 3) (s : StateValues) :
    ‖snapshot c hc m s‖^2/2=
      ∑ p,(PiecewiseCharge.endpointEnergy (parameterScales c.parameters m)
        (s.poloidal m p) (s.transverse m p) (s.height m p) : ℝ) := by
  rw [snapshot,snapshotForm,stateInclusion_encodeForm,encodeState_norm_sq]
  change (‖inclusion _ _ (testVelocity c hc m
    (fun p => curvature (s.poloidal m p)) (fun p => curvature (s.transverse m p)))‖^2+
      restoringWeight _ _*‖WithLp.toLp 2 (fun p => (s.height m p : ℝ))‖^2)/2=_
  rw [← real_inner_self_eq_norm_sq,test_mass_pair,restoring_parameter,
    PiLp.norm_sq_eq_of_L2,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro p _
  rw [endpointEnergy_denotes]
  simp only [real_inner_self_eq_norm_sq,curvature_primitive,K_denote,
    Real.norm_eq_abs,sq_abs,parameterScales]

theorem actual_endpoint_energy (c : CellData) (hc : c.Valid) (start : ℝ) :
    (c.endpointEnergy : ℝ)=∑ m,‖state c hc m start (start+(c.duration : ℝ))‖^2/2 := by
  simp only [CellData.endpointEnergy,Rat.cast_sum,state_at_end,snapshot_energy]

theorem endpoint_energy_nonneg (c : CellData) (hc : c.Valid) : 0≤c.endpointEnergy := by
  have h : (0 : ℝ)≤c.endpointEnergy := by
    rw [actual_endpoint_energy c hc 0]
    exact sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))
  exact_mod_cast h

end
end Navier.FreeSurface.PiecewiseCharge.EndpointEnergy
