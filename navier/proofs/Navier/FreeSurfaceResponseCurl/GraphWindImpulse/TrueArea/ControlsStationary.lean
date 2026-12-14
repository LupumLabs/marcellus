import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls

/-! A stationary wet-graph control with exactly balanced normal traction. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls

open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Continuation
open GraphWindImpulse.Controls (flatCell unitParameters)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def stationaryState (a : ℚ) : StageState :=
  ⟨0, fun m ph => if m = 0 ∧ ph = 0 then a else 0⟩

def stationaryTraction (a : ℚ) (m : Fin 3) : TractionQ :=
  ⟨fun ph => unitParameters.restoring (responseBand.frequency m) * (stationaryState a).height m ph, 0⟩

def stationaryCell (method : Method) (a : ℚ) : WindCell :=
  { flatCell method with startLoad := stationaryTraction a, endLoad := stationaryTraction a }

theorem stationary_load (method : Method) (a : ℚ) (m : Fin 3) (j : Fin 2) :
    (stationaryCell method a).load m j = stationaryTraction a m := by
  apply TractionQ.ext
  · funext ph
    simp only [WindCell.load, stationaryCell, TractionQ.affine]
    ring
  · funext ax ph
    simp [WindCell.load, stationaryCell, TractionQ.affine, stationaryTraction]

private theorem coordinate_zero (a : ℚ) (m : Fin 3) (r : Fin 17) (ph : Fin 2) (hr : r ≠ heightRow) :
    (stationaryState a).coordinate m r ph = 0 := by
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | eq
  · simp [stationaryState]
  · simp [stationaryState]
  · exact (hr eq).elim

private theorem stationary_rate_zero (method : Method) (dt a : ℚ) (j : Fin 2)
    (m : Fin 3) (r : Fin 17) (ph : Fin 2) :
    (stageRate method dt (stationaryState a) (fun _ => stationaryState a) j).coordinate m r ph = 0 := by
  rw [stageRate_coordinate]
  cases method with
  | BackwardEuler => simp [stageRateQ]
  | RadauIIA =>
    fin_cases j <;> norm_num [stageRateQ, div_eq_mul_inv] <;> ring_nf <;> simp

/-- Zero velocity and constant elevation satisfy every original momentum and
kinematic row of both methods with a normal traction equal to the restoring force. -/
theorem stationary_fits (method : Method) (a : ℚ) :
    (stationaryCell method a).Fits (stationaryState a) (fun _ => stationaryState a) := by
  intro m j r ph _ _
  rw [WindCell.rowResidual, stationary_load]
  dsimp only
  simp only [stationary_rate_zero, mul_zero, zero_add]
  rw [Finset.sum_eq_single heightRow]
  · change activeQ _ heightRow * (spatialQ unitParameters (responseBand.frequency m) heightRow r *
      (stationaryState a).height m ph) -
      forceQ unitParameters (responseBand.frequency m) (stationaryTraction a m) r ph = 0
    rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · simp only [activeQ, spatialQ, forceQ, rowKind_height, rowKind_poloidal, one_mul,
        stationaryTraction, poloidalForceQ, turnedLongitudinalQ, longitudinalQ, Pi.zero_apply,
        mul_zero, add_zero, neg_zero, ite_self, sub_zero]
      ring
    · simp [spatialQ, forceQ, transverseForceQ, transverseQ, stationaryTraction]
    · simp [spatialQ, forceQ]
  · intro r _ hr
    rw [coordinate_zero a m r ph hr, mul_zero, mul_zero]
  · simp

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls
