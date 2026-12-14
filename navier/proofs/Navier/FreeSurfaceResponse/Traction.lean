import Navier.FreeSurfaceResponse.Modal

/-! Exterior normal and Cartesian shear loads, paired with the physical traces.
Positive normal load is `p_ref - p_ext`, hence acts upward. Gravity and surface
tension remain internal restoring terms. -/

namespace Navier.FreeSurfaceResponse

open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def wave (p : Parameters) (k : Frequency) (j : Fin 2) : ℝ := p.fundamental*(k.wavevector j : ℝ)
def perpendicular (p : Parameters) (k : Frequency) : Fin 2 → ℝ := ![-wave p k 1, wave p k 0]
def longitudinalShear (p : Parameters) (k : Frequency) (shear : Fin 2 → PhaseVector) : PhaseVector :=
  ∑ j, wave p k j • shear j
def transverseShear (p : Parameters) (k : Frequency) (shear : Fin 2 → PhaseVector) : PhaseVector :=
  ∑ j, perpendicular p k j • shear j

theorem phaseTurn_skew (a b : PhaseVector) : inner ℝ a (phaseTurn b) = -inner ℝ (phaseTurn a) b := by
  have identity := phaseTurn_inner (phaseTurn a) b
  rw [phaseTurn_turn, inner_neg_left] at identity
  linarith

def poloidalForce (p : Parameters) (k : Frequency) (normal : PhaseVector)
    (shear : Fin 2 → PhaseVector) (shape : ClampedPolynomial) : PhaseVector :=
  shape.profile.top • normal -
    (shape.profile.slope 1/(p.waveSquare k*p.physical.1.depth)) •
      phaseTurn (longitudinalShear p k shear)

def transverseForce (p : Parameters) (k : Frequency)
    (shear : Fin 2 → PhaseVector) (potential : ClampedPolynomial) : PhaseVector :=
  potential.profile.slope 1 • transverseShear p k shear

theorem poloidal_force_work (p : Parameters) (k : Frequency) (normal : PhaseVector)
    (shear : Fin 2 → PhaseVector) (shape : ClampedPolynomial) (a : PhaseVector) :
    inner ℝ a (poloidalForce p k normal shear shape) =
      inner ℝ normal (shape.profile.top • a) +
        inner ℝ ((p.waveNumber k)⁻¹ • longitudinalShear p k shear)
          (phaseTurn ((shape.profile.slope 1/(p.waveNumber k*p.physical.1.depth)) • a)) := by
  simp only [poloidalForce, inner_sub_right, inner_smul_right, real_inner_smul_left,
    map_smul]
  rw [phaseTurn_skew, real_inner_comm normal a,
    real_inner_comm (phaseTurn a) (longitudinalShear p k shear), ← p.waveNumber_sq k]
  field_simp [(p.waveNumber_pos k).ne', p.physical.2.depth.ne']
  ring

theorem transverse_force_work (p : Parameters) (k : Frequency)
    (shear : Fin 2 → PhaseVector) (potential : ClampedPolynomial) (B : PhaseVector) :
    inner ℝ B (transverseForce p k shear potential) =
      inner ℝ ((p.waveNumber k)⁻¹ • transverseShear p k shear)
        ((p.waveNumber k*potential.profile.slope 1) • B) := by
  simp only [transverseForce, inner_smul_right, real_inner_smul_left]
  rw [real_inner_comm B (transverseShear p k shear)]
  field_simp [(p.waveNumber_pos k).ne']

theorem initial_forces (p : Parameters) (k : Frequency) (normal : PhaseVector)
    (shear : Fin 2 → PhaseVector) :
    poloidalForce p k normal shear beta0 = normal -
      (2/(p.waveSquare k*p.physical.1.depth)) • phaseTurn (longitudinalShear p k shear) ∧
    poloidalForce p k normal shear beta1 =
      -(1/(p.waveSquare k*p.physical.1.depth)) • phaseTurn (longitudinalShear p k shear) := by
  have traces := initial_traces
  have b0 : beta0.profile.top = 1 := by simpa using congrArg (fun x => x.1) traces
  have b1 : beta1.profile.top = 0 := by simpa using congrArg (fun x => x.2.1) traces
  have d0 : beta0.profile.slope 1 = 2 := by simpa using congrArg (fun x => x.2.2.1) traces
  have d1 : beta1.profile.slope 1 = 1 := by simpa using congrArg (fun x => x.2.2.2) traces
  simp only [poloidalForce, b0, b1, d0, d1, one_smul, zero_smul, zero_sub, neg_smul]
  constructor <;> trivial

end
end Navier.FreeSurfaceResponse
