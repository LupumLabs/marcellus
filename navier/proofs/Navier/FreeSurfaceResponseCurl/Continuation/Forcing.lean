import Navier.FreeSurfaceResponseCurl.Continuation.StageState
import Navier.FreeSurfaceResponse.ResidualPolynomial

/-! The original affine load evaluated at the method's exact nodes. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseSource
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction
open FreeSurfaceModeStateSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

@[ext] structure TractionQ where
  normal : Fin 2 → ℚ
  shear : Fin 2 → Fin 2 → ℚ

def TractionQ.zero : TractionQ := ⟨0, 0⟩

def TractionQ.affine (left right : TractionQ) (θ : ℚ) : TractionQ where
  normal := fun ph => (1 - θ) * left.normal ph + θ * right.normal ph
  shear := fun ax ph => (1 - θ) * left.shear ax ph + θ * right.shear ax ph

noncomputable section

def realPhase (a : Fin 2 → ℚ) : PhaseVector := WithLp.toLp 2 (fun ph => (a ph : ℝ))

def TractionQ.realLoad (a : TractionQ) : OriginalLoad.Load where
  normal := realPhase a.normal
  shear := fun ax => realPhase (a.shear ax)

theorem TractionQ.realLoad_affine (left right : TractionQ) (θ : ℚ) :
    (left.affine right θ).realLoad = OriginalLoad.affine left.realLoad right.realLoad (θ : ℝ) := by
  unfold TractionQ.realLoad OriginalLoad.affine
  congr 1
  · apply PiLp.ext
    intro ph
    simp [TractionQ.affine, realPhase]
  · funext ax
    apply PiLp.ext
    intro ph
    simp [TractionQ.affine, realPhase]

def stageNode (method : Method) (stage : Fin 2) : ℚ :=
  match method with
  | .BackwardEuler => 1
  | .RadauIIA => if stage = 0 then 1/3 else 1

theorem stageNode_cast (method : Method) (stage : Fin 2) :
    (stageNode method stage : ℝ) = Temporal.node method stage := by
  cases method <;> fin_cases stage <;> norm_num [stageNode, Temporal.node,
    OriginalLoad.eulerNode, OriginalLoad.radauNode]

def waveQ (p : RationalParameters) (k : Frequency) (ax : Fin 2) : ℚ :=
  p.fundamental * (k.wavevector ax : ℚ)

theorem waveQ_cast (p : RationalParameters) (k : Frequency) (ax : Fin 2) :
    (waveQ p k ax : ℝ) = wave p.parameters k ax := by
  simp [waveQ, wave, RationalParameters.parameters]

def poloidalTop (i : Fin 8) : ℚ := if i = 0 then 1 else 0
def poloidalSlope (i : Fin 8) : ℚ := if i = 0 then 2 else if i = 1 then 1 else 0
def transverseTop (i : Fin 8) : ℚ := if i = 0 then 1 else 0

theorem poloidalTop_cast (i : Fin 8) :
    (poloidalTop i : ℝ) = (poloidal i).profile.top := by
  rw [(poloidal_traces i).1]
  by_cases h : i = 0 <;> simp [poloidalTop, h]

theorem poloidalSlope_cast (i : Fin 8) :
    (poloidalSlope i : ℝ) = (poloidal i).profile.slope 1 := by
  rw [(poloidal_traces i).2]
  by_cases h : i = 0 <;> by_cases h' : i = 1 <;> simp [poloidalSlope, h, h']

theorem transverseTop_cast (i : Fin 8) :
    (transverseTop i : ℝ) = (transversePotential i).profile.slope 1 := by
  rw [transverse_traces]
  by_cases h : i = 0 <;> simp [transverseTop, h]

def longitudinalQ (p : RationalParameters) (k : Frequency) (a : TractionQ) (ph : Fin 2) : ℚ :=
  waveQ p k 0 * a.shear 0 ph + waveQ p k 1 * a.shear 1 ph

def turnedLongitudinalQ (p : RationalParameters) (k : Frequency) (a : TractionQ) (ph : Fin 2) : ℚ :=
  if ph = 0 then longitudinalQ p k a 1 else -longitudinalQ p k a 0

def transverseQ (p : RationalParameters) (k : Frequency) (a : TractionQ) (ph : Fin 2) : ℚ :=
  -waveQ p k 1 * a.shear 0 ph + waveQ p k 0 * a.shear 1 ph

def poloidalForceQ (p : RationalParameters) (k : Frequency) (a : TractionQ)
    (i : Fin 8) (ph : Fin 2) : ℚ :=
  poloidalTop i * a.normal ph - poloidalSlope i / (p.lambda k * p.depth) *
    turnedLongitudinalQ p k a ph

def transverseForceQ (p : RationalParameters) (k : Frequency) (a : TractionQ)
    (i : Fin 8) (ph : Fin 2) : ℚ :=
  transverseTop i * transverseQ p k a ph

theorem poloidalForceQ_cast (p : RationalParameters) (k : Frequency) (a : TractionQ)
    (i : Fin 8) (ph : Fin 2) :
    (poloidalForceQ p k a i ph : ℝ) =
      poloidalForce p.parameters k a.realLoad.normal a.realLoad.shear (poloidal i) ph := by
  simp only [poloidalForceQ, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, poloidalTop_cast,
    poloidalSlope_cast, p.lambda_cast, poloidalForce, phaseTurn_apply]
  fin_cases ph <;>
    simp [turnedLongitudinalQ, longitudinalQ, longitudinalShear, Fin.sum_univ_two, waveQ_cast,
      TractionQ.realLoad, realPhase, RationalParameters.parameters]

theorem transverseForceQ_cast (p : RationalParameters) (k : Frequency) (a : TractionQ)
    (i : Fin 8) (ph : Fin 2) :
    (transverseForceQ p k a i ph : ℝ) =
      transverseForce p.parameters k a.realLoad.shear (transversePotential i) ph := by
  simp [transverseForceQ, transverseQ, waveQ_cast, transverseTop_cast, transverseForce,
    transverseShear, perpendicular, Fin.sum_univ_two, TractionQ.realLoad, realPhase]
  ring

theorem physical_zero_load (p : Parameters) (k : Frequency) :
    OriginalLoad.physical p k TractionQ.zero.realLoad = 0 := by
  ext v
  rw [OriginalLoad.physical_apply]
  have phase : realPhase (0 : Fin 2 → ℚ) = 0 := by
    apply PiLp.ext
    intro ph
    simp [realPhase]
  simp [TractionQ.zero, TractionQ.realLoad, phase, longitudinalShear, transverseShear]

end
end Navier.FreeSurfaceResponseCurl.Continuation
