import Navier.FreeSurfaceResponseCurl.Captured

/-! Modal vorticity arranged over the common horizontal denominator used by the source. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl

open Navier.FreeSurfaceResponse Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters Rows capturedRows
  originalParameters captured_depth captured_frequency)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def integerWaveNorm (n : Fin 2 → ℤ) : ℝ := (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2

/-- The source combines the signed jets over `|n|² k₀ h²` before decoding a horizontal
coefficient. The shared basis denominator is accounted for in the jet values. -/
def clearedCoefficient (h k₀ : ℝ) (n : Fin 2 → ℤ) (w wrr b br : PhaseVector) :
    Fin 3 → PhaseVector :=
  let s := integerWaveNorm n
  let longitudinal := phaseTurn (wrr - (s * k₀ ^ 2 * h ^ 2) • w)
  let transverse := (s * k₀ ^ 2 * h) • br
  let divisor := (s * k₀ * h ^ 2)⁻¹
  ![divisor • (-(n 1 : ℝ) • longitudinal - (n 0 : ℝ) • transverse),
    divisor • ((n 0 : ℝ) • longitudinal - (n 1 : ℝ) • transverse),
    (s * k₀ ^ 2) • phaseTurn b]

theorem clearedCoefficient_eq (p : Parameters) (k : Frequency) (w wrr b br : PhaseVector) :
    clearedCoefficient p.physical.1.depth p.fundamental k.wavevector w wrr b br =
      modalCoefficient p k w wrr b br := by
  have hh := p.physical.2.depth.ne'
  have hk := p.fundamental_pos.ne'
  have hs := (FreeSurfaceModeFamily.waveSquare_pos k).ne'
  funext axis
  apply PiLp.ext
  intro phase
  have rewriteNorm : integerWaveNorm k.wavevector = FreeSurfaceModeFamily.waveSquare k := rfl
  fin_cases axis <;> fin_cases phase <;>
    simp [clearedCoefficient, modalCoefficient, poloidalDifference, perpendicular,
      phaseTurn_apply, wave, rewriteNorm, Parameters.waveSquare, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> field_simp [hh, hk, hs] <;>
      first | (ring; done) | simp

def rowWave (row : NavierFreeSurfaceResponseSource.free_surface.response.words.RowWords) : Fin 2 → ℤ :=
  fun axis => (entry row.integer_wave axis).val

def rowJets (jet : DepthJet) (rows : Rows) (theta r : ℝ) (mode : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (fun phase => jet.value (rows mode phase) theta r)

def rowsCoefficient (rows : Rows) (theta r : ℝ) (mode axis : Fin 3) : PhaseVector :=
  let base := rows 0 0
  let h := wordValue (entry base.«parameters» (0 : Fin 6)).val
  let k₀ := wordValue (entry base.«parameters» (5 : Fin 6)).val
  clearedCoefficient h k₀ (rowWave (rows mode 0))
    (rowJets .poloidalValue rows theta r mode) (rowJets .poloidalCurvature rows theta r mode)
    (rowJets .transverseValue rows theta r mode) (rowJets .transverseGradient rows theta r mode) axis

theorem captured_rowsCoefficient_eq (receipt : Navier.FreeSurfaceResponseDetail.Receipt)
    (admitted : AdmittedParameters receipt) (time depth : U64) (mode axis : Fin 3) :
    rowsCoefficient (capturedRows receipt) (wordValue time.val) (wordValue depth.val) mode axis =
      receiptCoefficient receipt admitted time depth mode axis := by
  have sameWave : rowWave (capturedRows receipt mode 0) = (responseBand.frequency mode).wavevector :=
    funext (captured_frequency receipt mode 0)
  dsimp only [rowsCoefficient]
  rw [← captured_depth receipt admitted 0 0, sameWave]
  change clearedCoefficient (originalParameters receipt admitted).physical.1.depth
    (originalParameters receipt admitted).fundamental (responseBand.frequency mode).wavevector
    _ _ _ _ axis = _
  rw [clearedCoefficient_eq]
  rfl

end
end Navier.FreeSurfaceResponseCurl
