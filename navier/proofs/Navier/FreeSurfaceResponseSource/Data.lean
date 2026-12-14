import Navier.FreeSurfaceResponseSource.Admission
import Navier.FreeSurfaceResponse.PhaseLocality
import Navier.FreeSurfaceResponse.OriginalLoad
import Navier.FreeSurfaceResponse.Readout

/-! Exact interpretation of the actual owner words. Captured velocity data is
phase-local, whereas both phases of both Cartesian shear loads are retained.
No rounded proposal coefficient or diagnostic is used in this interpretation. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceResponseSource.Data

open NavierFreeSurfaceResponseSource
open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponse.Reconstruction
open Capture

noncomputable section

def originalCoefficients (values : free_surface.response.ModeCoefficients) : Coefficients :=
  fun row phase =>
    if hp : row.val < 8 then wordValue (arrayAt (arrayAt values.poloidal ⟨row.val, hp⟩) phase).bits.val
    else if ht : row.val < 16 then
      wordValue (arrayAt (arrayAt values.transverse ⟨row.val-8, by change row.val-8 < 8; omega⟩) phase).bits.val
    else wordValue (arrayAt values.height phase).bits.val

def capturedCoefficients (poloidal transverse : Array U64 8#usize) (height : U64)
    (phase : Fin 2) : Coefficients := fun row other =>
  if other = phase then
    if hp : row.val < 8 then wordValue (arrayAt poloidal ⟨row.val, hp⟩).val
    else if ht : row.val < 16 then wordValue (arrayAt transverse ⟨row.val-8, by change row.val-8 < 8; omega⟩).val
    else wordValue height.val
  else 0

def old (words : free_surface.response.words.RowWords) (phase : Fin 2) : Coefficients :=
  capturedCoefficients words.source_poloidal words.source_transverse words.source_height phase

def stage (words : free_surface.response.words.RowWords) (phase index : Fin 2) : Coefficients :=
  capturedCoefficients (arrayAt words.stage_poloidal index) (arrayAt words.stage_transverse index)
    (arrayAt words.stage_height index) phase

theorem phaseBits_at (values : Array (Array F64 2#usize) 8#usize) (phase : Fin 2) (i : Fin 8) :
    arrayAt (phaseBits values phase) i = (arrayAt (arrayAt values i) phase).bits := by
  fin_cases i <;> rfl

theorem selected_coefficients (values : free_surface.response.ModeCoefficients) (phase : Fin 2) :
    capturedCoefficients (phaseBits values.poloidal phase) (phaseBits values.transverse phase)
        (arrayAt values.height phase).bits phase =
      phaseCoefficients (originalCoefficients values) phase := by
  funext row other
  by_cases selected : other = phase
  · subst other
    by_cases hp : row.val < 8
    · simp [capturedCoefficients, phaseCoefficients, originalCoefficients, hp, phaseBits_at]
    · by_cases ht : row.val < 16
      · simp [capturedCoefficients, phaseCoefficients, originalCoefficients, hp, ht, phaseBits_at]
      · simp [capturedCoefficients, phaseCoefficients, originalCoefficients, hp, ht]
  · simp [capturedCoefficients, phaseCoefficients, selected]

theorem old_captured (self : free_surface.response.Receipt) (mode : Fin 3) (phase : Fin 2)
    (index : Usize) (equation : free_surface.response.words.Equation) :
    old (captured self mode phase index equation) phase =
      phaseCoefficients (originalCoefficients (arrayAt self.source mode)) phase := by
  exact selected_coefficients (arrayAt self.source mode) phase

theorem stage_captured (self : free_surface.response.Receipt) (mode : Fin 3) (phase : Fin 2)
    (index : Usize) (equation : free_surface.response.words.Equation) (j : Fin 2)
    (active : j.val < stageCount self.method) :
    stage (captured self mode phase index equation) phase j =
      phaseCoefficients (originalCoefficients (arrayAt (arrayAt self.stages j) mode)) phase := by
  cases methodEq : self.method with
  | BackwardEuler =>
    have zero : j = 0 := by
      apply Fin.ext
      simp only [stageCount, methodEq] at active
      omega
    subst j
    simpa [stage, captured, methodEq, arrayAt, Array.make] using
      selected_coefficients (arrayAt (arrayAt self.stages ⟨0, by decide⟩) mode) phase
  | RadauIIA =>
    fin_cases j
    · simpa [stage, captured, methodEq, arrayAt, Array.make] using
        selected_coefficients (arrayAt (arrayAt self.stages ⟨0, by decide⟩) mode) phase
    · simpa [stage, captured, methodEq, arrayAt, Array.make] using
        selected_coefficients (arrayAt (arrayAt self.stages ⟨1, by decide⟩) mode) phase

def originalLoad (value : free_surface.response.Traction) : Navier.FreeSurfaceResponse.OriginalLoad.Load where
  normal := WithLp.toLp 2 (fun phase => wordValue (arrayAt value.normal phase).bits.val)
  shear := fun j => WithLp.toLp 2 (fun phase => wordValue (arrayAt (arrayAt value.shear j) phase).bits.val)

def capturedLoad (words : free_surface.response.words.RowWords) (endpoint : Fin 2) :
    Navier.FreeSurfaceResponse.OriginalLoad.Load where
  normal := WithLp.toLp 2 (fun phase =>
    wordValue (arrayAt (arrayAt (arrayAt words.original_load endpoint) ⟨0, by decide⟩) phase).val)
  shear := fun j => WithLp.toLp 2 (fun phase =>
    wordValue (arrayAt (arrayAt (arrayAt words.original_load endpoint) ⟨j.val+1, by change j.val+1 < 3; omega⟩) phase).val)

theorem load_captured (self : free_surface.response.Receipt) (mode : Fin 3) (phase : Fin 2)
    (index : Usize) (equation : free_surface.response.words.Equation) (endpoint : Fin 2) :
    capturedLoad (captured self mode phase index equation) endpoint =
      if endpoint = 0 then originalLoad (arrayAt self.start_load mode)
      else originalLoad (arrayAt self.end_load mode) := by
  fin_cases endpoint
  all_goals apply congrArg₂ Navier.FreeSurfaceResponse.OriginalLoad.Load.mk
  all_goals first
  | (apply PiLp.ext; intro ph; fin_cases ph <;> rfl)
  | (funext j; apply PiLp.ext; intro ph; fin_cases j <;> fin_cases ph <;> rfl)

theorem captured_wave (self : free_surface.response.Receipt) (mode : Fin 3) (phase : Fin 2)
    (index : Usize) (equation : free_surface.response.words.Equation) (j : Fin 2) :
    (arrayAt (captured self mode phase index equation).integer_wave j).val =
      (Navier.FreeSurfaceResponse.responseBand.frequency mode).wavevector j := by
  rw [Navier.FreeSurfaceResponse.catalogue_words]
  fin_cases mode <;> fin_cases j
  all_goals norm_num [captured, free_surface.response.WAVES, arrayAt, Array.make]

end
end Navier.FreeSurfaceResponseSource.Data
