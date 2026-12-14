import Navier.FreeSurfaceResponseCurl.Source.Evaluation
import Navier.FreeSurfaceResponseCurl.Source.PhysicalAssembly

/-! Both emitted assembly calls use the same physical scale and wave words. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.Semantics FreeSurfaceCellCertificate
open free_surface.response.residual.arithmetic free_surface.response.vorticity
open SharedArithmetic

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def modeFromJets (h k₀ : ℝ) (wave : Fin 2 → ℤ) (cosine sine : kernel.Jets)
    (exponent : ℤ) : Fin 3 → PhaseVector :=
  let jets := ![cosine, sine]
  clearedCoefficient h k₀ wave (jetVector jets .poloidalValue exponent)
    (jetVector jets .poloidalCurvature exponent) (jetVector jets .transverseValue exponent)
    (jetVector jets .transverseGradient exponent)

structure ModeDenotation (output : VorticityMode) (scale : kernel.PhysicalScale)
    (wave : Fin 2 → ℤ) (expected : Fin 3 → PhaseVector) (norm : U64) : Prop where
  meaning : ModeMeaning output wave expected
  norm_eq : (norm.val : ℤ) = (wave 0) ^ 2 + (wave 1) ^ 2
  denominator_eq : ∀ axis phase, coefficientDenominator (coefficientAt output axis phase) =
    (if axis = 2 then 2520 else horizontalDenominatorUnit scale * norm.val)
  exponent_eq : ∀ axis phase, (coefficientAt output axis phase).binary_exponent =
    (if axis = 2 then scale.vertical_exponent else scale.horizontal_exponent)

theorem mode_denotation (rows : Array free_surface.response.words.RowWords 2#usize) (time : CellInterpolation)
    (depth : kernel.Depth) (scale : kernel.PhysicalScale) (output : VorticityMode)
    (cosine sine : kernel.Jets)
    (calls : ModeCalls rows time depth scale output cosine sine)
    (h k₀ : ℝ) (exponent eh ek base : ℤ)
    (physical : PhysicalMeaning scale exponent h k₀ eh ek base) :
    let wave := rowWave (entry rows (0 : Fin 2))
    ∃ norm, ModeDenotation output scale wave (modeFromJets h k₀ wave cosine sine exponent) norm := by
  let wave := (entry rows (0 : Fin 2)).integer_wave
  have waveValue : waveWords wave = rowWave (entry rows (0 : Fin 2)) := rfl
  obtain ⟨norm, cosineMeaning⟩ := assemble_phase_integer cosine sine 0#usize
    wave scale output.cosine calls.cosine_assembly
  obtain ⟨normSine, sineMeaning⟩ := assemble_phase_integer sine cosine 1#usize
    wave scale output.sine calls.sine_assembly
  have same : normSine = norm := UScalar.eq_imp _ _ (by exact_mod_cast sineMeaning.norm_eq.trans cosineMeaning.norm_eq.symm)
  subst normSine
  have coefficient (axis : Fin 3) :
      modeCoefficient output axis = modeFromJets h k₀ (rowWave (entry rows (0 : Fin 2)))
        cosine sine exponent axis := by
    apply PiLp.ext
    intro phase
    fin_cases phase
    · change coefficientValue (entry output.cosine axis) = _
      rw [phase_assembly_value _ _ _ _ _ _ _ _ _ _ _ _ _ physical cosineMeaning,
        phase_coefficient_cosine, waveValue]
      rfl
    · change coefficientValue (entry output.sine axis) = _
      rw [phase_assembly_value _ _ _ _ _ _ _ _ _ _ _ _ _ physical sineMeaning,
        phase_coefficient_sine, waveValue]
      rfl
  have denominator (axis : Fin 3) (phase : Fin 2) :
      coefficientDenominator (coefficientAt output axis phase) =
      (if axis = 2 then 2520 else horizontalDenominatorUnit scale * norm.val) := by
    fin_cases phase
    · exact cosineMeaning.denominator_eq axis
    · exact sineMeaning.denominator_eq axis
  have scaleExponent (axis : Fin 3) (phase : Fin 2) :
      (coefficientAt output axis phase).binary_exponent =
      (if axis = 2 then scale.vertical_exponent else scale.horizontal_exponent) := by
    fin_cases phase
    · exact cosineMeaning.exponent_eq axis
    · exact sineMeaning.exponent_eq axis
  refine ⟨norm, ⟨?_, cosineMeaning.norm_eq, denominator, scaleExponent⟩⟩
  refine ⟨fun j => ?_, coefficient, fun axis phase => ?_⟩
  · rw [calls.wave_eq]
    rfl
  · rw [denominator]
    split_ifs
    · decide
    · exact Nat.mul_pos physical.denominator_pos cosineMeaning.norm_pos

end
end Navier.FreeSurfaceResponseCurl.Source
