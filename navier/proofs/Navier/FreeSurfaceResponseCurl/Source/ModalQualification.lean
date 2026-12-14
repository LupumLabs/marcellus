import Navier.FreeSurfaceResponseCurl.Source.ModalDenotation

/-! Receipt-level interpretation of the exact signed assembly. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponse (wordValue responseBand)
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy
  (AdmittedParameters capturedRows captured_frequency)
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open Navier.Semantics FreeSurfaceCellCertificate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem qualify_evaluation (receipt : Receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (parameters : AdmittedParameters receipt)
    (output : Array VorticityMode 3#usize)
    (actual : kernel.evaluate (packet receipt depth time) = ok (.Ok output))
    (depthBound : ∀ chart, kernel.depth_parts depth = ok (.Ok chart) → chart.fraction.val ≤ 1074)
    (jetLaw : ∀ (mode : Fin 3) (phase : Fin 2) (weights : CellInterpolation)
      (chart : kernel.Depth) (returned : kernel.Jets),
      free_surface.response.vertical_enstrophy.kernel.CellInterpolation.new
        time (capturedRows receipt 0 0).temporal.stages = ok (.Ok weights) →
      kernel.depth_parts depth = ok (.Ok chart) →
      kernel.phase_jets (capturedRows receipt mode phase) weights chart = ok (.Ok returned) →
      ∀ jet : DepthJet, jetValue returned jet (fieldExponent weights chart) =
        jet.value (capturedRows receipt mode phase) (wordValue time.bits.val) (wordValue depth.bits.val)) :
    ModalChart output ∧ ∀ mode : Fin 3, ModeMeaning (entry output mode)
      (responseBand.frequency mode).wavevector (receiptCoefficient receipt parameters time.bits depth.bits mode) := by
  let input := packet receipt depth time
  let history := capturedRows receipt
  have rowsEq : rows input = history := packet_rows receipt depth time
  let baseRow := history 0 0
  let h := wordValue (entry baseRow.«parameters» (0 : Fin 6)).val
  let k₀ := wordValue (entry baseRow.«parameters» (5 : Fin 6)).val
  let theta := wordValue time.bits.val
  let r := wordValue depth.bits.val
  obtain ⟨weights, chart, exponent, scale, calls⟩ := evaluation_calls input output actual
  have depthCall : kernel.depth_parts depth = ok (.Ok chart) := calls.depth_call
  have timeCall : free_surface.response.vertical_enstrophy.kernel.CellInterpolation.new time
      baseRow.temporal.stages = ok (.Ok weights) := by
    have timed := calls.time_call
    rw [rowsEq] at timed
    exact timed
  have scaleCall : kernel.physical_scale baseRow.«parameters» exponent = ok (.Ok scale) := by
    have scaled := calls.scale_call
    rw [rowsEq] at scaled
    exact scaled
  obtain ⟨eh, ek, base, physical⟩ := physical_scale_successful _ _ _ scaleCall
  rw [calls.exponent_eq (depthBound chart depthCall)] at physical
  have modes (mode : Fin 3) : ∃ norm, norm.val = catalogueNorm mode ∧
      ModeDenotation (entry output mode) scale (responseBand.frequency mode).wavevector
        (receiptCoefficient receipt parameters time.bits depth.bits mode) norm := by
    let modeRows := entry input.rows mode
    let value := entry output mode
    obtain ⟨cosine, sine, modal⟩ := mode_calls modeRows weights chart scale value (calls.mode_calls mode)
    have cosineCall : kernel.phase_jets (history mode 0) weights chart = ok (.Ok cosine) := by
      have sampled := modal.cosine_jets
      change kernel.phase_jets (rows input mode 0) weights chart = _ at sampled
      rw [rowsEq] at sampled
      exact sampled
    have sineCall : kernel.phase_jets (history mode 1) weights chart = ok (.Ok sine) := by
      have sampled := modal.sine_jets
      change kernel.phase_jets (rows input mode 1) weights chart = _ at sampled
      rw [rowsEq] at sampled
      exact sampled
    have jets (jet : DepthJet) :
        jetVector ![cosine, sine] jet (fieldExponent weights chart) = rowJets jet history theta r mode := by
      apply PiLp.ext
      intro phase
      fin_cases phase
      · exact jetLaw mode 0 weights chart cosine timeCall depthCall cosineCall jet
      · exact jetLaw mode 1 weights chart sine timeCall depthCall sineCall jet
    have rowEq : entry modeRows (0 : Fin 2) = history mode 0 := congrFun (congrFun (packet_rows receipt depth time) mode) 0
    have wave : rowWave (history mode 0) = (responseBand.frequency mode).wavevector :=
      funext (captured_frequency receipt mode 0)
    obtain ⟨norm, denoted⟩ := mode_denotation modeRows weights chart scale value
      cosine sine modal h k₀ _ eh ek base physical
    rw [rowEq] at denoted
    dsimp only [modeFromJets] at denoted
    simp only [jets] at denoted
    change ModeDenotation value scale (rowWave (history mode 0))
      (rowsCoefficient history theta r mode) norm at denoted
    have normReal : (norm.val : ℝ) = integerWaveNorm (rowWave (history mode 0)) := by
      unfold integerWaveNorm
      exact_mod_cast denoted.norm_eq
    rw [wave, ← catalogueNorm_eq] at normReal
    have normValue : norm.val = catalogueNorm mode := by exact_mod_cast normReal
    exact ⟨norm, normValue, ⟨⟨fun j => (denoted.meaning.wave_eq j).trans (congrFun wave j),
      fun axis => (denoted.meaning.coefficient_eq axis).trans (captured_rowsCoefficient_eq _ _ _ _ _ _),
      denoted.meaning.denominator_pos⟩, by simpa only [← wave] using denoted.norm_eq,
      denoted.denominator_eq, denoted.exponent_eq⟩⟩
  refine ⟨⟨fun mode axis => ?_, ?_⟩, fun mode => ?_⟩
  · exact (modes mode).choose_spec.2.meaning.wave_eq axis
  · refine ⟨horizontalDenominatorUnit scale, scale.horizontal_exponent, scale.vertical_exponent,
      physical.denominator_pos, fun mode axis phase => ?_⟩
    obtain ⟨norm, normValue, denoted⟩ := modes mode
    refine ⟨?_, denoted.exponent_eq axis phase⟩
    rw [← normValue]
    exact denoted.denominator_eq axis phase
  · exact (modes mode).choose_spec.2.meaning

end
end Navier.FreeSurfaceResponseCurl.Source
