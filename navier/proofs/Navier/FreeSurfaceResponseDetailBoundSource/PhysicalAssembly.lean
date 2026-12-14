import Navier.FreeSurfaceResponseDetailBoundSource.CapturedWords
import Navier.FreeSurfaceResponseDetailBoundSource.JetPhysical

/-! The actual admitted chart and assembled components have the existing
finite physical meaning. Capture ancestry remains explicit in the packet. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.PhysicalAssembly

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic
open free_surface.response.observation_bound

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (8#usize).val := ⟨by decide⟩

theorem chart_scaled (words : DetailPressureWords) (inputs : kernel.Inputs)
    (meaning : Admission.InputsMeaning words inputs) (index : Fin 7) :
    (Assembly.inputValue inputs (Admission.chartSlot index) : ℝ) =
      WordMeaning.scale inputs.fractional_bits * wordValue (Admission.chartWord words index).val := by
  exact meaning.values index

theorem chart_scale (words : DetailPressureWords) (inputs : kernel.Inputs)
    (meaning : Admission.InputsMeaning words inputs) :
    (Assembly.inputValue inputs 7 : ℝ) = WordMeaning.scale inputs.fractional_bits := by
  exact meaning.scale

theorem chart_normalized (words : DetailPressureWords) (inputs : kernel.Inputs)
    (meaning : Admission.InputsMeaning words inputs) (index : Fin 7) :
    (Assembly.inputValue inputs (Admission.chartSlot index) : ℝ) / (Assembly.inputValue inputs 7 : ℝ) =
      wordValue (Admission.chartWord words index).val := by
  rw [chart_scaled words inputs meaning index, chart_scale words inputs meaning]
  exact mul_div_cancel_left₀ _ (WordMeaning.scale_positive inputs.fractional_bits).ne'

theorem captured_chart (transfer : Transfer) (successor : Receipt) (mode : Fin 3) (phase : Fin 2)
    (depth : DetailDepth)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) :
    let words := CapturedWords.packet transfer successor mode phase depth
    let p := parameters transfer admitted
    wordValue (Admission.chartWord words 0).val = p.physical.1.depth ∧
      wordValue (Admission.chartWord words 1).val = p.physical.1.density ∧
      wordValue (Admission.chartWord words 2).val = p.physical.1.viscosity ∧
      wordValue (Admission.chartWord words 3).val = p.fundamental ∧
      wordValue (Admission.chartWord words 4).val = duration words.transfer.previous ∧
      wordValue (Admission.chartWord words 5).val = duration words.successor ∧
      wordValue (Admission.chartWord words 6).val = wordValue depth.bits.val := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem captured_waveSquare (transfer : Transfer) (successor : Receipt) (mode : Fin 3) (phase : Fin 2)
    (depth : DetailDepth) :
    ((Evaluation.multiplier (CapturedWords.packet transfer successor mode phase depth).mode).val : ℝ) =
      Navier.Semantics.FreeSurfaceModeFamily.waveSquare (responseBand.frequency mode) := by
  simp only [Evaluation.multiplier, CapturedWords.mode_val,
    Navier.Semantics.FreeSurfaceModeFamily.waveSquare, catalogue_words]
  fin_cases mode <;> norm_num

theorem scaled_jet_quotient (S J : ℝ) (nonzero : S ≠ 0) :
    (5040 * S^9 * J) / (5040 * S^9) = J := by
  exact mul_div_cancel_left₀ J (mul_ne_zero (by norm_num) (pow_ne_zero _ nonzero))

theorem scaled_rate_quotient (S d J : ℝ) (nonzero : S ≠ 0) (durationNonzero : d ≠ 0) :
    (5040 * S^9 * J) / (2 * (S*d) * 5040 * S^8) = J / (2*d) := by
  field_simp [nonzero, durationNonzero]

theorem assembled_captured (transfer : Transfer) (successor : Receipt) (mode : Fin 3) (phase : Fin 2)
    (depth : DetailDepth)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6)
    (inputs : kernel.Inputs) (jets : kernel.Jets) (output : Components)
    (inputCall : kernel.admit_words (CapturedWords.packet transfer successor mode phase depth) = ok (.Ok inputs))
    (assemblyCall : kernel.assemble inputs
      (Evaluation.multiplier (CapturedWords.packet transfer successor mode phase depth).mode) jets = ok (.Ok output))
    (produced : ReconstructionTerms.JetsMeaning (CapturedWords.packet transfer successor mode phase depth)
      inputs.fractional_bits (natDenote (entry inputs.values 6) : ℝ) (natDenote (entry inputs.values 7) : ℝ) jets) :
    Quotients.signed output.discarded_pressure output.denominator =
        discardedPressure transfer (parameters transfer admitted) mode (wordValue depth.bits.val) phase ∧
      Quotients.signed output.discarded_normal_stress output.denominator =
        discardedStress transfer (parameters transfer admitted) mode (wordValue depth.bits.val) phase ∧
      Quotients.signed output.signed_rate_jump output.denominator =
        signedRateJump transfer successor (parameters transfer admitted) mode (wordValue depth.bits.val) phase := by
  let words := CapturedWords.packet transfer successor mode phase depth
  let p := parameters transfer admitted
  let r := wordValue depth.bits.val
  let S : ℝ := Assembly.inputValue inputs 7
  let Z : ℝ := Assembly.inputValue inputs 6
  have meaning := Admission.successful words inputs inputCall
  have scale : WordMeaning.scale inputs.fractional_bits = S := (chart_scale words inputs meaning).symm
  have nonzero : S ≠ 0 := by rw [←scale]; exact (WordMeaning.scale_positive inputs.fractional_bits).ne'
  have coordinate : Z / S = r := chart_normalized words inputs meaning 6
  obtain ⟨chartH, chartRho, chartMu, chartK, chartA, chartB, _⟩ :=
    captured_chart transfer successor mode phase depth admitted
  have h := chart_normalized words inputs meaning 0
  have rho := chart_normalized words inputs meaning 1
  have mu := chart_normalized words inputs meaning 2
  have k := chart_normalized words inputs meaning 3
  have A := chart_scaled words inputs meaning 4
  have B := chart_scaled words inputs meaning 5
  rw [chartH] at h
  rw [chartRho] at rho
  rw [chartMu] at mu
  rw [chartK] at k
  rw [scale, chartA] at A
  rw [scale, chartB] at B
  change (Assembly.inputValue inputs 0 : ℝ) / S = p.physical.1.depth at h
  change (Assembly.inputValue inputs 1 : ℝ) / S = p.physical.1.density at rho
  change (Assembly.inputValue inputs 2 : ℝ) / S = p.physical.1.viscosity at mu
  change (Assembly.inputValue inputs 3 : ℝ) / S = p.fundamental at k
  change (Assembly.inputValue inputs 4 : ℝ) = S * duration words.transfer.previous at A
  change (Assembly.inputValue inputs 5 : ℝ) = S * duration words.successor at B
  have q : (Evaluation.multiplier words.mode).val *
      ((Assembly.inputValue inputs 3 : ℝ) / S)^2 = p.waveSquare (responseBand.frequency mode) := by
    erw [k, captured_waveSquare transfer successor mode phase depth]
    unfold Parameters.waveSquare
    ring
  have oldNonzero : duration words.transfer.previous ≠ 0 :=
    (show 0 < duration words.transfer.previous from meaning.positive_chart 4).ne'
  have newNonzero : duration words.successor ≠ 0 :=
    (show 0 < duration words.successor from meaning.positive_chart 5).ne'
  have physicalJets := JetPhysical.captured words meaning.context transfer mode phase rfl
    inputs.fractional_bits Z S scale jets produced
  rw [coordinate] at physicalJets
  have slope : (intDenote jets.discarded_slope : ℝ) / (5040*S^9) =
      ExactComponents.discardedSlope words.transfer r := by
    rw [physicalJets.discarded_slope]
    exact scaled_jet_quotient S _ nonzero
  have third : (intDenote jets.discarded_third : ℝ) / (5040*S^9) =
      ExactComponents.discardedThird words.transfer r := by
    rw [physicalJets.discarded_third]
    exact scaled_jet_quotient S _ nonzero
  have oldRate : (intDenote jets.discarded_rate : ℝ) /
      (2 * (Assembly.inputValue inputs 4 : ℝ) * 5040*S^8) =
      ExactComponents.discardedRateJet words.transfer r / (2 * duration words.transfer.previous) := by
    erw [physicalJets.discarded_rate, A]
    exact scaled_rate_quotient S _ _ nonzero oldNonzero
  have keptRate : (intDenote jets.retained_rate : ℝ) /
      (2 * (Assembly.inputValue inputs 4 : ℝ) * 5040*S^8) =
      ExactComponents.keptRateJet words.transfer r / (2 * duration words.transfer.previous) := by
    erw [physicalJets.retained_rate, A]
    exact scaled_rate_quotient S _ _ nonzero oldNonzero
  have nextRate : (intDenote jets.successor_rate : ℝ) /
      (2 * (Assembly.inputValue inputs 5 : ℝ) * 5040*S^8) =
      ExactComponents.successorRateJet words.successor r / (2 * duration words.successor) := by
    erw [physicalJets.successor_rate, B]
    exact scaled_rate_quotient S _ _ nonzero newNonzero
  have assembled := Assembly.assemble_cleared_components inputs (Evaluation.multiplier words.mode)
    jets output assemblyCall
  dsimp only at assembled
  erw [h, q, mu, rho, slope, third, oldRate, keptRate, nextRate] at assembled
  have physical := ExactComponents.component_jets transfer successor p mode phase r
  dsimp only at physical
  refine ⟨assembled.1.trans physical.1.symm, ?_, assembled.2.2.trans physical.2.2.symm⟩
  calc
    Quotients.signed output.discarded_normal_stress output.denominator = _ := assembled.2.1
    _ = discardedStress transfer p mode r phase := by
      erw [physical.2.1, physical.1]
      rfl

end
end Navier.FreeSurfaceResponseDetailBoundSource.PhysicalAssembly
