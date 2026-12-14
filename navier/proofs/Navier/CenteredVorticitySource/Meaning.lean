import Navier.CenteredVorticitySource.Funs
import Navier.Grid3.CenteredVorticityPhaseLedger
import Navier.MomentumVorticitySource.Meaning

/-! Exact-real interpretation of the original operands borrowed from a committed
centered transport outcome. -/

namespace Navier.CenteredVorticitySource

open Aeneas Aeneas.Std Result WP
open Navier.Grid3 Navier.Grid3.FaceTable
open NavierGrid3Source.cartesian.grid3
open NavierCenteredVorticitySource (F64)
open NavierCenteredVorticitySource.cartesian.stokes3.centered
open NavierRadauEndpointLimitCapture.cartesian.stokes3 (StokesFrame3)
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open MomentumVorticitySource (AdmittedCoefficients AdmittedField axisEntry coefficientWords
  coefficients faceValues wordValue)
open CenteredVorticityPhaseLedger (EnstrophyRates phaseRates)
open VorticityPhaseLedger (curlField meanEnstrophy meanPair)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem index_axis (values : Array F64 3#usize) (axis : Fin 3) :
    Array.index_usize values (wordOfFin 3#usize axis) = ok (axisEntry values axis) := by
  have inside : (wordOfFin 3#usize axis).val < values.val.length := by
    rw [wordOfFin_val]
    have length : values.val.length = 3 := by simp
    rw [length]
    exact axis.isLt
  obtain ⟨value, called, same⟩ := spec_imp_exists (Array.index_usize_spec values _ inside)
  have selected : value = axisEntry values axis := by
    simpa only [axisEntry, wordOfFin_val] using same
  simpa only [selected] using called

def selectedOperands (outcome : CenteredTransport3Outcome) (previous : StokesFrame3) :
    CenteredVorticityOperands3 :=
  let owner := outcome.state.current.velocity.operator
  {
    previous := _root_.Aeneas.Std.alloc.vec.Vec.deref previous.velocity.values
    committed := _root_.Aeneas.Std.alloc.vec.Vec.deref outcome.state.current.velocity.values
    external := _root_.Aeneas.Std.alloc.vec.Vec.deref outcome.receipt.external.values
    momentum_residual := _root_.Aeneas.Std.alloc.vec.Vec.deref outcome.receipt.diagnostics.momentum
    grid := owner.grid
    timestep := outcome.receipt.timestep.bits
    inverse_spacing := coefficientWords owner.inverse_spacing
    rates := coefficientWords owner.rates
  }

theorem phase_operands_source (outcome : CenteredTransport3Outcome) (previous : StokesFrame3)
    (history : outcome.state.previous = some previous) :
    phase_operands outcome = ok (some (selectedOperands outcome previous)) := by
  have index_zero (values : Array F64 3#usize) :
      Array.index_usize values 0#usize = ok (axisEntry values 0) := index_axis values 0
  have index_one (values : Array F64 3#usize) :
      Array.index_usize values 1#usize = ok (axisEntry values 1) := index_axis values 1
  have index_two (values : Array F64 3#usize) :
      Array.index_usize values 2#usize = ok (axisEntry values 2) := index_axis values 2
  simp only [phase_operands, history, index_zero, index_one, index_two, bind_tc_ok,
    NavierCenteredVorticitySource.alloc.vec.Vec.as_slice,
    NavierMomentumVorticitySource.alloc.vec.Vec.as_slice, NavierSource.core.f64.F64.to_bits,
    selectedOperands, coefficientWords]

theorem phase_operands_refusal_iff (outcome : CenteredTransport3Outcome) :
    phase_operands outcome = ok none ↔ outcome.state.previous = none := by
  cases history : outcome.state.previous with
  | none => simp only [phase_operands, history]
  | some previous => simp only [phase_operands_source outcome previous history, Result.ok.injEq,
      reduceCtorEq]

theorem successful_operands (outcome : CenteredTransport3Outcome) (operands : CenteredVorticityOperands3)
    (called : phase_operands outcome = ok (some operands)) :
    ∃ previous, outcome.state.previous = some previous ∧ operands = selectedOperands outcome previous := by
  cases history : outcome.state.previous with
  | none =>
    rw [(phase_operands_refusal_iff outcome).2 history] at called
    cases called
  | some previous =>
    have expected := phase_operands_source outcome previous history
    rw [called] at expected
    exact ⟨previous, rfl, Option.some.inj (Result.ok.inj expected)⟩

structure AdmittedOperands (operands : CenteredVorticityOperands3) : Prop where
  layout : AdmittedIntegerLayout operands.grid.layout
  previous : AdmittedField operands.grid.layout operands.previous
  committed : AdmittedField operands.grid.layout operands.committed
  external : AdmittedField operands.grid.layout operands.external
  momentumResidual : AdmittedField operands.grid.layout operands.momentum_residual
  timestepFinite : Word.exponent operands.timestep < 2047
  timestepPositive : 0 < wordValue operands.timestep
  inverseSpacing : AdmittedCoefficients operands.inverse_spacing
  diffusion : AdmittedCoefficients operands.rates

variable (operands : CenteredVorticityOperands3) (admitted : AdmittedOperands operands)

def reconstructedResidual (pressure : Cells operands.grid.layout → ℝ) : Faces operands.grid.layout → ℝ :=
  CenteredMomentumTransport.residual operands.grid.layout admitted.layout
    (coefficients admitted.inverseSpacing) (coefficients admitted.diffusion) (wordValue operands.timestep)
    (faceValues admitted.previous) (faceValues admitted.committed) (faceValues admitted.external) pressure

def ledgerFor (residual : Faces operands.grid.layout → ℝ) : EnstrophyRates :=
  phaseRates operands.grid.layout admitted.layout (coefficients admitted.inverseSpacing)
    (coefficients admitted.diffusion) (wordValue operands.timestep)
    (faceValues admitted.previous) (faceValues admitted.committed) (faceValues admitted.external) residual

def recordedLedger : EnstrophyRates := ledgerFor operands admitted (faceValues admitted.momentumResidual)

/-- A successful extracted read identifies the source words and supplies the
signed rate identity. The retained residual enters the identity in rate form. -/
theorem captured_ledger_balance (outcome : CenteredTransport3Outcome)
    (called : phase_operands outcome = ok (some operands)) (pressure : Cells operands.grid.layout → ℝ) :
    let κ := curlField operands.grid.layout admitted.layout (coefficients admitted.inverseSpacing)
    (∃ previous, outcome.state.previous = some previous ∧ operands = selectedOperands outcome previous) ∧
    (recordedLedger operands admitted).change =
      (meanEnstrophy operands.grid.layout (κ (faceValues admitted.committed)) -
        meanEnstrophy operands.grid.layout (κ (faceValues admitted.previous))) / wordValue operands.timestep ∧
    (recordedLedger operands admitted).defect =
      meanPair operands.grid.layout (κ (faceValues admitted.committed))
        (κ (reconstructedResidual operands admitted pressure - faceValues admitted.momentumResidual)) ∧
    (ledgerFor operands admitted (reconstructedResidual operands admitted pressure)).defect = 0 := by
  exact ⟨successful_operands outcome operands called,
    CenteredVorticityPhaseLedger.phase_change _ _ _ _ _ _ _ _ _,
    CenteredVorticityPhaseLedger.phase_defect _ _ _ _ _ admitted.timestepPositive.ne' _ _ _ _ pressure,
    CenteredVorticityPhaseLedger.reconstructed_defect_zero _ _ _ _ _ admitted.timestepPositive.ne' _ _ _ pressure⟩

end

end Navier.CenteredVorticitySource
