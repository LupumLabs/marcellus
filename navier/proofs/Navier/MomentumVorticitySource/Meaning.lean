import Navier.MomentumVorticitySource.Funs
import Navier.Grid3.VorticityPhaseLedger
import Navier.Arithmetic.TripleRow

/-! The completed transport outcome supplies all operands of the exact-real
vorticity phase ledger, in their original word order. -/

namespace Navier.MomentumVorticitySource

open Aeneas Aeneas.Std Result WP
open Navier.Grid3 Navier.Grid3.FaceTable
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open NavierMomentumVorticitySource (F64)
open NavierMomentumVorticitySource.cartesian.stokes3.transport
open NavierRadauEndpointLimitCapture.cartesian.stokes3 (StokesFrame3)
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open VorticityPhaseLedger (EnstrophyRates phaseRates meanPair curlField)
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def axisEntry {T : Type} (values : Array T 3#usize) (axis : Fin 3) : T :=
  values.val[axis.val]'(by
    have length : values.val.length = 3 := by simp
    rw [length]
    exact axis.isLt)

private theorem index_axis (values : Array F64 3#usize) (axis : Fin 3) :
    Array.index_usize values (wordOfFin 3#usize axis) = ok (axisEntry values axis) := by
  have inside : (wordOfFin 3#usize axis).val < values.val.length := by
    rw [wordOfFin_val]
    have length : values.val.length = 3 := by simp
    rw [length]
    exact axis.isLt
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values (wordOfFin 3#usize axis) inside)
  have selected : value = axisEntry values axis := by
    simpa only [axisEntry, wordOfFin_val] using same
  simpa only [selected] using called

def coefficientWords (values : Array F64 3#usize) : Array U64 3#usize :=
  Array.make 3#usize [(axisEntry values 0).bits, (axisEntry values 1).bits, (axisEntry values 2).bits]

theorem coefficientWords_at (values : Array F64 3#usize) (axis : Fin 3) :
    axisEntry (coefficientWords values) axis = (axisEntry values axis).bits := by
  fin_cases axis <;> rfl

def selectedOperands (outcome : MomentumTransport3Outcome)
    (previous : StokesFrame3) : MomentumVorticityOperands3 :=
  let owner := outcome.state.current.velocity.operator
  {
    previous := _root_.Aeneas.Std.alloc.vec.Vec.deref previous.velocity.values
    predictor := _root_.Aeneas.Std.alloc.vec.Vec.deref outcome.receipt.predictor.values
    committed := _root_.Aeneas.Std.alloc.vec.Vec.deref outcome.state.current.velocity.values
    external := _root_.Aeneas.Std.alloc.vec.Vec.deref outcome.receipt.external.values
    linear_residual := _root_.Aeneas.Std.alloc.vec.Vec.deref outcome.receipt.diagnostics.linear.momentum
    grid := owner.grid
    timestep := outcome.receipt.timestep.bits
    inverse_spacing := coefficientWords owner.inverse_spacing
    rates := coefficientWords owner.rates
  }

theorem phase_operands_source (outcome : MomentumTransport3Outcome) (previous : StokesFrame3)
    (history : outcome.state.previous = some previous) :
    phase_operands outcome = ok (some (selectedOperands outcome previous)) := by
  have index_zero (values : Array F64 3#usize) :
      Array.index_usize values 0#usize = ok (axisEntry values 0) := index_axis values 0
  have index_one (values : Array F64 3#usize) :
      Array.index_usize values 1#usize = ok (axisEntry values 1) := index_axis values 1
  have index_two (values : Array F64 3#usize) :
      Array.index_usize values 2#usize = ok (axisEntry values 2) := index_axis values 2
  simp only [phase_operands, history, index_zero, index_one, index_two, bind_tc_ok,
    NavierMomentumVorticitySource.alloc.vec.Vec.as_slice, NavierSource.core.f64.F64.to_bits,
    selectedOperands, coefficientWords]

theorem phase_operands_refusal_iff (outcome : MomentumTransport3Outcome) :
    phase_operands outcome = ok none ↔ outcome.state.previous = none := by
  cases history : outcome.state.previous with
  | none => simp only [phase_operands, history]
  | some previous => simp only [phase_operands_source outcome previous history, Result.ok.injEq,
      reduceCtorEq]

theorem successful_operands (outcome : MomentumTransport3Outcome) (operands : MomentumVorticityOperands3)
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

def wordValue (word : U64) : ℝ := (TripleRow.rationalWord word : ℝ)

structure AdmittedField (grid : Layout3) (words : Slice F64) : Prop where
  length : words.val.length = grid.faces.val
  finite : ∀ value ∈ words.val, Word.exponent value.bits < 2047

def AdmittedCoefficients (words : Array U64 3#usize) : Prop :=
  ∀ axis : Fin 3, Word.exponent (axisEntry words axis) < 2047 ∧ 0 ≤ wordValue (axisEntry words axis)

structure AdmittedOperands (operands : MomentumVorticityOperands3) : Prop where
  layout : AdmittedIntegerLayout operands.grid.layout
  previous : AdmittedField operands.grid.layout operands.previous
  predictor : AdmittedField operands.grid.layout operands.predictor
  committed : AdmittedField operands.grid.layout operands.committed
  external : AdmittedField operands.grid.layout operands.external
  linearResidual : AdmittedField operands.grid.layout operands.linear_residual
  timestepFinite : Word.exponent operands.timestep < 2047
  timestepPositive : 0 < wordValue operands.timestep
  inverseSpacing : AdmittedCoefficients operands.inverse_spacing
  diffusion : AdmittedCoefficients operands.rates

/-- Face index `i` denotes the original stored binary64 word in slot `i`. -/
def faceValues {grid : Layout3} {words : Slice F64} (fit : AdmittedField grid words) :
    Faces grid → ℝ :=
  fun face => wordValue (words.val[face.val]'(fit.length.symm ▸ face.isLt)).bits

def coefficients {words : Array U64 3#usize} (valid : AdmittedCoefficients words) : Axis3 → ℝ≥0 :=
  fun axis => ⟨wordValue (axisEntry words (axisPosition axis)), (valid (axisPosition axis)).2⟩

variable (operands : MomentumVorticityOperands3) (admitted : AdmittedOperands operands)

def reconstructedResidual : Faces operands.grid.layout → ℝ :=
  VorticityPhaseLedger.reconstructedResidual operands.grid.layout admitted.layout
    (coefficients admitted.diffusion) (wordValue operands.timestep)
    (faceValues admitted.predictor) (faceValues admitted.committed) (faceValues admitted.external)

def ledgerFor (residual : Faces operands.grid.layout → ℝ) : EnstrophyRates :=
  phaseRates operands.grid.layout admitted.layout (coefficients admitted.inverseSpacing)
    (coefficients admitted.diffusion) (wordValue operands.timestep)
    (faceValues admitted.previous) (faceValues admitted.predictor) (faceValues admitted.committed)
    (faceValues admitted.external) residual

/-- Exact interpretation of the operands including the retained rounded
residual words. This models the terms before native arithmetic and rounding. -/
def recordedLedger : EnstrophyRates :=
  ledgerFor operands admitted (faceValues admitted.linearResidual)

def reconstructedLedger : EnstrophyRates :=
  ledgerFor operands admitted (reconstructedResidual operands admitted)

/-- The actual extracted call supplies the decoded phase ledger. Its signed
defect is residual-gap work, and the reconstructed exact ledger closes. -/
theorem captured_ledger_balance (outcome : MomentumTransport3Outcome)
    (called : phase_operands outcome = ok (some operands)) :
    (∃ previous, outcome.state.previous = some previous ∧ operands = selectedOperands outcome previous) ∧
    (recordedLedger operands admitted).defect =
      meanPair operands.grid.layout
        (curlField operands.grid.layout admitted.layout (coefficients admitted.inverseSpacing)
          (faceValues admitted.committed))
        (curlField operands.grid.layout admitted.layout (coefficients admitted.inverseSpacing)
          (reconstructedResidual operands admitted - faceValues admitted.linearResidual)) ∧
    (reconstructedLedger operands admitted).defect = 0 := by
  refine ⟨successful_operands outcome operands called, ?_, ?_⟩
  · exact VorticityPhaseLedger.phase_defect operands.grid.layout admitted.layout
      (coefficients admitted.inverseSpacing) (coefficients admitted.diffusion) (wordValue operands.timestep)
      admitted.timestepPositive.ne' (faceValues admitted.previous) (faceValues admitted.predictor)
      (faceValues admitted.committed) (faceValues admitted.external) (faceValues admitted.linearResidual)
  · exact VorticityPhaseLedger.reconstructed_defect_zero operands.grid.layout admitted.layout
      (coefficients admitted.inverseSpacing) (coefficients admitted.diffusion) (wordValue operands.timestep)
      admitted.timestepPositive.ne' (faceValues admitted.previous) (faceValues admitted.predictor)
      (faceValues admitted.committed) (faceValues admitted.external)

theorem captured_pressure_annihilation (pressure : Cells operands.grid.layout → ℝ) :
    let grid := operands.grid.layout
    let spacing := coefficients admitted.inverseSpacing
    let rate := coefficients admitted.diffusion
    curlField grid admitted.layout spacing
      (Navier.Semantics.TransientStokes.momentumResidual
        (Viscosity.model grid admitted.layout rate) (FaceTable.model grid admitted.layout spacing)
        (wordValue operands.timestep) (faceValues admitted.predictor) (faceValues admitted.committed)
        (faceValues admitted.external) pressure) =
      curlField grid admitted.layout spacing (reconstructedResidual operands admitted) :=
  VorticityPhaseLedger.reconstructed_residual_pressure operands.grid.layout admitted.layout
    (coefficients admitted.inverseSpacing) (coefficients admitted.diffusion) (wordValue operands.timestep)
    (faceValues admitted.predictor) (faceValues admitted.committed) (faceValues admitted.external) pressure

end

end Navier.MomentumVorticitySource
