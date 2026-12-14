import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults

/-! Actual final numerator/denominator normalization. OriginalChart is derived
from the actual admission/chart calls; no ratio, charge or moment identity is
a caller premise. The mode-fold source proof supplies accumulator meanings. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization

open WordMeaning ReconstructionInterface ChargeCalls
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem mul_nat_rational {L R : Usize} (ctx : Context) (a : Register L) (b : Register R)
    (output : Register 160#usize) (next : Context)
    (actual : arithmetic.Context.mul_nat 160#usize ctx a b=ok (.Ok output,next)) :
    (natDenote output : ℚ)=(natDenote a : ℚ)*(natDenote b : ℚ) := by
  exact_mod_cast ArithmeticFacts.verified.mul_nat 160#usize ctx a b output next actual

structure Normalized (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : ExactCellCharge) (calls : CellCalls packet dual output) : Prop where
  original : ChartResults.OriginalChart packet dual calls.fractional calls.chart
  momentum_denominator : 0<natDenote output.momentum.denominator
  kinematic_denominator : 0<natDenote output.kinematic.denominator
  energy_denominator : 0<natDenote output.endpoint_energy.denominator
  momentum_denominator_value : (natDenote output.momentum.denominator : ℚ)=
    ChartAlgebra.iDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional) ChartMoments.normDenominator
  kinematic_denominator_value : (natDenote output.kinematic.denominator : ℚ)=
    ChartAlgebra.kDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional)
  energy_denominator_value : (natDenote output.endpoint_energy.denominator : ℚ)=
    ChartAlgebra.eDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional) ChartMoments.normDenominator
  momentum : OriginalWords.quotient output.momentum=
    (ChartMeaning.model calls.chart).a 6*(natDenote calls.accumulated.momentum : ℚ)/
      ChartAlgebra.iDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional) ChartMoments.normDenominator
  kinematic : OriginalWords.quotient output.kinematic=(natDenote calls.accumulated.kinematic : ℚ)/
    ChartAlgebra.kDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional)
  energy : OriginalWords.quotient output.endpoint_energy=(natDenote calls.accumulated.energy : ℚ)/
    ChartAlgebra.eDenominator (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional) ChartMoments.normDenominator

theorem p4_value (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : ExactCellCharge) (calls : CellCalls packet dual output)
    (original : ChartResults.OriginalChart packet dual calls.fractional calls.chart) :
    (natDenote calls.p4 : ℚ)=(ChartMeaning.model calls.chart).P^4 := by
  have oneValue := ArithmeticFacts.verified.natural 160#usize calls.c10 1#u64 calls.one calls.c11 calls.one_call
  change natDenote calls.one=1 at oneValue
  have castValue : (UScalar.cast .Usize calls.fractional).val=calls.fractional.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have bounded := original.bounded
    scalar_tac
  have multiplied := UScalar.mul_equiv 4#usize (UScalar.cast .Usize calls.fractional)
  have amountCall := calls.amount_call
  change UScalar.mul 4#usize (UScalar.cast .Usize calls.fractional)=ok calls.amount at amountCall
  rw [amountCall] at multiplied
  have amountValue : calls.amount.val=4*calls.fractional.val := by
    have value := multiplied.2.1
    rw [castValue] at value
    simpa using value
  have shifted := ReconstructionOperations.verified.shift calls.c11 calls.one calls.amount calls.p4 calls.c12 calls.p4_call
  rw [oneValue,one_mul,amountValue] at shifted
  change (natDenote calls.p4 : ℚ)=((2 : ℚ)^calls.chart.fractional.val)^4
  rw [original.meaning.fractional_value,←pow_mul,Nat.mul_comm]
  exact_mod_cast shifted

/-- The actual positive-ratio calls retain their input registers. Every final
normalizer below comes from the actual multiply/shift sequence. -/
theorem normalize_calls (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : ExactCellCharge) (calls : CellCalls packet dual output)
    (original : ChartResults.OriginalChart packet dual calls.fractional calls.chart) :
    Normalized packet dual output calls := by
  have totalI := mul_nat_rational _ _ _ _ _ calls.total_i
  have commonSquare := mul_nat_rational _ _ _ _ _ calls.common_square
  have physicalSquare := mul_nat_rational _ _ _ _ _ calls.physical_square
  have iBase := mul_nat_rational _ _ _ _ _ calls.i_base
  have iNorm := mul_nat_rational _ _ _ _ _ calls.i_norm
  have iWeight := mul_nat_rational _ _ _ _ _ calls.i_weight
  have iDenominator := mul_nat_rational _ _ _ _ _ calls.i_denominator
  have p4 := p4_value packet dual output calls original
  have kBase := mul_nat_rational _ _ _ _ _ calls.k_base
  have kProduct := mul_nat_rational _ _ _ _ _ calls.k_product
  have kWord := ArithmeticFacts.verified.word_nat calls.c14 calls.kProduct 540#u64 calls.kDenominator calls.c15 calls.k_denominator
  have kDenominator : (natDenote calls.kDenominator : ℚ)=(natDenote calls.kProduct : ℚ)*540 := by
    norm_num at kWord
    exact_mod_cast kWord
  have eBase := mul_nat_rational _ _ _ _ _ calls.e_base
  have eDenominator := mul_nat_rational _ _ _ _ _ calls.e_denominator
  have parameter6 : (natDenote (entry calls.chart.«parameters» (6 : Fin 7)).magnitude : ℚ)=
      (ChartMeaning.model calls.chart).a 6 := rfl
  have totalIValue : (natDenote calls.totalI : ℚ)=(ChartMeaning.model calls.chart).a 6*
      (natDenote calls.accumulated.momentum : ℚ) := by
    rw [totalI,parameter6]
    ring
  have iValue : (natDenote calls.iDenominator : ℚ)=ChartAlgebra.iDenominator
      (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional) ChartMoments.normDenominator := by
    rw [iDenominator,iWeight,iNorm,iBase,commonSquare,physicalSquare,
      original.meaning.common,original.meaning.physical,original.meaning.norm,original.meaning.weight,original.meaning.p]
    unfold ChartAlgebra.iDenominator
    ring
  have kValue : (natDenote calls.kDenominator : ℚ)=ChartAlgebra.kDenominator
      (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional) := by
    rw [kDenominator,kProduct,kBase,commonSquare,original.meaning.common,parameter6,p4]
    unfold ChartAlgebra.kDenominator
    ring
  have eValue : (natDenote calls.eDenominator : ℚ)=ChartAlgebra.eDenominator
      (ChartMeaning.model calls.chart) (shapeDenominator calls.fractional) ChartMoments.normDenominator := by
    rw [eDenominator,eBase,commonSquare,original.meaning.common,original.meaning.norm,original.meaning.energy]
    unfold ChartAlgebra.eDenominator
    ring
  have momentum := positive_ratio_successful calls.c17 calls.totalI calls.iDenominator calls.momentum calls.c18 calls.momentum_ratio
  have kinematic := positive_ratio_successful calls.c18 calls.accumulated.kinematic calls.kDenominator calls.kinematic calls.c19 calls.kinematic_ratio
  have energy := positive_ratio_successful calls.c19 calls.accumulated.energy calls.eDenominator calls.energy calls.c20 calls.energy_ratio
  have momentumReturned : output.momentum=calls.momentum := congrArg (fun value => value.momentum) calls.returned
  have kinematicReturned : output.kinematic=calls.kinematic := congrArg (fun value => value.kinematic) calls.returned
  have energyReturned : output.endpoint_energy=calls.energy := congrArg (fun value => value.endpoint_energy) calls.returned
  refine {
    original := original
    momentum_denominator := by rw [momentumReturned]; exact momentum.2.2
    kinematic_denominator := by rw [kinematicReturned]; exact kinematic.2.2
    energy_denominator := by rw [energyReturned]; exact energy.2.2
    momentum_denominator_value := by rw [momentumReturned,momentum.2.1]; exact iValue
    kinematic_denominator_value := by rw [kinematicReturned,kinematic.2.1]; exact kValue
    energy_denominator_value := by rw [energyReturned,energy.2.1]; exact eValue
    momentum := ?_
    kinematic := ?_
    energy := ?_
  }
  · rw [momentumReturned]
    unfold OriginalWords.quotient
    rw [momentum.1,momentum.2.1,totalIValue,iValue]
  · rw [kinematicReturned]
    unfold OriginalWords.quotient
    rw [kinematic.1,kinematic.2.1,kValue]
  · rw [energyReturned]
    unfold OriginalWords.quotient
    rw [energy.1,energy.2.1,eValue]

/-- Complete actual top normalization. The original chart, all three positive
denominators and all quotient identities are conclusions of successful calls. -/
theorem evaluate_cell_normalized (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : ExactCellCharge) (actual : kernel.evaluate_cell packet dual=ok (.Ok output)) :
    ∃ calls : CellCalls packet dual output,Normalized packet dual output calls := by
  obtain ⟨calls⟩ := evaluate_cell_calls packet dual output actual
  have original := ChartResults.original_chart_successful calls.context packet dual calls.fractional calls.integer
    calls.c1 {calls.c1 with stage := .Factors} calls.chart calls.c2 calls.admission calls.chart_call
  exact ⟨calls,normalize_calls packet dual output calls original⟩

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization.p4_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization.p4_value

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization.normalize_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization.normalize_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization.evaluate_cell_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization.evaluate_cell_normalized
