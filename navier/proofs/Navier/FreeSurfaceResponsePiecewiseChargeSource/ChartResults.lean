import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Admission

/-! The successful admission and complete chart calls establish the original
physical parameters and every chart invariant used by the cell consumer.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults

open WordMeaning ChartMeaning
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure OriginalChart (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) : Prop where
  meaning : Meaning packet fractional chart
  bounded : fractional.val ≤ 256
  positive : ∀ i, 0 < packetParameter packet i
  valid : (model chart).Valid
  parameters : (model chart).parameters = (OriginalWords.cellData packet dual).parameters
  duration : (model chart).duration = (OriginalWords.cellData packet dual).duration

theorem original_chart_successful (admissionContext : Context) (packet : OriginalWords.CellWords)
    (dual : OriginalWords.DualWords) (fractional integer : U32) (afterAdmission chartContext : Context)
    (chart : kernel.Chart) (next : Context)
    (admission : kernel.admission admissionContext packet dual = ok (.Ok (fractional,integer),afterAdmission))
    (actual : kernel.chart chartContext packet fractional = ok (.Ok chart,next)) :
    OriginalChart packet dual fractional chart := by
  obtain ⟨bounded,_integer,parameters,duration⟩ :=
    Admission.admission_successful admissionContext packet dual fractional integer afterAdmission admission
  have meaning := ChartConstruction.chart_successful chartContext packet fractional bounded chart next actual
  have positive (i : Fin 7) : 0 < packetParameter packet i := by
    unfold packetParameter
    split_ifs with inside
    · exact parameters ⟨i.val,inside⟩
    · exact duration
  exact ⟨meaning,bounded,positive,ChartMeaning.valid packet fractional chart meaning positive,
    parameters_equal packet dual fractional chart meaning positive,
    duration_equal packet dual fractional chart meaning positive⟩

theorem signed_parameters {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {fractional : U32} {chart : kernel.Chart}
    (original : OriginalChart packet dual fractional chart) (i : Fin 7) :
    (intDenote (entry chart.«parameters» i) : ℚ) = (model chart).a i := by
  have magnitude := parameter_magnitude packet fractional chart original.meaning original.positive i
  have scale : (model chart).P = (2 : ℚ)^fractional.val := by
    change (2 : ℚ)^chart.fractional.val = (2 : ℚ)^fractional.val
    rw [original.meaning.fractional_value]
  rw [magnitude,scale,original.meaning.parameters i]

theorem physical {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {fractional : U32} {chart : kernel.Chart}
    (original : OriginalChart packet dual fractional chart) (mode : Fin 3) (phase : Fin 2) :
    ((OriginalWords.cellData packet dual).block mode phase).physical = (model chart).physical mode := by
  change parameterScales (OriginalWords.cellData packet dual).parameters mode =
    parameterScales (model chart).parameters mode
  rw [original.parameters]

theorem k0 {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {fractional : U32} {chart : kernel.Chart}
    (original : OriginalChart packet dual fractional chart) :
    (model chart).k0 = (OriginalWords.cellData packet dual).parameters 5 := by
  have same := congrFun original.parameters 5
  exact same

theorem denominator_positive {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {fractional : U32} {chart : kernel.Chart}
    (original : OriginalChart packet dual fractional chart) :
    0 < (natDenote chart.common : ℚ) ∧ 0 < (natDenote chart.physical : ℚ) ∧
    0 < (natDenote chart.norm : ℚ) ∧ 0 < (natDenote chart.weight_denominator : ℚ) ∧
    0 < (natDenote chart.energy_denominator : ℚ) := by
  rw [original.meaning.common,original.meaning.physical,original.meaning.norm,
    original.meaning.weight,original.meaning.energy]
  refine ⟨ReconstructionInterface.shapeDenominator_positive fractional,
    ChartAlgebra.A_pos _ original.valid,?_,ChartAlgebra.Wden_pos _ original.valid,
    ChartAlgebra.Eden_pos _ original.valid⟩
  norm_num [ChartMoments.normDenominator,ChartMoments.spatialNorm,ChartMoments.oddScale]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors.factors_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors.factors_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors.weights_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors.weights_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors.energy_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors.energy_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction.chart_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction.chart_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults.original_chart_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults.original_chart_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults.signed_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults.signed_parameters
