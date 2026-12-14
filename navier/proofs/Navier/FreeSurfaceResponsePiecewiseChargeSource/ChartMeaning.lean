import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartBuild

/-! The common chart's original-word meaning. These local invariants are
constructed from the actual chart return before physical consumers use them.
-/

open Aeneas Aeneas.Std
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartMeaning

open WordMeaning ChartCalls ReconstructionInterface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def packetParameter (packet : OriginalWords.CellWords) (i : Fin 7) : ℚ :=
  if within : i.val < 6 then OriginalWords.wordRational (entry packet.«parameters» ⟨i.val,within⟩)
  else OriginalWords.wordRational packet.duration

abbrev model (chart : kernel.Chart) : ChartAlgebra.Chart :=
  chartOfWords chart.fractional chart.«parameters»

structure Meaning (packet : OriginalWords.CellWords) (fractional : U32) (chart : kernel.Chart) : Prop where
  fractional_value : chart.fractional = fractional
  parameters : ∀ i : Fin 7, (intDenote (entry chart.«parameters» i) : ℚ) =
    (2 : ℚ)^fractional.val*packetParameter packet i
  p : (natDenote chart.p : ℚ) = (model chart).P
  common : (natDenote chart.common : ℚ) = shapeDenominator fractional
  physical : (natDenote chart.physical : ℚ) = ChartAlgebra.A (model chart)
  norm : (natDenote chart.norm : ℚ) = ChartMoments.normDenominator
  weight : (natDenote chart.weight_denominator : ℚ) = ChartAlgebra.Wden (model chart)
  energy : (natDenote chart.energy_denominator : ℚ) = ChartAlgebra.Eden (model chart)

theorem parameter_magnitude (packet : OriginalWords.CellWords) (fractional : U32) (chart : kernel.Chart)
    (meaning : Meaning packet fractional chart)
    (positive : ∀ i, 0 < packetParameter packet i) (i : Fin 7) :
    (model chart).a i = (model chart).P*packetParameter packet i := by
  have signedPositive : 0 < intDenote (entry chart.«parameters» i) := by
    have rationalPositive : (0 : ℚ) < intDenote (entry chart.«parameters» i) := by
      rw [meaning.parameters i]
      exact mul_pos (by positivity) (positive i)
    exact_mod_cast rationalPositive
  have magnitude := Factors.magnitude_nonnegative (entry chart.«parameters» i) signedPositive.le
  have rational : (natDenote (entry chart.«parameters» i).magnitude : ℚ) =
      (intDenote (entry chart.«parameters» i) : ℚ) := by exact_mod_cast magnitude
  change (natDenote (entry chart.«parameters» i).magnitude : ℚ) =
    (2 : ℚ)^chart.fractional.val*packetParameter packet i
  rw [rational,meaning.parameters i,meaning.fractional_value]

theorem valid (packet : OriginalWords.CellWords) (fractional : U32) (chart : kernel.Chart)
    (meaning : Meaning packet fractional chart)
    (positive : ∀ i, 0 < packetParameter packet i) : (model chart).Valid := by
  refine ⟨by change (0 : ℚ) < 2^chart.fractional.val; positivity,?_⟩
  intro i
  rw [parameter_magnitude packet fractional chart meaning positive i]
  exact mul_pos (by change (0 : ℚ) < 2^chart.fractional.val; positivity) (positive i)

theorem parameters_equal (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (meaning : Meaning packet fractional chart)
    (positive : ∀ i, 0 < packetParameter packet i) :
    (model chart).parameters = (OriginalWords.cellData packet dual).parameters := by
  funext i
  have row : (model chart).parameters i =
      (model chart).a ⟨i.val,by omega⟩/(model chart).P := by
    fin_cases i <;> rfl
  rw [row,parameter_magnitude packet fractional chart meaning positive]
  have nonzero : (model chart).P ≠ 0 := by
    change (2 : ℚ)^chart.fractional.val ≠ 0
    positivity
  rw [mul_div_cancel_left₀ _ nonzero]
  change packetParameter packet ⟨i.val,by omega⟩ =
    OriginalWords.wordRational (entry packet.«parameters» i)
  simp only [packetParameter,dif_pos i.isLt]
  cases i
  rfl

theorem duration_equal (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (meaning : Meaning packet fractional chart)
    (positive : ∀ i, 0 < packetParameter packet i) :
    (model chart).duration = (OriginalWords.cellData packet dual).duration := by
  change (model chart).a 6/(model chart).P = OriginalWords.wordRational packet.duration
  rw [parameter_magnitude packet fractional chart meaning positive]
  have nonzero : (model chart).P ≠ 0 := by
    change (2 : ℚ)^chart.fractional.val ≠ 0
    positivity
  rw [mul_div_cancel_left₀ _ nonzero]
  rfl

theorem physical_equal (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (meaning : Meaning packet fractional chart)
    (positive : ∀ i, 0 < packetParameter packet i) (mode : Fin 3) :
    (model chart).physical mode = ((OriginalWords.cellData packet dual).block mode 0).physical := by
  change parameterScales (model chart).parameters mode =
    parameterScales (OriginalWords.cellData packet dual).parameters mode
  rw [parameters_equal packet dual fractional chart meaning positive]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartMeaning
