import Navier.FreeSurfaceResponsePiecewiseChargeSource.FactorCalls

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.EnergyFactors

open WordMeaning ChartCalls Factors FactorCalls
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem energy_weight_zero_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (output : Register 160#usize) (next : Context)
    (actual : kernel.energy_weight ctx chart n 0#usize = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.energyWeight
      (chartOfWords chart.fractional chart.«parameters») mode 0 := by
  unfold kernel.energy_weight at actual
  obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      if_neg (show (0#usize) ≠ 3#usize from by decide)] at tail
    have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
    rw [powers_values] at meaning
    rw [← returned]
    rw [ChartAlgebra.energyWeight,if_neg (show (0 : Fin 4) ≠ 3 from by decide),mul_one]
    convert meaning using 1
    rfl

theorem energy_weight_one_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.energy_weight ctx chart n 1#usize = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.energyWeight
      (chartOfWords chart.fractional chart.«parameters») mode 1 := by
  unfold kernel.energy_weight at actual
  obtain ⟨multiplier,divided,remaining⟩ := bind_success _ _ _ actual
  obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
  simp only [uncurry_apply_pair] at tail
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      if_neg (show (1#usize) ≠ 3#usize from by decide)] at tail
    have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    have nonzero : n.val ≠ 0 := by rw [wave]; exact Nat.ne_of_gt (ChartAlgebra.n_pos mode)
    have multiplierValue := divided_word 20#u64 n multiplier nonzero divided
    have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
    rw [powers_values,multiplierValue,wave] at meaning
    rw [← returned,ChartAlgebra.energyWeight,if_neg (show (1 : Fin 4) ≠ 3 from by decide),mul_one]
    convert meaning using 1
    rfl

theorem energy_weight_two_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.energy_weight ctx chart n 2#usize = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.energyWeight
      (chartOfWords chart.fractional chart.«parameters») mode 2 := by
  unfold kernel.energy_weight at actual
  obtain ⟨multiplier,multiplied,remaining⟩ := bind_success _ _ _ actual
  obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
  simp only [uncurry_apply_pair] at tail
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      if_neg (show (2#usize) ≠ 3#usize from by decide)] at tail
    have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    have multiplierValue := multiplied_word 20#u64 n multiplier multiplied
    have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
    rw [powers_values,multiplierValue,wave] at meaning
    rw [← returned,ChartAlgebra.energyWeight,if_neg (show (2 : Fin 4) ≠ 3 from by decide),mul_one]
    convert meaning using 1
    rfl

theorem energy_weight_three_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.energy_weight ctx chart n 3#usize = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.energyWeight
      (chartOfWords chart.fractional chart.«parameters») mode 3 := by
  unfold kernel.energy_weight at actual
  obtain ⟨⟨first,afterFirst⟩,firstCall,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases first with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨second,afterSecond⟩,secondCall,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases second with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok second =>
      simp only [bind_tc_ok] at tail
      have product := ArithmeticFacts.verified.mul_nat 160#usize afterSecond first second output next tail
      have rational : (natDenote output : ℚ) = (natDenote first : ℚ)*(natDenote second : ℚ) := by
        exact_mod_cast product
      have firstValue := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ first afterFirst firstCall
      rw [powers_values] at firstValue
      have secondValue := restoring_numerator_successful afterFirst chart mode n wave second afterSecond secondCall
      rw [rational,firstValue,secondValue,ChartAlgebra.energyWeight,if_pos rfl]
      rfl

theorem energy_weight_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode) (index : Fin 4)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.energy_weight ctx chart n (MomentCalls.indexWord index (by decide)) = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.energyWeight
      (chartOfWords chart.fractional chart.«parameters») mode index := by
  fin_cases index
  · exact energy_weight_zero_successful ctx chart mode n output next actual
  · exact energy_weight_one_successful ctx chart mode n wave output next actual
  · exact energy_weight_two_successful ctx chart mode n wave output next actual
  · exact energy_weight_three_successful ctx chart mode n wave output next actual

end Navier.FreeSurfaceResponsePiecewiseChargeSource.EnergyFactors
