import Navier.FreeSurfaceResponsePiecewiseChargeSource.EnergyFactors

/-! Every literal native physical factor column, including checked divisions
before rational casts and the complete restoring-force multiplication. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.PhysicalFactors

open WordMeaning ChartCalls Factors
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem factor_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode) (index : Fin 14)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.factor ctx chart n (MomentCalls.indexWord index (by decide)) = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.factor
      (chartOfWords chart.fractional chart.«parameters») mode index := by
  have nonzero : n.val ≠ 0 := by rw [wave]; exact Nat.ne_of_gt (ChartAlgebra.n_pos mode)
  unfold kernel.factor at actual
  fin_cases index
  · obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (0#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      obtain ⟨⟨restoring,afterRestoring⟩,restoringCall,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases restoring with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok restoring =>
        simp only [bind_tc_ok] at tail
        have multiplied := ArithmeticFacts.verified.mul_nat 160#usize afterRestoring value restoring output next tail
        have rational : (natDenote output : ℚ) = (natDenote value : ℚ)*(natDenote restoring : ℚ) := by exact_mod_cast multiplied
        have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
        rw [powers_values] at meaning
        have restoringValue := restoring_numerator_successful after chart mode n wave restoring afterRestoring restoringCall
        rw [rational,meaning,restoringValue,ChartAlgebra.factor]
        split_ifs with selected
        · rfl
        · exfalso
          apply selected
          apply Fin.ext
          norm_num
  · obtain ⟨multiplier,wordCall,remaining⟩ := bind_success _ _ _ actual
    have multiplierValue := divided_word 20#u64 n multiplier nonzero wordCall
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (2#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values,multiplierValue,wave] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (3#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (4#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (5#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨multiplier,wordCall,remaining⟩ := bind_success _ _ _ actual
    have multiplierValue := multiplied_word 20#u64 n multiplier wordCall
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (6#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values,multiplierValue,wave] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨multiplier,wordCall,remaining⟩ := bind_success _ _ _ actual
    have multiplierValue := divided_word 20#u64 n multiplier nonzero wordCall
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (7#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values,multiplierValue,wave] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨multiplier,wordCall,remaining⟩ := bind_success _ _ _ actual
    have multiplierValue := divided_word 20#u64 n multiplier nonzero wordCall
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (8#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values,multiplierValue,wave] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (9#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (10#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨multiplier,wordCall,remaining⟩ := bind_success _ _ _ actual
    have multiplierValue := multiplied_word 20#u64 n multiplier wordCall
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (11#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values,multiplierValue,wave] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨multiplier,wordCall,remaining⟩ := bind_success _ _ _ actual
    have multiplierValue := multiplied_word 20#u64 n multiplier wordCall
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (12#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values,multiplierValue,wave] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl
  · obtain ⟨firstMultiplier,firstWordCall,remaining⟩ := bind_success _ _ _ actual
    obtain ⟨multiplier,wordCall,remaining⟩ := bind_success _ _ _ remaining
    have firstMultiplierValue := multiplied_word 20#u64 n firstMultiplier firstWordCall
    have multiplierValue := multiplied_word firstMultiplier n multiplier wordCall
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ remaining
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        if_neg (show (13#usize) ≠ 1#usize from by decide)] at tail
      have returned : value = output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
      have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ value after called
      rw [powers_values,multiplierValue,firstMultiplierValue,wave] at meaning
      rw [← returned,ChartAlgebra.factor]
      split_ifs with selected
      · have impossible := congrArg Fin.val selected
        norm_num at impossible
      · rw [mul_one]
        convert meaning using 1
        rfl

end Navier.FreeSurfaceResponsePiecewiseChargeSource.PhysicalFactors
