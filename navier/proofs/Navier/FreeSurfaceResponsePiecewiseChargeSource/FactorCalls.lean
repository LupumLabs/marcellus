import Navier.FreeSurfaceResponsePiecewiseChargeSource.Factors

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.FactorCalls

open WordMeaning ChartCalls Factors
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def propagated (called : Result (core.result.Result (Register 160#usize) Refusal × Context)) :
    Result (core.result.Result (Register 160#usize) Refusal × Context) := do
  let (returned,after) ← called
  let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
  match branch with
  | .Continue output => ok (.Ok output,after)
  | .Break residual =>
    let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Register 160#usize) (core.convert.FromSame Refusal) residual
    ok (refused,after)

theorem propagated_eq (called : Result (core.result.Result (Register 160#usize) Refusal × Context)) :
    propagated called = called := by
  cases called with
  | fail _ => rfl
  | div => rfl
  | ok value =>
    rcases value with ⟨returned,after⟩
    cases returned <;> rfl

def restoringProduct (ctx : Context) (chart : kernel.Chart) (n : U64)
    (powers : Array U8 7#usize) (power : U32) (multiplier : U64) :
    Result (core.result.Result (Register 160#usize) Refusal × Context) := do
  let (returned,after) ← kernel.monomial ctx chart.«parameters» chart.fractional powers power multiplier
  let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
  match branch with
  | .Continue first =>
    let (restoring,next) ← kernel.restoring_numerator after chart n
    let branch ← core.result.Result.Insts.CoreOpsTry.branch restoring
    match branch with
    | .Continue second => arithmetic.Context.mul_nat 160#usize next first second
    | .Break residual =>
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Register 160#usize) (core.convert.FromSame Refusal) residual
      ok (refused,next)
  | .Break residual =>
    let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Register 160#usize) (core.convert.FromSame Refusal) residual
    ok (refused,after)

theorem restoring_product_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (powers : Array U8 7#usize) (power : U32) (multiplier : U64)
    (output : Register 160#usize) (next : Context)
    (actual : restoringProduct ctx chart n powers power multiplier = ok (.Ok output,next)) :
    (natDenote output : ℚ) =
      ChartAlgebra.monomial (chartOfWords chart.fractional chart.«parameters»)
        (fun i => (entry powers i).val) power.val multiplier.val *
      ChartAlgebra.Rnum (chartOfWords chart.fractional chart.«parameters») mode := by
  unfold restoringProduct at actual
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
      rw [rational,monomial_rational_successful ctx chart.«parameters» chart.fractional powers power multiplier first afterFirst firstCall,
        restoring_numerator_successful afterFirst chart mode n wave second afterSecond secondCall]

end Navier.FreeSurfaceResponsePiecewiseChargeSource.FactorCalls
