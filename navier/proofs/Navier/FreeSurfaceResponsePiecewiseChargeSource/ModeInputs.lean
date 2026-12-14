import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction

/-! Actual mode setup constructs its complete factor meaning before either
phase is evaluated. The finite wave arithmetic is checked explicitly.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs

open WordMeaning ChartCalls
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

def normWord (mode : Fin 3) : U64 := ![1#u64,4#u64,5#u64] mode

theorem norm_value (mode : Fin 3) : (normWord mode).val = ChartAlgebra.n mode := by
  fin_cases mode <;> rfl

private def prepared (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (initial : kernel.Accumulated) (mode : Usize) (n : U64) :
    Result (core.result.Result Unit Refusal × Context × kernel.Accumulated) := do
  let (r,c1) ← kernel.mode_factors {ctx with stage := .Factors} chart n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue factors =>
    let (r1,c2) ← kernel.mode_weights c1 chart n
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | .Continue weights =>
      let (r2,c3) ← kernel.mode_energy_weights c2 chart n
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | .Continue energy =>
        let (r3,c4) ← kernel.restoring_numerator c3 chart n
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | .Continue restoring =>
          kernel.evaluate_mode_loop c4 packet dual chart initial mode
            factors weights energy restoring 0#usize
        | .Break residual =>
          let refusal ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Refusal) residual
          ok (refusal,c4,initial)
      | .Break residual =>
        let refusal ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
        ok (refusal,c3,initial)
    | .Break residual =>
      let refusal ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
      ok (refusal,c2,initial)
  | .Break residual =>
    let refusal ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual
    ok (refusal,c1,initial)

private theorem mode_prepared (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (initial : kernel.Accumulated) (mode : Fin 3) :
    kernel.evaluate_mode ctx packet dual chart initial (MomentCalls.indexWord mode (by decide)) =
      prepared ctx packet dual chart initial (MomentCalls.indexWord mode (by decide)) (normWord mode) := by
  unfold kernel.evaluate_mode prepared
  fin_cases mode <;> unfold free_surface.response.WAVES normWord <;> rfl

structure Calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (initial : kernel.Accumulated) (mode : Usize)
    (output : kernel.Accumulated) (next : Context) where
  n : U64
  factors : Array (Register 160#usize) 14#usize
  weights : Array (Register 160#usize) 4#usize
  energy : Array (Register 160#usize) 4#usize
  restoring : Register 160#usize
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  mode_bound : mode.val < 3
  n_value : n.val = ChartAlgebra.n ⟨mode.val,mode_bound⟩
  factorsCall : kernel.mode_factors {ctx with stage := .Factors} chart n = ok (.Ok factors,c1)
  weightsCall : kernel.mode_weights c1 chart n = ok (.Ok weights,c2)
  energyCall : kernel.mode_energy_weights c2 chart n = ok (.Ok energy,c3)
  restoringCall : kernel.restoring_numerator c3 chart n = ok (.Ok restoring,c4)
  phases : kernel.evaluate_mode_loop c4 packet dual chart initial mode factors weights energy restoring 0#usize =
    ok (.Ok (),next,output)

abbrev Calls.data {ctx : Context} {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {chart : kernel.Chart} {initial : kernel.Accumulated} {mode : Usize}
    {output : kernel.Accumulated} {next : Context}
    (calls : Calls ctx packet dual chart initial mode output next) : kernel.ModeData :=
  { index := mode, factors := calls.factors, weights := calls.weights,
    energy_weights := calls.energy, restoring := calls.restoring }

theorem calls_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (initial : kernel.Accumulated) (mode : Usize) (hm : mode.val < 3)
    (output : kernel.Accumulated) (next : Context)
    (actual : kernel.evaluate_mode ctx packet dual chart initial mode = ok (.Ok (),next,output)) :
    Nonempty (Calls ctx packet dual chart initial mode output next) := by
  have word : MomentCalls.indexWord (⟨mode.val,hm⟩ : Fin 3) (by decide) = mode := by
    apply UScalar.eq_imp
    rfl
  have same := mode_prepared ctx packet dual chart initial ⟨mode.val,hm⟩
  rw [word] at same
  rw [same] at actual
  unfold prepared at actual
  obtain ⟨⟨factors,c1⟩,factorsCall,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases factors with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok factors =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨weights,c2⟩,weightsCall,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases weights with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok weights =>
      simp only [bind_tc_ok] at tail
      obtain ⟨⟨energy,c3⟩,energyCall,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases energy with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok energy =>
        simp only [bind_tc_ok] at tail
        obtain ⟨⟨restoring,c4⟩,restoringCall,tail⟩ := bind_success _ _ _ tail
        simp only [uncurry_apply_pair] at tail
        cases restoring with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
        | Ok restoring =>
          simp only [bind_tc_ok] at tail
          exact ⟨{
            n := normWord ⟨mode.val,hm⟩
            factors := factors
            weights := weights
            energy := energy
            restoring := restoring
            c1 := c1
            c2 := c2
            c3 := c3
            c4 := c4
            mode_bound := hm
            n_value := norm_value _
            factorsCall := factorsCall
            weightsCall := weightsCall
            energyCall := energyCall
            restoringCall := restoringCall
            phases := tail }⟩

theorem mode_meaning {ctx : Context} {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {chart : kernel.Chart} {initial : kernel.Accumulated} {mode : Usize} (hm : mode.val < 3)
    {output : kernel.Accumulated} {next : Context}
    (calls : Calls ctx packet dual chart initial mode output next) :
    FluxInterface.ModeMeaning (ChartMeaning.model chart) ⟨mode.val,hm⟩ calls.data := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · exact ModeFactors.factors_successful {ctx with stage := .Factors} chart _ calls.n calls.n_value calls.factors calls.c1 calls.factorsCall
  · exact ModeFactors.weights_successful calls.c1 chart _ calls.n calls.n_value calls.weights calls.c2 calls.weightsCall
  · exact ModeFactors.energy_successful calls.c2 chart _ calls.n calls.n_value calls.energy calls.c3 calls.energyCall
  · exact Factors.restoring_numerator_successful calls.c3 chart _ calls.n calls.n_value calls.restoring calls.c4 calls.restoringCall

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs.calls_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs.calls_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs.mode_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs.mode_meaning
