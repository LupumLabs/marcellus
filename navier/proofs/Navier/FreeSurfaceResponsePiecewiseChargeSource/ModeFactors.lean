import Navier.FreeSurfaceResponsePiecewiseChargeSource.PhysicalFactors
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface

/-! Successful full factor-array loops. Every entry is obtained from the
actual column call; the common induction preserves all earlier entries.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors

open WordMeaning ChartCalls
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev Values (size : Usize) := Array (Register 160#usize) size
private abbrev State (size : Usize) := Context × Values size × Usize
private abbrev Returned (size : Usize) := core.result.Result (Values size) Refusal × Context

private def fillBody (size : Usize)
    (column : Context → Usize → Result (core.result.Result (Register 160#usize) Refusal × Context))
    (ctx : Context) (values : Values size) (index : Usize) :
    Result (ControlFlow (State size) (Returned size)) := do
  if index < size then
    let (returned,next) ← column ctx index
    let control ← core.result.Result.Insts.CoreOpsTry.branch returned
    match control with
    | .Continue value =>
      let values ← Array.update values index value
      let index ← index + 1#usize
      ok (.cont (next,values,index))
    | .Break residual =>
      let returned ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Values size) (core.convert.FromSame Refusal) residual
      ok (.done (returned,next))
  else ok (.done (.Ok values,ctx))

private def fillStep (size : Usize) (meaning : Fin size.val → ℚ)
    (values : Values size) (index : Usize) :
    ControlFlow (State size) (Returned size) → Prop
  | .cont (_,nextValues,nextIndex) => ∃ within : index.val < size.val,
      nextIndex.val = index.val+1 ∧ ∀ query : Fin size.val,
        (natDenote (entry nextValues query) : ℚ) =
          if query.val = index.val then meaning ⟨index.val,within⟩
          else (natDenote (entry values query) : ℚ)
  | .done (returned,_) => ∀ output,
      returned = .Ok output → size.val ≤ index.val ∧ output = values

private theorem fill_body_successful (size : Usize) (meaning : Fin size.val → ℚ)
    (column : Context → Usize → Result (core.result.Result (Register 160#usize) Refusal × Context))
    (columnMeaning : ∀ ctx index (inside : index.val < size.val) output next,
      column ctx index = ok (.Ok output,next) →
        (natDenote output : ℚ) = meaning ⟨index.val,inside⟩)
    (ctx : Context) (values : Values size) (index : Usize)
    (flow : ControlFlow (State size) (Returned size))
    (actual : fillBody size column ctx values index = ok flow) :
    fillStep size meaning values index flow := by
  unfold fillBody at actual
  by_cases inside : index < size
  · simp only [if_pos inside] at actual
    have within : index.val < size.val := by scalar_tac
    obtain ⟨⟨returned,after⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      have same : flow = .done (.Err error,after) := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using tail.symm
      simp [same,fillStep]
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      rw [update_call values index within value,bind_tc_ok] at tail
      obtain ⟨nextIndex,advanced,tail⟩ := bind_success _ _ _ tail
      have addition := UScalar.add_equiv index 1#usize
      rw [advanced] at addition
      have successor : nextIndex.val = index.val+1 := by simpa using addition.2.1
      have same : flow = .cont (after,values.set index value,nextIndex) :=
        (Result.ok.inj tail).symm
      rw [same]
      refine ⟨within,successor,?_⟩
      intro query
      rw [entry_set]
      split_ifs with selected
      · exact columnMeaning ctx index within value after called
      · rfl
  · have same : flow = .done (.Ok values,ctx) := by
      simpa only [if_neg inside,Result.ok.injEq] using actual.symm
    rw [same]
    intro output same
    exact ⟨by scalar_tac,(core.result.Result.Ok.inj same).symm⟩

private theorem fill_successful (size : Usize) (meaning : Fin size.val → ℚ)
    (column : Context → Usize → Result (core.result.Result (Register 160#usize) Refusal × Context))
    (columnMeaning : ∀ ctx index (inside : index.val < size.val) output next,
      column ctx index = ok (.Ok output,next) →
        (natDenote output : ℚ) = meaning ⟨index.val,inside⟩)
    (ctx : Context) (initial output : Values size) (next : Context)
    (actual : loop (fun (context,values,index) => fillBody size column context values index)
      (ctx,initial,0#usize) = ok (.Ok output,next)) :
    ∀ index, (natDenote (entry output index) : ℚ) = meaning index := by
  let inv := fun state : State size => state.2.2.val ≤ size.val ∧
    ∀ query : Fin size.val, query.val < state.2.2.val →
      (natDenote (entry state.2.1 query) : ℚ) = meaning query
  let post := fun returned : Returned size => ∀ result after,
    returned = (.Ok result,after) →
      ∀ query, (natDenote (entry result query) : ℚ) = meaning query
  have checked : post (.Ok output,next) := LoopFacts.successful
    (fun (context,values,index) => fillBody size column context values index)
    inv (fun state => size.val-state.2.2.val) post
    (by
      rintro ⟨context,values,index⟩ ⟨after,nextValues,nextIndex⟩ ⟨bound,priorValues⟩ called
      obtain ⟨within,advanced,updated⟩ :=
        fill_body_successful size meaning column columnMeaning context values index
          (.cont (after,nextValues,nextIndex)) called
      change index.val ≤ size.val at bound
      change nextIndex.val = index.val+1 at advanced
      change ∀ query : Fin size.val, query.val < index.val →
        (natDenote (entry values query) : ℚ) = meaning query at priorValues
      refine ⟨⟨?_,?_⟩,?_⟩
      · change nextIndex.val ≤ size.val
        omega
      · intro query before
        change query.val < nextIndex.val at before
        change (natDenote (entry nextValues query) : ℚ) = meaning query
        rw [updated query]
        split_ifs with selected
        · have same : (⟨index.val,within⟩ : Fin size.val) = query := Fin.ext selected.symm
          rw [same]
        · apply priorValues query
          omega
      · change size.val-nextIndex.val < size.val-index.val
        omega)
    (by
      rintro ⟨context,values,index⟩ returned ⟨bound,priorValues⟩ called result after same
      subst returned
      obtain ⟨finished,unchanged⟩ :=
        fill_body_successful size meaning column columnMeaning context values index
          (.done (.Ok result,after)) called result rfl
      change index.val ≤ size.val at bound
      change ∀ query : Fin size.val, query.val < index.val →
        (natDenote (entry values query) : ℚ) = meaning query at priorValues
      intro query
      rw [unchanged]
      exact priorValues query (by omega))
    (ctx,initial,0#usize)
    (by
      refine ⟨Nat.zero_le _,?_⟩
      intro query impossible
      change query.val < 0 at impossible
      omega)
    (.Ok output,next) actual
  exact checked output next rfl

theorem factors_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (output : Values 14#usize) (next : Context)
    (actual : kernel.mode_factors ctx chart n = ok (.Ok output,next)) :
    ∀ index : Fin 14, (natDenote (entry output index) : ℚ) =
      ChartAlgebra.factor (chartOfWords chart.fractional chart.«parameters») mode index := by
  unfold kernel.mode_factors kernel.mode_factors_loop at actual
  change loop (fun ((context,values,index) : State 14#usize) => fillBody 14#usize
    (fun context index => kernel.factor context chart n index) context values index)
    _ = ok (core.result.Result.Ok output,next) at actual
  apply fill_successful 14#usize _ (fun context index => kernel.factor context chart n index) _ ctx _ output next actual
  intro context index inside result after called
  have word : MomentCalls.indexWord (⟨index.val,inside⟩ : Fin 14) (by decide) = index := by
    apply UScalar.eq_imp
    rfl
  rw [← word] at called
  exact PhysicalFactors.factor_successful context chart mode n wave _ result after called

theorem weights_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (output : Values 4#usize) (next : Context)
    (actual : kernel.mode_weights ctx chart n = ok (.Ok output,next)) :
    ∀ index : Fin 4, (natDenote (entry output index) : ℚ) =
      ChartAlgebra.weight (chartOfWords chart.fractional chart.«parameters») mode index := by
  unfold kernel.mode_weights kernel.mode_weights_loop at actual
  change loop (fun ((context,values,index) : State 4#usize) => fillBody 4#usize
    (fun context index => kernel.weight context chart n index) context values index)
    _ = ok (core.result.Result.Ok output,next) at actual
  apply fill_successful 4#usize _ (fun context index => kernel.weight context chart n index) _ ctx _ output next actual
  intro context index inside result after called
  have word : MomentCalls.indexWord (⟨index.val,inside⟩ : Fin 4) (by decide) = index := by
    apply UScalar.eq_imp
    rfl
  rw [← word] at called
  exact Factors.weight_successful context chart mode n wave _ result after called

theorem energy_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (output : Values 4#usize) (next : Context)
    (actual : kernel.mode_energy_weights ctx chart n = ok (.Ok output,next)) :
    ∀ index : Fin 4, (natDenote (entry output index) : ℚ) =
      ChartAlgebra.energyWeight (chartOfWords chart.fractional chart.«parameters») mode index := by
  unfold kernel.mode_energy_weights kernel.mode_energy_weights_loop at actual
  change loop (fun ((context,values,index) : State 4#usize) => fillBody 4#usize
    (fun context index => kernel.energy_weight context chart n index) context values index)
    _ = ok (core.result.Result.Ok output,next) at actual
  apply fill_successful 4#usize _ (fun context index => kernel.energy_weight context chart n index) _ ctx _ output next actual
  intro context index inside result after called
  have word : MomentCalls.indexWord (⟨index.val,inside⟩ : Fin 4) (by decide) = index := by
    apply UScalar.eq_imp
    rfl
  rw [← word] at called
  exact EnergyFactors.energy_weight_successful context chart mode n wave _ result after called

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors
