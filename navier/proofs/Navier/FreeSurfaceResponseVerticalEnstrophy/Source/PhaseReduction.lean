import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Exact signed accumulation through the two emitted Gram reduction loops. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open SharedArithmetic
open free_surface.response.residual.arithmetic
open free_surface.response.vertical_enstrophy
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private abbrev Calc (α : Type) := core.result.Result α Capacity
private abbrev Form := Integer 140#usize
private abbrev Coordinate := Integer 67#usize
private abbrev State := Form × Usize
private abbrev Flow := ControlFlow State (Calc Form)

private def prefixSum (term : Fin 8 → ℤ) (count : ℕ) : ℤ :=
  ∑ index ∈ Finset.univ.filter (fun index : Fin 8 => index.val < count), term index

private theorem prefix_succ (term : Fin 8 → ℤ) (index : ℕ) (inside : index < 8) :
    prefixSum term (index + 1) = prefixSum term index + term ⟨index, inside⟩ := by
  let current : Fin 8 := ⟨index, inside⟩
  have prefixSet : Finset.univ.filter (fun item : Fin 8 => item.val < index + 1) =
      insert current (Finset.univ.filter (fun item : Fin 8 => item.val < index)) := by
    ext item
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, current]
    omega
  have fresh : current ∉ Finset.univ.filter (fun item : Fin 8 => item.val < index) := by
    simp [current]
  rw [prefixSum, prefixSet, Finset.sum_insert fresh, prefixSum, add_comm]

private def ActiveStep (term : Fin 8 → ℤ) (before : Form) (index : Fin 8) (flow : Flow) : Prop :=
  match flow with
  | .done _ => False
  | .cont (after, next) =>
    next.val = index.val + 1 ∧ intDenote after = intDenote before + term index

private theorem next_index (index : Usize) (bounded : index.val < 8) :
    ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  obtain ⟨next, called, value⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  exact ⟨next, called, value⟩

private theorem fold_successful (body : State → Result Flow) (order : Usize)
    (bounded : order.val ≤ 8) (term : Fin 8 → ℤ)
    (advances : ∀ before index (active : index.val < order.val) flow,
      (∀ error : Capacity, flow ≠ .done (.Err error)) →
      body (before, index) = ok flow →
        ActiveStep term before ⟨index.val, active.trans_le bounded⟩ flow)
    (finishes : ∀ before index, ¬index < order →
      body (before, index) = ok (.done (.Ok before)))
    (initial output : Form) (actual : loop body (initial, 0#usize) = ok (.Ok output)) :
    intDenote output = intDenote initial + prefixSum term order.val := by
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := body)
    (invariant := fun (before, index) => index.val ≤ order.val ∧
      intDenote before = intDenote initial + prefixSum term index.val)
    (measure := fun state => order.val - state.2.val)
    (post := fun returned => match returned with
      | .Err _ => True
      | .Ok after => intDenote after = intDenote initial + prefixSum term order.val)
    ?_ ?_ (initial, 0#usize) ?_ (.Ok output) actual
  · rintro ⟨before, index⟩ ⟨after, next⟩ ⟨within, prior⟩ called
    by_cases active : index.val < order.val
    · obtain ⟨advanced, added⟩ := advances before index active (.cont (after, next)) (by simp) called
      change next.val = index.val + 1 at advanced
      change (next.val ≤ order.val ∧ intDenote after = intDenote initial + prefixSum term next.val) ∧
        order.val - next.val < order.val - index.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [added, prior, advanced, prefix_succ term _ (active.trans_le bounded), add_assoc]
    · rw [finishes before index (by scalar_tac)] at called
      cases called
  · rintro ⟨before, index⟩ returned ⟨within, prior⟩ called
    cases returned with
    | Err _ => trivial
    | Ok after =>
      by_cases active : index.val < order.val
      · exact False.elim (advances before index active (.done (.Ok after)) (by simp) called)
      · have endIndex : index.val = order.val := by omega
        rw [finishes before index (by scalar_tac)] at called
        cases called
        simpa only [endIndex] using prior
  · exact ⟨Nat.zero_le _, by simp [prefixSum]⟩

local macro "checked_step " first:term " as " value:ident ", " called:ident " at " actual:ident " excluding " forbidden:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have hasValue : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
         exact False.elim ($forbidden error ($actual).symm)
     obtain ⟨$value, replyValue⟩ := hasValue
     rw [replyValue] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private def gramRowTerm (coordinate : Coordinate) (coefficients : Array Coordinate 8#usize)
    (gramRow : Array I64 8#usize) (j : Fin 8) : ℤ :=
  intDenote coordinate * intDenote (entry coefficients j) * (entry gramRow j).val

private theorem gram_row_active (coordinate : Coordinate) (coefficients : Array Coordinate 8#usize)
    (gramRow : Array I64 8#usize) (order : Usize) (bounded : order.val ≤ 8)
    (before : Form) (j : Usize) (inside : j.val < order.val) (flow : Flow)
    (notError : ∀ error : Capacity, flow ≠ .done (.Err error))
    (actual : kernel.accumulate_gram_row_loop.body coordinate coefficients gramRow order before j = ok flow) :
    ActiveStep (gramRowTerm coordinate coefficients gramRow) before ⟨j.val, inside.trans_le bounded⟩ flow := by
  have within := inside.trans_le bounded
  let factor := entry gramRow ⟨j.val, within⟩
  let coefficient := entry coefficients ⟨j.val, within⟩
  have active : j < order := by scalar_tac
  obtain ⟨next, advanced, nextValue⟩ := next_index j within
  simp only [kernel.accumulate_gram_row_loop.body, if_pos active, entry_call gramRow j within,
    bind_tc_ok] at actual
  by_cases zero : factor = 0#i64
  · have skipped : ¬(factor != 0#i64) := by simp [zero]
    rw [if_neg skipped, advanced, bind_tc_ok] at actual
    cases actual
    have zeroValue : (entry gramRow (⟨j.val, within⟩ : Fin 8)).val = 0 := by
      change factor.val = 0
      rw [zero]
      rfl
    exact ⟨nextValue, by simp [gramRowTerm, zeroValue]⟩
  · have nonzero : factor != 0#i64 := by simp [zero]
    rw [if_pos nonzero, entry_call coefficients j within, bind_tc_ok] at actual
    checked_step (Integer.multiply 140#usize coordinate coefficient) as product, productCall at actual excluding notError
    obtain ⟨absolute, absoluteCall, absoluteValue⟩ := spec_imp_exists (unsigned_abs64_spec factor)
    rw [absoluteCall, bind_tc_ok] at actual
    checked_step (Integer.scale_word product absolute) as term, termCall at actual excluding notError
    have productValue := signed_multiply_successful _ _ _ _ productCall
    have termValue := scale_word_successful _ _ _ termCall
    by_cases negative : factor < 0#i64
    · rw [if_pos negative] at actual
      checked_step (Integer.subtract before term) as after, afterCall at actual excluding notError
      rw [advanced, bind_tc_ok] at actual
      have subtracted := signed_subtract_successful _ _ _ afterCall
      have absoluteInt : (absolute.val : ℤ) = -factor.val := by
        rw [absoluteValue, Int.natCast_natAbs, abs_of_neg (by scalar_tac)]
      cases actual
      refine ⟨nextValue, ?_⟩
      change intDenote after = intDenote before + intDenote coordinate * intDenote coefficient * factor.val
      rw [subtracted, termValue, productValue, absoluteInt]
      ring
    · rw [if_neg negative] at actual
      checked_step (Integer.add before term) as after, afterCall at actual excluding notError
      rw [advanced, bind_tc_ok] at actual
      have added := signed_add_successful _ _ _ afterCall
      have absoluteInt : (absolute.val : ℤ) = factor.val := by
        rw [absoluteValue, Int.natCast_natAbs, abs_of_nonneg (by scalar_tac)]
      cases actual
      change next.val = j.val + 1 ∧
        intDenote after = intDenote before + intDenote coordinate * intDenote coefficient * factor.val
      exact ⟨nextValue, by rw [added, termValue, productValue, absoluteInt]⟩

private theorem gram_row_successful (coordinate : Coordinate) (coefficients : Array Coordinate 8#usize)
    (gramRow : Array I64 8#usize) (order : Usize) (bounded : order.val ≤ 8)
    (before output : Form)
    (actual : kernel.accumulate_gram_row before coordinate coefficients gramRow order = ok (.Ok output)) :
    intDenote output = intDenote before +
      prefixSum (gramRowTerm coordinate coefficients gramRow) order.val := by
  unfold kernel.accumulate_gram_row kernel.accumulate_gram_row_loop at actual
  refine fold_successful
    (fun (sum, j) => kernel.accumulate_gram_row_loop.body coordinate coefficients gramRow order sum j)
    order bounded (gramRowTerm coordinate coefficients gramRow)
    (gram_row_active coordinate coefficients gramRow order bounded) ?_ before output actual
  intro sum j inactive
  simp [kernel.accumulate_gram_row_loop.body, inactive]

private theorem phase_row_active (order : Usize) (bounded : order.val ≤ 8)
    (gram : Array (Array I64 8#usize) 8#usize) (coefficients : Array Coordinate 8#usize)
    (before : Form) (i : Usize) (inside : i.val < order.val) (flow : Flow)
    (notError : ∀ error : Capacity, flow ≠ .done (.Err error))
    (actual : kernel.phase_form_loop.body order gram coefficients before i = ok flow) :
    ActiveStep (fun p => prefixSum (gramRowTerm (entry coefficients p) coefficients (entry gram p)) order.val)
      before ⟨i.val, inside.trans_le bounded⟩ flow := by
  have within := inside.trans_le bounded
  let coefficient := entry coefficients ⟨i.val, within⟩
  let gramRow := entry gram ⟨i.val, within⟩
  have active : i < order := by scalar_tac
  simp only [kernel.phase_form_loop.body, if_pos active, entry_call coefficients i within,
    entry_call gram i within, bind_tc_ok] at actual
  checked_step (kernel.accumulate_gram_row before coefficient coefficients gramRow order) as after, afterCall at actual excluding notError
  obtain ⟨next, advanced, nextValue⟩ := next_index i within
  rw [advanced, bind_tc_ok] at actual
  cases actual
  exact ⟨nextValue, gram_row_successful coefficient coefficients gramRow order bounded before after afterCall⟩

theorem phase_form_loop_successful (order : Usize) (bounded : order.val ≤ 8)
    (gram : Array (Array I64 8#usize) 8#usize) (coefficients : Array (Integer 67#usize) 8#usize)
    (output : Integer 140#usize)
    (actual : kernel.phase_form_loop order gram coefficients (Integer.ZERO 140#usize) 0#usize =
      ok (.Ok output)) :
    let active := Finset.univ.filter (fun i : Fin 8 => i.val < order.val)
    intDenote output = ∑ i ∈ active, ∑ j ∈ active,
      intDenote (entry coefficients i) * intDenote (entry coefficients j) * (entry (entry gram i) j).val := by
  unfold kernel.phase_form_loop at actual
  have exactForm := fold_successful
    (fun (sum, i) => kernel.phase_form_loop.body order gram coefficients sum i)
    order bounded (fun p => prefixSum (gramRowTerm (entry coefficients p) coefficients (entry gram p)) order.val)
    (phase_row_active order bounded gram coefficients)
    (by intro sum i inactive; simp [kernel.phase_form_loop.body, inactive])
    (Integer.ZERO 140#usize) output actual
  simpa only [zero_value, zero_add, prefixSum, gramRowTerm] using exactForm

end Navier.FreeSurfaceResponseVerticalEnstrophy.Source
