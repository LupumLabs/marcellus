import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.GramArithmetic
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.PhaseReduction
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.TimeArithmetic

/-! Receipt vertices, active-order interpolation, and the exact source Gram form. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponseDetail (cellValue decoded sectorSource sectorStage)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.words (RowWords)
open free_surface.response.residual.arithmetic
open free_surface.response.vertical_enstrophy
open SharedArithmetic
open scoped BigOperators SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

private abbrev Coordinates := Array (Integer 67#usize) 8#usize
private abbrev RowFlow := ControlFlow (Coordinates × Usize) (core.result.Result Coordinates Capacity)

private def vertexWords (row : RowWords) (index : Fin 8) : Array U64 3#usize :=
  Array.make 3#usize [
    entry row.source_transverse index,
    entry (entry row.stage_transverse (0 : Fin 2)) index,
    entry (entry row.stage_transverse (1 : Fin 2)) index]

private theorem vertices_call (row : RowWords) (index : Usize) (inside : index.val < 8) :
    kernel.vertices row index = ok (vertexWords row ⟨index.val, inside⟩) := by
  simp only [kernel.vertices, entry_call row.source_transverse index inside, bind_tc_ok,
    entry_call row.stage_transverse 0#usize (by decide),
    entry_call row.stage_transverse 1#usize (by decide), vertexWords]
  erw [entry_call (entry row.stage_transverse (0 : Fin 2)) index inside, bind_tc_ok,
    entry_call (entry row.stage_transverse (1 : Fin 2)) index inside, bind_tc_ok]
  rfl

private theorem vertex_weights_value (row : RowWords) (i : Fin 8) (theta : ℝ) :
    (∑ vertex : Fin 3, weightAt theta row.temporal.stages vertex *
      wordValue (entry (vertexWords row i) ⟨vertex.val, vertex.isLt⟩).val) =
      cellValue row .transverse i theta := by
  rw [Fin.sum_univ_three, cellValue_weights]
  have old : wordValue (entry (vertexWords row i) (0 : Fin 3)).val =
      decoded (sectorSource row .transverse) i := rfl
  have first : wordValue (entry (vertexWords row i) (1 : Fin 3)).val =
      decoded (sectorStage row 0 .transverse) i := rfl
  have last : wordValue (entry (vertexWords row i) (2 : Fin 3)).val =
      decoded (sectorStage row 1 .transverse) i := rfl
  change weightAt theta row.temporal.stages 0 * wordValue (entry (vertexWords row i) (0 : Fin 3)).val +
    weightAt theta row.temporal.stages 1 * wordValue (entry (vertexWords row i) (1 : Fin 3)).val +
    weightAt theta row.temporal.stages 2 * wordValue (entry (vertexWords row i) (2 : Fin 3)).val = _
  rw [old, first, last]
  by_cases euler : row.temporal.stages.val = 1
  · simp [weightAt, euler]
  · simp [weightAt, euler]
    ring

private def InterpolatedPrefix (row : RowWords) (theta scale : ℝ) (coefficients : Coordinates)
    (count : ℕ) : Prop :=
  ∀ i : Fin 8, i.val < count →
    (intDenote (entry coefficients i) : ℝ) * scale = cellValue row .transverse i theta

private def InterpolateStep (row : RowWords) (theta scale : ℝ) (index : Usize) (flow : RowFlow) : Prop :=
  match flow with
  | .done (.Err _) => True
  | .done (.Ok _) => False
  | .cont (after, next) =>
    next.val = index.val + 1 ∧ InterpolatedPrefix row theta scale after next.val

private theorem interpolate_row_active (row : RowWords) (order : Usize) (bounded : order.val ≤ 8)
    (exponent : I32) (weights : kernel.TimeWeights) (time : CellLocalTime)
    (meaningTime : TimeMeaning time row.temporal.stages weights)
    (coefficients : Coordinates) (index : Usize) (inside : index.val < order.val)
    (prior : InterpolatedPrefix row (wordValue time.bits.val)
      ((2 : ℝ) ^ (exponent.val - weights.fractional_bits.val)) coefficients index.val)
    (flow : RowFlow)
    (actual : kernel.interpolate_row_loop.body row order exponent weights coefficients index = ok flow) :
    InterpolateStep row (wordValue time.bits.val) ((2 : ℝ) ^ (exponent.val - weights.fractional_bits.val))
      index flow := by
  have within := inside.trans_le bounded
  have active : index < order := by scalar_tac
  simp only [kernel.interpolate_row_loop.body, if_pos active, vertices_call row index within,
    bind_tc_ok] at actual
  obtain ⟨reply, called, actual⟩ :=
    bind_success (kernel.interpolate (vertexWords row ⟨index.val, within⟩) exponent weights) _ _ actual
  cases reply with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at actual
    cases actual
    trivial
  | Ok value =>
    obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    change next.val = index.val + 1 at nextValue
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      update_call coefficients index within value, advanced] at actual
    cases actual
    refine ⟨nextValue, ?_⟩
    intro i visited
    change i.val < next.val at visited
    rw [entry_set]
    by_cases same : i.val = index.val
    · rw [if_pos same]
      have equality : i = ⟨index.val, within⟩ := Fin.ext same
      rw [equality, ← vertex_weights_value]
      exact interpolate_successful _ exponent weights time row.temporal.stages meaningTime value called
    · rw [if_neg same]
      exact prior i (by omega)

private theorem interpolate_row_successful (row : RowWords) (order : Usize) (bounded : order.val ≤ 8)
    (exponent : I32) (weights : kernel.TimeWeights) (time : CellLocalTime)
    (meaningTime : TimeMeaning time row.temporal.stages weights) (output : Coordinates)
    (actual : kernel.interpolate_row row order exponent weights = ok (.Ok output)) :
    InterpolatedPrefix row (wordValue time.bits.val)
      ((2 : ℝ) ^ (exponent.val - weights.fractional_bits.val)) output order.val := by
  let theta := wordValue time.bits.val
  let scale := (2 : ℝ) ^ (exponent.val - weights.fractional_bits.val)
  unfold kernel.interpolate_row kernel.interpolate_row_loop at actual
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := fun (coefficients, index) => kernel.interpolate_row_loop.body row order exponent weights coefficients index)
    (invariant := fun (coefficients, index) =>
      index.val ≤ order.val ∧ InterpolatedPrefix row theta scale coefficients index.val)
    (measure := fun state => order.val - state.2.val)
    (post := fun returned => match returned with
      | .Err _ => True
      | .Ok coefficients => InterpolatedPrefix row theta scale coefficients order.val)
    ?_ ?_ (_, 0#usize) ?_ (.Ok output) actual
  · rintro ⟨coefficients, index⟩ ⟨after, next⟩ ⟨within, prior⟩ called
    by_cases inside : index.val < order.val
    · obtain ⟨advanced, produced⟩ := interpolate_row_active row order bounded exponent weights time
        meaningTime coefficients index inside prior (.cont (after, next)) called
      change next.val = index.val + 1 at advanced
      change (next.val ≤ order.val ∧ InterpolatedPrefix row theta scale after next.val) ∧
        order.val - next.val < order.val - index.val
      exact ⟨⟨by omega, produced⟩, by omega⟩
    · simp only [kernel.interpolate_row_loop.body, if_neg (show ¬index < order from inside)] at called
      cases called
  · rintro ⟨coefficients, index⟩ returned ⟨within, prior⟩ called
    cases returned with
    | Err _ => trivial
    | Ok out =>
      by_cases inside : index.val < order.val
      · exact False.elim (interpolate_row_active row order bounded exponent weights time meaningTime
          coefficients index inside prior (.done (.Ok out)) called)
      · have atEnd : index.val = order.val := by omega
        simp only [kernel.interpolate_row_loop.body, if_neg (show ¬index < order from inside)] at called
        cases called
        simpa only [atEnd] using prior
  · exact ⟨Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem phase_form_successful (row : RowWords) (order : Usize) (exponent : I32)
    (weights : kernel.TimeWeights) (gram : Gram) (time : CellLocalTime)
    (meaningTime : TimeMeaning time row.temporal.stages weights) (meaningGram : GramMeaning order gram)
    (rowOrder : order = entry row.order (1 : Fin 2)) (bounded : order.val ≤ 8)
    (output : Integer 140#usize)
    (actual : kernel.phase_form row order exponent weights gram = ok (.Ok output)) :
    (intDenote output : ℝ) * (2 : ℝ) ^ (2 * (exponent.val - weights.fractional_bits.val)) =
      phaseGramSum row (wordValue time.bits.val) := by
  unfold kernel.phase_form at actual
  unwrap_checked (kernel.interpolate_row row order exponent weights) as coefficients, interpolated at actual
  have coefficientValue := interpolate_row_successful row order bounded exponent weights time meaningTime
    coefficients interpolated
  have integerForm := phase_form_loop_successful order bounded gram coefficients output actual
  have squareScale : (2 : ℝ) ^ (2 * (exponent.val - weights.fractional_bits.val)) =
      (2 : ℝ) ^ (exponent.val - weights.fractional_bits.val) *
        (2 : ℝ) ^ (exponent.val - weights.fractional_bits.val) := by
    rw [two_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [phaseGramSum_active, ← rowOrder, integerForm, squareScale]
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have insideI := (Finset.mem_filter.mp hi).2
  have insideJ := (Finset.mem_filter.mp hj).2
  rw [meaningGram i j insideI insideJ, ← coefficientValue i insideI, ← coefficientValue j insideJ]
  ring

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Source
