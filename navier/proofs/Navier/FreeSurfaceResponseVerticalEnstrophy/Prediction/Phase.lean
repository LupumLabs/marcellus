import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Source.Funs
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Ratio
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.PhaseArithmetic

/-! Exact endpoint register conversion and reuse of the captured Gram reduction. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophyPredictionSource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open Navier.FreeSurfaceResponseDetail (decoded)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open free_surface.response.residual.arithmetic
open free_surface.response.vertical_enstrophy
open Source.SharedArithmetic
open scoped BigOperators Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

noncomputable section

private abbrev Coordinates := Array (Integer 67#usize) 8#usize
private abbrev RowFlow := ControlFlow (Coordinates × Usize) (core.result.Result Coordinates Capacity)

private def ScaledPrefix (row : PhaseWords) (power : I32) (coefficients : Coordinates) (count : ℕ) : Prop :=
  ∀ i : Fin 8, i.val < count →
    (intDenote (entry coefficients i) : ℝ) * (2 : ℝ) ^ power.val = decoded row i

private def CoordinateStep (row : PhaseWords) (power : I32) (index : Usize) (flow : RowFlow) : Prop :=
  match flow with
  | .done (.Err _) => True
  | .done (.Ok _) => False
  | .cont (after, next) => next.val = index.val + 1 ∧ ScaledPrefix row power after next.val

private theorem scaled_word_value (word : U64) (exponent : I32) (coefficient : Integer 33#usize)
    (actual : kernel.scaled_coefficient word exponent = ok (.Ok coefficient)) :
    (intDenote coefficient : ℝ) * (2 : ℝ) ^ exponent.val = Navier.FreeSurfaceResponse.wordValue word.val := by
  have same : kernel.scaled_coefficient word exponent =
      NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.scaled_coefficient word exponent := by
    with_unfolding_all rfl
  rw [same] at actual
  exact Source.scaled_coefficient_successful word exponent coefficient actual

private theorem widened_value (owner : Integer 33#usize) (value : Integer 67#usize)
    (actual : Integer.widen 67#usize owner = ok (.Ok value)) : intDenote value = intDenote owner := by
  have same : Integer.widen 67#usize owner =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.widen 67#usize owner := by
    with_unfolding_all rfl
  rw [same] at actual
  exact Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.widen_successful _ _ _ actual

private theorem coordinate_step (row : PhaseWords) (order : Usize) (bounded : order.val ≤ 8)
    (exponent : I32) (coefficients : Coordinates) (index : Usize) (inside : index.val < order.val)
    (prior : ScaledPrefix row exponent coefficients index.val) (flow : RowFlow)
    (actual : kernel.endpoint.endpoint_coordinates_loop.body row order exponent coefficients index = ok flow) :
    CoordinateStep row exponent index flow := by
  have within := inside.trans_le bounded
  have active : index < order := by scalar_tac
  let i : Fin 8 := ⟨index.val, within⟩
  simp only [kernel.endpoint.endpoint_coordinates_loop.body, if_pos active, entry_call row index within,
    bind_tc_ok] at actual
  obtain ⟨packed, packedCall, actual⟩ := bind_success (kernel.scaled_coefficient (entry row i) exponent) _ _ actual
  cases packed with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at actual
    cases actual
    trivial
  | Ok coefficient =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
    obtain ⟨wide, wideCall, actual⟩ := bind_success (Integer.widen 67#usize coefficient) _ _ actual
    cases wide with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at actual
      cases actual
      trivial
    | Ok value =>
      simp only [bind_tc_ok, update_call coefficients index within value,
        add_one index within] at actual
      cases actual
      refine ⟨rfl, ?_⟩
      intro j visited
      change j.val < index.val + 1 at visited
      rw [entry_set]
      by_cases same : j.val = index.val
      · rw [if_pos same, widened_value coefficient value wideCall]
        have ij : j = i := Fin.ext same
        rw [ij]
        exact scaled_word_value _ exponent coefficient packedCall
      · rw [if_neg same]
        exact prior j (by omega)

private theorem coordinate_words (row : PhaseWords) (order : Usize) (bounded : order.val ≤ 8)
    (exponent : I32) (output : Coordinates)
    (actual : kernel.endpoint.endpoint_coordinates row order exponent = ok (.Ok output)) :
    ScaledPrefix row exponent output order.val := by
  unfold kernel.endpoint.endpoint_coordinates kernel.endpoint.endpoint_coordinates_loop at actual
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := fun (coefficients, index) =>
      kernel.endpoint.endpoint_coordinates_loop.body row order exponent coefficients index)
    (invariant := fun (coefficients, index) => index.val ≤ order.val ∧ ScaledPrefix row exponent coefficients index.val)
    (measure := fun state => order.val - state.2.val)
    (post := fun returned => match returned with
      | .Err _ => True
      | .Ok coefficients => ScaledPrefix row exponent coefficients order.val)
    ?_ ?_ (_, 0#usize) ?_ (.Ok output) actual
  · rintro ⟨coefficients, index⟩ ⟨after, next⟩ ⟨within, prior⟩ called
    by_cases inside : index.val < order.val
    · obtain ⟨advanced, produced⟩ := coordinate_step row order bounded exponent coefficients index inside
        prior (.cont (after, next)) called
      change next.val = index.val + 1 at advanced
      change (next.val ≤ order.val ∧ ScaledPrefix row exponent after next.val) ∧
        order.val - next.val < order.val - index.val
      exact ⟨⟨by omega, produced⟩, by omega⟩
    · simp only [kernel.endpoint.endpoint_coordinates_loop.body, if_neg (show ¬index < order from inside)] at called
      cases called
  · rintro ⟨coefficients, index⟩ returned ⟨within, prior⟩ called
    cases returned with
    | Err _ => trivial
    | Ok out =>
      by_cases inside : index.val < order.val
      · exact False.elim (coordinate_step row order bounded exponent coefficients index inside prior
          (.done (.Ok out)) called)
      · have atEnd : index.val = order.val := by omega
        simp only [kernel.endpoint.endpoint_coordinates_loop.body, if_neg (show ¬index < order from inside)] at called
        cases called
        simpa only [atEnd] using prior
  · exact ⟨Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem phase_form_successful (row : PhaseWords) (order : Usize) (bounded : order.val ≤ 8)
    (exponent : I32) (gram : Source.GramRegisters) (meaningGram : Source.GramMeaning order gram)
    (output : Source.PhaseForm)
    (actual : kernel.endpoint.phase_form row order exponent gram = ok (.Ok output)) :
    (intDenote output : ℝ) * (2 : ℝ) ^ (2 * exponent.val) = endpointGram row order := by
  unfold kernel.endpoint.phase_form at actual
  unwrap_checked (kernel.endpoint.endpoint_coordinates row order exponent) as coefficients, coordinates at actual
  have coefficientValue := coordinate_words row order bounded exponent coefficients coordinates
  have same : kernel.endpoint.phase_form_loop order gram coefficients (Integer.ZERO 140#usize) 0#usize =
      NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.phase_form_loop
        order gram coefficients
        (NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.ZERO 140#usize) 0#usize := by
    with_unfolding_all rfl
  rw [same] at actual
  have integerForm := Source.phase_form_loop_successful order bounded gram coefficients output actual
  have squareScale : (2 : ℝ) ^ (2 * exponent.val) =
      (2 : ℝ) ^ exponent.val * (2 : ℝ) ^ exponent.val := by
    rw [two_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [endpointGram, integerForm, squareScale]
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
end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
