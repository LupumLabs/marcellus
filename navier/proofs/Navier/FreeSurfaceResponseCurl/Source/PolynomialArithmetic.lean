import Navier.FreeSurfaceResponseCurl.Captured
import Navier.FreeSurfaceResponseCurl.Source.ShapeFactor
import Navier.FreeSurfaceResponseCurl.Source.TimeInterpolation
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! Exact polynomial places from the actual checked shape and interpolation loops. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponseDetail (Sector shape spatial sectorSource sectorStage decoded cellValue)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts (successful)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open Navier.FreeSurfaceResponseVerticalEnstrophy (amplitude cellValue_weights)
open Navier.FreeSurfaceResponseVerticalEnstrophy.Source (TimeMeaning weightAt)
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.residual.arithmetic
open free_surface.response.words (RowWords)
open free_surface.response.vertical_enstrophy.kernel (CellInterpolation)
open free_surface.response.vorticity
open SharedArithmetic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

noncomputable section

private abbrev Place := Integer 68#usize
private abbrev Places := Array Place 10#usize
private abbrev Flow := ControlFlow (Places × Usize) (core.result.Result Places Capacity)

private def placeValue (place : Place) : ℝ := (intDenote place : ℝ) / 2520

private theorem advance_index (index : Usize) (bounded : index.val < 10) :
    ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  obtain ⟨next, called, value⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  exact ⟨next, called, value⟩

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
         simp! [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
         exact False.elim ($forbidden error ($actual).symm)
     obtain ⟨$value, replyValue⟩ := hasValue
     rw [replyValue] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private def shapePlace (polynomial : Places) (coordinate : Place) (index : Fin 8)
    (transverse : Bool) (power : Fin 10) : ℝ :=
  placeValue (entry polynomial power) +
    (intDenote coordinate : ℝ) * (shape (shapeSector transverse) index).coeff power.val

private theorem add_shape_active (polynomial : Places) (coordinate : Place)
    (index : Usize) (transverse : Bool) (indexBound : index.val < 8)
    (result : Places) (power : Usize) (inside : power.val < 10) (flow : Flow)
    (notError : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.add_shape_loop.body polynomial coordinate index transverse result power = ok flow) :
    ∃ value next, flow = .cont (result.set power value, next) ∧ next.val = power.val + 1 ∧
      placeValue value = shapePlace polynomial coordinate ⟨index.val, indexBound⟩ transverse ⟨power.val, inside⟩ := by
  have active : power < 10#usize := inside
  simp only [kernel.add_shape_loop.body, powers_call, bind_tc_ok, if_pos active] at actual
  checked_step (kernel.shape_factor index power transverse) as factor, factorCall at actual excluding notError
  checked_step (kernel.signed_scale coordinate factor) as term, termCall at actual excluding notError
  rw [entry_call polynomial power inside, bind_tc_ok] at actual
  let before := entry polynomial (⟨power.val, inside⟩ : Fin 10)
  checked_step (Integer.add before term) as value, addCall at actual excluding notError
  obtain ⟨next, nextCall, nextValue⟩ := advance_index power inside
  simp only [update_call result power inside value, nextCall, bind_tc_ok] at actual
  refine ⟨value, next, (Result.ok.inj actual).symm, nextValue, ?_⟩
  have valueInt := signed_add_successful _ _ _ addCall
  rw [signed_scale_successful _ _ _ termCall] at valueInt
  have valueReal : (intDenote value : ℝ) = (intDenote before : ℝ) + (intDenote coordinate : ℝ) * factor.val := by
    exact_mod_cast valueInt
  unfold shapePlace placeValue
  rw [valueReal, add_div, mul_div_assoc, shape_factor_successful index power indexBound transverse factor factorCall]

private theorem add_shape_successful (polynomial : Places) (coordinate : Place)
    (index : Usize) (transverse : Bool) (indexBound : index.val < 8) (output : Places)
    (actual : kernel.add_shape polynomial coordinate index transverse = ok (.Ok output)) :
    ∀ power : Fin 10, placeValue (entry output power) =
      shapePlace polynomial coordinate ⟨index.val, indexBound⟩ transverse power := by
  let expected := shapePlace polynomial coordinate ⟨index.val, indexBound⟩ transverse
  unfold kernel.add_shape kernel.add_shape_loop at actual
  refine successful
    (body := fun (result, power) => kernel.add_shape_loop.body polynomial coordinate index transverse result power)
    (invariant := fun (result, power) => ∀ p : Fin 10, p.val < power.val → placeValue (entry result p) = expected p)
    (measure := fun state => 10 - state.2.val)
    (post := fun result => match result with
      | .Err _ => True
      | .Ok after => ∀ p : Fin 10, placeValue (entry after p) = expected p)
    ?_ ?_ (_, 0#usize) ?_ (.Ok output) actual
  · rintro ⟨result, power⟩ ⟨after, finish⟩ prior called
    by_cases active : power.val < 10
    · obtain ⟨value, next, step, nextValue, entryValue⟩ :=
        add_shape_active polynomial coordinate index transverse indexBound result power active
          (.cont (after, finish)) (by simp) called
      cases step
      change (∀ p : Fin 10, p.val < finish.val → placeValue (entry (result.set power value) p) = expected p) ∧
        10 - finish.val < 10 - power.val
      refine ⟨?_, by omega⟩
      intro p visited
      rw [entry_set]
      by_cases same : p.val = power.val
      · rw [if_pos same, show p = ⟨power.val, active⟩ from Fin.ext same]
        exact entryValue
      · rw [if_neg same]
        exact prior p (by omega)
    · simp only [kernel.add_shape_loop.body, powers_call, bind_tc_ok,
        if_neg (show ¬power < 10#usize from active)] at called
      cases called
  · rintro ⟨result, power⟩ returned prior called
    cases returned with
    | Err _ => trivial
    | Ok after =>
      by_cases active : power.val < 10
      · obtain ⟨_, _, step, _, _⟩ := add_shape_active polynomial coordinate index transverse indexBound result power active
          (.done (.Ok after)) (by simp) called
        cases step
      · simp only [kernel.add_shape_loop.body, powers_call, bind_tc_ok,
          if_neg (show ¬power < 10#usize from active)] at called
        cases called
        intro p
        exact prior p (by have := p.isLt; omega)
  · intro p impossible
    exact False.elim (Nat.not_lt_zero _ impossible)

private def vertexWords (row : RowWords) (sector : Sector) (index : Fin 8) : Array U64 3#usize :=
  Array.make 3#usize [entry (sectorSource row sector) index, entry (sectorStage row 0 sector) index,
    entry (sectorStage row 1 sector) index]

private theorem vertices_call (row : RowWords) (index : Usize) (transverse : Bool)
    (inside : index.val < 8) :
    kernel.vertices row index transverse = ok (vertexWords row (shapeSector transverse) ⟨index.val, inside⟩) := by
  cases transverse with
  | false =>
    simp only [kernel.vertices, vertexWords, shapeSector, Bool.false_eq_true, if_false, sectorSource,
      sectorStage, entry_call row.source_poloidal index inside, bind_tc_ok,
      entry_call row.stage_poloidal 0#usize (by decide), entry_call row.stage_poloidal 1#usize (by decide)]
    erw [entry_call (entry row.stage_poloidal (0 : Fin 2)) index inside, bind_tc_ok,
      entry_call (entry row.stage_poloidal (1 : Fin 2)) index inside, bind_tc_ok]
    rfl
  | true =>
    simp only [kernel.vertices, vertexWords, shapeSector, if_true, sectorSource,
      sectorStage, entry_call row.source_transverse index inside, bind_tc_ok,
      entry_call row.stage_transverse 0#usize (by decide), entry_call row.stage_transverse 1#usize (by decide)]
    erw [entry_call (entry row.stage_transverse (0 : Fin 2)) index inside, bind_tc_ok,
      entry_call (entry row.stage_transverse (1 : Fin 2)) index inside, bind_tc_ok]
    rfl

private theorem vertex_weights_value (row : RowWords) (sector : Sector) (index : Fin 8) (theta : ℝ) :
    (∑ vertex : Fin 3, weightAt theta row.temporal.stages vertex *
      wordValue (entry (vertexWords row sector index) vertex).val) = cellValue row sector index theta := by
  rw [Fin.sum_univ_three, cellValue_weights]
  have source : wordValue (entry (vertexWords row sector index) (0 : Fin 3)).val =
      decoded (sectorSource row sector) index := rfl
  have first : wordValue (entry (vertexWords row sector index) (1 : Fin 3)).val =
      decoded (sectorStage row 0 sector) index := rfl
  have last : wordValue (entry (vertexWords row sector index) (2 : Fin 3)).val =
      decoded (sectorStage row 1 sector) index := rfl
  change weightAt theta row.temporal.stages 0 * wordValue (entry (vertexWords row sector index) (0 : Fin 3)).val +
    weightAt theta row.temporal.stages 1 * wordValue (entry (vertexWords row sector index) (1 : Fin 3)).val +
    weightAt theta row.temporal.stages 2 * wordValue (entry (vertexWords row sector index) (2 : Fin 3)).val = _
  rw [source, first, last]
  by_cases euler : row.temporal.stages.val = 1
  · simp [weightAt, euler]
  · simp [weightAt, euler]
    ring

private def phaseScale (weights : CellInterpolation) : ℝ :=
  (2 : ℝ) ^ ((-1074 : ℤ) - weights.fractional_bits.val)

private def phaseTerm (row : RowWords) (sector : Sector) (theta : ℝ) (power : Fin 10) (index : Fin 8) : ℝ :=
  cellValue row sector index theta * (shape sector index).coeff power.val

private def phaseBody (row : RowWords) (weights : CellInterpolation) (transverse : Bool)
    (order : Usize) (state : Places × Usize) : Result Flow :=
  kernel.phase_polynomial_loop.body row.«parameters» row.integer_wave row.order row.temporal row.equation
    row.phase row.stage row.start row.duration row.stage_times row.source_poloidal row.source_transverse
    row.source_height row.stage_poloidal row.stage_transverse row.stage_height row.original_load
    weights transverse order state.1 state.2

private theorem phase_active (row : RowWords) (transverse : Bool) (order : Usize) (bounded : order.val ≤ 8)
    (weights : CellInterpolation) (time : CellLocalTime) (timeMeaning : TimeMeaning time row.temporal.stages weights)
    (before : Places) (index : Usize) (active : index.val < order.val) (flow : Flow)
    (notError : ∀ error, flow ≠ .done (.Err error))
    (actual : phaseBody row weights transverse order (before, index) = ok flow) :
    ∃ after next, flow = .cont (after, next) ∧ next.val = index.val + 1 ∧
      ∀ power : Fin 10, placeValue (entry after power) * phaseScale weights =
        placeValue (entry before power) * phaseScale weights +
          phaseTerm row (shapeSector transverse) (wordValue time.bits.val) power ⟨index.val, active.trans_le bounded⟩ := by
  have inside := active.trans_le bounded
  have activeWord : index < order := active
  simp only [phaseBody, kernel.phase_polynomial_loop.body, if_pos activeWord] at actual
  obtain ⟨vertices, vertexCall, actual⟩ := bind_success (kernel.vertices row index transverse) _ _ actual
  have verticesEq : vertices = vertexWords row (shapeSector transverse) ⟨index.val, inside⟩ :=
    Result.ok.inj (vertexCall.symm.trans (vertices_call row index transverse inside))
  subst vertices
  let vertexArray := vertexWords row (shapeSector transverse) ⟨index.val, inside⟩
  checked_step (CellInterpolation.at weights vertexArray kernel.COEFFICIENT_EXPONENT)
    as coordinate, interpolateCall at actual excluding notError
  checked_step (Integer.widen 68#usize coordinate) as wide, widenCall at actual excluding notError
  checked_step (kernel.add_shape before wide index transverse) as after, shapeCall at actual excluding notError
  obtain ⟨next, nextCall, nextValue⟩ := advance_index index (by omega)
  rw [nextCall, bind_tc_ok] at actual
  refine ⟨after, next, (Result.ok.inj actual).symm, nextValue, ?_⟩
  have exponentValue : kernel.COEFFICIENT_EXPONENT.val = -1074 := by
    unfold kernel.COEFFICIENT_EXPONENT
    rfl
  have coordinateValue := TimeInterpolation.interpolate_successful vertexArray kernel.COEFFICIENT_EXPONENT
    weights time row.temporal.stages timeMeaning coordinate interpolateCall
  rw [exponentValue, vertex_weights_value] at coordinateValue
  have wideValue : (intDenote wide : ℝ) * phaseScale weights =
    cellValue row (shapeSector transverse) ⟨index.val, inside⟩ (wordValue time.bits.val) := by
    simpa only [phaseScale, widen_successful _ _ _ widenCall] using coordinateValue
  intro power
  rw [add_shape_successful before wide index transverse inside after shapeCall power]
  unfold shapePlace phaseTerm
  rw [add_mul, mul_right_comm _ _ (phaseScale weights), wideValue]

private def prefixSum (term : Fin 8 → ℝ) (count : ℕ) : ℝ :=
  ∑ item ∈ Finset.univ.filter (fun item : Fin 8 => item.val < count), term item

private theorem prefix_succ (term : Fin 8 → ℝ) (index : ℕ) (inside : index < 8) :
    prefixSum term (index + 1) = prefixSum term index + term ⟨index, inside⟩ := by
  let current : Fin 8 := ⟨index, inside⟩
  have split : Finset.univ.filter (fun item : Fin 8 => item.val < index + 1) =
      insert current (Finset.univ.filter (fun item : Fin 8 => item.val < index)) := by
    ext item
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, current]
    omega
  have fresh : current ∉ Finset.univ.filter (fun item : Fin 8 => item.val < index) := by simp [current]
  rw [prefixSum, split, Finset.sum_insert fresh, prefixSum, add_comm]

private def emptyPlaces : Places := Array.repeat 10#usize (Integer.ZERO 68#usize)

private theorem phase_fold_successful (row : RowWords) (transverse : Bool) (order : Usize) (bounded : order.val ≤ 8)
    (weights : CellInterpolation) (time : CellLocalTime) (meaningTime : TimeMeaning time row.temporal.stages weights)
    (output : Places)
    (actual : loop (phaseBody row weights transverse order) (emptyPlaces, 0#usize) = ok (.Ok output)) :
    ∀ power : Fin 10, placeValue (entry output power) * phaseScale weights =
      prefixSum (phaseTerm row (shapeSector transverse) (wordValue time.bits.val) power) order.val := by
  let term := phaseTerm row (shapeSector transverse) (wordValue time.bits.val)
  refine successful
    (body := phaseBody row weights transverse order)
    (invariant := fun (places, index) => index.val ≤ order.val ∧ ∀ power : Fin 10,
      placeValue (entry places power) * phaseScale weights = prefixSum (term power) index.val)
    (measure := fun state => order.val - state.2.val)
    (post := fun result => match result with
      | .Err _ => True
      | .Ok places => ∀ power : Fin 10,
        placeValue (entry places power) * phaseScale weights = prefixSum (term power) order.val)
    ?_ ?_ (emptyPlaces, 0#usize) ?_ (.Ok output) actual
  · rintro ⟨places, index⟩ ⟨after, next⟩ ⟨_, prior⟩ called
    by_cases active : index.val < order.val
    · obtain ⟨update, finish, continued, nextValue, step⟩ := phase_active row transverse order bounded
        weights time meaningTime places index active (.cont (after, next)) (by simp) called
      cases continued
      change ((next.val ≤ order.val) ∧ ∀ power : Fin 10,
        placeValue (entry after power) * phaseScale weights = prefixSum (term power) next.val) ∧
          order.val - next.val < order.val - index.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro power
      rw [step power, prior power, nextValue, prefix_succ (term power) index.val (active.trans_le bounded)]
    · simp only [phaseBody, kernel.phase_polynomial_loop.body,
        if_neg (show ¬index < order from active)] at called
      cases called
  · rintro ⟨places, index⟩ returned ⟨within, prior⟩ called
    cases returned with
    | Err _ => trivial
    | Ok after =>
      by_cases active : index.val < order.val
      · obtain ⟨_, _, impossible, _, _⟩ := phase_active row transverse order bounded
          weights time meaningTime places index active (.done (.Ok after)) (by simp) called
        cases impossible
      · have endIndex : index.val = order.val := by omega
        simp only [phaseBody, kernel.phase_polynomial_loop.body,
          if_neg (show ¬index < order from active)] at called
        cases called
        simpa only [endIndex] using prior
  · refine ⟨Nat.zero_le _, ?_⟩
    intro power
    simp [emptyPlaces, placeValue, zero_value, prefixSum]

private theorem phase_polynomial_call (row : RowWords) (weights : CellInterpolation) (transverse : Bool) :
    kernel.phase_polynomial row weights transverse =
      loop (phaseBody row weights transverse (entry row.order (shapeSector transverse).index)) (emptyPlaces, 0#usize) := by
  cases transverse with
  | false =>
    simp only [kernel.phase_polynomial, Bool.false_eq_true, if_false, bind_tc_ok,
      entry_call row.order 0#usize (by decide)]
    unfold kernel.phase_polynomial_loop phaseBody emptyPlaces Integer.ZERO reference.Register.ZERO
    rfl
  | true =>
    simp only [kernel.phase_polynomial, if_true, bind_tc_ok, entry_call row.order 1#usize (by decide)]
    unfold kernel.phase_polynomial_loop phaseBody emptyPlaces Integer.ZERO reference.Register.ZERO
    rfl

private theorem row_polynomial_coeff (row : RowWords) (sector : Sector) (theta : ℝ) (power : Fin 10) :
    (rowPolynomial sector row theta).coeff power.val =
      prefixSum (phaseTerm row sector theta power) (entry row.order sector.index).val := by
  rw [rowPolynomial, spatial, Polynomial.finsetSum_coeff, prefixSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro shapeIndex _
  by_cases active : shapeIndex.val < (entry row.order sector.index).val <;>
    simp [amplitude, phaseTerm, Polynomial.coeff_smul, smul_eq_mul, active]

/-- Every returned coefficient uses the original receipt vertices and active
vertical prefix, with the exact binary64 time and cleared shape denominator. -/
theorem phase_polynomial_successful (row : RowWords) (weights : CellInterpolation)
    (transverse : Bool) (time : CellLocalTime)
    (bounded : (entry row.order (shapeSector transverse).index).val ≤ 8)
    (meaningTime : TimeMeaning time row.temporal.stages weights) (output : Places)
    (actual : kernel.phase_polynomial row weights transverse = ok (.Ok output)) :
    ∀ power : Fin 10,
      (intDenote (entry output power) : ℝ) * (2 : ℝ) ^ ((-1074 : ℤ) - weights.fractional_bits.val) / 2520 =
        (rowPolynomial (shapeSector transverse) row (wordValue time.bits.val)).coeff power.val := by
  rw [phase_polynomial_call] at actual
  intro power
  rw [row_polynomial_coeff, ← phase_fold_successful row transverse _ bounded weights time meaningTime output actual power]
  unfold placeValue phaseScale
  ring

end
end Navier.FreeSurfaceResponseCurl.Source
