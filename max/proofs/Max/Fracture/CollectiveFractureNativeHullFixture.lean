import Max.Fracture.CollectiveFractureNativeEnvelope
import Max.Fracture.CollectiveFractureRetainHull

/-! A native pinned-leaf cover with two radical cuts and two certified hull bridges. -/

namespace Max.CollectiveFracture.NativeHullFixture

open Aeneas.Std Result ControlFlow
open MaxCollectiveFractureSource.collective_fracture
open MaxCollectiveFractureSource.collective_fracture.interval
open Max.CollectiveFractureNativeInterval
open NativeAdvance NativeArithmetic NativeCover NativeEnvelope NativeTrace RetainGeometry RetainHull Set

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048

private def rat (n : I64) : Rational := ⟨n, 1#u64⟩

private def rationalCut (n : I64) : Breakpoint := .Rational (rat n)

private def switch (upper : Bool) : Breakpoint := .Quadratic 1#i64 0#i64 (-3)#i64 upper

private def word (a b c : I64) : Polynomial := ⟨a, b, c, 1#u64⟩

private def intact : Polynomial := word 2#i64 0#i64 0#i64
private def rupture : Polynomial := word 0#i64 0#i64 6#i64

private def leftCell : Cell := ⟨some (switch false), 1#usize⟩
private def innerCell : Cell := ⟨some (switch true), 0#usize⟩
private def rightCell : Cell := ⟨none, 1#usize⟩

def leafStage : Stage := ⟨⟨0#usize, 2#usize⟩, ⟨0#usize, 2#usize⟩, ⟨0#usize, 3#usize⟩⟩

def leafSpring : ParentSpring := ⟨1#usize, rat 4#i64, rat 6#i64⟩
def leafVertex : Vertex := ⟨some (rat 0#i64), some leafSpring⟩

def leafTrace : Trace where
  nodes := (Array.make 2#usize
    [⟨⟨0#usize, 0#usize⟩, rat 0#i64, .ToParent leafStage⟩,
      ⟨⟨0#usize, 0#usize⟩, rat 0#i64, .Root (rat 0#i64)⟩]).to_slice
  joins := Slice.new _
  polynomials := (Array.make 2#usize [intact, rupture]).to_slice
  kept := (Array.make 2#usize [0#usize, 1#usize]).to_slice
  cells := (Array.make 3#usize [leftCell, innerCell, rightCell]).to_slice

private theorem usize_add {a b c : Usize} (eq : a.val + b.val = c.val) : a + b = ok c := by
  have bound : a.val + b.val ≤ UScalar.max .Usize := by
    rw [eq, UScalar.max]
    exact Nat.le_pred_of_lt c.bv.isLt
  obtain ⟨out, run, value⟩ := WP.spec_imp_exists (UScalar.add_spec bound)
  rw [run, (UScalar.eq_equiv out c).mpr (value.trans eq)]

private theorem usize_mul {a b c : Usize} (eq : a.val * b.val = c.val) : a * b = ok c := by
  have bound : a.val * b.val ≤ UScalar.max .Usize := by
    rw [eq, UScalar.max]
    exact Nat.le_pred_of_lt c.bv.isLt
  obtain ⟨out, run, value⟩ := WP.spec_imp_exists (UScalar.mul_spec bound)
  rw [run, (UScalar.eq_equiv out c).mpr (value.trans eq)]

private theorem usize_sub {a b c : Usize} (bound : b.val ≤ a.val)
    (eq : a.val - b.val = c.val) : a - b = ok c := by
  obtain ⟨out, run, value, _⟩ := WP.spec_imp_exists (UScalar.sub_spec bound)
  rw [run, (UScalar.eq_equiv out c).mpr (value.trans eq)]

private theorem add_zero_start (i : Usize) : 0#usize + i = ok i := usize_add (Nat.zero_add _)

private theorem one_step : (1#usize : Usize) + 1#usize = ok 2#usize := usize_add rfl

private theorem two_step : (2#usize : Usize) + 1#usize = ok 3#usize := usize_add rfl

private theorem loop_step {S T : Type} {body : S → Result (ControlFlow S T)}
    {state next : S} {out : T} (step : body state = ok (cont next))
    (rest : loop body next = ok out) : loop body state = ok out := by
  rw [loop.eq_1, step]
  exact rest

private theorem kept_accepted : check_kept leafTrace leafStage = ok (.Ok ()) := by
  unfold check_kept check_kept_loop
  apply loop_step (next := 1#usize)
  · simp only [check_kept_loop.body, show ¬0#usize ≥ leafStage.kept.len by decide, if_false,
      show leafStage.kept.start = 0#usize from rfl, add_zero_start,
      show leafTrace.kept.index_usize 0#usize = ok 0#usize from rfl, bind_tc_ok]
    rfl
  apply loop_step (next := 2#usize)
  · simp only [check_kept_loop.body, show ¬1#usize ≥ leafStage.kept.len by decide, if_false,
      show leafStage.kept.start = 0#usize from rfl, add_zero_start,
      show leafTrace.kept.index_usize 1#usize = ok 1#usize from rfl, bind_tc_ok,
      show ¬1#usize ≥ leafStage.candidates.len by decide, one_step]
  rw [loop.eq_1]
  rfl

private theorem candidate_lookup (i : Usize) :
    candidate leafTrace leafStage i = leafTrace.polynomials.index_usize i := by
  simp only [candidate, show leafStage.candidates.start = 0#usize from rfl,
    add_zero_start, bind_tc_ok]

private theorem branch_lookup (i : Usize) :
    branch leafTrace (.Stage leafStage) i = (do
      let offset ← leafTrace.kept.index_usize i
      leafTrace.polynomials.index_usize offset) := by
  simp only [branch, show leafStage.kept.start = 0#usize from rfl, add_zero_start,
    bind_tc_ok, candidate_lookup]

private theorem interval_accepted (cell : Cell) (lower : Option Breakpoint) (winner : Polynomial)
    (index : ¬cell.winner ≥ leafStage.kept.len)
    (lookup : branch leafTrace (.Stage leafStage) cell.winner = ok winner)
    (first : dominates winner intact lower cell.upper = ok (some true))
    (second : dominates winner rupture lower cell.upper = ok (some true)) :
    check_interval leafTrace leafStage cell lower = ok (.Ok ()) := by
  simp only [check_interval, index, if_false, lookup, bind_tc_ok, check_interval_loop]
  apply loop_step (next := 1#usize)
  · simp only [check_interval_loop.body, show ¬0#usize ≥ leafStage.candidates.len by decide,
      if_false, show candidate leafTrace leafStage 0#usize = ok intact by rw [candidate_lookup]; rfl,
      bind_tc_ok, first, require, if_true, add_zero_start]
  apply loop_step (next := 2#usize)
  · simp only [check_interval_loop.body, show ¬1#usize ≥ leafStage.candidates.len by decide,
      if_false, show candidate leafTrace leafStage 1#usize = ok rupture by rw [candidate_lookup]; rfl,
      bind_tc_ok, second, require, if_true, one_step]
  rw [loop.eq_1]
  rfl

private theorem intervals_accepted :
    check_interval leafTrace leafStage leftCell none = ok (.Ok ()) ∧
    check_interval leafTrace leafStage innerCell leftCell.upper = ok (.Ok ()) ∧
    check_interval leafTrace leafStage rightCell innerCell.upper = ok (.Ok ()) := by
  refine ⟨interval_accepted _ _ rupture (by decide) ?_ ?_ ?_,
    interval_accepted _ _ intact (by decide) ?_ ?_ ?_,
    interval_accepted _ _ rupture (by decide) ?_ ?_ ?_⟩
  all_goals first | rw [branch_lookup]; rfl | with_unfolding_all rfl

theorem leaf_cover_accepted : check_cover leafTrace leafStage = ok (.Ok ()) := by
  simp only [check_cover, kept_accepted, bind_tc_ok, check_cover_loop]
  apply loop_step (next := (leftCell.upper, 1#usize))
  · simp only [check_cover_loop.body, show ¬0#usize ≥ leafStage.cells.len by decide, if_false,
      show leafStage.cells.start = 0#usize from rfl, add_zero_start,
      show leafTrace.cells.index_usize 0#usize = ok leftCell from rfl, bind_tc_ok]
    change (do
      let result ← check_interval leafTrace leafStage leftCell none
      match result with
      | .Ok _ => ok (cont (leftCell.upper, 1#usize))
      | .Err _ => ok (done result)) = _
    rw [intervals_accepted.1]
    rfl
  apply loop_step (next := (innerCell.upper, 2#usize))
  · simp only [check_cover_loop.body, show ¬1#usize ≥ leafStage.cells.len by decide, if_false,
      show leafStage.cells.start = 0#usize from rfl, add_zero_start,
      show leafTrace.cells.index_usize 1#usize = ok innerCell from rfl, bind_tc_ok, one_step]
    change (do
      let result ← check_interval leafTrace leafStage innerCell leftCell.upper
      match result with
      | .Ok _ => ok (cont (innerCell.upper, 2#usize))
      | .Err _ => ok (done result)) = _
    rw [intervals_accepted.2.1]
    rfl
  apply loop_step (next := (rightCell.upper, 3#usize))
  · simp only [check_cover_loop.body, show ¬2#usize ≥ leafStage.cells.len by decide, if_false,
      show leafStage.cells.start = 0#usize from rfl, add_zero_start,
      show leafTrace.cells.index_usize 2#usize = ok rightCell from rfl, bind_tc_ok, two_step]
    change (do
      let result ← check_interval leafTrace leafStage rightCell innerCell.upper
      match result with
      | .Ok _ => ok (cont (rightCell.upper, 3#usize))
      | .Err _ => ok (done result)) = _
    rw [intervals_accepted.2.2]
    rfl
  rw [loop.eq_1]
  rfl

private theorem full_span_fits (n : Usize) : (⟨0#usize, n⟩ : Span).fits n = ok true := by
  have start : (0#usize : Usize) ≤ n := (UScalar.le_equiv _ _).mpr (Nat.zero_le _)
  simp [Span.fits, start,
    usize_sub (a := n) (b := 0#usize) (c := n) (Nat.zero_le _) (Nat.sub_zero _)]

private theorem stage_admitted :
    admit_stage leafTrace leafStage 13#usize = ok (.Ok 0#usize) := by
  simp [admit_stage, leafStage, MAX_BRANCHES, MAX_CELLS,
    show (2#usize : Usize) ≠ 0#usize by decide, show (3#usize : Usize) ≠ 0#usize by decide,
    show leafTrace.polynomials.len = 2#usize from rfl,
    show leafTrace.kept.len = 2#usize from rfl, show leafTrace.cells.len = 3#usize from rfl,
    full_span_fits, show ¬(2#usize : Usize) > 1024#usize by decide,
    show ¬(3#usize : Usize) > 2048#usize by decide,
    show (3#usize : Usize) + 1#usize = ok 4#usize from usize_add rfl,
    show (2#usize : Usize) * 4#usize = ok 8#usize from usize_mul rfl,
    show (8#usize : Usize) + 2#usize = ok 10#usize from usize_add rfl,
    show (10#usize : Usize) + 3#usize = ok 13#usize from usize_add rfl,
    bind_tc_ok,
    show (13#usize : Usize) - 13#usize = ok 0#usize from usize_sub (by decide) rfl]

theorem leaf_advance_accepted :
    check_advance leafTrace leafStage .Zero leafVertex leafSpring (rat 0#i64) 13#usize =
      ok (.Ok 0#usize) := by
  simp only [check_advance, stage_admitted, bind_tc_ok,
    show leafVertex.anchor = some (rat 0#i64) from rfl]
  change (do let i ← (1#usize : Usize) + 1#usize; _) = _
  simp [one_step, show leafStage.candidates.len = 2#usize from rfl, candidate_lookup,
    show leafTrace.polynomials.index_usize 0#usize = ok intact from rfl,
    show leafTrace.polynomials.index_usize 1#usize = ok rupture from rfl,
    show intact.valid = ok true by with_unfolding_all rfl,
    show rupture.valid = ok true by with_unfolding_all rfl,
    show arithmetic.anchor_matches (rat 0#i64) leafSpring.stiffness (rat 0#i64) intact =
      ok (some true) by with_unfolding_all rfl,
    show arithmetic.cap_matches rupture leafSpring.charge (rat 0#i64) =
      ok (some true) by with_unfolding_all rfl,
    require, leaf_cover_accepted]

private theorem advance :
    AdvanceChecks leafTrace leafStage .Zero leafVertex.anchor leafSpring (rat 0#i64) :=
  check_advance_sound leaf_advance_accepted

noncomputable def leafResponse : ℝ → ℝ := envelopeValue leafTrace (.Stage leafStage)

noncomputable def leafLift : ℝ → ℝ := RetainHull.lift leafResponse 2

noncomputable def leftSwitch : ℝ := endpointValue (switch false)
noncomputable def rightSwitch : ℝ := endpointValue (switch true)

private theorem val_zero : (0#i64 : I64).val = 0 := rfl
private theorem val_one : (1#i64 : I64).val = 1 := rfl
private theorem val_four : (4#i64 : I64).val = 4 := rfl
private theorem val_six : (6#i64 : I64).val = 6 := rfl
private theorem val_neg_three : ((-3)#i64 : I64).val = -3 := rfl

private theorem rat_val (n : I64) : (rationalValue (rat n) : ℝ) = (n.val : ℝ) := by
  simp [rat]

private theorem rational_cut_val (n : I64) : endpointValue (rationalCut n) = (n.val : ℝ) := by
  simp [rationalCut, endpointValue, rat]

/-- The two finite bounds are the stored roots of the same quadratic. -/
theorem source_switches :
    leftSwitch = -Real.sqrt 3 ∧ rightSwitch = Real.sqrt 3 := by
  have sqrt_twelve : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  constructor
  · change (-((0#i64 : I64).val : ℝ) + -Real.sqrt
      (((0#i64 : I64).val : ℝ) ^ 2 - 4 * (1#i64 : I64).val * ((-3)#i64 : I64).val)) /
        (2 * (1#i64 : I64).val) = _
    norm_num [val_zero, val_one, val_neg_three, sqrt_twelve]
    ring
  · change (-((0#i64 : I64).val : ℝ) + Real.sqrt
      (((0#i64 : I64).val : ℝ) ^ 2 - 4 * (1#i64 : I64).val * ((-3)#i64 : I64).val)) /
        (2 * (1#i64 : I64).val) = _
    norm_num [val_zero, val_one, val_neg_three, sqrt_twelve]

private theorem switch_order :
    -3 < leftSwitch ∧ leftSwitch < -1 ∧ 1 < rightSwitch ∧ rightSwitch < 3 := by
  rw [source_switches.1, source_switches.2]
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have nonnegative := Real.sqrt_nonneg 3
  constructor
  · nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private theorem candidate_valid (i : Nat) (hi : i < leafStage.candidates.len.val) :
    PolyValid (candidateAt leafTrace leafStage i) := by
  change i < 2 at hi
  interval_cases i
  · exact advance.retained.1
  · exact advance.reset_valid

theorem leaf_partition : Partition (cellAt leafTrace leafStage) leafStage.cells.len.val :=
  (check_cover_sound advance.shape (fun i hi => (candidate_valid i hi).denominator) advance.cover).2.1

private theorem switch_valid (upper : Bool) : EndpointValid (switch upper) := by
  cases upper
  · exact (leaf_partition.bounds 0 (by decide)).valid _ rfl
  · exact (leaf_partition.bounds 1 (by decide)).valid _ rfl

private theorem source_cell (i : Nat) (hi : i < leafStage.cells.len.val) (y : ℝ)
    (within : Within (cellLower (cellAt leafTrace leafStage) i) (cellAt leafTrace leafStage i).upper y) :
    leafResponse y =
      polynomialValue (branchAt leafTrace (.Stage leafStage) (cellAt leafTrace leafStage i).winner.val) y := by
  obtain ⟨kept, _, cells⟩ :=
    check_cover_sound advance.shape (fun j hj => (candidate_valid j hj).denominator) advance.cover
  obtain ⟨winner, compares⟩ := cells i hi
  refine le_antisymm (envelope_le_branch _ _ _ winner) ?_
  obtain ⟨j, hj, attained⟩ :=
    envelope_attained (trace := leafTrace) (env := .Stage leafStage) advance.shape.kept_nonempty y
  change _ ≤ envelopeValue leafTrace (.Stage leafStage) y
  rw [← attained]
  exact compares y within (keptAt leafTrace leafStage j) (kept j hj)

private theorem intact_value (y : ℝ) :
    polynomialValue (branchAt leafTrace (.Stage leafStage) 0) y = 2 * y ^ 2 := by
  change polynomialValue (candidateAt leafTrace leafStage 0) y = _
  have run : arithmetic.anchor_matches (rat 0#i64) (rat 4#i64) (rat 0#i64)
      (candidateAt leafTrace leafStage 0) = ok (some true) := advance.retained.2
  rw [anchor_matches_sound (by decide) (by decide) (by decide) advance.retained.1.denominator run]
  simp only [rat_val]
  norm_num [val_zero, val_four]
  ring

private theorem rupture_value (y : ℝ) :
    polynomialValue (branchAt leafTrace (.Stage leafStage) 1) y = 6 := by
  change polynomialValue (candidateAt leafTrace leafStage 1) y = _
  have run : arithmetic.cap_matches (candidateAt leafTrace leafStage 1)
      (rat 6#i64) (rat 0#i64) = ok (some true) := advance.reset
  have valid : PolyValid (candidateAt leafTrace leafStage 1) := advance.reset_valid
  rw [cap_matches_sound valid.denominator (by decide) (by decide) run]
  simp only [rat_val]
  norm_num [val_zero, val_six]

theorem leaf_response_formula (y : ℝ) : leafResponse y = min (2 * y ^ 2) 6 := by
  have hi := envelope_le_branch leafTrace (.Stage leafStage) y (i := 0) (by decide)
  have hr := envelope_le_branch leafTrace (.Stage leafStage) y (i := 1) (by decide)
  rw [intact_value] at hi
  rw [rupture_value] at hr
  refine le_antisymm (le_min hi hr) ?_
  obtain ⟨j, hj, attained⟩ :=
    envelope_attained (trace := leafTrace) (env := .Stage leafStage) advance.shape.kept_nonempty y
  change j < 2 at hj
  change min (2 * y ^ 2) 6 ≤ envelopeValue leafTrace (.Stage leafStage) y
  rw [← attained]
  interval_cases j
  · rw [intact_value]
    exact min_le_left _ _
  · rw [rupture_value]
    exact min_le_right _ _

private noncomputable def outer : Quadratic := ⟨1, 0, 6⟩
private noncomputable def inner : Quadratic := ⟨3, 0, 0⟩
private noncomputable def leftLine : Quadratic := ⟨0, -6, -3⟩
private noncomputable def rightLine : Quadratic := ⟨0, 6, -3⟩

private theorem left_source (y : ℝ) (inside : y ≤ leftSwitch) : leafLift y = outer.val y := by
  have selected := source_cell 0 (by decide) y ⟨True.intro, inside⟩
  change leafResponse y = polynomialValue (branchAt leafTrace (.Stage leafStage) 1) y at selected
  simp [leafLift, RetainHull.lift, selected, rupture_value, outer, Quadratic.val]; ring

private theorem inner_source (y : ℝ) (inside : y ∈ Icc leftSwitch rightSwitch) :
    leafLift y = inner.val y := by
  have selected := source_cell 1 (by decide) y ⟨inside.1, inside.2⟩
  change leafResponse y = polynomialValue (branchAt leafTrace (.Stage leafStage) 0) y at selected
  simp [leafLift, RetainHull.lift, selected, intact_value, inner, Quadratic.val]; ring

private theorem right_source (y : ℝ) (inside : rightSwitch ≤ y) : leafLift y = outer.val y := by
  have selected := source_cell 2 (by decide) y ⟨inside, True.intro⟩
  change leafResponse y = polynomialValue (branchAt leafTrace (.Stage leafStage) 1) y at selected
  simp [leafLift, RetainHull.lift, selected, rupture_value, outer, Quadratic.val]; ring

private def outerWord : Polynomial := word 1#i64 0#i64 6#i64
private def innerWord : Polynomial := word 3#i64 0#i64 0#i64
private def leftWord : Polynomial := word 0#i64 (-6)#i64 (-3)#i64
private def rightWord : Polynomial := word 0#i64 6#i64 (-3)#i64

private theorem word_val (a b c : I64) (y : ℝ) :
    polynomialValue (word a b c) y = (a.val : ℝ) * y ^ 2 + (b.val : ℝ) * y + c.val := by
  simp [word, polynomialValue_coefficients]

private theorem outer_word_val (y : ℝ) : polynomialValue outerWord y = outer.val y := by
  simp [outerWord, word_val, outer, Quadratic.val]

private theorem inner_word_val (y : ℝ) : polynomialValue innerWord y = inner.val y := by
  simp [innerWord, word_val, inner, Quadratic.val]

private theorem left_word_val (y : ℝ) : polynomialValue leftWord y = -6 * y + -3 := by
  simp [leftWord, word_val]

private theorem right_word_val (y : ℝ) : polynomialValue rightWord y = 6 * y + -3 := by
  simp [rightWord, word_val]

private theorem rational_cut_valid (n : I64) : EndpointValid (rationalCut n) := by
  change 0 < (1#u64 : U64).val
  decide

private theorem checked_clearance {line quad : Polynomial} {lo hi : Breakpoint}
    {s t l r : ℝ} {q : Quadratic}
    (lower : endpointValue lo = l) (upper : endpointValue hi = r)
    (hlo : EndpointValid lo) (hhi : EndpointValid hi)
    (linePositive : 0 < line.denominator.val) (quadPositive : 0 < quad.denominator.val)
    (lineValue : ∀ y, polynomialValue line y = s * y + t)
    (quadValue : ∀ y, polynomialValue quad y = q.val y)
    (positive : 0 < q.a) (ordered : l ≤ r)
    (run : dominates line quad (some lo) (some hi) = ok (some true)) :
    s * clampedVertex q s l r + t ≤ q.val (clampedVertex q s l r) := by
  apply (bridge_clearance_iff q s t l r positive ordered).mp
  intro y hy
  have within : Within (some lo) (some hi) y := by
    change endpointValue lo ≤ y ∧ y ≤ endpointValue hi
    rw [lower, upper]
    exact hy
  have validLo : EndValid (some lo) := by simp [EndValid, hlo]
  have validHi : EndValid (some hi) := by simp [EndValid, hhi]
  simpa only [lineValue, quadValue] using
    dominates_sound linePositive quadPositive validLo validHi run within

private theorem left_overlaps :
    OverlapChecks leafLift (-6) (-3) (-1) (-3) [(leftSwitch, outer), (-1, inner)] := by
  obtain ⟨toSwitch, fromSwitch, nextSwitch, _⟩ := switch_order
  have negThree : endpointValue (rationalCut (-3)#i64) = -3 := by
    simp [rational_cut_val]
  have negOne : endpointValue (rationalCut (-1)#i64) = -1 := by
    simp [rational_cut_val]
  refine ⟨toSwitch.le, by norm_num [outer], fun y hy => left_source y hy.2, ?_,
    fromSwitch.le, by norm_num [inner], ?_, ?_, rfl⟩
  · exact checked_clearance negThree rfl (rational_cut_valid _) (switch_valid false)
      (by decide) (by decide) left_word_val outer_word_val (by norm_num [outer]) toSwitch.le
      (by with_unfolding_all rfl)
  · intro y hy
    exact inner_source y ⟨hy.1, hy.2.trans (by linarith)⟩
  · exact checked_clearance rfl negOne (switch_valid false) (rational_cut_valid _)
      (by decide) (by decide) left_word_val inner_word_val (by norm_num [inner]) fromSwitch.le
      (by with_unfolding_all rfl)

private theorem right_overlaps :
    OverlapChecks leafLift 6 (-3) 3 1 [(rightSwitch, inner), (3, outer)] := by
  obtain ⟨_, prevSwitch, toSwitch, fromSwitch⟩ := switch_order
  have one : endpointValue (rationalCut 1#i64) = 1 := by
    simp [rational_cut_val]
  have three : endpointValue (rationalCut 3#i64) = 3 := by
    simp [rational_cut_val]
  refine ⟨toSwitch.le, by norm_num [inner], ?_, ?_, fromSwitch.le,
    by norm_num [outer], fun y hy => right_source y hy.1, ?_, rfl⟩
  · intro y hy
    exact inner_source y ⟨(show leftSwitch ≤ 1 by linarith).trans hy.1, hy.2⟩
  · exact checked_clearance one rfl (rational_cut_valid _) (switch_valid true)
      (by decide) (by decide) right_word_val inner_word_val (by norm_num [inner]) toSwitch.le
      (by with_unfolding_all rfl)
  · exact checked_clearance rfl three (switch_valid true) (rational_cut_valid _)
      (by decide) (by decide) right_word_val outer_word_val (by norm_num [outer]) fromSwitch.le
      (by with_unfolding_all rfl)

private noncomputable def hullCuts : List (ℝ × Quadratic) :=
  [(-3, leftLine), (-1, inner), (1, rightLine), (3, outer)]

noncomputable def leafHull : ℝ → ℝ := splice outer hullCuts

private theorem hull_sorted : (hullCuts.map Prod.fst).Pairwise (· < ·) := by
  norm_num [hullCuts, List.pairwise_cons]

private theorem hull_joints : ConvexJoints outer hullCuts := by
  norm_num [hullCuts, ConvexJoints, outer, inner, leftLine, rightLine, Quadratic.val, Quadratic.slope]

private theorem hull_left (y : ℝ) (hy : y ≤ -3) : leafHull y = outer.val y := by
  rcases lt_or_eq_of_le hy with below | rfl
  · simp [leafHull, hullCuts, splice, below]
  · norm_num [leafHull, hullCuts, splice, outer, leftLine, Quadratic.val]

private theorem hull_left_affine (y : ℝ) (hy : y ∈ Icc (-3) (-1)) :
    leafHull y = -6 * y + -3 := by
  rcases lt_or_eq_of_le hy.2 with below | rfl
  · simp [leafHull, hullCuts, splice, not_lt.mpr hy.1, below, leftLine, Quadratic.val]
  · norm_num [leafHull, hullCuts, splice, inner, Quadratic.val]

private theorem hull_inner (y : ℝ) (hy : y ∈ Icc (-1) 1) : leafHull y = inner.val y := by
  rcases lt_or_eq_of_le hy.2 with below | rfl
  · simp [leafHull, hullCuts, splice, show ¬y < -3 by linarith [hy.1],
      not_lt.mpr hy.1, below]
  · norm_num [leafHull, hullCuts, splice, inner, rightLine, Quadratic.val]

private theorem hull_right_affine (y : ℝ) (hy : y ∈ Icc 1 3) :
    leafHull y = 6 * y + -3 := by
  rcases lt_or_eq_of_le hy.2 with below | rfl
  · simp [leafHull, hullCuts, splice, show ¬y < -3 by linarith [hy.1],
      show ¬y < -1 by linarith [hy.1], not_lt.mpr hy.1, below, rightLine, Quadratic.val]
  · norm_num [leafHull, hullCuts, splice, outer, Quadratic.val]

private theorem hull_right (y : ℝ) (hy : 3 ≤ y) : leafHull y = outer.val y := by
  simp [leafHull, hullCuts, splice, show ¬y < -3 by linarith,
    show ¬y < -1 by linarith, show ¬y < 1 by linarith, not_lt.mpr hy]

noncomputable def leftBridge : Bridge leafLift leafHull :=
  Bridge.ofOverlaps (-3) (-1) (-6) (-3) (by norm_num) hull_left_affine
    (by rw [left_source _ switch_order.1.le]; norm_num [outer, Quadratic.val])
    (by
      rw [inner_source _ ⟨switch_order.2.1.le, by linarith [switch_order.2.2.1]⟩]
      norm_num [inner, Quadratic.val])
    [(leftSwitch, outer), (-1, inner)] left_overlaps

noncomputable def rightBridge : Bridge leafLift leafHull :=
  Bridge.ofOverlaps 1 3 6 (-3) (by norm_num) hull_right_affine
    (by
      rw [inner_source _ ⟨by linarith [switch_order.2.1], switch_order.2.2.1.le⟩]
      norm_num [inner, Quadratic.val])
    (by rw [right_source _ switch_order.2.2.2.le]; norm_num [outer, Quadratic.val])
    [(rightSwitch, inner), (3, outer)] right_overlaps

private theorem hull_contacts : ContactGaps none [leftBridge, rightBridge] := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · intro y _ below
    change y ≤ -3 at below
    exact (hull_left y below).trans (left_source y (below.trans switch_order.1.le)).symm
  · simp [leftBridge, rightBridge, Bridge.ofOverlaps]
  · intro y above below
    have lower : -1 ≤ y := above _ (by simp [leftBridge, Bridge.ofOverlaps])
    change y ≤ 1 at below
    exact (hull_inner y ⟨lower, below⟩).trans
      (inner_source y ⟨switch_order.2.1.le.trans lower, below.trans switch_order.2.2.1.le⟩).symm
  · intro y above
    have lower : 3 ≤ y := above _ (by simp [rightBridge, Bridge.ofOverlaps])
    exact (hull_right y lower).trans (right_source y (switch_order.2.2.2.le.trans lower)).symm

theorem leaf_hull_certificate : Certificate leafLift leafHull :=
  Certificate.ofSplice outer hullCuts hull_sorted hull_joints [leftBridge, rightBridge] hull_contacts

theorem leaf_hull_greatest :
    IsGreatest {g : ℝ → ℝ | ConvexOn ℝ univ g ∧ g ≤ leafLift} leafHull :=
  leaf_hull_certificate.greatest

theorem leaf_retained_tie :
    RetainedAt leafResponse 2 3 6 ∧
      objective leafResponse 2 3 1 = 6 ∧ objective leafResponse 2 3 3 = 6 := by
  have tie := Bridge.retained_tie (k := 2) (x := 3) leaf_hull_certificate rightBridge
    (by change (2 : ℝ) * 3 = 6; norm_num)
  change RetainedAt leafResponse 2 3 ((2 : ℝ) * 3 ^ 2 / 2 + -3) ∧
    objective leafResponse 2 3 1 = (2 : ℝ) * 3 ^ 2 / 2 + -3 ∧
    objective leafResponse 2 3 3 = (2 : ℝ) * 3 ^ 2 / 2 + -3 at tie
  norm_num at tie
  exact tie

end Max.CollectiveFracture.NativeHullFixture

/--
info: 'Max.CollectiveFracture.NativeHullFixture.leaf_hull_greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.NativeHullFixture.leaf_hull_greatest

/--
info: 'Max.CollectiveFracture.NativeHullFixture.leaf_retained_tie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.NativeHullFixture.leaf_retained_tie
