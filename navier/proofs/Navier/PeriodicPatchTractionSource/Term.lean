import Navier.PeriodicPatchTractionSource.Gauge
import Navier.PeriodicPatchTractionSource.Order104

/-! Successful kernel::term on the retained emitted body. Original sample
and length words use binary64 decoding, and the three independent signed
Q48 weight intervals supply the only weight premises. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Term

open SharedArithmetic (intDenote)
open SuccessfulCall (rustThen)
open Gauge (Contains realDenote array_read length0 length1 dyadic)
open cartesian.stokes3.stress.patch.arithmetic
open cartesian.stokes3.stress.patch.weights (PatchWeight3)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private abbrev PatchError := SharedArithmetic.Error
local instance : Inhabited Integer :=
  ⟨{ negative := false, magnitude := ⟨Array.repeat 104#usize 0#u64⟩ }⟩

theorem integer_clone (value : Integer) : Integer.Insts.CoreCloneClone.clone value = ok value := by
  with_unfolding_all
  unfold Integer.Insts.CoreCloneClone.clone
  simp only [SharedArithmetic.clone_call,clone_spec,core.clone.impls.CloneBool.clone,lift,bind_tc_ok]

def lowerChoice (candidate old : Integer) : Ordering → Integer
  | .lt => candidate
  | _ => old

def upperChoice (candidate old : Integer) : Ordering → Integer
  | .gt => candidate
  | _ => old

private theorem lowerChoice_exact (candidate old : Integer) (order : Ordering)
    (ordered : Order104.WeakOrdered (intDenote candidate) (intDenote old) order) :
    intDenote (lowerChoice candidate old order) = min (intDenote old) (intDenote candidate) := by
  cases order with
  | lt => exact (min_eq_right ordered).symm
  | eq => rw [show intDenote candidate = intDenote old from ordered, min_self]; rfl
  | gt => exact (min_eq_left ordered).symm

private theorem upperChoice_exact (candidate old : Integer) (order : Ordering)
    (ordered : Order104.WeakOrdered (intDenote candidate) (intDenote old) order) :
    intDenote (upperChoice candidate old order) = max (intDenote old) (intDenote candidate) := by
  cases order with
  | lt => exact (max_eq_left ordered).symm
  | eq => rw [show intDenote candidate = intDenote old from ordered, max_self]; rfl
  | gt => exact (max_eq_right ordered).symm

private def prefixFold (slice : Slice Integer) (count : ℕ) (select : ℤ → ℤ → ℤ)
    (initial : Integer) : ℤ :=
  ((slice.val.take count).map intDenote).foldl select (intDenote initial)

private theorem prefixStep (slice : Slice Integer) (index : ℕ) (active : index < slice.val.length)
    (select : ℤ → ℤ → ℤ) (initial : Integer) :
    prefixFold slice (index + 1) select initial =
      select (prefixFold slice index select initial) (intDenote slice[index]) := by
  unfold prefixFold
  rw [List.take_succ_eq_append_getElem active, List.map_append, List.foldl_append]
  rfl

private theorem weight_loop_spec (slice : Slice Integer) (initial_lower initial_upper : Integer) :
    Interval.weight_loop ⟨slice,0⟩ initial_lower initial_upper ⦃ output =>
      intDenote output.1 = (slice.val.map intDenote).foldl min (intDenote initial_lower) ∧
      intDenote output.2 = (slice.val.map intDenote).foldl max (intDenote initial_upper) ⦄ := by
  with_unfolding_all
  unfold Interval.weight_loop
  apply loop.spec_decr_nat
    (measure := fun (iterator,_,_) => slice.val.length - iterator.i)
    (inv := fun (iterator,lower,upper) => iterator.slice = slice ∧ iterator.i ≤ slice.val.length ∧
      intDenote lower = prefixFold slice iterator.i min initial_lower ∧
      intDenote upper = prefixFold slice iterator.i max initial_upper)
    (post := fun output =>
      intDenote output.1 = (slice.val.map intDenote).foldl min (intDenote initial_lower) ∧
      intDenote output.2 = (slice.val.map intDenote).foldl max (intDenote initial_upper))
    (body := fun (iterator,lower,upper) => Interval.weight_loop.body iterator lower upper)
    (x := (⟨slice,0⟩,initial_lower,initial_upper))
  · rintro ⟨⟨current,index⟩,lower,upper⟩ invariant
    change current = slice ∧ index ≤ slice.val.length ∧
      intDenote lower = prefixFold slice index min initial_lower ∧
      intDenote upper = prefixFold slice index max initial_upper at invariant
    obtain ⟨same, within, lower_exact, upper_exact⟩ := invariant
    by_cases active : index < slice.val.length
    · let candidate := slice[index]'active
      obtain ⟨lower_order,lower_call,lower_ordered⟩ := spec_imp_exists (Order104.compare_spec candidate lower)
      obtain ⟨upper_order,upper_call,upper_ordered⟩ := spec_imp_exists (Order104.compare_spec candidate upper)
      have next_call : core.slice.iter.IteratorSliceIter.next (⟨current,index⟩ : core.slice.iter.Iter Integer) =
          ok (some candidate,⟨slice,index+1⟩) := by
        rw [same]
        unfold core.slice.iter.IteratorSliceIter.next
        simp only [Slice.len_val]
        rw [dif_pos active]
        rfl
      have body_call : Interval.weight_loop.body ⟨current,index⟩ lower upper =
          ok (.cont (⟨slice,index+1⟩,lowerChoice candidate lower lower_order,upperChoice candidate upper upper_order)) := by
        cases lower_order <;> cases upper_order <;>
          simp [Interval.weight_loop.body,next_call,lower_call,upper_call,
            NavierPeriodicPatchTractionSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
            integer_clone,lowerChoice,upperChoice]
      simp only [body_call, spec_ok]
      refine ⟨⟨trivial, by omega, ?_, ?_⟩, by omega⟩
      · rw [lowerChoice_exact candidate lower lower_order lower_ordered, lower_exact, prefixStep]
      · rw [upperChoice_exact candidate upper upper_order upper_ordered, upper_exact, prefixStep]
    · have next_call : core.slice.iter.IteratorSliceIter.next (⟨current,index⟩ : core.slice.iter.Iter Integer) =
          ok (none,⟨current,index⟩) := by
        rw [same]
        unfold core.slice.iter.IteratorSliceIter.next
        simp only [Slice.len_val]
        rw [dif_neg active]
      have body_call : Interval.weight_loop.body ⟨current,index⟩ lower upper = ok (.done (lower,upper)) := by
        simp [Interval.weight_loop.body,next_call]
      simp only [body_call, spec_ok]
      have finished : index = slice.val.length := by omega
      simpa only [finished, prefixFold, List.take_length] using And.intro lower_exact upper_exact
  · exact ⟨rfl, Nat.zero_le _, rfl, rfl⟩

theorem corners_lower (a b c d x y bound : ℝ) (ax : a ≤ x) (xb : x ≤ b)
    (cy : c ≤ y) (yd : y ≤ d)
    (ac : bound ≤ a*c) (ad : bound ≤ a*d) (bc : bound ≤ b*c) (bd : bound ≤ b*d) :
    bound ≤ x*y := by
  by_cases positive_y : 0 ≤ y
  · have first := mul_le_mul_of_nonneg_right ax positive_y
    by_cases positive_a : 0 ≤ a
    · exact ac.trans ((mul_le_mul_of_nonneg_left cy positive_a).trans first)
    · exact ad.trans ((mul_le_mul_of_nonpos_left yd (le_of_lt (lt_of_not_ge positive_a))).trans first)
  · have first := mul_le_mul_of_nonpos_right xb (le_of_lt (lt_of_not_ge positive_y))
    by_cases positive_b : 0 ≤ b
    · exact bc.trans ((mul_le_mul_of_nonneg_left cy positive_b).trans first)
    · exact bd.trans ((mul_le_mul_of_nonpos_left yd (le_of_lt (lt_of_not_ge positive_b))).trans first)

theorem corners_upper (a b c d x y bound : ℝ) (ax : a ≤ x) (xb : x ≤ b)
    (cy : c ≤ y) (yd : y ≤ d)
    (ac : a*c ≤ bound) (ad : a*d ≤ bound) (bc : b*c ≤ bound) (bd : b*d ≤ bound) :
    x*y ≤ bound := by
  by_cases positive_y : 0 ≤ y
  · have first := mul_le_mul_of_nonneg_right xb positive_y
    by_cases positive_b : 0 ≤ b
    · exact first.trans ((mul_le_mul_of_nonneg_left yd positive_b).trans bd)
    · exact first.trans ((mul_le_mul_of_nonpos_left cy (le_of_lt (lt_of_not_ge positive_b))).trans bc)
  · have first := mul_le_mul_of_nonpos_right ax (le_of_lt (lt_of_not_ge positive_y))
    by_cases positive_a : 0 ≤ a
    · exact first.trans ((mul_le_mul_of_nonneg_left yd positive_a).trans ad)
    · exact first.trans ((mul_le_mul_of_nonpos_left cy (le_of_lt (lt_of_not_ge positive_a))).trans ac)

def tailSlice (a b c d : Integer) : Slice Integer :=
  (Array.make 4#usize [a,b,c,d]).to_slice.drop 1#usize

theorem tailSlice_values (a b c d : Integer) : (tailSlice a b c d).val = [b,c,d] := by
  with_unfolding_all rfl

theorem four_first (a b c d : Integer) :
    Array.index_usize (Array.make 4#usize [a,b,c,d]) 0#usize = ok a := by
  with_unfolding_all rfl

theorem four_tail (a b c d : Integer) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Integer))
      (Array.make 4#usize [a,b,c,d]) {start := 1#usize} = ok (tailSlice a b c d) := by
  with_unfolding_all
  rw [Array.index_SliceIndexRangeFromUsizeSlice]
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
  rw [if_pos (by change (1 : Nat) ≤ 4; decide)]
  rfl

def weightTail (a b c d : Integer) : Result (core.result.Result Interval PatchError) := do
  let (lower,upper) ← Interval.weight_loop ⟨tailSlice a b c d,0⟩ a a
  ok (.Ok {lower,upper})

private theorem weightTail_endpoints (a b c d : Integer) (output : Interval)
    (actual : weightTail a b c d = ok (.Ok output)) :
    intDenote output.lower = min (min (min (intDenote a) (intDenote b)) (intDenote c)) (intDenote d) ∧
    intDenote output.upper = max (max (max (intDenote a) (intDenote b)) (intDenote c)) (intDenote d) := by
  obtain ⟨⟨lower, upper⟩, called, selected⟩ := spec_imp_exists (weight_loop_spec (tailSlice a b c d) a a)
  unfold weightTail at actual
  rw [called, bind_tc_ok] at actual
  have same := core.result.Result.Ok.inj (Result.ok.inj actual)
  subst output
  simpa only [tailSlice_values, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] using selected

private theorem weightTail_successful (a b c d : Integer) (output : Interval)
    (actual : weightTail a b c d = ok (.Ok output)) :
    (intDenote output.lower ≤ intDenote a ∧ intDenote a ≤ intDenote output.upper) ∧
    (intDenote output.lower ≤ intDenote b ∧ intDenote b ≤ intDenote output.upper) ∧
    (intDenote output.lower ≤ intDenote c ∧ intDenote c ≤ intDenote output.upper) ∧
    (intDenote output.lower ≤ intDenote d ∧ intDenote d ≤ intDenote output.upper) := by
  have ⟨lower, upper⟩ := weightTail_endpoints a b c d output actual
  rw [lower, upper]
  exact ⟨⟨(min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
        (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))⟩,
      ⟨(min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))⟩,
      ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩,
      ⟨min_le_right _ _, le_max_right _ _⟩⟩

theorem weight_call (input : Interval) (weight : cartesian.stokes3.stress.patch.weights.PatchWeight3) :
    Interval.weight input weight =
      rustThen (Integer.signed_weight input.lower weight.lower) fun a =>
      rustThen (Integer.signed_weight input.lower weight.upper) fun b =>
      rustThen (Integer.signed_weight input.upper weight.lower) fun c =>
      rustThen (Integer.signed_weight input.upper weight.upper) fun d => weightTail a b c d := by
  with_unfolding_all
  unfold Interval.weight rustThen
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro first _
  cases first with
  | Err error => rfl
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    apply (Aeneas.Std.bind_eq_iff _ _ _).2
    intro second _
    cases second with
    | Err error => rfl
    | Ok b =>
      simp only [bind_tc_ok]
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro third _
      cases third with
      | Err error => rfl
      | Ok c =>
        simp only [bind_tc_ok]
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro fourth _
        cases fourth with
        | Err error => rfl
        | Ok d =>
          simp only [bind_tc_ok,four_first,integer_clone,four_tail]
          all_goals rfl

private theorem weight_stages (input output : Interval) (weight : PatchWeight3)
    (actual : Interval.weight input weight = ok (.Ok output)) :
    ∃ a b c d : Integer,
      Integer.signed_weight input.lower weight.lower = ok (.Ok a) ∧
      Integer.signed_weight input.lower weight.upper = ok (.Ok b) ∧
      Integer.signed_weight input.upper weight.lower = ok (.Ok c) ∧
      Integer.signed_weight input.upper weight.upper = ok (.Ok d) ∧
      weightTail a b c d = ok (.Ok output) := by
  rw [weight_call] at actual
  obtain ⟨a, called0, rest⟩ := SuccessfulCall.successful _ _ _ actual
  obtain ⟨b, called1, rest⟩ := SuccessfulCall.successful _ _ _ rest
  obtain ⟨c, called2, rest⟩ := SuccessfulCall.successful _ _ _ rest
  obtain ⟨d, called3, rest⟩ := SuccessfulCall.successful _ _ _ rest
  exact ⟨a, b, c, d, called0, called1, called2, called3, rest⟩

/-- The signed endpoint integer values of one native interval. -/
def endpoints (value : Interval) : ℤ × ℤ := (intDenote value.lower, intDenote value.upper)

/-- The rectangular product hull, expressed in the current integer units. -/
def weightHull (ends : ℤ × ℤ) (weight : PatchWeight3) : ℤ × ℤ :=
  let a := ends.1 * weight.lower.val
  let b := ends.1 * weight.upper.val
  let c := ends.2 * weight.lower.val
  let d := ends.2 * weight.upper.val
  (min (min (min a b) c) d, max (max (max a b) c) d)

theorem weight_exact_endpoints (input output : Interval) (weight : PatchWeight3)
    (actual : Interval.weight input weight = ok (.Ok output)) :
    endpoints output = weightHull (endpoints input) weight := by
  obtain ⟨a, b, c, d, called0, called1, called2, called3, rest⟩ := weight_stages input output weight actual
  have av := Order104.signed_weight_successful input.lower a weight.lower called0
  have bv := Order104.signed_weight_successful input.lower b weight.upper called1
  have cv := Order104.signed_weight_successful input.upper c weight.lower called2
  have dv := Order104.signed_weight_successful input.upper d weight.upper called3
  simpa only [endpoints, weightHull, Prod.mk.injEq, av, bv, cv, dv] using
    weightTail_endpoints a b c d output rest

theorem weight_successful (input output : Interval)
    (weight : cartesian.stokes3.stress.patch.weights.PatchWeight3) (x y : ℝ)
    (inside : Contains input x)
    (weight_inside : (weight.lower.val : ℝ) ≤ y ∧ y ≤ weight.upper.val)
    (actual : Interval.weight input weight = ok (.Ok output)) : Contains output (x*y) := by
  obtain ⟨a, b, c, d, a_call, b_call, c_call, d_call, rest⟩ := weight_stages input output weight actual
  have corners := weightTail_successful a b c d output rest
  have av := Order104.signed_weight_successful input.lower a weight.lower a_call
  have bv := Order104.signed_weight_successful input.lower b weight.upper b_call
  have cv := Order104.signed_weight_successful input.upper c weight.lower c_call
  have dv := Order104.signed_weight_successful input.upper d weight.upper d_call
  have av_real : realDenote a = realDenote input.lower * weight.lower.val := by
    dsimp only [realDenote]; exact_mod_cast av
  have bv_real : realDenote b = realDenote input.lower * weight.upper.val := by
    dsimp only [realDenote]; exact_mod_cast bv
  have cv_real : realDenote c = realDenote input.upper * weight.lower.val := by
    dsimp only [realDenote]; exact_mod_cast cv
  have dv_real : realDenote d = realDenote input.upper * weight.upper.val := by
    dsimp only [realDenote]; exact_mod_cast dv
  have a_bounds : realDenote output.lower ≤ realDenote a ∧ realDenote a ≤ realDenote output.upper := by
    dsimp only [realDenote]
    exact ⟨by exact_mod_cast corners.1.1,by exact_mod_cast corners.1.2⟩
  have b_bounds : realDenote output.lower ≤ realDenote b ∧ realDenote b ≤ realDenote output.upper := by
    dsimp only [realDenote]
    exact ⟨by exact_mod_cast corners.2.1.1,by exact_mod_cast corners.2.1.2⟩
  have c_bounds : realDenote output.lower ≤ realDenote c ∧ realDenote c ≤ realDenote output.upper := by
    dsimp only [realDenote]
    exact ⟨by exact_mod_cast corners.2.2.1.1,by exact_mod_cast corners.2.2.1.2⟩
  have d_bounds : realDenote output.lower ≤ realDenote d ∧ realDenote d ≤ realDenote output.upper := by
    dsimp only [realDenote]
    exact ⟨by exact_mod_cast corners.2.2.2.1,by exact_mod_cast corners.2.2.2.2⟩
  rw [av_real] at a_bounds
  rw [bv_real] at b_bounds
  rw [cv_real] at c_bounds
  rw [dv_real] at d_bounds
  exact ⟨corners_lower _ _ _ _ _ _ _ inside.1 inside.2 weight_inside.1 weight_inside.2
      a_bounds.1 b_bounds.1 c_bounds.1 d_bounds.1,
    corners_upper _ _ _ _ _ _ _ inside.1 inside.2 weight_inside.1 weight_inside.2
      a_bounds.2 b_bounds.2 c_bounds.2 d_bounds.2⟩

theorem exact_call (input : Integer) : Interval.exact input = ok {lower := input,upper := input} := by
  unfold Interval.exact
  rw [integer_clone,bind_tc_ok]

def weightThree (input : Interval) (weights : Array cartesian.stokes3.stress.patch.weights.PatchWeight3 3#usize) :
    Result (core.result.Result Interval PatchError) := do
  let first ← Array.index_usize weights 0#usize
  rustThen (Interval.weight input first) fun first_product => do
    let second ← Array.index_usize weights 1#usize
    rustThen (Interval.weight first_product second) fun second_product => do
      let third ← Array.index_usize weights 2#usize
      Interval.weight second_product third

theorem term_call (stress : U64) (lengths : Array U64 2#usize)
    (weights : Array cartesian.stokes3.stress.patch.weights.PatchWeight3 3#usize) :
    cartesian.stokes3.stress.patch.kernel.term stress lengths weights = (do
      let first ← Array.index_usize lengths 0#usize
      let second ← Array.index_usize lengths 1#usize
      rustThen (Integer.product (Array.make 3#usize [stress,first,second])) fun product =>
        weightThree {lower := product,upper := product} weights) := by
  with_unfolding_all
  unfold cartesian.stokes3.stress.patch.kernel.term
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro first _
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro second _
  unfold rustThen
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro returned _
  cases returned with
  | Err error => rfl
  | Ok product =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,exact_call]
    unfold weightThree rustThen
    apply (Aeneas.Std.bind_eq_iff _ _ _).2
    intro first_weight _
    apply (Aeneas.Std.bind_eq_iff _ _ _).2
    intro first_product _
    cases first_product with
    | Err error => rfl
    | Ok first_product =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro second_weight _
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro second_product _
      cases second_product with
      | Err error => rfl
      | Ok second_product =>
        simp only [bind_tc_ok]

def weight0 (weights : Array PatchWeight3 3#usize) : PatchWeight3 :=
  weights.val[0]'(by rw [weights.property]; decide)

def weight1 (weights : Array PatchWeight3 3#usize) : PatchWeight3 :=
  weights.val[1]'(by rw [weights.property]; decide)

def weight2 (weights : Array PatchWeight3 3#usize) : PatchWeight3 :=
  weights.val[2]'(by rw [weights.property]; decide)

private theorem readLength0 (lengths : Array U64 2#usize) :
    Array.index_usize lengths 0#usize = ok (length0 lengths) :=
  array_read lengths 0#usize (by rw [lengths.property]; decide)

private theorem readLength1 (lengths : Array U64 2#usize) :
    Array.index_usize lengths 1#usize = ok (length1 lengths) :=
  array_read lengths 1#usize (by rw [lengths.property]; decide)

private theorem readWeight0 (weights : Array PatchWeight3 3#usize) :
    Array.index_usize weights 0#usize = ok (weight0 weights) :=
  array_read weights 0#usize (by rw [weights.property]; decide)

private theorem readWeight1 (weights : Array PatchWeight3 3#usize) :
    Array.index_usize weights 1#usize = ok (weight1 weights) :=
  array_read weights 1#usize (by rw [weights.property]; decide)

private theorem readWeight2 (weights : Array PatchWeight3 3#usize) :
    Array.index_usize weights 2#usize = ok (weight2 weights) :=
  array_read weights 2#usize (by rw [weights.property]; decide)

private theorem term_stages (stress : U64) (lengths : Array U64 2#usize)
    (weights : Array PatchWeight3 3#usize) (output : Interval)
    (actual : cartesian.stokes3.stress.patch.kernel.term stress lengths weights = ok (.Ok output)) :
    ∃ product : Integer, ∃ first second : Interval,
      Integer.product (Array.make 3#usize [stress, length0 lengths, length1 lengths]) = ok (.Ok product) ∧
      Interval.weight {lower := product, upper := product} (weight0 weights) = ok (.Ok first) ∧
      Interval.weight first (weight1 weights) = ok (.Ok second) ∧
      Interval.weight second (weight2 weights) = ok (.Ok output) := by
  rw [term_call, readLength0, bind_tc_ok, readLength1, bind_tc_ok] at actual
  obtain ⟨product, multiplied, tail⟩ := SuccessfulCall.successful _ _ _ actual
  unfold weightThree at tail
  rw [readWeight0, bind_tc_ok] at tail
  obtain ⟨first, weighted0, tail⟩ := SuccessfulCall.successful _ _ _ tail
  rw [readWeight1, bind_tc_ok] at tail
  obtain ⟨second, weighted1, tail⟩ := SuccessfulCall.successful _ _ _ tail
  rw [readWeight2, bind_tc_ok] at tail
  exact ⟨product, first, second, multiplied, weighted0, weighted1, tail⟩

private theorem term_product (stress : U64) (lengths : Array U64 2#usize) (product : Integer)
    (actual : Integer.product (Array.make 3#usize [stress, length0 lengths, length1 lengths]) =
      ok (.Ok product)) :
    Word104.FiniteWord stress ∧ Word104.FiniteWord (length0 lengths) ∧
    Word104.FiniteWord (length1 lengths) ∧ intDenote product =
      Word104.units stress * Word104.units (length0 lengths) * Word104.units (length1 lengths) :=
  Word104.product_successful _ product actual

/-- Both emitted endpoint registers are exactly the extrema from the actual
ordered sequence of signed integer products. -/
theorem term_exact_endpoints (stress : U64) (lengths : Array U64 2#usize)
    (weights : Array PatchWeight3 3#usize) (output : Interval)
    (actual : cartesian.stokes3.stress.patch.kernel.term stress lengths weights = ok (.Ok output)) :
    let product := Word104.units stress * Word104.units (length0 lengths) * Word104.units (length1 lengths)
    endpoints output =
      weightHull (weightHull (weightHull (product, product) (weight0 weights)) (weight1 weights))
        (weight2 weights) := by
  obtain ⟨product, first, second, multiplied, weighted0, weighted1, weighted2⟩ :=
    term_stages stress lengths weights output actual
  have exactProduct := (term_product stress lengths product multiplied).2.2.2
  rw [weight_exact_endpoints second output _ weighted2, weight_exact_endpoints first second _ weighted1,
    weight_exact_endpoints _ first _ weighted0]
  simp only [endpoints, exactProduct]

def WeightContains (bounds : PatchWeight3) (value : ℝ) : Prop :=
  (bounds.lower.val : ℝ) ≤ value ∧ value ≤ bounds.upper.val

theorem term_successful_units (stress : U64) (lengths : Array U64 2#usize)
    (weights : Array PatchWeight3 3#usize) (output : Interval) (x y z : ℝ)
    (inside0 : WeightContains (weight0 weights) x) (inside1 : WeightContains (weight1 weights) y)
    (inside2 : WeightContains (weight2 weights) z)
    (actual : cartesian.stokes3.stress.patch.kernel.term stress lengths weights = ok (.Ok output)) :
    Word104.FiniteWord stress ∧ Word104.FiniteWord (length0 lengths) ∧ Word104.FiniteWord (length1 lengths) ∧
      Contains output ((Word104.units stress : ℝ) * Word104.units (length0 lengths) *
        Word104.units (length1 lengths) * x * y * z) := by
  obtain ⟨product, first, second, multiplied, weighted0, weighted1, weighted2⟩ :=
    term_stages stress lengths weights output actual
  obtain ⟨s, a, b, product_value⟩ := term_product stress lengths product multiplied
  have first_value := weight_successful {lower := product, upper := product} first _
    (realDenote product) x ⟨le_rfl, le_rfl⟩ inside0 weighted0
  have second_value := weight_successful first second _ _ y first_value inside1 weighted1
  have third_value := weight_successful second output _ _ z second_value inside2 weighted2
  have scaled : realDenote product = (Word104.units stress : ℝ) * Word104.units (length0 lengths) *
      Word104.units (length1 lengths) := by
    dsimp only [realDenote]
    exact_mod_cast product_value
  exact ⟨s, a, b, by simpa only [scaled] using third_value⟩

def Q48Contains (bounds : PatchWeight3) (value : ℝ) : Prop :=
  (bounds.lower.val : ℝ) / 2 ^ 48 ≤ value ∧ value ≤ (bounds.upper.val : ℝ) / 2 ^ 48

private theorem weight_scale (bounds : PatchWeight3) (value : ℝ) (inside : Q48Contains bounds value) :
    WeightContains bounds (value * (2 : ℝ) ^ 48) :=
  ⟨(div_le_iff₀ (by positivity)).mp inside.1, (le_div_iff₀ (by positivity)).mp inside.2⟩

private theorem normalize (s a b x y z u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (s * a * b * (x * v) * (y * v) * (z * v)) / (u * u * u * v * v * v) =
      (s / u) * (a / u) * (b / u) * x * y * z := by
  field_simp

/-- Endpoints of the actual sign-aware three-weight multiplication enclose
the term in physical units. The selected weights may have either sign. -/
theorem term_successful (stress : U64) (lengths : Array U64 2#usize)
    (weights : Array PatchWeight3 3#usize) (output : Interval) (x y z : ℝ)
    (inside0 : Q48Contains (weight0 weights) x) (inside1 : Q48Contains (weight1 weights) y)
    (inside2 : Q48Contains (weight2 weights) z)
    (actual : cartesian.stokes3.stress.patch.kernel.term stress lengths weights = ok (.Ok output)) :
    Word104.FiniteWord stress ∧ Word104.FiniteWord (length0 lengths) ∧ Word104.FiniteWord (length1 lengths) ∧
    let value := Word104.decoded stress * Word104.decoded (length0 lengths) *
      Word104.decoded (length1 lengths) * x * y * z
    dyadic 3366 output.lower ≤ value ∧ value ≤ dyadic 3366 output.upper := by
  let v := (2 : ℝ) ^ 48
  obtain ⟨s, a, b, endpoints⟩ := term_successful_units stress lengths weights output (x * v) (y * v) (z * v)
    (weight_scale _ _ inside0) (weight_scale _ _ inside1) (weight_scale _ _ inside2) actual
  have scale : (2 : ℝ) ^ 3366 = (2 : ℝ) ^ 1074 * 2 ^ 1074 * 2 ^ 1074 * v * v * v := by
    dsimp only [v]
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have represented : ((Word104.units stress : ℝ) * Word104.units (length0 lengths) *
      Word104.units (length1 lengths) * (x * v) * (y * v) * (z * v)) / (2 : ℝ) ^ 3366 =
      Word104.decoded stress * Word104.decoded (length0 lengths) * Word104.decoded (length1 lengths) *
        x * y * z := by
    rw [scale]
    exact normalize _ _ _ _ _ _ _ _ (by positivity) (by positivity)
  have positiveBase : 0 ≤ (2 : ℝ) ^ 3366 := by positivity
  exact ⟨s, a, b, by
    rw [← represented]
    exact ⟨div_le_div_of_nonneg_right endpoints.1 positiveBase,
      div_le_div_of_nonneg_right endpoints.2 positiveBase⟩⟩

end Navier.PeriodicPatchTractionSource.Term

/-- info: 'Navier.PeriodicPatchTractionSource.Term.term_exact_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.Term.term_exact_endpoints

/-- info: 'Navier.PeriodicPatchTractionSource.Term.term_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.Term.term_successful
