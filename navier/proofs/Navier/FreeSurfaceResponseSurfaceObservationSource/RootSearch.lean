import Navier.FreeSurfaceResponseSurfaceObservationSource.RootArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! Successful-return invariants for the emitted fixed 65-step Q64 searches.
The proofs follow the actual checked scalar arithmetic and predicate calls.
-/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.RootSearch

open RootArithmetic SharedArithmetic
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev State := U128 × U128 × I32

private theorem subtract_successful (left right output : U128)
    (actual : left - right = ok output) :
    right.val ≤ left.val ∧ output.val = left.val - right.val := by
  have specification := UScalar.sub_equiv left right
  rw [actual] at specification
  exact ⟨specification.1, by omega⟩

private theorem add_successful (left right output : U128)
    (actual : left + right = ok output) : output.val = left.val + right.val := by
  have specification := UScalar.add_equiv left right
  rw [actual] at specification
  exact specification.2.1

private theorem index_successful (index next : I32)
    (actual : index + 1#i32 = ok next) : next.val = index.val + 1 := by
  have specification := IScalar.add_equiv index 1#i32
  rw [actual] at specification
  simpa only [show (1#i32).val = 1 from rfl] using specification.2.1

private theorem half_successful (input output : U128)
    (actual : input / 2#u128 = ok output) : output.val = input.val / 2 := by
  have specification := U128.div_spec input (y := 2#u128) (by decide)
  simpa only [actual, spec_ok, show (2#u128).val = 2 from rfl] using specification

private theorem midpoint_bound (lower upper : ℕ)
    (lowerBound : lower ≤ unitNat) (upperBound : upper ≤ unitNat + 1)
    (ordered : lower ≤ upper) : lower + (upper - lower) / 2 ≤ unitNat := by
  omega

private theorem midpoint_below_upper (lower upper : ℕ) (ordered : lower ≤ upper) :
    lower + (upper - lower) / 2 ≤ upper := by omega

def lowerInvariant (total target : Natural) : State → Prop := fun (lower,upper,index) =>
  0 ≤ index.val ∧ index.val ≤ 65 ∧ lower.val ≤ unitNat ∧ upper.val ≤ unitNat + 1 ∧
    lower.val ^ 2 * natDenote total ≤ natDenote target

def upperInvariant (denominator target : Natural) : State → Prop := fun (lower,upper,index) =>
  0 ≤ index.val ∧ index.val ≤ 65 ∧ lower.val ≤ unitNat + 1 ∧ upper.val ≤ unitNat ∧
    natDenote target ≤ upper.val ^ 2 * natDenote denominator

local macro "extract_flow " first:term " as " value:ident ", " called:ident " at " actual:ident " excluding " forbidden:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input,rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
         exact False.elim ($forbidden error ($actual).symm)
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private theorem lower_active (total target : Natural) (lower upper : U128) (index : I32)
    (valid : lowerInvariant total target (lower,upper,index)) (active : index.val < 65)
    (flow : ControlFlow State (core.result.Result U128 free_surface.response.residual.arithmetic.Capacity))
    (forbidden : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.lower_search_loop.body total target lower upper index = ok flow) :
    ∃ next, flow = .cont next ∧ lowerInvariant total target next ∧
      next.2.2.val = index.val + 1 := by
  obtain ⟨indexLow,indexHigh,lowerBound,upperBound,accepted⟩ := valid
  unfold kernel.lower_search_loop.body at actual
  rw [if_pos (show index < 65#i32 by scalar_tac)] at actual
  obtain ⟨gap,gapCall,actual⟩ := bind_success _ _ _ actual
  obtain ⟨ordered,gapValue⟩ := subtract_successful upper lower gap gapCall
  obtain ⟨half,halfCall,actual⟩ := bind_success _ _ _ actual
  have halfValue := half_successful gap half halfCall
  obtain ⟨midpoint,midpointCall,actual⟩ := bind_success _ _ _ actual
  have midpointValue := add_successful lower half midpoint midpointCall
  have midpointBound : midpoint.val ≤ unitNat := by
    rw [midpointValue,halfValue,gapValue]
    exact midpoint_bound lower.val upper.val lowerBound upperBound ordered
  extract_flow (kernel.lower_predicate midpoint total target) as answer,predicateCall at actual excluding forbidden
  have predicate := lower_predicate_successful midpoint total target answer predicateCall
  cases answer with
  | false =>
    simp only [Bool.false_eq_true, reduceIte, bind_tc_ok] at actual
    obtain ⟨next,nextCall,actual⟩ := bind_success _ _ _ actual
    have nextValue := index_successful index next nextCall
    refine ⟨(lower,midpoint,next), (Result.ok.inj actual).symm, ?_, nextValue⟩
    exact ⟨by omega,by omega,lowerBound,by omega,accepted⟩
  | true =>
    simp only [reduceIte, bind_tc_ok] at actual
    obtain ⟨next,nextCall,actual⟩ := bind_success _ _ _ actual
    have nextValue := index_successful index next nextCall
    refine ⟨(midpoint,upper,next), (Result.ok.inj actual).symm, ?_, nextValue⟩
    exact ⟨by omega,by omega,midpointBound,upperBound,predicate.mp rfl⟩

private theorem upper_active (denominator target : Natural) (lower upper : U128) (index : I32)
    (valid : upperInvariant denominator target (lower,upper,index)) (active : index.val < 65)
    (flow : ControlFlow State (core.result.Result U128 free_surface.response.residual.arithmetic.Capacity))
    (forbidden : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.upper_search_loop.body denominator target lower upper index = ok flow) :
    ∃ next, flow = .cont next ∧ upperInvariant denominator target next ∧
      next.2.2.val = index.val + 1 := by
  obtain ⟨indexLow,indexHigh,lowerBound,upperBound,accepted⟩ := valid
  unfold kernel.upper_search_loop.body at actual
  rw [if_pos (show index < 65#i32 by scalar_tac)] at actual
  obtain ⟨gap,gapCall,actual⟩ := bind_success _ _ _ actual
  obtain ⟨ordered,gapValue⟩ := subtract_successful upper lower gap gapCall
  obtain ⟨half,halfCall,actual⟩ := bind_success _ _ _ actual
  have halfValue := half_successful gap half halfCall
  obtain ⟨midpoint,midpointCall,actual⟩ := bind_success _ _ _ actual
  have midpointValue := add_successful lower half midpoint midpointCall
  have midpointBound : midpoint.val ≤ unitNat := by
    rw [midpointValue,halfValue,gapValue]
    exact (midpoint_below_upper lower.val upper.val ordered).trans upperBound
  extract_flow (kernel.upper_predicate midpoint denominator target) as answer,predicateCall at actual excluding forbidden
  have predicate := upper_predicate_successful midpoint denominator target answer predicateCall
  cases answer with
  | false =>
    simp only [Bool.false_eq_true, reduceIte] at actual
    obtain ⟨pair,pairCall,actual⟩ := bind_success _ _ _ actual
    obtain ⟨lowerNext,lowerNextCall,pairCall⟩ := bind_success _ _ _ pairCall
    cases pairCall
    have lowerNextValue := add_successful midpoint 1#u128 lowerNext lowerNextCall
    obtain ⟨next,nextCall,actual⟩ := bind_success _ _ _ actual
    have nextValue := index_successful index next nextCall
    refine ⟨(lowerNext,upper,next), (Result.ok.inj actual).symm, ?_, nextValue⟩
    refine ⟨by omega,by omega,?_,upperBound,accepted⟩
    rw [lowerNextValue]
    simpa only [show (1#u128).val = 1 from rfl] using
      (show midpoint.val + 1 ≤ unitNat + 1 by omega)
  | true =>
    simp only [reduceIte, bind_tc_ok] at actual
    obtain ⟨next,nextCall,actual⟩ := bind_success _ _ _ actual
    have nextValue := index_successful index next nextCall
    refine ⟨(lower,midpoint,next), (Result.ok.inj actual).symm, ?_, nextValue⟩
    exact ⟨by omega,by omega,lowerBound,midpointBound,predicate.mp rfl⟩

theorem lower_loop_successful (total target : Natural) (lower upper : U128) (index : I32)
    (valid : lowerInvariant total target (lower,upper,index)) (output : U128)
    (actual : kernel.lower_search_loop total target lower upper index = ok (.Ok output)) :
    output.val ≤ unitNat ∧ output.val ^ 2 * natDenote total ≤ natDenote target := by
  unfold kernel.lower_search_loop at actual
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := fun (lower,upper,index) => kernel.lower_search_loop.body total target lower upper index)
    (invariant := lowerInvariant total target) (measure := fun state : State => 65 - state.2.2.val.toNat)
    (post := fun result : core.result.Result U128 free_surface.response.residual.arithmetic.Capacity =>
      match result with | .Err _ => True | .Ok q => q.val ≤ unitNat ∧ q.val ^ 2 * natDenote total ≤ natDenote target)
    (preserves := ?_) (finishes := ?_) (state := (lower,upper,index)) (valid := valid)
    (output := .Ok output) (actual := actual)
  · rintro ⟨lower,upper,index⟩ ⟨lowerNext,upperNext,next⟩ valid called
    by_cases active : index.val < 65
    · obtain ⟨state,same,nextValid,advance⟩ := lower_active total target lower upper index valid active
        (.cont (lowerNext,upperNext,next)) (by intro error; simp) called
      cases same
      change next.val = index.val + 1 at advance
      change lowerInvariant total target (lowerNext,upperNext,next) ∧ 65 - next.val.toNat < 65 - index.val.toNat
      refine ⟨nextValid, ?_⟩
      obtain ⟨indexLow,_,_,_,_⟩ := valid
      omega
    · unfold kernel.lower_search_loop.body at called
      dsimp only at called
      rw [if_neg (show ¬index < 65#i32 by scalar_tac)] at called
      cases called
  · rintro ⟨lower,upper,index⟩ result valid called
    cases result with
    | Err error => trivial
    | Ok output =>
      by_cases active : index.val < 65
      · obtain ⟨_,impossible,_⟩ := lower_active total target lower upper index valid active
          (.done (.Ok output)) (by intro error; simp) called
        cases impossible
      · unfold kernel.lower_search_loop.body at called
        dsimp only at called
        rw [if_neg (show ¬index < 65#i32 by scalar_tac)] at called
        cases called
        exact ⟨valid.2.2.1,valid.2.2.2.2⟩

theorem upper_loop_successful (denominator target : Natural) (lower upper : U128) (index : I32)
    (valid : upperInvariant denominator target (lower,upper,index)) (output : U128)
    (actual : kernel.upper_search_loop denominator target lower upper index = ok (.Ok output)) :
    output.val ≤ unitNat ∧ natDenote target ≤ output.val ^ 2 * natDenote denominator := by
  unfold kernel.upper_search_loop at actual
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := fun (lower,upper,index) => kernel.upper_search_loop.body denominator target lower upper index)
    (invariant := upperInvariant denominator target) (measure := fun state : State => 65 - state.2.2.val.toNat)
    (post := fun result : core.result.Result U128 free_surface.response.residual.arithmetic.Capacity =>
      match result with | .Err _ => True | .Ok q => q.val ≤ unitNat ∧ natDenote target ≤ q.val ^ 2 * natDenote denominator)
    (preserves := ?_) (finishes := ?_) (state := (lower,upper,index)) (valid := valid)
    (output := .Ok output) (actual := actual)
  · rintro ⟨lower,upper,index⟩ ⟨lowerNext,upperNext,next⟩ valid called
    by_cases active : index.val < 65
    · obtain ⟨state,same,nextValid,advance⟩ := upper_active denominator target lower upper index valid active
        (.cont (lowerNext,upperNext,next)) (by intro error; simp) called
      cases same
      change next.val = index.val + 1 at advance
      change upperInvariant denominator target (lowerNext,upperNext,next) ∧ 65 - next.val.toNat < 65 - index.val.toNat
      refine ⟨nextValid, ?_⟩
      obtain ⟨indexLow,_,_,_,_⟩ := valid
      omega
    · unfold kernel.upper_search_loop.body at called
      dsimp only at called
      rw [if_neg (show ¬index < 65#i32 by scalar_tac)] at called
      cases called
  · rintro ⟨lower,upper,index⟩ result valid called
    cases result with
    | Err error => trivial
    | Ok output =>
      by_cases active : index.val < 65
      · obtain ⟨_,impossible,_⟩ := upper_active denominator target lower upper index valid active
          (.done (.Ok output)) (by intro error; simp) called
        cases impossible
      · unfold kernel.upper_search_loop.body at called
        dsimp only at called
        rw [if_neg (show ¬index < 65#i32 by scalar_tac)] at called
        cases called
        exact ⟨valid.2.2.2.1,valid.2.2.2.2⟩

theorem lower_search_successful (total target : Natural) (output : U128)
    (actual : kernel.lower_search total target = ok (.Ok output)) :
    output.val ≤ unitNat ∧ output.val ^ 2 * natDenote total ≤ natDenote target := by
  unfold kernel.lower_search at actual
  rw [unit_call,bind_tc_ok] at actual
  obtain ⟨upper,upperCall,actual⟩ := bind_success _ _ _ actual
  have upperValue := add_successful unit 1#u128 upper upperCall
  apply lower_loop_successful total target 0#u128 upper 0#i32 _ output actual
  simp only [lowerInvariant,show (0#u128).val = 0 from rfl,show (0#i32).val = 0 from rfl]
  refine ⟨by omega,by omega,by positivity,?_,by simp⟩
  simpa only [unit_value,show (1#u128).val = 1 from rfl] using upperValue.le

theorem upper_search_successful (denominator target : Natural)
    (initial : natDenote target ≤ 2 ^ 128 * natDenote denominator) (output : U128)
    (actual : kernel.upper_search denominator target = ok (.Ok output)) :
    output.val ≤ unitNat ∧ natDenote target ≤ output.val ^ 2 * natDenote denominator := by
  unfold kernel.upper_search at actual
  rw [unit_call,bind_tc_ok] at actual
  apply upper_loop_successful denominator target 0#u128 unit 0#i32 _ output actual
  simp only [upperInvariant,show (0#u128).val = 0 from rfl,show (0#i32).val = 0 from rfl,unit_value]
  exact ⟨by omega,by omega,by positivity,le_rfl,by simpa only [unit_square] using initial⟩

end Navier.FreeSurfaceResponseSurfaceObservationSource.RootSearch
