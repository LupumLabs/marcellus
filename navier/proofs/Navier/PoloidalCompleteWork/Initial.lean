import Navier.PoloidalCompleteWork.Input
import Navier.PoloidalCompleteWork.Kernel

/-! The two actual bounded denominator loops. Arithmetic capacity may refuse;
every successful value retains all four original denominator words. -/
namespace Navier.PoloidalCompleteWork.Initial
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

def denominatorPrefix (input : Meaning.Input) (skip : Option (Fin 4)) (count : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < count ∧ skip≠some i),
    (initialWords input i).denominator.val

theorem prefix_zero (input : Meaning.Input) (skip : Option (Fin 4)) :
    denominatorPrefix input skip 0=1 := by simp [denominatorPrefix]

theorem prefix_step (input : Meaning.Input) (skip : Option (Fin 4)) (index : Fin 4) :
    denominatorPrefix input skip (index.val+1)=denominatorPrefix input skip index.val*
      (if skip=some index then 1 else (initialWords input index).denominator.val) := by
  cases skip with
  | none => fin_cases index <;> simp [denominatorPrefix,Finset.prod_filter,Fin.prod_univ_succ] <;> ring
  | some selected =>
    fin_cases selected <;> fin_cases index <;>
      simp [denominatorPrefix,Finset.prod_filter,Fin.prod_univ_succ] <;> ring

theorem prefix_all (input : Meaning.Input) :
    denominatorPrefix input none 4=commonDenominator input := by
  simp [denominatorPrefix,commonDenominator]

theorem prefix_others (input : Meaning.Input) (selected : Fin 4) :
    denominatorPrefix input (some selected) 4=
      ∏ i ∈ Finset.univ.erase selected,(initialWords input i).denominator.val := by
  unfold denominatorPrefix
  congr 1
  ext i
  simp [ne_comm]

theorem common_loop_spec (input : Meaning.Input) (common : Natural) (index : Std.Usize)
    (inside : index.val≤4) (value : natValue common=denominatorPrefix input none index.val) :
    free_surface.complete_work.poloidal.initial_common_denominator_loop input common index ⦃ reply =>
      ReplyMeaning (fun out => natValue out=commonDenominator input) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.initial_common_denominator_loop
  apply loop.spec_decr_nat
    (measure := fun state : Natural×Std.Usize => 4-state.2.val)
    (inv := fun state : Natural×Std.Usize => state.2.val≤4 ∧
      natValue state.1=denominatorPrefix input none state.2.val)
    (post := fun reply => ReplyMeaning (fun out => natValue out=commonDenominator input) reply)
    (body := fun state =>
      free_surface.complete_work.poloidal.initial_common_denominator_loop.body input state.1 state.2)
    (x := (common,index))
  · intro state invariant
    rcases state with ⟨current,count⟩
    rcases invariant with ⟨bound,current_value⟩
    change count.val≤4 at bound
    change natValue current=denominatorPrefix input none count.val at current_value
    unfold free_surface.complete_work.poloidal.initial_common_denominator_loop.body
    by_cases within : count.val < 4
    · have admitted : count < 4#usize := by scalar_tac
      have read := Input.array_index input.initial count within
      change Array.index_usize input.initial count=ok (initialWords input ⟨count.val,within⟩) at read
      rw [if_pos admitted,read,bind_tc_ok]
      obtain ⟨reply,called,meaning⟩ := spec_imp_exists
        (Kernel.times_spec current (initialWords input ⟨count.val,within⟩).denominator .CommonDenominator)
      rw [called,bind_tc_ok]
      cases reply with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
      | Ok out =>
        change natValue out=natValue current*(initialWords input ⟨count.val,within⟩).denominator.val at meaning
        obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x:=count) (y:=1#usize) (by scalar_tac))
        have next_count : next.val=count.val+1 := by scalar_tac
        simp only [core.result.Result.Insts.CoreOpsTry.branch,advanced,bind_tc_ok,spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [next_count,meaning,current_value]
        exact (prefix_step input none ⟨count.val,within⟩).symm
    · have stopped : ¬count < 4#usize := by scalar_tac
      have at_end : count.val=4 := by omega
      simp only [if_neg stopped,spec_ok,ReplyMeaning]
      rw [current_value,at_end,prefix_all]
  · exact ⟨inside,value⟩

theorem common_spec (input : Meaning.Input) :
    free_surface.complete_work.poloidal.initial_common_denominator input ⦃ reply =>
      ReplyMeaning (fun out => natValue out=commonDenominator input) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.initial_common_denominator
  obtain ⟨one,called,value⟩ := spec_imp_exists (Kernel.natural_spec 1#u64)
  rw [called,bind_tc_ok]
  exact common_loop_spec input one 0#usize (by decide) (by simpa [prefix_zero] using value)

theorem scaled_signed_magnitude (input : Meaning.Input) (selected : Fin 4) :
    (if (initialWords input selected).negative then
      -(((initialWords input selected).magnitude.val*
        denominatorPrefix input (some selected) 4:ℕ):ℤ)
    else (((initialWords input selected).magnitude.val*
        denominatorPrefix input (some selected) 4:ℕ):ℤ))=scaledInitial input selected := by
  rw [prefix_others]
  cases sign : (initialWords input selected).negative <;>
    simp [scaledInitial,rawSigned,sign,Nat.cast_mul,Nat.cast_prod]

theorem scaled_component_loop_spec (input : Meaning.Input) (component : Std.Usize)
    (selected_inside : component.val < 4) (magnitude : Natural) (index : Std.Usize)
    (inside : index.val≤4)
    (value : natValue magnitude=(initialWords input ⟨component.val,selected_inside⟩).magnitude.val*
      denominatorPrefix input (some ⟨component.val,selected_inside⟩) index.val) :
    free_surface.complete_work.poloidal.scaled_initial_component_loop input.initial component magnitude index ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧
        signedValue out=scaledInitial input ⟨component.val,selected_inside⟩) reply ⦄ := by
  let selected : Fin 4 := ⟨component.val,selected_inside⟩
  unfold free_surface.complete_work.poloidal.scaled_initial_component_loop
  apply loop.spec_decr_nat
    (measure := fun state : Natural×Std.Usize => 4-state.2.val)
    (inv := fun state : Natural×Std.Usize => state.2.val≤4 ∧
      natValue state.1=(initialWords input selected).magnitude.val*
        denominatorPrefix input (some selected) state.2.val)
    (post := fun reply => ReplyMeaning (fun out => Canonical out ∧
      signedValue out=scaledInitial input selected) reply)
    (body := fun state =>
      free_surface.complete_work.poloidal.scaled_initial_component_loop.body
        input.initial component state.1 state.2)
    (x := (magnitude,index))
  · intro state invariant
    rcases state with ⟨current,count⟩
    rcases invariant with ⟨bound,current_value⟩
    change count.val≤4 at bound
    change natValue current=(initialWords input selected).magnitude.val*
      denominatorPrefix input (some selected) count.val at current_value
    unfold free_surface.complete_work.poloidal.scaled_initial_component_loop.body
    by_cases within : count.val < 4
    · have admitted : count < 4#usize := by scalar_tac
      rw [if_pos admitted]
      obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x:=count) (y:=1#usize) (by scalar_tac))
      have next_count : next.val=count.val+1 := by scalar_tac
      by_cases different : count != component
      · have different_words : count≠component := bne_iff_ne.mp different
        have not_selected : some selected≠some (⟨count.val,within⟩:Fin 4) := by
          intro equal
          have same_fin : selected=(⟨count.val,within⟩:Fin 4) := Option.some.inj equal
          have same := congrArg (fun i : Fin 4 => i.val) same_fin
          change component.val=count.val at same
          exact different_words (UScalar.eq_of_val_eq same.symm)
        have read := Input.array_index input.initial count within
        change Array.index_usize input.initial count=ok (initialWords input ⟨count.val,within⟩) at read
        rw [if_pos different,read,bind_tc_ok]
        obtain ⟨reply,called,meaning⟩ := spec_imp_exists
          (Kernel.times_spec current (initialWords input ⟨count.val,within⟩).denominator .CommonDenominator)
        rw [called,bind_tc_ok]
        cases reply with
        | Err error =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
        | Ok out =>
          change natValue out=natValue current*(initialWords input ⟨count.val,within⟩).denominator.val at meaning
          simp only [core.result.Result.Insts.CoreOpsTry.branch,advanced,bind_tc_ok,spec_ok]
          refine ⟨⟨by omega,?_⟩,by omega⟩
          rw [next_count,meaning,current_value]
          have step := prefix_step input (some selected) ⟨count.val,within⟩
          rw [if_neg not_selected] at step
          rw [step]
          exact Nat.mul_assoc _ _ _
      · have same_words : count=component := by simpa only [bne_iff_ne,not_not] using different
        have is_selected : (some selected:Option (Fin 4))=some ⟨count.val,within⟩ := by
          congr 1
          apply Fin.ext
          exact congrArg UScalar.val same_words.symm
        rw [if_neg different,advanced,bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [next_count,current_value]
        have step := prefix_step input (some selected) ⟨count.val,within⟩
        rw [if_pos is_selected,Nat.mul_one] at step
        rw [step]
    · have stopped : ¬count < 4#usize := by scalar_tac
      have at_end : count.val=4 := by omega
      have read := Input.array_index input.initial component selected_inside
      change Array.index_usize input.initial component=ok (initialWords input selected) at read
      rw [if_neg stopped,read,bind_tc_ok]
      obtain ⟨out,called,meaning⟩ := spec_imp_exists
        (Kernel.from_parts_spec (initialWords input selected).negative current)
      rw [called,bind_tc_ok]
      simp only [spec_ok,ReplyMeaning]
      refine ⟨meaning.1,?_⟩
      rw [meaning.2,current_value,at_end,scaled_signed_magnitude]
  · exact ⟨inside,value⟩

theorem scaled_component_spec (input : Meaning.Input) (component : Std.Usize)
    (inside : component.val < 4) :
    free_surface.complete_work.poloidal.scaled_initial_component input component ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧
        signedValue out=scaledInitial input ⟨component.val,inside⟩) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.scaled_initial_component
  have read := Input.array_index input.initial component inside
  change Array.index_usize input.initial component=ok (initialWords input ⟨component.val,inside⟩) at read
  rw [read,bind_tc_ok]
  obtain ⟨magnitude,called,value⟩ := spec_imp_exists
    (Kernel.natural_spec (initialWords input ⟨component.val,inside⟩).magnitude)
  rw [called,bind_tc_ok]
  exact scaled_component_loop_spec input component inside magnitude 0#usize (by decide)
    (by simpa [prefix_zero] using value)

theorem scaled_spec (input : Meaning.Input) :
    free_surface.complete_work.poloidal.scaled_initial input ⦃ reply =>
      ReplyMeaning (fun out : Array Signed 4#usize => ∀ i : Fin 4,Canonical (arrayGet out i) ∧
        signedValue (arrayGet out i)=scaledInitial input i) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.scaled_initial
  obtain ⟨r0,c0,m0⟩ := spec_imp_exists (scaled_component_spec input 0#usize (by decide))
  rw [c0,bind_tc_ok]
  cases r0 with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    obtain ⟨r1,c1,m1⟩ := spec_imp_exists (scaled_component_spec input 1#usize (by decide))
    rw [c1,bind_tc_ok]
    cases r1 with
    | Err error =>
      simp only [
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
    | Ok b =>
      simp only [bind_tc_ok]
      obtain ⟨r2,c2,m2⟩ := spec_imp_exists (scaled_component_spec input 2#usize (by decide))
      rw [c2,bind_tc_ok]
      cases r2 with
      | Err error =>
        simp only [
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
      | Ok c =>
        simp only [bind_tc_ok]
        obtain ⟨r3,c3,m3⟩ := spec_imp_exists (scaled_component_spec input 3#usize (by decide))
        rw [c3,bind_tc_ok]
        cases r3 with
        | Err error =>
          simp only [
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from,bind_tc_ok,spec_ok,ReplyMeaning]
        | Ok d =>
          simp only [bind_tc_ok,spec_ok,ReplyMeaning]
          intro i
          fin_cases i
          · simpa [arrayGet,Array.make,ReplyMeaning] using m0
          · simpa [arrayGet,Array.make,ReplyMeaning] using m1
          · simpa [arrayGet,Array.make,ReplyMeaning] using m2
          · simpa [arrayGet,Array.make,ReplyMeaning] using m3

end
end Navier.PoloidalCompleteWork.Initial
