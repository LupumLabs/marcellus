import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Exact copies of arbitrary words. No addition or floating arithmetic is used. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetailSource.WordPartition

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response
open ArrayFacts

abbrev Words := Array U64 8#usize
abbrev Accumulator := Words × Words × Usize

def retained (source : Words) (old target : Usize) : Words :=
  ⟨List.ofFn (fun index : Fin 8 =>
    if index.val < old.val ∧ index.val < target.val then entry source index else 0#u64), by simp⟩

def discarded (source : Words) (old target : Usize) : Words :=
  ⟨List.ofFn (fun index : Fin 8 =>
    if target.val ≤ index.val ∧ index.val < old.val then entry source index else 0#u64), by simp⟩

@[simp] theorem retained_entry (source : Words) (old target : Usize) (index : Fin 8) :
    entry (retained source old target) index =
      if index.val < old.val ∧ index.val < target.val then entry source index else 0#u64 := by
  simp only [retained, entry, List.getElem_ofFn]

@[simp] theorem discarded_entry (source : Words) (old target : Usize) (index : Fin 8) :
    entry (discarded source old target) index =
      if target.val ≤ index.val ∧ index.val < old.val then entry source index else 0#u64 := by
  simp only [discarded, entry, List.getElem_ofFn]

private def invariant (source : Words) (old target : Usize) (state : Accumulator) : Prop :=
  state.2.2.val ≤ 8 ∧
    (∀ index : Fin 8, entry state.1 index =
      if index.val < state.2.2.val ∧ index.val < old.val ∧ index.val < target.val
      then entry source index else 0#u64) ∧
    (∀ index : Fin 8, entry state.2.1 index =
      if index.val < state.2.2.val ∧ target.val ≤ index.val ∧ index.val < old.val
      then entry source index else 0#u64)

private def advance (source : Words) (old target : Usize) (state : Accumulator)
    (inside : state.2.2.val < 8) : Accumulator :=
  (if state.2.2.val < old.val ∧ state.2.2.val < target.val
    then state.1.set state.2.2 (entry source ⟨state.2.2.val, inside⟩) else state.1,
   if target.val ≤ state.2.2.val ∧ state.2.2.val < old.val
    then state.2.1.set state.2.2 (entry source ⟨state.2.2.val, inside⟩) else state.2.1,
   small (state.2.2.val + 1) (by omega))

private theorem body_inside (source : Words) (old target : Usize) (state : Accumulator)
    (inside : state.2.2.val < 8) :
    detail.words.split_vertical_words_loop.body source old target state.1 state.2.1 state.2.2 =
      ok (.cont (advance source old target state inside)) := by
  rcases state with ⟨kept, lost, index⟩
  change index.val < 8 at inside
  unfold detail.words.split_vertical_words_loop.body
  have active : index < MAX_VERTICAL := by simpa [MAX_VERTICAL] using inside
  rw [if_pos active]
  by_cases before_old : index < old
  · rw [if_pos before_old]
    by_cases before_target : index < target
    · simp only [if_pos before_target, entry_call source index inside, bind_tc_ok,
        update_call kept index inside, add_one index inside]
      have old_nat := (UScalar.lt_equiv index old).mp before_old
      have target_nat := (UScalar.lt_equiv index target).mp before_target
      simp [advance, old_nat, target_nat, Nat.not_le_of_gt target_nat]
    · simp only [if_neg before_target, entry_call source index inside, bind_tc_ok,
        update_call lost index inside, add_one index inside]
      have old_nat := (UScalar.lt_equiv index old).mp before_old
      have target_nat : target.val ≤ index.val := by
        exact Nat.le_of_not_gt (by simpa only [UScalar.lt_equiv] using before_target)
      simp [advance, old_nat, target_nat, Nat.not_lt.mpr target_nat]
  · simp only [if_neg before_old, bind_tc_ok, add_one index inside]
    have old_nat : ¬index.val < old.val := by simpa only [UScalar.lt_equiv] using before_old
    simp [advance, old_nat]

private theorem advance_invariant (source : Words) (old target : Usize) (state : Accumulator)
    (valid : invariant source old target state) (inside : state.2.2.val < 8) :
    invariant source old target (advance source old target state inside) := by
  rcases state with ⟨kept, lost, index⟩
  change index.val < 8 at inside
  dsimp only [invariant] at valid
  rcases valid with ⟨bounded, kept_valid, lost_valid⟩
  refine ⟨by simp only [advance, small_val]; omega, ?_, ?_⟩
  · intro query
    have query_bound : query.val < 8 := query.isLt
    dsimp only [advance]
    simp only [small_val]
    split_ifs <;> simp only [entry_set, kept_valid]
    all_goals split_ifs <;> simp_all
    all_goals first
      | omega
      | apply congrArg (entry source)
        apply Fin.ext
        change index.val = query.val
        omega
  · intro query
    have query_bound : query.val < 8 := query.isLt
    dsimp only [advance]
    simp only [small_val]
    split_ifs <;> simp only [entry_set, lost_valid]
    all_goals split_ifs <;> simp_all
    all_goals first
      | omega
      | apply congrArg (entry source)
        apply Fin.ext
        change index.val = query.val
        omega

theorem loop_call (source : Words) (old target : Usize) :
    detail.words.split_vertical_words_loop source old target
      (Array.repeat 8#usize 0#u64) (Array.repeat 8#usize 0#u64) 0#usize =
      ok (retained source old target, discarded source old target) := by
  have verified :
      loop (fun state : Accumulator =>
        detail.words.split_vertical_words_loop.body source old target state.1 state.2.1 state.2.2)
        (Array.repeat 8#usize 0#u64, Array.repeat 8#usize 0#u64, 0#usize)
        ⦃ output => output = (retained source old target, discarded source old target) ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state : Accumulator => 8 - state.2.2.val)
      (inv := invariant source old target)
    · intro state valid
      by_cases inside : state.2.2.val < 8
      · rw [body_inside source old target state inside, spec_ok]
        refine ⟨advance_invariant source old target state valid inside, ?_⟩
        simp only [advance, small_val]
        omega
      · have at_end : state.2.2.val = 8 := by have := valid.1; omega
        have inactive : ¬state.2.2 < MAX_VERTICAL := by simpa [MAX_VERTICAL] using inside
        simp only [detail.words.split_vertical_words_loop.body, if_neg inactive, spec_ok]
        apply Prod.ext
        · apply array_ext
          intro query
          simpa [at_end, query.isLt] using valid.2.1 query
        · apply array_ext
          intro query
          simpa [at_end, query.isLt] using valid.2.2 query
    · refine ⟨by decide, ?_, ?_⟩ <;> intro query <;> simp
  obtain ⟨output, called, same⟩ := spec_imp_exists verified
  simpa only [same, detail.words.split_vertical_words_loop] using called

theorem split_call (source : Words) (old target : Usize)
    (old_admitted : old.val ≤ 8) (target_admitted : target.val ≤ 8) :
    detail.words.split_vertical_words source old target =
      ok (some ⟨retained source old target, discarded source old target⟩) := by
  have old_inside : ¬old > MAX_VERTICAL := by simpa [MAX_VERTICAL] using Nat.not_lt.mpr old_admitted
  have target_inside : ¬target > MAX_VERTICAL := by simpa [MAX_VERTICAL] using Nat.not_lt.mpr target_admitted
  simp only [detail.words.split_vertical_words, if_neg old_inside, if_neg target_inside,
    loop_call, bind_tc_ok]
  rfl

theorem split_refuses (source : Words) (old target : Usize)
    (outside : 8 < old.val ∨ 8 < target.val) :
    detail.words.split_vertical_words source old target = ok none := by
  simp only [detail.words.split_vertical_words]
  rcases outside with left | right
  · have active : old > MAX_VERTICAL := by simpa [MAX_VERTICAL] using left
    simp only [if_pos active]
  · have active : target > MAX_VERTICAL := by simpa [MAX_VERTICAL] using right
    by_cases left : old > MAX_VERTICAL <;> simp [left, active]

end Navier.FreeSurfaceResponseDetailSource.WordPartition
