import Navier.Handoff.EncodingCells

/-! Complete group reconstruction preserves other owners and accumulates absolute errors. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Tolerance (value_repeat_zero)
open reference.handoff reference.handoff.rounding reference.handoff.collection

namespace Navier.SourceProofs.Handoff.Encoding

def GroupReport (group : UniformGroup) (initial output : Array Std.U64 4096#usize)
    (bound : reference.Register 66#usize) : Prop :=
  (∀ cell, cell < group.words.capacities.val.length → group.words.owners.val[cell]! = group.group →
    Encoded group cell output.val[cell]!) ∧
  (∀ cell, cell < group.words.capacities.val.length → group.words.owners.val[cell]! ≠ group.group →
    output.val[cell]! = initial.val[cell]!) ∧
  Ceil (groupError group.words group.group.val output group.words.capacities.val.length)
    (denote group.denominator) (denote bound) ∧ denote bound ≤ denote group.denominator

private abbrev GroupState := Array Std.U64 4096#usize × reference.Register 66#usize × Std.Usize

theorem round_group_spec (group : UniformGroup) (initial : Array Std.U64 4096#usize)
    (prepared : Prepared group) :
    round_group group initial ⦃ returned =>
      ∃ bound, returned.1 = .Ok bound ∧ GroupReport group initial returned.2 bound ⦄ := by
  unfold round_group round_group_loop
  apply loop.spec_decr_nat
    (measure := fun state : GroupState => group.words.capacities.val.length - state.2.2.val)
    (inv := fun state : GroupState => state.2.2.val ≤ group.words.capacities.val.length ∧
      (∀ i, i < state.2.2.val → group.words.owners.val[i]! = group.group → Encoded group i state.1.val[i]!) ∧
      (∀ i, i < group.words.capacities.val.length →
        (state.2.2.val ≤ i ∨ group.words.owners.val[i]! ≠ group.group) → state.1.val[i]! = initial.val[i]!) ∧
      denote state.2.1 = groupError group.words group.group.val state.1 state.2.2.val ∧
      denote state.2.1 ≤ denote group.denominator *
        groupSum group.words.owners group.words.capacities group.group.val state.2.2.val)
    (post := fun returned => ∃ bound, returned.1 = .Ok bound ∧ GroupReport group initial returned.2 bound)
    (body := fun state : GroupState => round_group_loop.body group.group group.words.owners
      group.words.capacities group.words.amounts group.denominator state.1 state.2.1 state.2.2)
    (x := (initial, ⟨Array.repeat 66#usize 0#u64⟩, 0#usize))
  · rintro ⟨amounts, numerator, cell⟩ ⟨count, prior, untouched, arithmetic, bounded⟩
    dsimp only at count prior untouched arithmetic bounded ⊢
    by_cases inside : cell.val < group.words.capacities.val.length
    · have condition : cell < Slice.len group.words.capacities := by simpa using inside
      have within : cell.val < 4096 := by have := prepared.1.1.fine_bounded; omega
      obtain ⟨owner, read_owner, owner_at⟩ := spec_imp_exists
        (Slice.index_usize_spec group.words.owners cell (by simpa only [prepared.1.1.shape] using inside))
      have owner_digit : group.words.owners.val[cell.val]! = owner := by
        simpa only [getElem!_pos group.words.owners.val cell.val (by rw [prepared.1.1.shape]; exact inside)]
          using owner_at.symm
      obtain ⟨next, advance, increment⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = cell.val + 1 := by scalar_tac
      by_cases owned : owner = group.group
      · have own : group.words.owners.val[cell.val]! = group.group := owner_digit.trans owned
        have own_nat := congrArg UScalar.val own
        obtain ⟨returned, encoded, word, error, returned_eq, witness, exact_error, error_bound⟩ :=
          spec_imp_exists (encode_cell_spec group cell prepared inside own)
        subst returned
        have sum_bound : denote numerator + denote error ≤ denote group.denominator *
            groupSum group.words.owners group.words.capacities group.group.val (cell.val + 1) := by
          rw [groupSum_succ, if_pos own_nat, Nat.mul_add]
          exact Nat.add_le_add bounded error_bound
        have capacity_prefix := groupSum_mono group.words group.group.val (cell.val + 1)
          group.words.capacities.val.length (by omega)
        have sum_square : denote numerator + denote error ≤ denote group.denominator * denote group.denominator := by
          apply sum_bound.trans
          rw [prepared.2.2]
          exact Nat.mul_le_mul_left _ capacity_prefix
        obtain ⟨updated_numerator, added, sum_value⟩ := overflowing_add_exact numerator error
          (sum_square.trans_lt (square_fits _ (denominator_bound group prepared)))
        obtain ⟨updated, update, updated_eq⟩ := spec_imp_exists
          (Array.update_spec amounts cell word (by simpa using within))
        subst updated
        have written : (amounts.set cell word).val[cell.val]! = word := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_eq amounts cell cell.val word ⟨rfl, by simpa using within⟩
        have body : round_group_loop.body group.group group.words.owners group.words.capacities
            group.words.amounts group.denominator amounts numerator cell =
            ok (.cont (amounts.set cell word, updated_numerator, next)) := by
          simp! only [round_group_loop.body, if_pos condition, read_owner, bind_tc_ok, if_pos owned,
            encoded, core.result.Result.Insts.CoreOpsTry.branch, added, Bool.false_eq_true,
            ↓reduceIte, update, advance]
        rw [body, spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · intro i earlier own_i
          by_cases same : i = cell.val
          · subst i
            rwa [written]
          · have before : i < cell.val := by omega
            have unchanged : (amounts.set cell word).val[i]! = amounts.val[i]! := by
              simpa only [Array.getElem!_Nat_eq] using Array.getElem!_Nat_set_ne amounts cell i word (by omega)
            rw [unchanged]
            exact prior i before own_i
        · intro i fine preserved
          have different : cell.val ≠ i := by
            rcases preserved with later | other
            · omega
            · intro same
              subst i
              exact other own
          have unchanged : (amounts.set cell word).val[i]! = amounts.val[i]! := by
            simpa only [Array.getElem!_Nat_eq] using Array.getElem!_Nat_set_ne amounts cell i word different
          rw [unchanged]
          apply untouched i fine
          rcases preserved with later | other
          · exact Or.inl (by omega)
          · exact Or.inr other
        · rw [next_count, groupError_succ, groupError_prefix_set, if_pos own_nat, written]
          rw [sum_value, arithmetic, exact_error]
        · rw [next_count, sum_value]
          exact sum_bound
      · have other : group.words.owners.val[cell.val]! ≠ group.group := by rwa [owner_digit]
        have other_nat : group.words.owners.val[cell.val]!.val ≠ group.group.val := by
          intro same
          apply other
          exact UScalar.eq_of_val_eq same
        have body : round_group_loop.body group.group group.words.owners group.words.capacities
            group.words.amounts group.denominator amounts numerator cell = ok (.cont (amounts, numerator, next)) := by
          simp only [round_group_loop.body, if_pos condition, read_owner, bind_tc_ok, if_neg owned, advance]
        rw [body, spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · intro i earlier own_i
          have before : i < cell.val := by
            by_contra absent
            have same : i = cell.val := by omega
            exact other (same ▸ own_i)
          exact prior i before own_i
        · intro i fine preserved
          apply untouched i fine
          rcases preserved with later | other
          · exact Or.inl (by omega)
          · exact Or.inr other
        · rw [next_count, groupError_succ, if_neg other_nat, Nat.add_zero]
          exact arithmetic
        · rw [next_count, groupSum_succ, if_neg other_nat, Nat.add_zero]
          exact bounded
    · have condition : ¬cell < Slice.len group.words.capacities := by simpa using inside
      have final_count : cell.val = group.words.capacities.val.length := by omega
      obtain ⟨bound, rounded, ceiling_value⟩ := spec_imp_exists
        (ceiling_spec numerator group.denominator (denominator_positive group prepared))
      have within : denote bound ≤ denote group.denominator := by
        apply ceil_le (denominator_positive group prepared) ceiling_value
        simpa only [final_count, ← prepared.2.2] using bounded
      simp only [round_group_loop.body, if_neg condition, rounded, bind_tc_ok, spec_ok]
      refine ⟨bound, rfl, ?_, ?_, ?_, within⟩
      · simpa only [final_count] using prior
      · intro i fine other
        exact untouched i fine (Or.inr other)
      · rwa [arithmetic, final_count] at ceiling_value
  · have zero : denote (⟨Array.repeat 66#usize 0#u64⟩ : reference.Register 66#usize) = 0 :=
      value_repeat_zero 66 (by decide)
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro i before
      have : i < 0 := before
      omega
    · intros; rfl
    · simpa only [groupError, show (0#usize).val = 0 from rfl, Finset.range_zero, Finset.sum_empty] using zero
    · rw [zero]
      exact Nat.zero_le _

end Navier.SourceProofs.Handoff.Encoding

/-- info: 'Navier.SourceProofs.Handoff.Encoding.round_group_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.round_group_spec
