import Navier.Handoff.EncodingGroup

/-! Complete native reconstruction binds every cell and every group error charge. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Tolerance (value_repeat_zero)
open reference.handoff reference.handoff.rounding reference.handoff.collection

namespace Navier.SourceProofs.Handoff.Encoding

set_option exponentiation.threshold 8192

def Produced (words : Words) (cell : Nat) (word : Std.U64) : Prop :=
  ∃ group : UniformGroup, Liftable.uniform_group ⟨words⟩ group.group = ok (.Ok group) ∧
    Encoded group cell word

def GroupCharge (words : Words) (output : Array Std.U64 4096#usize) (group charge : Nat) : Prop :=
  Ceil (groupError words group output words.capacities.val.length)
    (groupSum words.owners words.capacities group words.capacities.val.length) charge ∧
    charge ≤ 2 ^ 2110

def Report (words : Words) (output : Array Std.U64 4096#usize) (bound : EncodingBound) : Prop :=
  (∀ cell, cell < words.capacities.val.length → Produced words cell output.val[cell]!) ∧
  ∃ charges : Nat → Nat, denote bound.numerator = ∑ group ∈ Finset.range words.amounts.val.length, charges group ∧
    ∀ group, group < words.amounts.val.length → GroupCharge words output group (charges group)

theorem collect_group_spec (words : Words) (group : Std.Usize) (initial : Array Std.U64 4096#usize)
    (valid : Admitted words) (inside : group.val < words.amounts.val.length) :
    collect_group words group initial ⦃ returned => ∃ bound, returned.1 = .Ok bound ∧
      (∀ cell, cell < words.capacities.val.length → words.owners.val[cell]! = group →
        Produced words cell returned.2.val[cell]!) ∧
      (∀ cell, cell < words.capacities.val.length → words.owners.val[cell]! ≠ group →
        returned.2.val[cell]! = initial.val[cell]!) ∧
      GroupCharge words returned.2 group.val (denote bound) ⦄ := by
  obtain ⟨returned, group_call, checked⟩ := spec_imp_exists (uniform_group_spec ⟨words⟩ group valid)
  cases returned with
  | Err error =>
    have outside : words.amounts.val.length ≤ group.val := checked.2
    exact False.elim (by omega)
  | Ok prepared =>
    obtain ⟨retained, owner, ready⟩ := checked
    dsimp only at retained
    obtain ⟨⟨returned, output⟩, collected, bound, returned_eq, report⟩ :=
      spec_imp_exists (round_group_spec prepared initial ready)
    dsimp only at returned_eq report
    subst returned
    simp only [collect_group, group_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      collected, spec_ok]
    have ceiling_value := report.2.2.1
    rw [ready.2.2, retained, owner] at ceiling_value
    refine ⟨bound, rfl, ?_, ?_, ceiling_value, report.2.2.2.trans (denominator_bound prepared ready)⟩
    · intro cell fine owned
      refine ⟨prepared, ?_, ?_⟩
      · simpa only [owner] using group_call
      · apply report.1 cell (by simpa only [retained] using fine)
        simpa only [retained, owner] using owned
    · intro cell fine other
      apply report.2.1 cell (by simpa only [retained] using fine)
      simpa only [retained, owner] using other

theorem groupError_congr (words : Words) (group : Nat) (left right : Array Std.U64 4096#usize)
    (same : ∀ cell, cell < words.capacities.val.length → words.owners.val[cell]!.val = group →
      left.val[cell]! = right.val[cell]!) :
    groupError words group left words.capacities.val.length =
      groupError words group right words.capacities.val.length := by
  apply Finset.sum_congr rfl
  intro cell inside
  split_ifs with owned
  · rw [same cell (Finset.mem_range.mp inside) owned]
  · rfl

private abbrev CollectionState := Array Std.U64 4096#usize × reference.Register 66#usize × Std.Usize

theorem collect_spec (words : Words) (initial : Array Std.U64 4096#usize) (valid : Admitted words) :
    collect words initial ⦃ returned => ∃ bound, returned.1 = .Ok bound ∧ Report words returned.2 bound ⦄ := by
  unfold collect collect_loop
  apply loop.spec_decr_nat
    (measure := fun state : CollectionState => words.amounts.val.length - state.2.2.val)
    (inv := fun state : CollectionState => state.2.2.val ≤ words.amounts.val.length ∧
      (∀ cell, cell < words.capacities.val.length → words.owners.val[cell]!.val < state.2.2.val →
        Produced words cell state.1.val[cell]!) ∧
      ∃ charges : Nat → Nat, denote state.2.1 = ∑ group ∈ Finset.range state.2.2.val, charges group ∧
        ∀ group, group < state.2.2.val → GroupCharge words state.1 group (charges group))
    (post := fun returned => ∃ bound, returned.1 = .Ok bound ∧ Report words returned.2 bound)
    (body := fun state : CollectionState => collect_loop.body words.owners words.capacities words.amounts
      state.1 state.2.1 state.2.2)
    (x := (initial, ⟨Array.repeat 66#usize 0#u64⟩, 0#usize))
  · rintro ⟨amounts, total, group⟩ ⟨count, prior, charges, arithmetic, bounded⟩
    dsimp only at count prior arithmetic bounded ⊢
    by_cases inside : group.val < words.amounts.val.length
    · have condition : group < Slice.len words.amounts := by simpa using inside
      obtain ⟨⟨returned, output⟩, collected, bound, returned_eq, produced, unchanged, charge⟩ :=
        spec_imp_exists (collect_group_spec words group amounts valid inside)
      dsimp only at returned_eq produced unchanged charge
      subst returned
      have total_bound : denote total ≤ group.val * 2 ^ 2110 := by
        rw [arithmetic]
        calc
          _ ≤ ∑ _ ∈ Finset.range group.val, 2 ^ 2110 := by
            apply Finset.sum_le_sum
            intro i before
            exact (bounded i (Finset.mem_range.mp before)).2
          _ = _ := by simp
      have sum_bound : denote total + denote bound ≤ (group.val + 1) * 2 ^ 2110 := by
        nlinarith [charge.2]
      have fits : denote total + denote bound < radix ^ 66 := by
        calc
          _ ≤ 64 * 2 ^ 2110 := sum_bound.trans (Nat.mul_le_mul_right _ (by have := valid.1.coarse_bounded; omega))
          _ = 2 ^ 2116 := by rw [show (64 : Nat) = 2 ^ 6 from rfl, ← pow_add]
          _ < radix ^ 66 := by
            change 2 ^ 2116 < (2 ^ 64) ^ 66
            rw [← pow_mul]
            exact Nat.pow_lt_pow_right (by decide) (by decide)
      obtain ⟨next_total, added, sum_value⟩ := overflowing_add_exact total bound fits
      obtain ⟨next, advance, increment⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := group) (y := 1#usize) (by have := valid.1.coarse_bounded; scalar_tac))
      have next_count : next.val = group.val + 1 := by scalar_tac
      have body : collect_loop.body words.owners words.capacities words.amounts amounts total group =
          ok (.cont (output, next_total, next)) := by
        simp! only [collect_loop.body, if_pos condition, collected, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, added, Bool.false_eq_true, ↓reduceIte, advance]
      rw [body, spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro cell fine processed
        by_cases owned : words.owners.val[cell]! = group
        · exact produced cell fine owned
        · have before : words.owners.val[cell]!.val < group.val := by
            have different : words.owners.val[cell]!.val ≠ group.val := by
              intro same
              exact owned (UScalar.eq_of_val_eq same)
            omega
          rw [unchanged cell fine owned]
          exact prior cell fine before
      · let next_charges := fun i => if i = group.val then denote bound else charges i
        refine ⟨next_charges, ?_, ?_⟩
        · rw [next_count, Finset.sum_range_succ, sum_value, arithmetic]
          have earlier : ∑ i ∈ Finset.range group.val, next_charges i =
              ∑ i ∈ Finset.range group.val, charges i := by
            apply Finset.sum_congr rfl
            intro i before
            simp only [next_charges, if_neg (Nat.ne_of_lt (Finset.mem_range.mp before))]
          rw [earlier]
          simp only [next_charges, ↓reduceIte]
        · intro i processed
          by_cases same : i = group.val
          · subst i
            simpa only [next_charges, ↓reduceIte] using charge
          · have before : i < group.val := by omega
            have same_error : groupError words i output words.capacities.val.length =
                groupError words i amounts words.capacities.val.length := by
              apply groupError_congr
              intro cell fine owned
              apply unchanged cell fine
              intro equal
              have : i = group.val := owned.symm.trans (congrArg UScalar.val equal)
              exact same this
            obtain ⟨ceil, small⟩ := bounded i before
            refine ⟨?_, ?_⟩
            · simpa only [next_charges, if_neg same, same_error] using ceil
            · simpa only [next_charges, if_neg same] using small
    · have condition : ¬group < Slice.len words.amounts := by simpa using inside
      have final_count : group.val = words.amounts.val.length := by omega
      simp only [collect_loop.body, if_neg condition, spec_ok]
      refine ⟨⟨total⟩, rfl, ?_, charges, ?_, ?_⟩
      · intro cell fine
        apply prior cell fine
        rw [final_count]
        exact valid.1.owners cell fine
      · simpa only [final_count] using arithmetic
      · simpa only [final_count] using bounded
  · have zero : denote (⟨Array.repeat 66#usize 0#u64⟩ : reference.Register 66#usize) = 0 :=
      value_repeat_zero 66 (by decide)
    refine ⟨by simp, ?_, (fun _ => 0), ?_, ?_⟩
    · intro cell _ before
      have : words.owners.val[cell]!.val < 0 := before
      omega
    · simpa only [Finset.sum_const_zero] using zero
    · intro group before
      have : group < 0 := before
      omega

end Navier.SourceProofs.Handoff.Encoding

/-- info: 'Navier.SourceProofs.Handoff.Encoding.collect_group_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.collect_group_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.groupError_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.groupError_congr

/-- info: 'Navier.SourceProofs.Handoff.Encoding.collect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.collect_spec
