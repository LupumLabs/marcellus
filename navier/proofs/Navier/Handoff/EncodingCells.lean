import Navier.Handoff.EncodingArithmetic

/-! Owned numerical cell outputs retain their source receipts and absolute errors. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff reference.handoff.rounding reference.handoff.collection

namespace Navier.SourceProofs.Handoff.Encoding

set_option exponentiation.threshold 8192

def errorNumerator (words : Words) (group cell : Nat) (word : Std.U64) : Nat :=
  Nat.dist (Word.magnitude words.amounts.val[group]! * Word.magnitude words.capacities.val[cell]!)
    (groupSum words.owners words.capacities group words.capacities.val.length * Word.magnitude word)

def Encoded (group : UniformGroup) (cell : Nat) (word : Std.U64) : Prop :=
  ∃ index : Std.Usize, index.val = cell ∧ ∃ result : RoundedCell,
    UniformGroup.round_cell group index = ok (.Ok result) ∧ result.word = word

theorem receipt_magnitude (n d : Nat) (word : Std.U64) (receipt : Roundoff)
    (valid : Rounding.Receipt n d word receipt) :
    magnitude receipt = Nat.dist n (d * Word.magnitude word) := by
  cases receipt <;> simp only [Rounding.Receipt, magnitude, Nat.dist] at valid ⊢ <;> omega

theorem encode_cell_spec (group : UniformGroup) (cell : Std.Usize)
    (prepared : Prepared group) (inside : cell.val < group.words.capacities.val.length)
    (owned : group.words.owners.val[cell.val]! = group.group) :
    encode_cell group.words group.group group.denominator cell ⦃ returned =>
      ∃ word error, returned = .Ok (word, error) ∧ Encoded group cell.val word ∧
        denote error = errorNumerator group.words group.group.val cell.val word ∧
        denote error ≤ denote group.denominator * Word.magnitude group.words.capacities.val[cell.val]! ⦄ := by
  obtain ⟨returned, cell_call, checked⟩ := spec_imp_exists (round_cell_spec group cell prepared)
  cases returned with
  | Err error =>
    rcases checked with ⟨_, outside⟩ | ⟨_, _, wrong_owner⟩
    · exact False.elim (by omega)
    · exact False.elim (wrong_owner owned)
  | Ok result =>
    obtain ⟨error, magnitude_call, exact_magnitude⟩ := spec_imp_exists (magnitude_spec result.roundoff)
    have rounded := checked.2.2.2.2.2.2
    have valid := prepared.1.2 group.group.val prepared.2.1
    have capacity := valid.2.1 cell.val inside (congrArg UScalar.val owned)
    have fits : Word.magnitude group.words.amounts.val[group.group.val]! *
        Word.magnitude group.words.capacities.val[cell.val]! ≤
        denote group.denominator * Word.magnitude group.words.capacities.val[cell.val]! := by
      rw [prepared.2.2]
      exact Nat.mul_le_mul_right _ valid.2.2.2
    have bounded := magnitude_bound _ _ _ _ _ rounded
      (Rounding.positive_finite _ capacity.1 capacity.2) fits
    have equation := receipt_magnitude _ _ _ _ rounded.2.2.2
    simp only [encode_cell, reference.NonZeroRegister.Insts.CoreCloneClone.clone, clone_spec,
      bind_tc_ok, cell_call, core.result.Result.Insts.CoreOpsTry.branch,
      magnitude_call, spec_ok]
    refine ⟨result.word, error, rfl, ⟨cell, rfl, result, cell_call, rfl⟩, ?_, ?_⟩
    · rw [exact_magnitude, equation, prepared.2.2]
      rfl
    · rwa [exact_magnitude]

theorem denominator_positive (group : UniformGroup) (prepared : Prepared group) :
    0 < denote group.denominator := by
  rw [prepared.2.2]
  exact (prepared.1.2 group.group.val prepared.2.1).2.2.1

theorem denominator_bound (group : UniformGroup) (prepared : Prepared group) :
    denote group.denominator ≤ 2 ^ 2110 := by
  rw [prepared.2.2]
  calc
    _ ≤ group.words.capacities.val.length * 2 ^ 2098 :=
      groupSum_bound _ _ _ _ (prepared.1.2 group.group.val prepared.2.1).2.1
    _ ≤ 4096 * 2 ^ 2098 := Nat.mul_le_mul_right _ prepared.1.1.fine_bounded
    _ = _ := by rw [show (4096 : Nat) = 2 ^ 12 from rfl, ← pow_add]

theorem square_fits (d : Nat) (bound : d ≤ 2 ^ 2110) : d * d < radix ^ 66 := by
  calc
    _ ≤ 2 ^ 2110 * 2 ^ 2110 := Nat.mul_le_mul bound bound
    _ = 2 ^ 4220 := by rw [← pow_add]
    _ < radix ^ 66 := by
      change 2 ^ 4220 < (2 ^ 64) ^ 66
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem groupSum_mono (words : Words) (group before after : Nat) (bound : before ≤ after) :
    groupSum words.owners words.capacities group before ≤
      groupSum words.owners words.capacities group after :=
  Finset.sum_le_sum_of_subset (Finset.range_mono bound)

def groupError (words : Words) (group : Nat) (amounts : Array Std.U64 4096#usize) (count : Nat) : Nat :=
  ∑ cell ∈ Finset.range count, if words.owners.val[cell]!.val = group then
    errorNumerator words group cell amounts.val[cell]! else 0

theorem groupError_succ (words : Words) (group : Nat) (amounts : Array Std.U64 4096#usize) (count : Nat) :
    groupError words group amounts (count + 1) = groupError words group amounts count +
      if words.owners.val[count]!.val = group then errorNumerator words group count amounts.val[count]! else 0 :=
  Finset.sum_range_succ _ _

theorem groupError_prefix_set (words : Words) (group : Nat) (amounts : Array Std.U64 4096#usize)
    (cell : Std.Usize) (word : Std.U64) :
    groupError words group (amounts.set cell word) cell.val = groupError words group amounts cell.val := by
  apply Finset.sum_congr rfl
  intro i inside
  have unchanged : (amounts.set cell word).val[i]! = amounts.val[i]! := by
    simpa only [Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_ne amounts cell i word (by have := Finset.mem_range.mp inside; omega)
  rw [unchanged]

end Navier.SourceProofs.Handoff.Encoding

/-- info: 'Navier.SourceProofs.Handoff.Encoding.receipt_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.receipt_magnitude

/-- info: 'Navier.SourceProofs.Handoff.Encoding.encode_cell_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.encode_cell_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.denominator_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.denominator_positive

/-- info: 'Navier.SourceProofs.Handoff.Encoding.denominator_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.denominator_bound

/-- info: 'Navier.SourceProofs.Handoff.Encoding.square_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.square_fits

/-- info: 'Navier.SourceProofs.Handoff.Encoding.groupSum_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.groupSum_mono

/-- info: 'Navier.SourceProofs.Handoff.Encoding.groupError_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.groupError_succ

/-- info: 'Navier.SourceProofs.Handoff.Encoding.groupError_prefix_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.groupError_prefix_set
