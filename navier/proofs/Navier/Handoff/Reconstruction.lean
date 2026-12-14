import Navier.Handoff.Admission
import Navier.Handoff.Rounding
import Navier.Arithmetic.DecodedProduct

/-! Actual group and cell returns retain admission, ownership and exact rounding evidence. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff reference.handoff.rounding

namespace Navier.SourceProofs.Handoff

def Prepared (group : UniformGroup) : Prop :=
  Admitted group.words ∧ group.group.val < group.words.amounts.val.length ∧
    denote group.denominator = groupSum group.words.owners group.words.capacities
      group.group.val group.words.capacities.val.length

theorem uniform_group_spec (accepted : Liftable) (group : Std.Usize)
    (valid : Admitted accepted.words) :
    Liftable.uniform_group accepted group ⦃ returned =>
      match returned with
      | .Ok prepared => prepared.words = accepted.words ∧ prepared.group = group ∧ Prepared prepared
      | .Err error => error = .Group group ∧ accepted.words.amounts.val.length ≤ group.val ⦄ := by
  by_cases inside : group.val < accepted.words.amounts.val.length
  · have condition : ¬group >= Slice.len accepted.words.amounts := by simpa using inside
    have admitted := valid.2 group.val inside
    obtain ⟨result, capacity_call, capacity_value⟩ := spec_imp_exists
      (capacity_spec accepted.words.owners accepted.words.capacities group valid.1.shape valid.1.fine_bounded)
    cases result with
    | Err error => exact False.elim (capacity_value admitted.2.1)
    | Ok total =>
      obtain ⟨result, nonzero_call, nonzero_value⟩ := spec_imp_exists (nonzero_new_spec total)
      have positive : 0 < denote total := by rw [capacity_value.2]; exact admitted.2.2.1
      have same : result = some total := by simpa only [if_neg (Nat.ne_of_gt positive)] using nonzero_value
      rw [same] at nonzero_call
      simp only [Liftable.uniform_group, if_neg condition, capacity_call, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch, nonzero_call, spec_ok]
      exact ⟨trivial, trivial, valid, inside, capacity_value.2⟩
  · have condition : group >= Slice.len accepted.words.amounts := by simpa using Nat.le_of_not_gt inside
    simp only [Liftable.uniform_group, if_pos condition, spec_ok]
    exact ⟨trivial, Nat.le_of_not_gt inside⟩

def CellRounded (group : UniformGroup) (cell : Std.Usize) (result : RoundedCell) : Prop :=
  cell.val < group.words.capacities.val.length ∧ group.words.owners.val[cell.val]! = group.group ∧
    result.words = group.words ∧ result.cell = cell ∧ result.group = group.group ∧
    result.denominator = group.denominator ∧
    Rounding.Rounded
      (Word.magnitude group.words.amounts.val[group.group.val]! * Word.magnitude group.words.capacities.val[cell.val]!)
      (denote group.denominator) group.words.capacities.val[cell.val]! (result.word, result.roundoff)

def SelectorRefusal (group : UniformGroup) (cell : Std.Usize) (error : ReconstructionError) : Prop :=
  (error = .Cell cell ∧ group.words.capacities.val.length ≤ cell.val) ∨
    (error = .Owner cell group.group ∧ cell.val < group.words.capacities.val.length ∧
      group.words.owners.val[cell.val]! ≠ group.group)

private theorem admit_admitted (word : Std.U64) (component : Component) (valid : Word.Admitted word) :
    ∃ decoded, admit word component = ok (.Ok decoded) ∧ Word.Decoded word decoded := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (admit_spec word component)
  cases result with
  | Err error => exact False.elim (classified valid)
  | Ok decoded => exact ⟨decoded, called, ReleaseAudit.decoded_return word decoded classified⟩

theorem round_cell_spec (group : UniformGroup) (cell : Std.Usize) (prepared : Prepared group) :
    UniformGroup.round_cell group cell ⦃ returned =>
      match returned with
      | .Ok result => CellRounded group cell result
      | .Err error => SelectorRefusal group cell error ⦄ := by
  obtain ⟨valid, group_bound, denominator_value⟩ := prepared
  by_cases inside : cell.val < group.words.capacities.val.length
  · have condition : ¬cell >= Slice.len group.words.capacities := by simpa using inside
    have owner_bound : cell.val < group.words.owners.val.length := by rw [valid.1.shape]; exact inside
    obtain ⟨owner, owner_call, owner_at⟩ := spec_imp_exists
      (Slice.index_usize_spec group.words.owners cell (by simpa using owner_bound))
    have owner_digit : group.words.owners.val[cell.val]! = owner := by
      simpa only [getElem!_pos group.words.owners.val cell.val owner_bound] using owner_at.symm
    by_cases owned : owner = group.group
    · have admitted := valid.2 group.group.val group_bound
      have capacity_valid := admitted.2.1 cell.val inside (by rw [owner_digit, owned])
      obtain ⟨amount_word, amount_read, amount_at⟩ := spec_imp_exists
        (Slice.index_usize_spec group.words.amounts group.group (by simpa using group_bound))
      have amount_digit : group.words.amounts.val[group.group.val]! = amount_word := by
        simpa only [getElem!_pos group.words.amounts.val group.group.val group_bound] using amount_at.symm
      obtain ⟨capacity_word, capacity_read, capacity_at⟩ := spec_imp_exists
        (Slice.index_usize_spec group.words.capacities cell (by simpa using inside))
      have capacity_digit : group.words.capacities.val[cell.val]! = capacity_word := by
        simpa only [getElem!_pos group.words.capacities.val cell.val inside] using capacity_at.symm
      dsimp only [GroupAdmitted] at admitted
      dsimp only [Positive] at capacity_valid
      rw [amount_digit] at admitted
      rw [capacity_digit] at capacity_valid
      obtain ⟨amount, amount_call, amount_decoded⟩ :=
        admit_admitted amount_word (.Amount group.group) admitted.1
      obtain ⟨capacity, capacity_call, capacity_decoded⟩ :=
        admit_admitted capacity_word (.Capacity cell) capacity_valid.1
      obtain ⟨numerator, product_call, product_value⟩ := spec_imp_exists
        (DecodedProduct.product_spec amount capacity amount_decoded.2.2 capacity_decoded.2.2)
      have exact_product : denote numerator = Word.magnitude amount_word * Word.magnitude capacity_word := by
        simpa only [DecodedProduct.scaledMagnitude, amount_decoded.2.1, capacity_decoded.2.1] using product_value
      have positive : 0 < denote group.denominator := by rw [denominator_value]; exact admitted.2.2.1
      have fits : denote numerator ≤ denote group.denominator * Word.magnitude capacity_word := by
        rw [exact_product, denominator_value]
        exact Nat.mul_le_mul_right _ admitted.2.2.2
      obtain ⟨returned, round_call, value, round_result, rounding⟩ := spec_imp_exists
        (Rounding.round_spec numerator group.denominator capacity_word
          (Rounding.positive_finite capacity_word capacity_valid.1 capacity_valid.2) positive fits)
      subst returned
      obtain ⟨word, roundoff⟩ := value
      rw [exact_product] at rounding
      simp only [UniformGroup.round_cell, if_neg condition, owner_call, bind_tc_ok, owned,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, amount_read, amount_call,
        core.result.Result.Insts.CoreOpsTry.branch, capacity_read, capacity_call, product_call,
        round_call, reference.NonZeroRegister.Insts.CoreCloneClone.clone, clone_spec]
      refine ⟨inside, owner_digit.trans owned, rfl, rfl, rfl, rfl, ?_⟩
      simpa only [amount_digit, capacity_digit] using rounding
    · have flag : (owner != group.group) = true := by simpa only [bne_iff_ne] using owned
      simp only [UniformGroup.round_cell, if_neg condition, owner_call, bind_tc_ok,
        flag, ↓reduceIte, spec_ok]
      exact Or.inr ⟨rfl, inside, by simpa only [owner_digit] using owned⟩
  · have condition : cell >= Slice.len group.words.capacities := by simpa using Nat.le_of_not_gt inside
    simp only [UniformGroup.round_cell, if_pos condition, spec_ok]
    exact Or.inl ⟨rfl, Nat.le_of_not_gt inside⟩

theorem accepted_group (words : Words) (accepted : Liftable) (group : Std.Usize) (prepared : UniformGroup)
    (admission : admit_lift words = ok (.Ok accepted))
    (actual : Liftable.uniform_group accepted group = ok (.Ok prepared)) :
    prepared.words = words ∧ prepared.group = group ∧ Prepared prepared := by
  obtain ⟨retained, valid⟩ := accepted_words words accepted admission
  have result := uniform_group_spec accepted group (by simpa only [retained] using valid)
  simp only [actual, spec_ok] at result
  exact ⟨result.1.trans retained, result.2⟩

theorem accepted_cell (group : UniformGroup) (cell : Std.Usize) (prepared : Prepared group)
    (result : RoundedCell) (actual : UniformGroup.round_cell group cell = ok (.Ok result)) :
    CellRounded group cell result := by
  have specification := round_cell_spec group cell prepared
  simpa only [actual, spec_ok] using specification

theorem group_views (group : UniformGroup) :
    UniformGroup.impl.words group = ok group.words ∧
      UniformGroup.impl.group group = ok group.group ∧
      UniformGroup.impl.denominator group = ok group.denominator := ⟨rfl, rfl, rfl⟩

theorem cell_views (cell : RoundedCell) :
    RoundedCell.impl.words cell = ok cell.words ∧ RoundedCell.impl.cell cell = ok cell.cell ∧
      RoundedCell.impl.group cell = ok cell.group ∧ RoundedCell.to_bits cell = ok cell.word ∧
      RoundedCell.impl.denominator cell = ok cell.denominator ∧
      RoundedCell.impl.roundoff cell = ok cell.roundoff := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navier.SourceProofs.Handoff

/-- info: 'Navier.SourceProofs.Handoff.uniform_group_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.uniform_group_spec

/-- info: 'Navier.SourceProofs.Handoff.round_cell_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.round_cell_spec

/-- info: 'Navier.SourceProofs.Handoff.accepted_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.accepted_group

/-- info: 'Navier.SourceProofs.Handoff.accepted_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.accepted_cell

/-- info: 'Navier.SourceProofs.Handoff.group_views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.group_views

/-- info: 'Navier.SourceProofs.Handoff.cell_views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.cell_views
