import Navier.Word
import Navier.Tolerance

/-! Exact sums and first domain refusal for the production paired cell loop. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory Navier.SourceProofs.Word
open NavierSource.inventory

namespace Navier.SourceProofs.Cells

def Rejects (word : Std.U64) (side : InventorySide) (cell : Std.Usize)
    (error : InventoryError) : Prop :=
  (exponent word = 2047 ∧ error = .Nonfinite side cell) ∨
  (exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
    (exponent word ≠ 0 ∨ fraction word ≠ 0) ∧ error = .Negative side cell)

theorem refused_word (word : Std.U64) (side : InventorySide) (cell : Std.Usize)
    (invalid : ¬Admitted word) : ∃ error, Rejects word side cell error := by
  have bounded := exponent_bound word
  by_cases finite : exponent word < 2047
  · refine ⟨.Negative side cell, Or.inr ⟨finite, ?_, ?_, rfl⟩⟩
    · simp only [Admitted] at invalid
      tauto
    · simp only [Admitted] at invalid
      tauto
  · exact ⟨.Nonfinite side cell, Or.inl ⟨by omega, rfl⟩⟩

theorem rejection_equation (sum : ScaledInventory) (word : Std.U64)
    (side : InventorySide) (cell : Std.Usize) (error : InventoryError)
    (rejected : Rejects word side cell error) :
    ScaledInventory.add_word sum word side cell = ok (.Err error, sum) := by
  rcases rejected with ⟨nonfinite, rfl⟩ | ⟨finite, negative, nonzero, rfl⟩
  · exact add_word_nonfinite sum word side cell nonfinite
  · exact add_word_negative sum word side cell (by omega) negative nonzero

theorem rejection_not_admitted (word : Std.U64) (side : InventorySide)
    (cell : Std.Usize) (error : InventoryError) (rejected : Rejects word side cell error) :
    ¬Admitted word := by
  rcases rejected with ⟨nonfinite, _⟩ | ⟨finite, negative, nonzero, _⟩
  · simp [Admitted, nonfinite]
  · simp only [Admitted]
    tauto

def prefix_sum (words : List Std.U64) (count : Nat) : Nat :=
  ((words.take count).map magnitude).sum

theorem prefix_sum_zero (words : List Std.U64) : prefix_sum words 0 = 0 := by
  simp [prefix_sum]

theorem prefix_sum_succ (words : List Std.U64) (count : Nat) (inside : count < words.length) :
    prefix_sum words (count + 1) = prefix_sum words count + magnitude words[count]! := by
  simp only [prefix_sum, List.take_succ_eq_append_getElem inside, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, getElem!_pos words count inside]

def PrefixAdmitted (source candidate : Slice Std.U64) (count : Nat) : Prop :=
  ∀ j, j < count → Admitted source.val[j]! ∧ Admitted candidate.val[j]!

def FirstRefusal (source candidate : Slice Std.U64) (error : InventoryError) : Prop :=
  ∃ cell : Std.Usize, cell.val < source.val.length ∧ PrefixAdmitted source candidate cell.val ∧
    (Rejects source.val[cell.val]! .Source cell error ∨
      (Admitted source.val[cell.val]! ∧ Rejects candidate.val[cell.val]! .Candidate cell error))

def Checked (source candidate : Slice Std.U64)
    (returned : core.result.Result (ScaledInventory × ScaledInventory) InventoryError) : Prop :=
  match returned with
  | .Ok (source_sum, candidate_sum) =>
    PrefixAdmitted source candidate source.val.length ∧
      value source_sum.val 33 = prefix_sum source.val source.val.length ∧
      value candidate_sum.val 33 = prefix_sum candidate.val candidate.val.length
  | .Err error => FirstRefusal source candidate error

theorem prefix_sum_bound (words : List Std.U64) (count : Nat)
    (admitted : ∀ j, j < count → Admitted words[j]!) (inside : count ≤ words.length) :
    prefix_sum words count ≤ count * 2 ^ 2098 := by
  induction count with
  | zero => simp only [prefix_sum_zero, zero_mul, Nat.le_refl]
  | succ count ih =>
    have prior := ih (fun j hj => admitted j (Nat.lt_succ_of_lt hj)) (Nat.le_of_succ_le inside)
    have current := magnitude_bound words[count]! (admitted count (Nat.lt_succ_self count)).1
    rw [prefix_sum_succ words count (Nat.lt_of_succ_le inside), Nat.add_mul, one_mul]
    exact Nat.add_le_add prior (Nat.le_of_lt current)

private theorem two_pow_strict (a b : Nat) (order : a < b) : (2 : Nat) ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) order

theorem next_sum_fits (sum : ScaledInventory) (word : Std.U64) (count : Nat)
    (bounded : value sum.val 33 ≤ count * 2 ^ 2098) (inside : count < 64)
    (admitted : Admitted word) : value sum.val 33 + magnitude word < radix ^ 33 := by
  have word_bound := magnitude_bound word admitted.1
  calc
    value sum.val 33 + magnitude word ≤ count * 2 ^ 2098 + 2 ^ 2098 :=
      Nat.add_le_add bounded (Nat.le_of_lt word_bound)
    _ = (count + 1) * 2 ^ 2098 := by rw [Nat.add_mul, one_mul]
    _ ≤ 64 * 2 ^ 2098 := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)
    _ = 2 ^ 2104 := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, ← pow_add]
    _ < radix ^ 33 := by
      change 2 ^ 2104 < (2 ^ 64) ^ 33
      rw [← pow_mul]
      exact two_pow_strict 2104 (64 * 33) (by decide)

theorem accumulate_words_spec (source candidate : Slice Std.U64)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64) :
    accumulate_words source candidate ⦃ returned => Checked source candidate returned ⦄ := by
  unfold accumulate_words accumulate_words_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, cell) => source.val.length - cell.val)
    (inv := fun (source_sum, candidate_sum, cell) => cell.val ≤ source.val.length ∧
      PrefixAdmitted source candidate cell.val ∧
      value source_sum.val 33 = prefix_sum source.val cell.val ∧
      value candidate_sum.val 33 = prefix_sum candidate.val cell.val)
    (post := Checked source candidate)
    (body := fun (source_sum, candidate_sum, cell) =>
      accumulate_words_loop.body source candidate source_sum candidate_sum cell)
    (x := (ScaledInventory.ZERO, ScaledInventory.ZERO, 0#usize))
  · intro state invariant
    rcases state with ⟨source_sum, candidate_sum, cell⟩
    rcases invariant with ⟨count, prior, source_value, candidate_value⟩
    dsimp only
    by_cases inside : cell.val < source.val.length
    · have condition : cell < Slice.len source := by simpa using inside
      obtain ⟨source_word, read_source, source_word_value⟩ := spec_imp_exists
        (Slice.index_usize_spec source cell (by simpa using inside))
      have source_digit : source.val[cell.val]! = source_word := by
        simpa [getElem!_pos source.val cell.val inside] using source_word_value.symm
      have increment_bound : cell.val + (1#usize : Std.Usize).val ≤ Std.Usize.max := by scalar_tac
      by_cases source_admitted : Admitted source_word
      · have source_bound : value source_sum.val 33 ≤ cell.val * 2 ^ 2098 := by
          rw [source_value]
          exact prefix_sum_bound source.val cell.val (fun j hj => (prior j hj).1) count
        obtain ⟨source_next, source_added, source_next_value⟩ :=
          add_word_bounded_ordinary source_sum source_word .Source cell source_admitted
            (next_sum_fits source_sum source_word cell.val source_bound (by omega) source_admitted)
        obtain ⟨candidate_word, read_candidate, candidate_word_value⟩ := spec_imp_exists
          (Slice.index_usize_spec candidate cell (by simpa only [← shape] using inside))
        have candidate_inside : cell.val < candidate.val.length := by omega
        have candidate_digit : candidate.val[cell.val]! = candidate_word := by
          simpa [getElem!_pos candidate.val cell.val candidate_inside] using candidate_word_value.symm
        by_cases candidate_admitted : Admitted candidate_word
        · have candidate_bound : value candidate_sum.val 33 ≤ cell.val * 2 ^ 2098 := by
            rw [candidate_value]
            exact prefix_sum_bound candidate.val cell.val (fun j hj => (prior j hj).2) (by omega)
          obtain ⟨candidate_next, candidate_added, candidate_next_value⟩ :=
            add_word_bounded_ordinary candidate_sum candidate_word .Candidate cell candidate_admitted
              (next_sum_fits candidate_sum candidate_word cell.val candidate_bound
                (by omega) candidate_admitted)
          obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := cell) (y := 1#usize) increment_bound)
          have next_count : next.val = cell.val + 1 := by simpa using next_value
          have body_eq : accumulate_words_loop.body source candidate source_sum candidate_sum cell =
              ok (.cont (source_next, candidate_next, next)) := by
            simp! only [accumulate_words_loop.body, if_pos condition, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, read_source, source_added,
              read_candidate, candidate_added, advanced]
          rw [body_eq]
          simp only [spec_ok]
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
          · intro j hj
            by_cases before : j < cell.val
            · exact prior j before
            · have same : j = cell.val := by omega
              simpa only [same, source_digit, candidate_digit] using
                And.intro source_admitted candidate_admitted
          · rw [next_count, prefix_sum_succ source.val cell.val inside, source_digit]
            omega
          · rw [next_count, prefix_sum_succ candidate.val cell.val candidate_inside, candidate_digit]
            omega
        · obtain ⟨error, rejected⟩ := refused_word candidate_word .Candidate cell candidate_admitted
          have refused := rejection_equation candidate_sum candidate_word .Candidate cell error rejected
          have body_eq : accumulate_words_loop.body source candidate source_sum candidate_sum cell =
              ok (.done (.Err error)) := by
            simp! only [accumulate_words_loop.body, if_pos condition, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, read_source, source_added,
              read_candidate, refused]
          rw [body_eq]
          simp only [spec_ok, Checked]
          exact ⟨cell, inside, prior, Or.inr ⟨by simpa [source_digit] using source_admitted,
            by simpa [candidate_digit] using rejected⟩⟩
      · obtain ⟨error, rejected⟩ := refused_word source_word .Source cell source_admitted
        have refused := rejection_equation source_sum source_word .Source cell error rejected
        have body_eq : accumulate_words_loop.body source candidate source_sum candidate_sum cell =
            ok (.done (.Err error)) := by
          simp! only [accumulate_words_loop.body, if_pos condition, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, read_source, refused]
        rw [body_eq]
        simp only [spec_ok, Checked]
        exact ⟨cell, inside, prior, Or.inl (by simpa [source_digit] using rejected)⟩
    · have finished : ¬cell < Slice.len source := by simpa using inside
      have final_count : cell.val = source.val.length := by omega
      simp only [accumulate_words_loop.body, if_neg finished, spec_ok, Checked]
      simpa only [final_count, ← shape] using And.intro prior (And.intro source_value candidate_value)
  · have zero : value ScaledInventory.ZERO.val 33 = 0 := by
      unfold ScaledInventory.ZERO
      exact Navier.SourceProofs.Tolerance.value_repeat_zero 33 (by decide)
    simp [PrefixAdmitted, prefix_sum_zero, zero]

theorem accumulate_words_ordinary (source candidate : Slice Std.U64)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64) :
    ∃ returned, accumulate_words source candidate = ok returned ∧ Checked source candidate returned :=
  spec_imp_exists (accumulate_words_spec source candidate shape bounded)

theorem first_refusal_unique (source candidate : Slice Std.U64) (left right : InventoryError)
    (first : FirstRefusal source candidate left) (second : FirstRefusal source candidate right) :
    left = right := by
  obtain ⟨a, _, before_a, at_a⟩ := first
  obtain ⟨b, _, before_b, at_b⟩ := second
  have same : a = b := by
    have invalid_a : ¬(Admitted source.val[a.val]! ∧ Admitted candidate.val[a.val]!) := by
      rcases at_a with rejected | ⟨_, rejected⟩
      · exact fun both => rejection_not_admitted _ _ _ _ rejected both.1
      · exact fun both => rejection_not_admitted _ _ _ _ rejected both.2
    have invalid_b : ¬(Admitted source.val[b.val]! ∧ Admitted candidate.val[b.val]!) := by
      rcases at_b with rejected | ⟨_, rejected⟩
      · exact fun both => rejection_not_admitted _ _ _ _ rejected both.1
      · exact fun both => rejection_not_admitted _ _ _ _ rejected both.2
    have not_before : ¬a.val < b.val := fun h => invalid_a (before_b a.val h)
    have not_after : ¬b.val < a.val := fun h => invalid_b (before_a b.val h)
    scalar_tac
  subst b
  rcases at_a with rejected_a | ⟨admitted_a, rejected_a⟩ <;>
    rcases at_b with rejected_b | ⟨admitted_b, rejected_b⟩
  · rcases rejected_a with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      rcases rejected_b with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | rfl | omega
  · exact False.elim (rejection_not_admitted _ _ _ _ rejected_a admitted_b)
  · exact False.elim (rejection_not_admitted _ _ _ _ rejected_b admitted_a)
  · rcases rejected_a with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      rcases rejected_b with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | rfl | omega

theorem admitted_excludes_refusal (source candidate : Slice Std.U64)
    (admitted : PrefixAdmitted source candidate source.val.length) (error : InventoryError) :
    ¬FirstRefusal source candidate error := by
  rintro ⟨cell, inside, _, rejected | ⟨_, rejected⟩⟩
  · exact rejection_not_admitted _ _ _ _ rejected (admitted cell.val inside).1
  · exact rejection_not_admitted _ _ _ _ rejected (admitted cell.val inside).2

theorem accumulate_words_refusal_iff (source candidate : Slice Std.U64)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64)
    (error : InventoryError) :
    accumulate_words source candidate = ok (.Err error) ↔ FirstRefusal source candidate error := by
  obtain ⟨returned, actual, checked⟩ := accumulate_words_ordinary source candidate shape bounded
  rw [actual]
  cases returned with
  | Ok sums =>
    have excluded := admitted_excludes_refusal source candidate checked.1 error
    simp [excluded]
  | Err found =>
    constructor
    · intro same
      cases same
      exact checked
    · intro refused
      rw [first_refusal_unique source candidate found error checked refused]

theorem accumulate_words_success (source candidate : Slice Std.U64)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64)
    (admitted : PrefixAdmitted source candidate source.val.length) :
    ∃ source_sum candidate_sum,
      accumulate_words source candidate = ok (.Ok (source_sum, candidate_sum)) ∧
      value source_sum.val 33 = (source.val.map magnitude).sum ∧
      value candidate_sum.val 33 = (candidate.val.map magnitude).sum := by
  obtain ⟨returned, actual, checked⟩ := accumulate_words_ordinary source candidate shape bounded
  cases returned with
  | Ok sums =>
    exact ⟨sums.1, sums.2, actual, by simpa [prefix_sum] using checked.2⟩
  | Err error => exact False.elim (admitted_excludes_refusal source candidate admitted error checked)

theorem accumulate_words_no_capacity (source candidate : Slice Std.U64)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64) :
    accumulate_words source candidate ≠ ok (.Err .Capacity) := by
  intro actual
  have refused := (accumulate_words_refusal_iff source candidate shape bounded .Capacity).mp actual
  rcases refused with ⟨_, _, _, rejected | ⟨_, rejected⟩⟩ <;> simp [Rejects] at rejected

end Navier.SourceProofs.Cells

/-- info: 'Navier.SourceProofs.Cells.refused_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.refused_word

/-- info: 'Navier.SourceProofs.Cells.rejection_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.rejection_equation

/-- info: 'Navier.SourceProofs.Cells.rejection_not_admitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.rejection_not_admitted

/-- info: 'Navier.SourceProofs.Cells.prefix_sum_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.prefix_sum_zero

/-- info: 'Navier.SourceProofs.Cells.prefix_sum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.prefix_sum_succ

/-- info: 'Navier.SourceProofs.Cells.prefix_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.prefix_sum_bound

/-- info: 'Navier.SourceProofs.Cells.next_sum_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.next_sum_fits

/-- info: 'Navier.SourceProofs.Cells.accumulate_words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.accumulate_words_spec

/-- info: 'Navier.SourceProofs.Cells.accumulate_words_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.accumulate_words_ordinary

/-- info: 'Navier.SourceProofs.Cells.first_refusal_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.first_refusal_unique

/-- info: 'Navier.SourceProofs.Cells.admitted_excludes_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.admitted_excludes_refusal

/-- info: 'Navier.SourceProofs.Cells.accumulate_words_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.accumulate_words_refusal_iff

/-- info: 'Navier.SourceProofs.Cells.accumulate_words_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.accumulate_words_success

/-- info: 'Navier.SourceProofs.Cells.accumulate_words_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Cells.accumulate_words_no_capacity
