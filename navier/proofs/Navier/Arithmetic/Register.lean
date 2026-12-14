import Navier.ArithmeticSource.Funs
import Navier.Arithmetic.LimbOperations

/-! Natural-number interpretation of source-backed reference registers. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

open NavierArithmeticSource

def denote {N : Std.Usize} (register : reference.Register N) : Nat :=
  value register.limbs.val N.val

theorem denote_bound {N : Std.Usize} (register : reference.Register N) :
    denote register < radix ^ N.val := value_bound _ _

theorem clone_spec {N : Std.Usize} (register : reference.Register N) :
    reference.Register.Insts.CoreCloneClone.clone register = ok register := by
  obtain ⟨limbs, called, same⟩ := spec_imp_exists
    (core.array.CloneArray.clone_spec core.clone.CloneU64 register.limbs (by intros; rfl))
  rw [← same] at called
  simp only [reference.Register.Insts.CoreCloneClone.clone, called, bind_tc_ok]

theorem from_limbs_spec {N : Std.Usize} (words : Array Std.U64 N) :
    reference.Register.from_limbs words = ok ⟨words⟩ := rfl

theorem limbs_spec {N : Std.Usize} (register : reference.Register N) :
    reference.Register.impl.limbs register = ok register.limbs := rfl

theorem is_zero_loop_spec {N : Std.Usize} (register : reference.Register N)
    (index : Std.Usize) (bound : index.val ≤ N.val)
    (prefix_zero : value register.limbs.val index.val = 0) :
    reference.Register.is_zero_loop register index ⦃ result =>
      result = true ↔ denote register = 0 ⦄ := by
  unfold reference.Register.is_zero_loop
  apply loop.spec_decr_nat
    (measure := fun next : Std.Usize => N.val - next.val)
    (inv := fun next => next.val ≤ N.val ∧ value register.limbs.val next.val = 0)
    (post := fun result => result = true ↔ denote register = 0)
    (body := fun next => reference.Register.is_zero_loop.body register next)
    (x := index)
  · intro next invariant
    obtain ⟨bounded, zero⟩ := invariant
    unfold reference.Register.is_zero_loop.body
    by_cases inside : next < N
    · have within : next.val < N.val := (UScalar.lt_equiv _ _).mp inside
      obtain ⟨word, read, word_value⟩ := spec_imp_exists
        (Array.index_usize_spec register.limbs next (by simpa using within))
      have digit : register.limbs.val[next.val]!.val = word.val := by
        have h : next.val < register.limbs.val.length := by simpa using within
        simp only [getElem!_pos register.limbs.val next.val h, word_value]
      rw [if_pos inside, read, bind_tc_ok]
      by_cases nonzero : word ≠ 0#u64
      · have nonzero_value : word.val ≠ 0 := by scalar_tac
        have flag : (word != 0#u64) = true := by simp [nonzero]
        simp only [flag, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        intro total_zero
        have all := (value_zero_iff register.limbs.val N.val).mp total_zero
        exact nonzero_value (digit.symm.trans (all next.val within))
      · have word_zero : word = 0#u64 := Classical.not_not.mp nonzero
        obtain ⟨advanced, increment, increment_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
        have successor : advanced.val = next.val + 1 := by scalar_tac
        simp only [word_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          increment, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [successor, value_succ, zero, digit, word_zero]
        simp
    · have last : next.val = N.val := by scalar_tac
      rw [if_neg inside]
      simp only [spec_ok, true_iff]
      simpa only [denote, last] using zero
  · exact ⟨bound, prefix_zero⟩

theorem is_zero_spec {N : Std.Usize} (register : reference.Register N) :
    reference.Register.is_zero register ⦃ result => result = true ↔ denote register = 0 ⦄ :=
  is_zero_loop_spec register 0#usize (by simp) (value_zero _)

theorem nonzero_new_spec {N : Std.Usize} (register : reference.Register N) :
    reference.NonZeroRegister.new register ⦃ result =>
      result = if denote register = 0 then none else some register ⦄ := by
  obtain ⟨zero, called, correct⟩ := spec_imp_exists (is_zero_spec register)
  unfold reference.NonZeroRegister.new
  rw [called, bind_tc_ok]
  cases zero <;> simp_all

theorem nonzero_new_positive {N : Std.Usize} (input result : reference.Register N)
    (actual : reference.NonZeroRegister.new input = ok (some result)) :
    result = input ∧ 0 < denote result := by
  obtain ⟨returned, called, correct⟩ := spec_imp_exists (nonzero_new_spec input)
  rw [actual] at called
  cases called
  by_cases zero : denote input = 0
  · simp [zero] at correct
  · have same : result = input := Option.some.inj (by simpa [zero] using correct)
    subst result
    exact ⟨rfl, Nat.pos_of_ne_zero zero⟩

theorem nonzero_register_spec {N : Std.Usize} (divisor : reference.NonZeroRegister N) :
    reference.NonZeroRegister.register divisor = ok divisor := rfl

theorem compare_loop_spec {N : Std.Usize} (left right : reference.Register N)
    (index : Std.Usize) (bound : index.val ≤ N.val) :
    reference.Register.compare_loop left right index ⦃ order =>
      Ordered (value left.limbs.val index.val) (value right.limbs.val index.val) order ⦄ :=
  compare_limbs_spec left.limbs right.limbs index bound

theorem compare_spec {N : Std.Usize} (left right : reference.Register N) :
    reference.Register.compare left right ⦃ order =>
      Ordered (value left.limbs.val N.val) (value right.limbs.val N.val) order ⦄ :=
  compare_loop_spec left right N (Nat.le_refl _)

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.nonzero_register_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.nonzero_register_spec

/-- info: 'Navier.SourceProofs.Arithmetic.denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.denote

/-- info: 'Navier.SourceProofs.Arithmetic.denote_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.denote_bound

/-- info: 'Navier.SourceProofs.Arithmetic.from_limbs_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.from_limbs_spec

/-- info: 'Navier.SourceProofs.Arithmetic.limbs_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.limbs_spec

/-- info: 'Navier.SourceProofs.Arithmetic.is_zero_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.is_zero_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.is_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.is_zero_spec

/-- info: 'Navier.SourceProofs.Arithmetic.nonzero_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.nonzero_new_spec

/-- info: 'Navier.SourceProofs.Arithmetic.nonzero_new_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.nonzero_new_positive

/-- info: 'Navier.SourceProofs.Arithmetic.compare_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.compare_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.compare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.compare_spec

/-- info: 'Navier.SourceProofs.Arithmetic.clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.clone_spec
