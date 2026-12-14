import Navier.PeriodicPatchTractionSource.Funs

/-! Successful values of the concrete models; iterator scans preserve order,
short circuit and the returned cursor. No arbitrary callback is made total. -/

open Aeneas Aeneas.Std Result NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.Library

set_option autoImplicit false
set_option warningAsError true

theorem unsigned_abs_successful (value : I64) (output : U64)
    (actual : core.num.I64.unsigned_abs value = ok output) :
    output.val = value.val.natAbs := by
  have classified := UScalar.tryMk_eq .U64 value.val.natAbs
  change UScalar.tryMk .U64 value.val.natAbs = ok output at actual
  rw [actual] at classified
  exact classified.1

theorem div_euclid_successful (numerator denominator output : I128)
    (actual : core.num.I128.div_euclid numerator denominator = ok output) :
    denominator.val ≠ 0 ∧ output.val = numerator.val / denominator.val := by
  unfold core.num.I128.div_euclid at actual
  by_cases zero : denominator.val = 0
  · simp [zero] at actual
  · rw [if_neg zero] at actual
    have classified := IScalar.tryMk_eq .I128 (numerator.val / denominator.val)
    rw [actual] at classified
    exact ⟨zero, classified.1⟩

theorem div_euclid_zero (numerator denominator : I128) (zero : denominator.val = 0) :
    core.num.I128.div_euclid numerator denominator = fail .divisionByZero := by
  simp [core.num.I128.div_euclid, zero]

theorem range_contains_unexhausted {T U : Type}
    (self : Aeneas.Std.core.cmp.PartialOrd T T)
    (first : Aeneas.Std.core.cmp.PartialOrd T U)
    (last : Aeneas.Std.core.cmp.PartialOrd U T)
    (start finish : T) (value : U) :
    core.ops.range.RangeInclusive.contains self first last ⟨start,finish,false⟩ value =
      (do let lower ← first.le start value; if lower then last.le value finish else ok false) := rfl

theorem range_contains_exhausted {T U : Type}
    (self : Aeneas.Std.core.cmp.PartialOrd T T)
    (first : Aeneas.Std.core.cmp.PartialOrd T U)
    (last : Aeneas.Std.core.cmp.PartialOrd U T)
    (start finish : T) (value : U) :
    core.ops.range.RangeInclusive.contains self first last ⟨start,finish,true⟩ value =
      (do let lower ← first.le start value; if lower then last.lt value finish else ok false) := rfl

theorem sliceAny_cons {T F : Type}
    (predicate : Aeneas.Std.core.ops.function.FnMut F T Bool)
    (slice : Slice T) (index : Nat) (first : T) (rest : List T) (state : F) :
    LibraryModel.sliceAny predicate slice index (first :: rest) state =
      (do let (found,state) ← predicate.call_mut state first
          if found then ok (true,⟨slice,index + 1⟩)
          else LibraryModel.sliceAny predicate slice (index + 1) rest state) := rfl

theorem sliceAny_zero_of_false {F : Type}
    (predicate : Aeneas.Std.core.ops.function.FnMut F U64 Bool)
    (calls : ∀ state word, predicate.call_mut state word = ok (word != 0#u64, state))
    (slice : Slice U64) (index : Nat) (words : List U64) (state : F)
    (returned : Aeneas.Std.core.slice.iter.Iter U64)
    (actual : LibraryModel.sliceAny predicate slice index words state = ok (false, returned)) :
    (∀ word ∈ words, word = 0#u64) ∧ returned = ⟨slice, index + words.length⟩ := by
  induction words generalizing index with
  | nil => simpa [LibraryModel.sliceAny] using actual.symm
  | cons first rest ih =>
    rw [sliceAny_cons, calls, bind_tc_ok] at actual
    by_cases zero : first = 0#u64
    · simp only [zero, bne_self_eq_false] at actual
      obtain ⟨cleared, cursor⟩ := ih (index + 1) actual
      constructor
      · intro word member
        rcases List.mem_cons.mp member with same | member
        · simpa [same] using zero
        · exact cleared word member
      · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cursor
    · simp [zero] at actual

theorem encode_scan_zero (iterator returned : Aeneas.Std.core.slice.iter.Iter U64)
    (actual : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      cartesian.stokes3.stress.patch.arithmetic.Integer.encode.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool
      iterator () = ok (false,returned)) :
    ∀ word ∈ iterator.slice.val.drop iterator.i, word = 0#u64 := by
  exact (sliceAny_zero_of_false _ (by intros; rfl) _ _ _ _ _ actual).1

end Navier.PeriodicPatchTractionSource.Library
