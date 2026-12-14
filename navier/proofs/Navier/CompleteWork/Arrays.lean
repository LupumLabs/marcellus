import Navier.CompleteWork.Representation

/-! Exact fixed-array representatives for the emitted coefficient helpers.
Bounds use the existing source array type; this adds no solver interface. -/
namespace Navier.CompleteWork.Arrays

open Aeneas Aeneas.Std Result
open Kernel Representation
set_option autoImplicit false
noncomputable section

def ofFn {α : Type} (count : Std.Usize) (value : Fin count.val → α) :
    Array α count := ⟨List.ofFn value,by simp⟩

def encode (count : Std.Usize) (value : Fin count.val → ℤ) : Array Signed count :=
  ofFn count (fun index => encodeSigned (value index))

theorem zero_encoded :
    NavierCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.ZERO=encodeSigned 0 := by
  have canonical : Canonical
      NavierCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.ZERO := by
    rw [Arithmetic.signed_zero_eq]
    unfold NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.ZERO
    intro _
    rfl
  have value : signedValue
      NavierCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.ZERO=0 := by
    rw [Arithmetic.signed_zero_eq]
    unfold NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.ZERO
    change (natValue (NavierArithmeticSource.reference.Register.ZERO 64#usize):ℤ)=0
    exact congrArg (fun n : ℕ => (n:ℤ)) Navier.FreeSurface.ResidualArithmetic.zero_value
  simpa only [value] using eq_encodeSigned
    NavierCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.ZERO canonical

theorem index_ofFn {α : Type} (count : Std.Usize) (value : Fin count.val → α)
    (index : Std.Usize) (inside : index.val<count.val) :
    Array.index_usize (ofFn count value) index=ok (value ⟨index.val,inside⟩) := by
  simp [Array.index_usize,ofFn,inside]

theorem index_encode (count : Std.Usize) (value : Fin count.val → ℤ)
    (index : Std.Usize) (inside : index.val<count.val) :
    Array.index_usize (encode count value) index=ok (encodeSigned (value ⟨index.val,inside⟩)) := by
  exact index_ofFn count _ index inside

theorem ofFn_two {α : Type} (value : Fin 2 → α) :
    ofFn 2#usize value=Array.make 2#usize [value 0,value 1] := by
  rfl

theorem ofFn_three {α : Type} (value : Fin 3 → α) :
    ofFn 3#usize value=Array.make 3#usize [value 0,value 1,value 2] := by
  rfl

theorem ofFn_five {α : Type} (value : Fin 5 → α) :
    ofFn 5#usize value=Array.make 5#usize [value 0,value 1,value 2,value 3,value 4] := by
  rfl

theorem set_ofFn {α : Type} (count : Std.Usize) (value : Fin count.val → α)
    (index : Std.Usize) (replacement : α) :
    (ofFn count value).set index replacement=
      ofFn count (fun position => if position.val=index.val then replacement else value position) := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp only [Array.set_val_eq,ofFn,List.length_set,List.length_ofFn]
  · intro position in_first in_second
    have in_count : position<count.val := by simpa [ofFn,Array.set_val_eq] using in_first
    simp only [Array.set_val_eq,ofFn,List.getElem_set,List.getElem_ofFn]
    by_cases equal : index.val=position
    · simp only [if_pos equal,if_pos equal.symm]
    · simp only [if_neg equal,if_neg (Ne.symm equal)]

end
end Navier.CompleteWork.Arrays
