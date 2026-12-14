import Navier.PeriodicPatchTractionSource.Register104

/-! Output-indexed shift loops and their checked finite-storage boundary. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Shift104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem modulus_extend (number index : Nat) :
    number % radix ^ index + (number / radix ^ index % radix) * radix ^ index =
      number % radix ^ (index + 1) := by
  simpa [pow_succ, Nat.mul_comm] using
    (Nat.mod_mul (a := radix ^ index) (b := radix) (x := number)).symm

theorem loop_spec (register : reference.Register 104#usize) (shift : Usize)
    (initial : Array U64 104#usize) (start : Usize)
    (bound : start.val ≤ 104)
    (arithmetic : value initial.val start.val =
      natDenote register * 2 ^ shift.val % radix ^ start.val) :
    Integer.shift_loop0 register shift initial start ⦃ output =>
      value output.val 104 = natDenote register * 2 ^ shift.val % radix ^ 104 ⦄ := by
  unfold Integer.shift_loop0
  apply loop.spec_decr_nat
    (measure := fun (_,index) => 104 - index.val)
    (inv := fun (words,index) => index.val ≤ 104 ∧
      value words.val index.val = natDenote register * 2 ^ shift.val % radix ^ index.val)
    (post := fun output => value output.val 104 = natDenote register * 2 ^ shift.val % radix ^ 104)
    (body := fun (words,index) => Integer.shift_loop0.body register shift words index)
    (x := (initial,start))
  · rintro ⟨words,index⟩ ⟨within,equation⟩
    dsimp only
    unfold Integer.shift_loop0.body
    simp only [LIMBS]
    by_cases active : index.val < 104
    · have active' : index < 104#usize := by scalar_tac
      obtain ⟨digit,read,exact_digit⟩ := spec_imp_exists (shifted_limb_spec register shift index)
      have read' : reference.Register.shifted_limb register shift index = ok digit := by
        rw [SharedArithmetic.shifted_limb_call]
        exact read
      obtain ⟨updated,update,updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index digit (by simpa using active))
      subst updated
      obtain ⟨next,advance,next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have successor : next.val = index.val + 1 := by scalar_tac
      rw [if_pos active', read', bind_tc_ok, update, bind_tc_ok, advance, bind_tc_ok]
      simp only [spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      rw [successor, value_set_next _ _ _ (by simpa using active), equation, exact_digit]
      exact modulus_extend _ _
    · have inactive : ¬index < 104#usize := by scalar_tac
      have last : index.val = 104 := by omega
      rw [if_neg inactive]
      simpa only [spec_ok,last] using equation
  · exact ⟨bound,arithmetic⟩

theorem second_loop_call (register : reference.Register 104#usize) (shift : Usize)
    (words : Array U64 104#usize) (index : Usize) :
    Integer.shift_loop1 register shift words index =
      Integer.shift_loop0 register shift words index := rfl

theorem loop_zero_spec (register : reference.Register 104#usize) (shift : Usize) :
    Integer.shift_loop0 register shift (Array.repeat 104#usize 0#u64) 0#usize ⦃ output =>
      value output.val 104 = natDenote register * 2 ^ shift.val % radix ^ 104 ⦄ := by
  apply loop_spec register shift _ _ (by decide)
  rw [show (0#usize).val = 0 by rfl,value_zero,pow_zero,Nat.mod_one]

end Navier.PeriodicPatchTractionSource.Shift104
