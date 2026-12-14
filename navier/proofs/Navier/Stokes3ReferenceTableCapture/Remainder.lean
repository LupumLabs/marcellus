import Navier.Stokes3ReferenceTableCapture.Normalize

/-! The sticky bit records a conservative outward-rounding remainder. -/

open Aeneas Aeneas.Std

namespace Navier.Stokes3ReferenceTableCapture.Remainder

set_option autoImplicit false

theorem clear_parts (dropped sticky : Bool)
    (clear : (if dropped then true else sticky)=false) : dropped=false ∧ sticky=false := by
  cases dropped <;> cases sticky <;> simp_all

theorem after_cut (n k : Nat) (word : U128) (wordValue : word.val=n%2^k)
    (sticky : Bool) (f : ℚ) (fraction : Math.Remainder sticky f) (exponent : Int) :
    ∃ g : ℚ, Math.Remainder (if word != 0#u128 then true else sticky) g ∧
      (((n/2^k:Nat):ℚ)+g)*(2:ℚ)^(exponent+(k:Int))=((n:ℚ)+f)*(2:ℚ)^exponent := by
  let g : ℚ := (((n%2^k:Nat):ℚ)+f)/(2:ℚ)^k
  have split := Math.split_remainder n k sticky f fraction
  change 0≤g ∧ g<1 ∧ (((n/2^k:Nat):ℚ)+g)*(2:ℚ)^k=(n:ℚ)+f at split
  have remainder : Math.Remainder (if word != 0#u128 then true else sticky) g := by
    refine ⟨split.1,split.2.1,?_⟩
    intro clear
    have parts := clear_parts (word != 0#u128) sticky clear
    have wordZero : word=0#u128 := bne_eq_false_iff_eq.mp parts.1
    have zero : n%2^k=0 := by rw [←wordValue,wordZero];rfl
    simp only [g,zero,Nat.cast_zero,zero_add,fraction.2.2 parts.2,zero_div]
  refine ⟨g,remainder,?_⟩
  rw [zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_natCast]
  calc
    (((n/2^k:Nat):ℚ)+g)*((2:ℚ)^exponent*(2:ℚ)^k) =
        ((((n/2^k:Nat):ℚ)+g)*(2:ℚ)^k)*(2:ℚ)^exponent :=
      (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
    _ = _ := by rw [split.2.2]

end Navier.Stokes3ReferenceTableCapture.Remainder
