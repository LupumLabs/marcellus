import Navier.Stokes3ReferenceTableCapture.ShiftLow

/-! The actual low-word bit count bounds the complete stored magnitude. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate

namespace Navier.Stokes3ReferenceTableCapture.Count

set_option autoImplicit false

theorem low_returns (n : U128) : ∃ length : U32,
    dyadic.bit_length 0#u128 n=ok length ∧ length.val≤128 ∧ n.val<2^length.val := by
  obtain ⟨length,called,value⟩ := Bits.leading_count_returns n
  refine ⟨length,?_,?_,?_⟩
  · simpa only [dyadic.bit_length,bne_self_eq_false,Bool.false_eq_true,reduceIte,lift,bind_tc_ok] using called
  · rw [value]
    exact Bits.length_le n
  · rw [value]
    exact Bits.upper _

theorem low_successful (n : U128) (length : U32)
    (called : dyadic.bit_length 0#u128 n=ok length) :
    length.val≤128 ∧ n.val<2^length.val := by
  obtain ⟨expected,expectedCall,bounded,upper⟩ := low_returns n
  have same : expected=length := Result.ok.inj (expectedCall.symm.trans called)
  exact same ▸ ⟨bounded,upper⟩

end Navier.Stokes3ReferenceTableCapture.Count
