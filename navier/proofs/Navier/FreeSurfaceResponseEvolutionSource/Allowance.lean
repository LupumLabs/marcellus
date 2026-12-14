import Navier.FreeSurfaceResponseEvolutionSource.Funs
import Navier.FreeSurfaceResponseEvolutionSource.DurationRatio
import Navier.FreeSurfaceResponseEvolutionSource.AllowanceAlgebra
import Navier.FreeSurfaceResponseResidualSource.RegisterProduct
import Navier.FreeSurfaceResponseResidualSource.Readouts

/-! Exact successful-call meaning of the original-word allowance computation.
The witness equations come from the emitted calls. No capacity-fit or desired
ratio equation is a caller premise. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseEvolutionSource.Allowance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual
open Navier.FreeSurfaceResponseResidualSource

private theorem bind_success {α β : Type} (input : Result α) (next : α → Result β)
    (returned : β) (actual : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

private theorem try_success {α β : Type}
    (input : Result (core.result.Result α arithmetic.Capacity))
    (next : core.result.Result α arithmetic.Capacity → Result (core.result.Result β arithmetic.Capacity))
    (returned : β) (actual : (input >>= next) = ok (.Ok returned))
    (propagated : ∀ failure, next (.Err failure) = ok (.Err failure)) :
    ∃ value, input = ok (.Ok value) ∧ next (.Ok value) = ok (.Ok returned) := by
  obtain ⟨status,called,tail⟩ := bind_success _ _ _ actual
  cases status with
  | Err failure =>
    rw [propagated] at tail
    cases tail
  | Ok value =>
    exact ⟨value,called,tail⟩

private theorem nonzero_successful {N : Usize} (value : reference.Register N)
    (output : reference.NonZeroRegister N)
    (called : reference.NonZeroRegister.new value = ok (some output)) :
    output = value ∧ 0 < denote output := by
  obtain ⟨zero,zero_call,meaning⟩ := spec_imp_exists (RegisterOps.is_zero_spec value)
  rw [reference.NonZeroRegister.new,zero_call,bind_tc_ok] at called
  cases zero with
  | true => simp at called
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at called
    cases called
    refine ⟨rfl, Nat.pos_of_ne_zero ?_⟩
    intro equal
    have impossible := meaning.mpr equal
    cases impossible

/-- Successful arithmetic derives both positive denominators and the exact
allowance from the original receipt word and the same three component slots. -/
theorem successful (charge : SquaredResidualCharge)
    (numerator : reference.Register 160#usize) (denominator : reference.NonZeroRegister 160#usize)
    (called : evolution.allowance charge = ok (.Ok (numerator,denominator))) :
    0 < denote denominator ∧ 0 < denote charge.denominator ∧
      Readouts.ratioQ ⟨numerator,denominator⟩ =
        4*(Readouts.componentQ charge 0+Readouts.componentQ charge 1) +
        8*Navier.FreeSurfaceResponse.ResidualWords.rationalWord charge.receipt.duration.bits.val*
          Readouts.componentQ charge 2 := by
  unfold evolution.allowance at called
  simp only [core.f64.F64.to_bits,bind_tc_ok] at called
  obtain ⟨⟨nh,dh⟩,duration_call,tail⟩ := try_success
    (evolution.duration_ratio charge.receipt.duration.bits) _ (numerator,denominator) called
      (by intro failure; rfl)
  simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
  have duration := DurationRatio.duration_ratio_successful charge.receipt.duration.bits nh dh duration_call
  have read_p := Readouts.component_read charge 0#usize (by decide)
  have read_t := Readouts.component_read charge 1#usize (by decide)
  have read_k := Readouts.component_read charge 2#usize (by decide)
  simp only [read_p,read_t,bind_tc_ok] at tail
  obtain ⟨sum,sum_call,tail⟩ := try_success
    (arithmetic.add (Readouts.component charge 0) (Readouts.component charge 1)) _ _ tail
      (by intro failure; rfl)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
  obtain ⟨four,four_call,tail⟩ := try_success (arithmetic.mul_word sum 4#u64) _ _ tail
    (by intro failure; rfl)
  simp only [bind_tc_ok] at tail
  obtain ⟨momentum,momentum_call,tail⟩ := try_success (arithmetic.multiply 160#usize four dh) _ _ tail
    (by intro failure; rfl)
  simp only [bind_tc_ok] at tail
  simp only [read_k,bind_tc_ok] at tail
  obtain ⟨height,height_call,tail⟩ := try_success
    (arithmetic.multiply 160#usize (Readouts.component charge 2) nh) _ _ tail
      (by intro failure; rfl)
  simp only [bind_tc_ok] at tail
  obtain ⟨eight,eight_call,tail⟩ := try_success (arithmetic.mul_word height 8#u64) _ _ tail
    (by intro failure; rfl)
  simp only [bind_tc_ok] at tail
  obtain ⟨total,total_call,tail⟩ := try_success (arithmetic.add momentum eight) _ _ tail
    (by intro failure; rfl)
  simp only [bind_tc_ok] at tail
  simp only [reference.NonZeroRegister.register,bind_tc_ok] at tail
  obtain ⟨product,product_call,tail⟩ := try_success
    (arithmetic.multiply 160#usize charge.denominator dh) _ _ tail (by intro failure; rfl)
  simp only [bind_tc_ok] at tail
  obtain ⟨nonzero,nonzero_call,finished⟩ := bind_success _ _ _ tail
  cases nonzero with
  | none => simp at finished
  | some output =>
    have pair_same : (total,output) = (numerator,denominator) := by simpa using finished
    have numerator_same : total = numerator := congrArg Prod.fst pair_same
    have denominator_same : output = denominator := congrArg Prod.snd pair_same
    subst numerator
    subst denominator
    obtain ⟨output_same,positive⟩ := nonzero_successful product output nonzero_call
    have sum_eq := RegisterOps.add_successful _ _ _ sum_call
    have four_eq := RegisterOps.mul_word_successful _ _ 4#u64 four_call
    have momentum_eq := RegisterProduct.multiply_successful 160#usize _ _ _ momentum_call
    have height_eq := RegisterProduct.multiply_successful 160#usize _ _ _ height_call
    have eight_eq := RegisterOps.mul_word_successful _ _ 8#u64 eight_call
    have total_eq := RegisterOps.add_successful _ _ _ total_call
    have product_eq := RegisterProduct.multiply_successful 160#usize _ _ _ product_call
    have denominator_eq : denote output = denote charge.denominator*denote dh := by
      rw [output_same,product_eq]
    have original_positive : 0 < denote charge.denominator := by
      have nonzero : denote charge.denominator ≠ 0 := by
        intro zero
        rw [denominator_eq,zero,Nat.zero_mul] at positive
        omega
      exact Nat.pos_of_ne_zero nonzero
    refine ⟨positive,original_positive,?_⟩
    apply AllowanceAlgebra.quotient
      (denote (Readouts.component charge 0)) (denote (Readouts.component charge 1))
      (denote (Readouts.component charge 2)) (denote charge.denominator)
      (denote nh) (denote dh) (denote total) (denote output)
      (Navier.FreeSurfaceResponse.ResidualWords.rationalWord charge.receipt.duration.bits.val)
      original_positive duration.2.1 ?_ denominator_eq duration.2.2
    simpa only [sum_eq,four_eq,momentum_eq,height_eq,eight_eq,
      show (4#u64 : U64).val = 4 from rfl,show (8#u64 : U64).val = 8 from rfl]
      using total_eq

end Navier.FreeSurfaceResponseEvolutionSource.Allowance
