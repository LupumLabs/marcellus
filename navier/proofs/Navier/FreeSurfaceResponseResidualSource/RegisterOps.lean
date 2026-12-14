import Navier.FreeSurfaceResponseResidualSource.FunsParts.Arithmetic
import Navier.Arithmetic.Addition
import Navier.Arithmetic.Product

/-! The residual producer's actual fixed-register operations reuse the accepted
register equations. A capacity refusal grants no arithmetic result. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.FreeSurfaceResponseResidualSource.RegisterOps

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Register := NavierArithmeticSource.reference.Register
abbrev Capacity := free_surface.response.residual.arithmetic.Capacity

def Meaning {N : Usize} (property : Register N → Prop)
    (returned : core.result.Result (Register N) Capacity) : Prop :=
  match returned with
  | .Ok output => property output
  | .Err _ => True

theorem clone_call {N : Usize} (value : Register N) :
    reference.Register.Insts.CoreCloneClone.clone value = ok value := by
  exact Navier.SourceProofs.Arithmetic.clone_spec value

theorem overflowing_add_call {N : Usize} (left right : Register N) :
    reference.Register.overflowing_add left right =
      NavierArithmeticSource.reference.Register.overflowing_add left right := rfl

theorem mul_word_call {N : Usize} (value : Register N) (factor : U64) :
    reference.Register.mul_word value factor =
      NavierArithmeticSource.reference.Register.mul_word value factor := rfl

theorem compare_body_call {N : Usize} (left right : Register N) (index : Usize) :
    free_surface.response.residual.arithmetic.compare_loop.body left right index =
      NavierArithmeticSource.reference.Register.compare_loop.body left right index := by
  unfold free_surface.response.residual.arithmetic.compare_loop.body
    NavierArithmeticSource.reference.Register.compare_loop.body
  by_cases zero : index = 0#usize
  · simp [zero]
  · have nonzero : (index != 0#usize) = true := by simp [zero]
    simp only [nonzero, ↓reduceIte]
    cases index - 1#usize with
    | fail error => simp
    | div => simp
    | ok previous =>
      simp only [bind_tc_ok, reference.Register.impl.limbs]
      cases Array.index_usize left.limbs previous <;>
        cases Array.index_usize right.limbs previous <;> simp

theorem compare_call {N : Usize} (left right : Register N) :
    free_surface.response.residual.arithmetic.compare left right =
      NavierArithmeticSource.reference.Register.compare left right := by
  have body : (fun index => free_surface.response.residual.arithmetic.compare_loop.body left right index) =
      (fun index => NavierArithmeticSource.reference.Register.compare_loop.body left right index) :=
    funext (compare_body_call left right)
  unfold free_surface.response.residual.arithmetic.compare
    free_surface.response.residual.arithmetic.compare_loop
    NavierArithmeticSource.reference.Register.compare NavierArithmeticSource.reference.Register.compare_loop
  rw [body]

theorem is_zero_call {N : Usize} (value : Register N) :
    reference.Register.is_zero value =
      NavierArithmeticSource.reference.Register.is_zero value := rfl

theorem add_spec {N : Usize} (left right : Register N) :
    free_surface.response.residual.arithmetic.add left right
      ⦃ returned => Meaning (fun output => denote output = denote left + denote right) returned ⦄ := by
  obtain ⟨⟨carry, output⟩, called, equation⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.overflowing_add_spec left right)
  rw [free_surface.response.residual.arithmetic.add, clone_call, bind_tc_ok,
    overflowing_add_call, called, bind_tc_ok]
  cases carry with
  | false =>
    change denote output = denote left + denote right
    simpa only [Bool.toNat_false, zero_mul, Nat.add_zero] using equation
  | true =>
    change True
    trivial

theorem add_successful {N : Usize} (left right output : Register N)
    (called : free_surface.response.residual.arithmetic.add left right = ok (.Ok output)) :
    denote output = denote left + denote right := by
  have result := add_spec left right
  simpa only [called, spec_ok, Meaning] using result

theorem mul_word_spec {N : Usize} (value : Register N) (factor : U64) :
    free_surface.response.residual.arithmetic.mul_word value factor
      ⦃ returned => Meaning (fun output => denote output = denote value * factor.val) returned ⦄ := by
  obtain ⟨⟨output, carry⟩, called, equation⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.mul_word_spec value factor)
  rw [free_surface.response.residual.arithmetic.mul_word, mul_word_call, called, bind_tc_ok]
  change (if carry = 0#u64 then ok (.Ok output) else ok (.Err ()))
    ⦃ returned => Meaning (fun result => denote result = denote value * factor.val) returned ⦄
  by_cases zero : carry = 0#u64
  · rw [if_pos zero]
    change denote output = denote value * factor.val
    have zero_value : carry.val = 0 := by rw [zero]; rfl
    simpa only [zero_value, zero_mul, Nat.add_zero] using equation
  · simp only [if_neg zero, spec_ok, Meaning]

theorem mul_word_successful {N : Usize} (value output : Register N) (factor : U64)
    (called : free_surface.response.residual.arithmetic.mul_word value factor = ok (.Ok output)) :
    denote output = denote value * factor.val := by
  have result := mul_word_spec value factor
  simpa only [called, spec_ok, Meaning] using result

theorem compare_spec {N : Usize} (left right : Register N) :
    free_surface.response.residual.arithmetic.compare left right
      ⦃ Ordered (denote left) (denote right) ⦄ := by
  rw [compare_call]
  exact Navier.SourceProofs.Arithmetic.compare_spec left right

theorem is_zero_spec {N : Usize} (value : Register N) :
    reference.Register.is_zero value ⦃ result => result = true ↔ denote value = 0 ⦄ := by
  rw [is_zero_call]
  exact Navier.SourceProofs.Arithmetic.is_zero_spec value

end Navier.FreeSurfaceResponseResidualSource.RegisterOps
