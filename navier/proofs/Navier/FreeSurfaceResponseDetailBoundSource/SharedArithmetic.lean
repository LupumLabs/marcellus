import Navier.FreeSurfaceResponseDetailBoundSource.Funs
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic
import Navier.FreeSurfaceResponseResidualSource.RegisterOps
import Navier.FreeSurfaceResponseResidualSource.RegisterProduct
import Navier.FreeSurfaceResponseResidualSource.WordAdmission
import Navier.FreeSurfaceResponseResidualSource.FunsParts.ReferenceClock
import Navier.FreeSurfaceResponseSource.Basis

/-! The actual detail-bound emission reuses the canonical word and integer
helpers. Call equalities inspect those bodies; successful-call consequences
then reuse the qualified arithmetic specifications without fit premises. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic

open NavierFreeSurfaceResponseDetailBoundSource
open Navier.FreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev natDenote {N : Usize} (value : reference.Register N) : ℕ :=
  Navier.SourceProofs.Arithmetic.denote value

abbrev intDenote {N : Usize} (value : free_surface.response.residual.arithmetic.Integer N) : ℤ :=
  SignedArithmetic.denote value

theorem parts_call (word : U64) :
    free_surface.response.residual.parts word =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts word := rfl

theorem bit_length_call (word : U64) :
    free_surface.response.residual.bit_length word =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.bit_length word := rfl

theorem scaled_small_call (word : U64) (bits : U32) :
    free_surface.response.residual.scaled_small word bits =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.scaled_small word bits := by
  unfold free_surface.response.residual.scaled_small
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.scaled_small
    free_surface.response.residual.arithmetic.Integer.ZERO
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.ZERO
    reference.Register.ZERO NavierFreeSurfaceResponseResidualSource.reference.Register.ZERO
  rfl

theorem natural_call (N : Usize) (value : U64) :
    free_surface.response.residual.arithmetic.natural N value =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.natural N value := rfl

theorem add_call {N : Usize} (left right : reference.Register N) :
    free_surface.response.residual.arithmetic.add left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.add left right := rfl

theorem mul_word_call {N : Usize} (value : reference.Register N) (factor : U64) :
    free_surface.response.residual.arithmetic.mul_word value factor =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.mul_word value factor := rfl

theorem multiply_call {L R : Usize} (O : Usize)
    (left : reference.Register L) (right : reference.Register R) :
    free_surface.response.residual.arithmetic.multiply O left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.multiply O left right := by
  unfold free_surface.response.residual.arithmetic.multiply
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.multiply
    reference.Register.ZERO NavierFreeSurfaceResponseResidualSource.reference.Register.ZERO
  rfl

theorem widen_call {N : Usize} (O : Usize) (value : reference.Register N) :
    free_surface.response.residual.arithmetic.widen O value =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.widen O value := rfl

theorem signed_call {N : Usize} (value : reference.Register N) (negative : Bool) :
    free_surface.response.residual.arithmetic.Integer.signed value negative =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.signed value negative := rfl

theorem zero_call (N : Usize) :
    free_surface.response.residual.arithmetic.Integer.ZERO N =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.ZERO N := by
  unfold free_surface.response.residual.arithmetic.Integer.ZERO
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.ZERO
    reference.Register.ZERO NavierFreeSurfaceResponseResidualSource.reference.Register.ZERO
  rfl

theorem negate_call {N : Usize} (value : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.negate value =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.negate value := rfl

theorem signed_add_call {N : Usize}
    (left right : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.add left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.add left right := rfl

theorem signed_subtract_call {N : Usize}
    (left right : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.subtract left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.subtract left right := rfl

theorem scale_word_call {N : Usize}
    (value : free_surface.response.residual.arithmetic.Integer N) (factor : U64) :
    free_surface.response.residual.arithmetic.Integer.scale_word value factor =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.scale_word value factor := rfl

theorem scale_call {N R : Usize} (O : Usize)
    (value : free_surface.response.residual.arithmetic.Integer N) (factor : reference.Register R) :
    free_surface.response.residual.arithmetic.Integer.scale O value factor =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.scale O value factor := by
  simp only [free_surface.response.residual.arithmetic.Integer.scale,
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.scale,
    multiply_call, signed_call, free_surface.response.residual.arithmetic.Capacity,
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Capacity]
  rfl

theorem signed_multiply_call {N R : Usize} (O : Usize)
    (left : free_surface.response.residual.arithmetic.Integer N)
    (right : free_surface.response.residual.arithmetic.Integer R) :
    free_surface.response.residual.arithmetic.Integer.multiply O left right =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.multiply O left right := by
  simp only [free_surface.response.residual.arithmetic.Integer.multiply,
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.multiply,
    multiply_call, signed_call, free_surface.response.residual.arithmetic.Capacity,
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Capacity]
  rfl

theorem signed_widen_call {N : Usize} (O : Usize)
    (value : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.widen O value =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.widen O value := rfl

theorem nonzero_call {N : Usize} (value : reference.Register N) :
    reference.NonZeroRegister.new value =
      NavierFreeSurfaceResponseResidualSource.reference.NonZeroRegister.new value := rfl

theorem coefficient_call (index power : Usize) :
    free_surface.response.basis.poloidal_coefficient index power =
      NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient index power := by
  unfold free_surface.response.basis.poloidal_coefficient
    NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient
    free_surface.response.MAX_VERTICAL NavierFreeSurfaceResponseSource.free_surface.response.MAX_VERTICAL
    free_surface.response.basis.LEGENDRE NavierFreeSurfaceResponseSource.free_surface.response.basis.LEGENDRE
  rfl

theorem descriptor_call (method : free_surface.response.Method) :
    free_surface.response.words.Method.descriptor method =
      NavierFreeSurfaceResponseSource.free_surface.response.words.Method.descriptor method := rfl

theorem bit_length_spec (word : U64) :
    free_surface.response.residual.bit_length word ⦃ result =>
      result.val = (if word.val = 0 then 0 else (word.val.log2 + 1 : ℕ)) ∧
      0 ≤ result.val ∧ result.val ≤ 64 ⦄ := by
  rw [bit_length_call]
  exact WordAdmission.bit_length_spec word

theorem bit_length_successful (word : U64) (output : I32)
    (called : free_surface.response.residual.bit_length word = ok output) :
    output.val = (if word.val = 0 then 0 else (word.val.log2 + 1 : ℕ)) ∧
      0 ≤ output.val ∧ output.val ≤ 64 := by
  have result := bit_length_spec word
  simpa only [called, spec_ok] using result

theorem parts_spec (word : U64) :
    free_surface.response.residual.parts word ⦃ returned => WordAdmission.PartsMeaning word returned ⦄ := by
  rw [parts_call]
  exact WordAdmission.parts_spec word

theorem parts_successful (word : U64) (part : free_surface.response.residual.Parts)
    (called : free_surface.response.residual.parts word = ok (some part)) :
    WordAdmission.Decoded word part := by
  rw [parts_call] at called
  exact WordAdmission.parts_successful word part called

theorem scaled_small_spec (word : U64) (bits : U32) (bounded : bits.val < 256) :
    free_surface.response.residual.scaled_small word bits
      ⦃ returned => WordAdmission.ScaledMeaning word bits returned ⦄ := by
  rw [scaled_small_call]
  exact WordAdmission.scaled_small_spec word bits bounded

theorem scaled_small_successful (word : U64) (bits : U32) (bounded : bits.val < 256)
    (output : free_surface.response.residual.arithmetic.Integer 4#usize)
    (called : free_surface.response.residual.scaled_small word bits = ok (.Ok output)) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧
      (intDenote output : ℚ) / (2 : ℚ) ^ bits.val =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val ∧ WordAdmission.Normalized output := by
  rw [scaled_small_call] at called
  exact WordAdmission.scaled_small_successful word bits bounded output called

theorem natural_spec (N : Usize) (coefficient : U64) :
    free_surface.response.residual.arithmetic.natural N coefficient
      ⦃ returned => RegisterOps.Meaning (fun output => natDenote output = coefficient.val) returned ⦄ := by
  rw [natural_call]
  have zero := Navier.SourceProofs.Tolerance.value_repeat_zero (N := N) N.val (Nat.le_refl _)
  unfold NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.natural
  by_cases empty : N = 0#usize
  · rw [if_pos empty]
    by_cases nonzero : coefficient != 0#u64
    · simp only [if_pos nonzero, spec_ok, RegisterOps.Meaning]
    · have same : coefficient = 0#u64 := by scalar_tac
      simp only [if_neg nonzero, NavierFreeSurfaceResponseResidualSource.reference.Register.from_limbs,
        bind_tc_ok, spec_ok, RegisterOps.Meaning]
      simpa only [natDenote, denote, same, show (0#u64 : U64).val = 0 from rfl] using zero
  · rw [if_neg empty]
    have inside : (0#usize : Usize).val < N.val := by scalar_tac
    obtain ⟨updated, called, same⟩ := spec_imp_exists
      (Array.update_spec (Array.repeat N 0#u64) 0#usize coefficient (by scalar_tac))
    subst updated
    rw [called, bind_tc_ok, NavierFreeSurfaceResponseResidualSource.reference.Register.from_limbs,
      bind_tc_ok, spec_ok]
    change value ((Array.repeat N 0#u64).set 0#usize coefficient).val N.val = coefficient.val
    have update := array_set_value (Array.repeat N 0#u64) 0#usize coefficient inside
    have fresh : arrayLimb (Array.repeat N 0#u64) ⟨(0#usize : Usize).val, inside⟩ = 0#u64 :=
      zero_suffix_repeat _ (by omega)
    rw [fresh, zero] at update
    simpa only [show (0#usize : Usize).val = 0 from rfl,
      show (0#u64 : U64).val = 0 from rfl, zero_mul, pow_zero, mul_one, add_zero, zero_add] using update

theorem natural_successful (N : Usize) (coefficient : U64) (output : reference.Register N)
    (called : free_surface.response.residual.arithmetic.natural N coefficient = ok (.Ok output)) :
    natDenote output = coefficient.val := by
  have result := natural_spec N coefficient
  simpa only [called, spec_ok, RegisterOps.Meaning] using result

theorem add_spec {N : Usize} (left right : reference.Register N) :
    free_surface.response.residual.arithmetic.add left right
      ⦃ returned => RegisterOps.Meaning (fun output => natDenote output = natDenote left + natDenote right) returned ⦄ := by
  rw [add_call]
  exact RegisterOps.add_spec left right

theorem add_successful {N : Usize} (left right output : reference.Register N)
    (called : free_surface.response.residual.arithmetic.add left right = ok (.Ok output)) :
    natDenote output = natDenote left + natDenote right := by
  rw [add_call] at called
  exact RegisterOps.add_successful left right output called

theorem mul_word_spec {N : Usize} (value : reference.Register N) (factor : U64) :
    free_surface.response.residual.arithmetic.mul_word value factor ⦃ returned =>
      RegisterOps.Meaning (fun output => natDenote output = natDenote value * factor.val) returned ⦄ := by
  rw [mul_word_call]
  exact RegisterOps.mul_word_spec value factor

theorem mul_word_successful {N : Usize} (value output : reference.Register N) (factor : U64)
    (called : free_surface.response.residual.arithmetic.mul_word value factor = ok (.Ok output)) :
    natDenote output = natDenote value * factor.val := by
  rw [mul_word_call] at called
  exact RegisterOps.mul_word_successful value output factor called

theorem multiply_spec {L R : Usize} (O : Usize)
    (left : reference.Register L) (right : reference.Register R) :
    free_surface.response.residual.arithmetic.multiply O left right ⦃ returned =>
      RegisterOps.Meaning (fun output => natDenote output = natDenote left * natDenote right) returned ⦄ := by
  rw [multiply_call]
  have meaning : RegisterProduct.ProductMeaning (O := O) left right =
      RegisterOps.Meaning (fun output : reference.Register O =>
        natDenote output = natDenote left * natDenote right) := by
    funext returned
    cases returned <;> rfl
  simpa only [meaning] using RegisterProduct.multiply_spec O left right

theorem multiply_successful {L R : Usize} (O : Usize)
    (left : reference.Register L) (right : reference.Register R) (output : reference.Register O)
    (called : free_surface.response.residual.arithmetic.multiply O left right = ok (.Ok output)) :
    natDenote output = natDenote left * natDenote right := by
  rw [multiply_call] at called
  exact RegisterProduct.multiply_successful O left right output called

theorem widen_spec {N : Usize} (O : Usize) (value : reference.Register N) :
    free_surface.response.residual.arithmetic.widen O value
      ⦃ returned => RegisterProduct.CopyMeaning value returned ⦄ := by
  rw [widen_call]
  exact RegisterProduct.widen_spec O value

theorem widen_successful {N : Usize} (O : Usize) (value : reference.Register N)
    (output : reference.Register O)
    (called : free_surface.response.residual.arithmetic.widen O value = ok (.Ok output)) :
    natDenote output = natDenote value ∧ ZeroSuffix value.limbs O.val ∧ ZeroSuffix output.limbs N.val := by
  rw [widen_call] at called
  exact RegisterProduct.widen_successful O value output called

theorem signed_spec {N : Usize} (value : reference.Register N) (negative : Bool) :
    free_surface.response.residual.arithmetic.Integer.signed value negative ⦃ output =>
      intDenote output = (if negative then -(natDenote value : ℤ) else (natDenote value : ℤ)) ∧
      output.magnitude = value ∧ (natDenote value = 0 → output.negative = false) ⦄ := by
  rw [signed_call]
  exact SignedArithmetic.signed_value value negative

theorem signed_successful {N : Usize} (value : reference.Register N) (negative : Bool)
    (output : free_surface.response.residual.arithmetic.Integer N)
    (called : free_surface.response.residual.arithmetic.Integer.signed value negative = ok output) :
    intDenote output = (if negative then -(natDenote value : ℤ) else (natDenote value : ℤ)) ∧
      output.magnitude = value ∧ (natDenote value = 0 → output.negative = false) := by
  have result := signed_spec value negative
  simpa only [called, spec_ok] using result

theorem zero_value (N : Usize) :
    intDenote (free_surface.response.residual.arithmetic.Integer.ZERO N) = 0 := by
  rw [zero_call]
  exact SignedArithmetic.zero_value N

theorem negate_spec {N : Usize} (value : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.negate value ⦃ output => intDenote output = -intDenote value ⦄ := by
  rw [negate_call]
  exact SignedArithmetic.negate_value value

theorem negate_successful {N : Usize} (value output : free_surface.response.residual.arithmetic.Integer N)
    (called : free_surface.response.residual.arithmetic.Integer.negate value = ok output) :
    intDenote output = -intDenote value := by
  have result := negate_spec value
  simpa only [called, spec_ok] using result

theorem signed_add_spec {N : Usize} (left right : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.add left right ⦃ returned =>
      SignedArithmetic.Meaning (fun output => intDenote output = intDenote left + intDenote right) returned ⦄ := by
  rw [signed_add_call]
  exact SignedArithmetic.add_spec left right

theorem signed_add_successful {N : Usize} (left right output : free_surface.response.residual.arithmetic.Integer N)
    (called : free_surface.response.residual.arithmetic.Integer.add left right = ok (.Ok output)) :
    intDenote output = intDenote left + intDenote right := by
  rw [signed_add_call] at called
  exact SignedArithmetic.add_successful left right output called

theorem signed_subtract_spec {N : Usize} (left right : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.subtract left right ⦃ returned =>
      SignedArithmetic.Meaning (fun output => intDenote output = intDenote left - intDenote right) returned ⦄ := by
  rw [signed_subtract_call]
  exact SignedArithmetic.subtract_spec left right

theorem signed_subtract_successful {N : Usize} (left right output : free_surface.response.residual.arithmetic.Integer N)
    (called : free_surface.response.residual.arithmetic.Integer.subtract left right = ok (.Ok output)) :
    intDenote output = intDenote left - intDenote right := by
  rw [signed_subtract_call] at called
  exact SignedArithmetic.subtract_successful left right output called

theorem scale_word_spec {N : Usize} (value : free_surface.response.residual.arithmetic.Integer N) (factor : U64) :
    free_surface.response.residual.arithmetic.Integer.scale_word value factor ⦃ returned =>
      SignedArithmetic.Meaning (fun output => intDenote output = intDenote value * (factor.val : ℤ)) returned ⦄ := by
  rw [scale_word_call]
  exact SignedArithmetic.scale_word_spec value factor

theorem scale_word_successful {N : Usize} (value output : free_surface.response.residual.arithmetic.Integer N) (factor : U64)
    (called : free_surface.response.residual.arithmetic.Integer.scale_word value factor = ok (.Ok output)) :
    intDenote output = intDenote value * (factor.val : ℤ) := by
  rw [scale_word_call] at called
  exact SignedArithmetic.scale_word_successful value output factor called

theorem scale_spec {N R : Usize} (O : Usize)
    (value : free_surface.response.residual.arithmetic.Integer N) (factor : reference.Register R) :
    free_surface.response.residual.arithmetic.Integer.scale O value factor ⦃ returned =>
      SignedArithmetic.Meaning (fun output => intDenote output = intDenote value * (natDenote factor : ℤ)) returned ⦄ := by
  rw [scale_call]
  exact SignedArithmetic.scale_spec O value factor

theorem scale_successful {N R : Usize} (O : Usize)
    (value : free_surface.response.residual.arithmetic.Integer N) (factor : reference.Register R)
    (output : free_surface.response.residual.arithmetic.Integer O)
    (called : free_surface.response.residual.arithmetic.Integer.scale O value factor = ok (.Ok output)) :
    intDenote output = intDenote value * (natDenote factor : ℤ) := by
  rw [scale_call] at called
  exact SignedArithmetic.scale_successful O value factor output called

theorem signed_multiply_spec {N R : Usize} (O : Usize)
    (left : free_surface.response.residual.arithmetic.Integer N)
    (right : free_surface.response.residual.arithmetic.Integer R) :
    free_surface.response.residual.arithmetic.Integer.multiply O left right ⦃ returned =>
      SignedArithmetic.Meaning (fun output => intDenote output = intDenote left * intDenote right) returned ⦄ := by
  rw [signed_multiply_call]
  exact SignedArithmetic.multiply_spec O left right

theorem signed_multiply_successful {N R : Usize} (O : Usize)
    (left : free_surface.response.residual.arithmetic.Integer N)
    (right : free_surface.response.residual.arithmetic.Integer R)
    (output : free_surface.response.residual.arithmetic.Integer O)
    (called : free_surface.response.residual.arithmetic.Integer.multiply O left right = ok (.Ok output)) :
    intDenote output = intDenote left * intDenote right := by
  rw [signed_multiply_call] at called
  exact SignedArithmetic.multiply_successful O left right output called

theorem signed_widen_spec {N : Usize} (O : Usize) (value : free_surface.response.residual.arithmetic.Integer N) :
    free_surface.response.residual.arithmetic.Integer.widen O value ⦃ returned =>
      SignedArithmetic.Meaning (fun output => intDenote output = intDenote value) returned ⦄ := by
  rw [signed_widen_call]
  exact SignedArithmetic.widen_spec O value

theorem signed_widen_successful {N : Usize} (O : Usize)
    (value : free_surface.response.residual.arithmetic.Integer N)
    (output : free_surface.response.residual.arithmetic.Integer O)
    (called : free_surface.response.residual.arithmetic.Integer.widen O value = ok (.Ok output)) :
    intDenote output = intDenote value := by
  rw [signed_widen_call] at called
  exact SignedArithmetic.widen_successful O value output called

def NonzeroMeaning {N : Usize} (original : reference.Register N)
    (returned : Option (reference.NonZeroRegister N)) : Prop :=
  match returned with
  | none => natDenote original = 0
  | some value => value = original ∧ 0 < natDenote value

theorem nonzero_spec {N : Usize} (original : reference.Register N) :
    reference.NonZeroRegister.new original ⦃ returned => NonzeroMeaning original returned ⦄ := by
  rw [nonzero_call]
  obtain ⟨empty, called, zero⟩ := spec_imp_exists (RegisterOps.is_zero_spec original)
  rw [NavierFreeSurfaceResponseResidualSource.reference.NonZeroRegister.new, called, bind_tc_ok]
  cases empty with
  | true =>
    simp only [↓reduceIte, spec_ok, NonzeroMeaning]
    exact zero.mp rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, NonzeroMeaning]
    refine ⟨True.intro, ?_⟩
    have nonzero : natDenote original ≠ 0 := by
      intro same
      have impossible := zero.mpr same
      contradiction
    omega

theorem nonzero_successful {N : Usize} (original : reference.Register N)
    (output : reference.NonZeroRegister N)
    (called : reference.NonZeroRegister.new original = ok (some output)) :
    output = original ∧ 0 < natDenote output := by
  have result := nonzero_spec original
  simpa only [called, spec_ok, NonzeroMeaning] using result

theorem coefficient_successful (index power : Usize)
    (coefficient : free_surface.response.basis.RationalCoefficient)
    (called : free_surface.response.basis.poloidal_coefficient index power = ok (some coefficient)) :
    ∃ i : Fin 8, i.val = index.val ∧ power.val ≤ 9 ∧
      0 < coefficient.denominator.val ∧
      FreeSurfaceResponseSource.Basis.rationalValue coefficient =
        (Navier.FreeSurfaceResponse.poloidal i).polynomial.coeff power.val := by
  rw [coefficient_call] at called
  exact FreeSurfaceResponseSource.Basis.poloidal_successful index power coefficient called

end Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic
