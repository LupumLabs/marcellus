import Navier.Stokes3ProblemIdFieldCapture.Types
import Navier.Stokes3ProblemIdCapture.Bytes

/-! The installed endian primitives produce the existing identity byte format. -/

namespace Navier.Stokes3ProblemIdFieldCapture

open Aeneas Aeneas.Std
open Navier.Stokes3ProblemIdCapture (fixedBytes)

set_option autoImplicit false

theorem bitvec_fixedBytes (count : ℕ) {width : ℕ} (word : BitVec width) (size : width = 8 * count) :
    word.toBEBytes.map BitVec.toNat = fixedBytes count word.toNat := by
  induction count generalizing width with
  | zero =>
    subst width
    simp [BitVec.toBEBytes, BitVec.toLEBytes, fixedBytes]
  | succ count ih =>
    have positive : 0 < width := by omega
    have narrower : width - 8 = 8 * count := by omega
    let upper := (word >>> 8).setWidth (width - 8)
    have upperValue : upper.toNat = word.toNat / 256 := by
      change ((word >>> 8).setWidth (width - 8)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_ushiftRight_lt word 8 (by omega)),
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold BitVec.toBEBytes
    rw [BitVec.toLEBytes, if_pos positive, List.reverse_cons, List.map_append, List.map_singleton]
    change upper.toBEBytes.map BitVec.toNat ++ [(word.setWidth 8).toNat] = _
    rw [ih upper narrower, upperValue, BitVec.toNat_setWidth]
    rfl

theorem unsigned16_bytes (word : U16) :
    (core.num.U16.to_be_bytes word).val.map UScalar.val = fixedBytes 2 word.val := by
  simp only [core.num.U16.to_be_bytes, List.map_map]
  exact bitvec_fixedBytes 2 word.bv rfl

theorem unsigned32_bytes (word : U32) :
    (core.num.U32.to_be_bytes word).val.map UScalar.val = fixedBytes 4 word.val := by
  simp only [core.num.U32.to_be_bytes, List.map_map]
  exact bitvec_fixedBytes 4 word.bv rfl

theorem signed32_bytes (word : I32) :
    (NavierStokes3ProblemIdFieldCapture.core.num.I32.to_be_bytes word).val.map UScalar.val =
      fixedBytes 4 word.bv.toNat := by
  simp only [NavierStokes3ProblemIdFieldCapture.core.num.I32.to_be_bytes_val, List.map_map]
  exact bitvec_fixedBytes 4 word.bv rfl

theorem signed128_bytes (word : I128) :
    (NavierStokes3ProblemIdFieldCapture.core.num.I128.to_be_bytes word).val.map UScalar.val =
      fixedBytes 16 word.bv.toNat := by
  simp only [NavierStokes3ProblemIdFieldCapture.core.num.I128.to_be_bytes_val, List.map_map]
  exact bitvec_fixedBytes 16 word.bv rfl

end Navier.Stokes3ProblemIdFieldCapture
