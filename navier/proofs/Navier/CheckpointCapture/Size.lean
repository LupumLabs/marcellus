import Navier.CheckpointCapture.Funs

/-! Checkpoint v1 sizes, computed without trusting a count from the file. -/

namespace Navier.CheckpointCapture

open Aeneas Aeneas.Std Result WP NavierCheckpointCapture framing

set_option autoImplicit false

def byteCount (f : Frame) (n : ℕ) : ℕ :=
  let d := f.dimension.val
  let header := 12 + 9 * d + 2 * d * d
  let components := d * (1 + f.body.toNat) + f.scalar.toNat + f.source.toNat
  8 * (header + 4 * f.held.val + components * n)

/-- The complete byte count fits in 128 bits, even if both counts are maximal. -/
theorem bytes_spec (f : Frame) (n : U64) :
    f.bytes n ⦃ b => b.val = byteCount f n.val ⦄ := by
  have d : f.dimension.val ≤ 255 := by scalar_tac
  have body : f.body.toNat ≤ 1 := by cases f.body <;> decide
  have scalar : f.scalar.toNat ≤ 1 := by cases f.scalar <;> decide
  have source : f.source.toNat ≤ 1 := by cases f.source <;> decide
  have square := Nat.mul_le_mul (Nat.mul_le_mul_left 2 d) d
  have faces := Nat.mul_le_mul d (Nat.add_le_add_left body 1)
  have width := Nat.add_le_add (Nat.add_le_add faces scalar) source
  have grid := Nat.mul_le_mul width (show n.val ≤ 2 ^ 64 - 1 by scalar_tac)
  have held : f.held.val ≤ 2 ^ 64 - 1 := by scalar_tac
  unfold Frame.bytes byteCount
  step*
  all_goals
    simp_all only [U8.cast_U128_val_eq, U64.cast_U128_val_eq]
    scalar_tac

/-- Counts are exact, or explicitly refused if the third factor would overflow. -/
theorem count_spec (x y z : U64) :
    count x y z ⦃ c => match c with
      | some n => n.val = x.val * y.val * z.val
      | none => U128.max < x.val * y.val * z.val ⦄ := by
  have fit : x.val * y.val ≤ U128.max :=
    (Nat.mul_le_mul (show x.val ≤ U64.max by scalar_tac)
      (show y.val ≤ U64.max by scalar_tac)).trans (by scalar_tac)
  obtain ⟨p, call, hp⟩ := spec_imp_exists
    (U128.mul_spec (x := UScalar.cast .U128 x) (y := UScalar.cast .U128 y)
      (by simpa only [U64.cast_U128_val_eq] using fit))
  simp only [U64.cast_U128_val_eq] at hp
  simp only [count, lift, bind_tc_ok, call, spec_ok]
  have product := U128.checked_mul_bv_spec p (UScalar.cast .U128 z)
  cases hc : U128.checked_mul p (UScalar.cast .U128 z) <;>
    simp only [hc, hp, U64.cast_U128_val_eq] at product
  · exact product
  · exact product.2.1

end Navier.CheckpointCapture
