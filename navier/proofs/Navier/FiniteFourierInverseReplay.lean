import Navier.Arithmetic.FourierInverse
import Navier.HomPolyCapture.StreamingAndGateRefinement

/-! The two captured comparisons prove the scalar gates only.
The decoded matrices, weights and row and column bounds remain separate premises. -/

namespace Navier.FiniteFourierInverseReplay

set_option autoImplicit false

section CapturedComparison

open Aeneas Aeneas.Std Result
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness (mag4Val)
open Navier.HomPolyCapture.StreamingAndGateRefinement (check_u512_product_lt_shifted_sound)

private theorem u64_bound {n : ℕ} (h : n < 2 ^ 64) : n ≤ UScalar.cMax .U64 :=
  Nat.le_sub_one_of_lt h

/-- The low and high words passed to the comparator by the Rust `u128` adapter. -/
def u128Limbs (n : ℕ) (h : n < 2 ^ 128) : Aeneas.Std.Array U64 4#usize :=
  Array.make 4#usize [
    U64.ofNat (n % 2 ^ 64) (u64_bound (Nat.mod_lt _ (by decide))),
    U64.ofNat (n / 2 ^ 64) (u64_bound ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)),
    0#u64, 0#u64]

/-- The two-word split retains the entire `u128` operand. -/
@[simp] theorem mag4Val_u128Limbs (n : ℕ) (h : n < 2 ^ 128) : mag4Val (u128Limbs n h) = n := by
  calc
    _ = n % 2 ^ 64 + n / 2 ^ 64 * 2 ^ 64 + 0 * 2 ^ 128 + 0 * 2 ^ 192 := rfl
    _ = n % 2 ^ 64 + n / 2 ^ 64 * 2 ^ 64 := by rw [Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero]
    _ = n := Nat.mod_add_div' n (2 ^ 64)

/-- Specialization of the captured comparator to the actual gate operands and zero shifts.
The `mag4Val` equalities connect input limbs to the indicated natural numbers. -/
theorem Bounds.gates_of_captured_checks (b : Bounds)
    (eRow eCol eLimit aRow aCol aLimit : Aeneas.Std.Array U64 4#usize)
    (heRow : mag4Val eRow = 1000000 * b.eRow) (heCol : mag4Val eCol = 1000000 * b.eCol)
    (heLimit : mag4Val eLimit = Q * D * W)
    (haRow : mag4Val aRow = 2 * b.aRow) (haCol : mag4Val aCol = 2 * b.aCol)
    (haLimit : mag4Val aLimit = 7 * Q)
    (he : hom_poly.kernel.check_u512_product_lt_shifted eRow eCol 0#u32 eLimit eLimit 0#u32 true =
      ok hom_poly.kernel.HomStatus.Ok)
    (ha : hom_poly.kernel.check_u512_product_lt_shifted aRow aCol 0#u32 aLimit aLimit 0#u32 false =
      ok hom_poly.kernel.HomStatus.Ok) :
    b.residualPass ∧ b.inversePass := by
  have hzero : (0#u32).val = 0 := rfl
  constructor
  · simpa only [Bounds.residualPass, hzero, pow_zero, mul_one, heRow, heCol, heLimit,
      ↓reduceIte, pow_two] using
      check_u512_product_lt_shifted_sound eRow eCol 0#u32 eLimit eLimit 0#u32 true he
  · simpa only [Bounds.inversePass, hzero, pow_zero, mul_one, haRow, haCol, haLimit, Bool.false_eq_true,
      ↓reduceIte, pow_two] using
      check_u512_product_lt_shifted_sound aRow aCol 0#u32 aLimit aLimit 0#u32 false ha

/-- Both captured zero-shift checks imply the gates when the scaled sums fit in `u128`. -/
theorem Bounds.gates_of_captured_u128_checks (b : Bounds)
    (heRow : 1000000 * b.eRow < 2 ^ 128) (heCol : 1000000 * b.eCol < 2 ^ 128)
    (haRow : 2 * b.aRow < 2 ^ 128) (haCol : 2 * b.aCol < 2 ^ 128)
    (he : let limit := u128Limbs (Q * D * W) (by decide)
      hom_poly.kernel.check_u512_product_lt_shifted
        (u128Limbs _ heRow) (u128Limbs _ heCol) 0#u32 limit limit 0#u32 true =
          ok hom_poly.kernel.HomStatus.Ok)
    (ha : let limit := u128Limbs (7 * Q) (by decide)
      hom_poly.kernel.check_u512_product_lt_shifted
        (u128Limbs _ haRow) (u128Limbs _ haCol) 0#u32 limit limit 0#u32 false =
          ok hom_poly.kernel.HomStatus.Ok) :
    b.residualPass ∧ b.inversePass :=
  b.gates_of_captured_checks _ _ _ _ _ _
    (mag4Val_u128Limbs _ heRow) (mag4Val_u128Limbs _ heCol) (mag4Val_u128Limbs _ (by decide))
    (mag4Val_u128Limbs _ haRow) (mag4Val_u128Limbs _ haCol) (mag4Val_u128Limbs _ (by decide)) he ha

end CapturedComparison

end Navier.FiniteFourierInverseReplay

/-- info: 'Navier.FiniteFourierInverseReplay.Bounds.gates_of_captured_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FiniteFourierInverseReplay.Bounds.gates_of_captured_checks

/-- info: 'Navier.FiniteFourierInverseReplay.mag4Val_u128Limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FiniteFourierInverseReplay.mag4Val_u128Limbs

/-- info: 'Navier.FiniteFourierInverseReplay.Bounds.gates_of_captured_u128_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FiniteFourierInverseReplay.Bounds.gates_of_captured_u128_checks
