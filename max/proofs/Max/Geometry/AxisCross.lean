import Max.Generated.AxisCrossSource
import Max.Arithmetic.CompactBinary64
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases

/-!
The word semantics of the captured Rust axis cross and its exact decoded value.
The Rust correspondence uses IEEE binary64 storage for finite values. Copy preserves the
word, literal `0.0` encodes positive zero, and unary negation flips the sign bit.
-/

namespace Max.AxisCross

open Aeneas Aeneas.Std Result
open MaxAxisCrossSource.circuit (Axis)
open Max.CompactBinary64 (FiniteWord finite_opposite opposite valueUnits valueUnits_opposite)
open scoped Matrix

def words (x y z : U64) : Std.Array U64 3#usize := .make 3#usize [x, y, z]

/-- Expected stored words, including the sign of zero in each output lane. -/
def crossWords (axis : Axis) (x y z : U64) : Std.Array U64 3#usize :=
  match axis with
  | .X => words 0#u64 (opposite z) y
  | .Y => words z 0#u64 (opposite x)
  | .Z => words (opposite y) x 0#u64

/-- The generated word program always succeeds on three lanes and returns these exact words. -/
theorem execution (axis : Axis) (x y z : U64) :
    axis.cross (words x y z) = ok (crossWords axis x y z) := by
  cases axis <;> rfl

/-- The positive coordinate normal represented by the Rust enum. -/
def normal : Axis → Fin 3 → Int
  | .X => ![1, 0, 0]
  | .Y => ![0, 1, 0]
  | .Z => ![0, 0, 1]

/-- Decode the lanes in exact units of `2^-1074`. -/
def decode (field : Std.Array U64 3#usize) (i : Fin 3) : Int :=
  have bound : i.val < field.val.length := by rw [field.property]; exact i.isLt
  valueUnits field.val[i.val]

/-- Finite inputs produce finite outputs whose decoded values equal the positive-basis cross product. -/
theorem decoded_execution (axis : Axis) {x y z : U64}
    (hx : FiniteWord x) (hy : FiniteWord y) (hz : FiniteWord z) :
    ∃ out, axis.cross (words x y z) = ok out ∧ (∀ word ∈ out.val, FiniteWord word) ∧
      decode out = normal axis ⨯₃ decode (words x y z) := by
  refine ⟨crossWords axis x y z, execution axis x y z, ?_, ?_⟩
  · have zeroFinite : FiniteWord 0#u64 := by unfold FiniteWord; decide
    cases axis <;> simp [crossWords, words, Std.Array.make, finite_opposite, zeroFinite, hx, hy, hz]
  · have zeroValue : valueUnits 0#u64 = 0 := by decide
    funext i
    cases axis <;> fin_cases i <;>
      simp [decode, normal, crossWords, words, Std.Array.make, cross_apply, valueUnits_opposite, zeroValue]

/-- The captured cross gives the sign of the normal motional field in the modal law.
When `u` decodes finite velocity words, the exact dot products are in units of `2^-2148`.
The equality describes the field before face-distance scaling. -/
theorem motional_sign (axis : Axis) (u : Fin 3 → Int) {x y z : U64}
    (hx : FiniteWord x) (hy : FiniteWord y) (hz : FiniteWord z)
    {out : Std.Array U64 3#usize} (ran : axis.cross (words x y z) = ok out) :
    -(u ⬝ᵥ decode out) = (u ⨯₃ decode (words x y z)) ⬝ᵥ normal axis := by
  obtain ⟨captured, capturedRan, _, decoded⟩ := decoded_execution axis hx hy hz
  rw [Result.ok.inj (ran.symm.trans capturedRan), decoded,
    triple_product_permutation u (normal axis), ← dotProduct_neg, cross_anticomm, dotProduct_comm]

/-- In exact arithmetic, pairing velocity with the Lorentz force has the opposite motional sign.
`integratedCurrent` scales the captured cross as in the face force. -/
theorem lorentz_pairing (axis : Axis) (u : Fin 3 → Int) (integratedCurrent : Int)
    {x y z : U64} (hx : FiniteWord x) (hy : FiniteWord y) (hz : FiniteWord z)
    {out : Std.Array U64 3#usize} (ran : axis.cross (words x y z) = ok out) :
    u ⬝ᵥ (integratedCurrent • decode out) =
      -(integratedCurrent * ((u ⨯₃ decode (words x y z)) ⬝ᵥ normal axis)) := by
  rw [dotProduct_smul, smul_eq_mul, ← motional_sign axis u hx hy hz ran, mul_neg, neg_neg]

/-- Both zero signs and the minimum subnormal are retained at the word boundary. -/
theorem signed_zero_and_subnormal_controls :
    Axis.X.cross (words 1#u64 9223372036854775808#u64 0#u64) =
      ok (words 0#u64 9223372036854775808#u64 9223372036854775808#u64) ∧
    Axis.Y.cross (words 1#u64 9223372036854775808#u64 0#u64) =
      ok (words 0#u64 0#u64 9223372036854775809#u64) ∧
    Axis.Z.cross (words 1#u64 9223372036854775808#u64 0#u64) =
      ok (words 0#u64 1#u64 0#u64) := ⟨rfl, rfl, rfl⟩

end Max.AxisCross

/-- info: 'Max.AxisCross.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.AxisCross.execution

/-- info: 'Max.AxisCross.decoded_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.AxisCross.decoded_execution

/-- info: 'Max.AxisCross.motional_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.AxisCross.motional_sign

/-- info: 'Max.AxisCross.lorentz_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.AxisCross.lorentz_pairing
