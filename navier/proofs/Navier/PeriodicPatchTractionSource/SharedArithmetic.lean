import Navier.PeriodicPatchTractionSource.Funs
import Navier.Arithmetic.Division
import Navier.Arithmetic.EncodingRound
import Navier.Arithmetic.FiniteDecoding
import Navier.Arithmetic.ShiftedLimb
import Navier.Arithmetic.Magnitude
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic

/-! Exact calls to canonical, freshly checked source arithmetic. These equations
connect the emitted calls, rather than assuming laws for similarly shaped types.
The only type specialization is the residual signed carrier at 104 limbs. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Integer := cartesian.stokes3.stress.patch.arithmetic.Integer
abbrev Interval := cartesian.stokes3.stress.patch.arithmetic.Interval
abbrev Error := cartesian.stokes3.stress.patch.PatchTraction3Error
abbrev natDenote {N : Usize} := @Navier.SourceProofs.Arithmetic.denote N
abbrev intDenote := @Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.denote 104#usize

def signed (negative : Bool) (magnitude : Nat) : ℤ :=
  if negative then -(magnitude : ℤ) else magnitude

theorem intDenote_eq (value : Integer) :
    intDenote value = signed value.negative (natDenote value.magnitude) := rfl

def Normalized (value : Integer) : Prop :=
  natDenote value.magnitude = 0 → value.negative = false

def Meaning {T : Type} (property : T → Prop) : core.result.Result T Error → Prop
  | .Ok value => property value
  | .Err _ => True

theorem bind_success {T U : Type} (call : Result T) (next : T → Result U) (output : U)
    (actual : (do let value ← call; next value) = ok output) :
    ∃ value, call = ok value ∧ next value = ok output := by
  cases call with
  | fail error => simp at actual
  | div => simp at actual
  | ok value => exact ⟨value, rfl, by simpa using actual⟩

theorem clone_call {N : Usize} (value : reference.Register N) :
    reference.Register.Insts.CoreCloneClone.clone value =
      NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone value := rfl

theorem from_limbs_call {N : Usize} (value : Array U64 N) :
    reference.Register.from_limbs value = NavierArithmeticSource.reference.Register.from_limbs value := rfl

theorem limbs_call {N : Usize} (value : reference.Register N) :
    reference.Register.impl.limbs value = NavierArithmeticSource.reference.Register.impl.limbs value := rfl

theorem zero_call {N : Usize} (value : reference.Register N) :
    reference.Register.is_zero value = NavierArithmeticSource.reference.Register.is_zero value := rfl

theorem add_call {N : Usize} (left right : reference.Register N) :
    reference.Register.overflowing_add left right =
      NavierArithmeticSource.reference.Register.overflowing_add left right := rfl

theorem mul_word_call {N : Usize} (value : reference.Register N) (factor : U64) :
    reference.Register.mul_word value factor = NavierArithmeticSource.reference.Register.mul_word value factor := rfl

theorem compare_call {N : Usize} (left right : reference.Register N) :
    reference.Register.compare left right = NavierArithmeticSource.reference.Register.compare left right := rfl

theorem highest_call {N : Usize} (value : reference.Register N) :
    reference.Register.highest_bit value = NavierArithmeticSource.reference.Register.highest_bit value := rfl

theorem shifted_limb_call {N : Usize} (value : reference.Register N) (shift index : Usize) :
    reference.Register.shifted_limb value shift index =
      NavierArithmeticSource.reference.Register.shifted_limb value shift index := rfl

theorem nonzero_call {N : Usize} (value : reference.Register N) :
    reference.NonZeroRegister.new value = NavierArithmeticSource.reference.NonZeroRegister.new value := rfl

theorem division_call {N : Usize} (value : reference.Register N) (divisor : reference.NonZeroRegister N) :
    reference.Register.div_rem value divisor = NavierArithmeticSource.reference.Register.div_rem value divisor := rfl

theorem quotient_call {N : Usize} (value : reference.Division N) :
    reference.Division.impl.quotient value = NavierArithmeticSource.reference.Division.impl.quotient value := rfl

theorem remainder_call {N : Usize} (value : reference.Division N) :
    reference.Division.impl.remainder value = NavierArithmeticSource.reference.Division.impl.remainder value := rfl

theorem finite_call (word : U64) :
    binary64.Finite.from_bits word = NavierArithmeticSource.binary64.Finite.from_bits word := rfl

theorem magnitude_call (value : binary64.Finite) :
    binary64.Finite.impl.magnitude value = NavierArithmeticSource.binary64.Finite.impl.magnitude value := rfl

theorem negative_call (value : binary64.Finite) :
    binary64.Finite.is_negative value = NavierArithmeticSource.binary64.Finite.is_negative value := rfl

theorem parts_call (value : binary64.Nonnegative) :
    binary64.Nonnegative.parts value = NavierArithmeticSource.binary64.Nonnegative.parts value := rfl

theorem lattice_call (format : reference.encoding.BinaryFormat) (scale : U16) :
    reference.encoding.BinaryLattice.new format scale =
      NavierArithmeticSource.reference.encoding.BinaryLattice.new format scale := rfl

theorem point_call (lattice : reference.encoding.BinaryLattice) (significand : U64) :
    reference.encoding.BinaryLattice.point lattice significand =
      NavierArithmeticSource.reference.encoding.BinaryLattice.point lattice significand := rfl

theorem encode_call (point : reference.encoding.LatticePoint) (sign : reference.encoding.Sign) :
    reference.encoding.LatticePoint.encode point sign =
      NavierArithmeticSource.reference.encoding.LatticePoint.encode point sign := rfl

theorem round_call {N : Usize} (lattice : reference.encoding.BinaryLattice)
    (sign : reference.encoding.Sign) (numerator : reference.Register N)
    (denominator : reference.NonZeroRegister N) :
    reference.encoding.BinaryLattice.round lattice sign numerator denominator =
      NavierArithmeticSource.reference.encoding.BinaryLattice.round lattice sign numerator denominator := rfl

theorem bits_call (word : reference.encoding.BinaryWord) :
    reference.encoding.BinaryWord.to_bits word = NavierArithmeticSource.reference.encoding.BinaryWord.to_bits word := rfl

end Navier.PeriodicPatchTractionSource.SharedArithmetic
