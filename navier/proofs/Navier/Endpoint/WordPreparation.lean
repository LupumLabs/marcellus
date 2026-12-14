import Navier.Endpoint.Preparation

/-! Stored binary64 magnitudes supply unreduced fractions with explicit operand widths. -/

namespace Navier.Endpoint.Uniformization

open Navier.SourceProofs

def wordDenominator : PositiveDivisor := ⟨2 ^ 1074, Nat.two_pow_pos _⟩

theorem decode_fraction (word : Aeneas.Std.U64) :
    decode word = (Word.magnitude word : ℚ) / wordDenominator.val := by
  simp only [decode, wordDenominator, Nat.cast_pow, Nat.cast_ofNat]

def Kernel.rateSum (kernel : Kernel) : PositiveDivisor :=
  ⟨Word.magnitude kernel.val.right.val + Word.magnitude kernel.val.left.val, by
    have positive := kernel.property
    dsimp [Ring.outgoing, decode] at positive
    rw [← add_div] at positive
    have total := (div_pos_iff_of_pos_right (by positivity : (0 : ℚ) < 2 ^ 1074)).mp positive
    exact_mod_cast total⟩

theorem Kernel.rateSum_value (kernel : Kernel) :
    (kernel.rateSum.val : ℚ) / wordDenominator.val = kernel.val.outgoing := by
  simp only [rateSum, Ring.outgoing, decode_fraction, Nat.cast_add, add_div]

def Kernel.rightEncoding (kernel : Kernel) : UnitEncoding kernel.right where
  numerator := Word.magnitude kernel.val.right.val
  denominator := kernel.rateSum
  denotes := by
    rw [Kernel.right, ← kernel.rateSum_value, decode_fraction, div_div_div_cancel_right₀]
    exact_mod_cast wordDenominator.property.ne'
  bounded := Nat.le_add_right _ _

def Kernel.leftEncoding (kernel : Kernel) : UnitEncoding kernel.left where
  numerator := Word.magnitude kernel.val.left.val
  denominator := kernel.rateSum
  denotes := by
    rw [Kernel.left, ← kernel.rateSum_value, decode_fraction, div_div_div_cancel_right₀]
    exact_mod_cast wordDenominator.property.ne'
  bounded := Nat.le_add_left _ _

theorem Kernel.rateSum_fits (kernel : Kernel) : kernel.rateSum.val < 2 ^ 2099 := by
  have bound := Nat.add_lt_add
    (Word.magnitude_bound kernel.val.right.val kernel.val.right.property.1)
    (Word.magnitude_bound kernel.val.left.val kernel.val.left.property.1)
  rw [show 2099 = 2098 + 1 from rfl, pow_succ, Nat.mul_two]
  exact bound

theorem Kernel.rightPreparation_fits (kernel : Kernel) (grid : Grid) :
    UnitOperandsFit kernel.rightEncoding grid 2099 :=
  kernel.rightEncoding.operands_fit grid kernel.rateSum_fits

theorem Kernel.leftPreparation_fits (kernel : Kernel) (grid : Grid) :
    UnitOperandsFit kernel.leftEncoding grid 2099 :=
  kernel.leftEncoding.operands_fit grid kernel.rateSum_fits

def Plan.wordStiffness {request : Request} (plan : Plan request) : StiffnessEncoding (requestStiffness request) where
  numerator := Word.magnitude (intervalWord request.interval).val * plan.kernel.rateSum.val
  denominator := ⟨wordDenominator.val * wordDenominator.val,
    Nat.mul_pos wordDenominator.property wordDenominator.property⟩
  denotes := by
    change ((_ * _ : Nat) : ℚ) / (_ * _ : Nat) = request.duration * request.ring.outgoing
    rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, plan.kernel.rateSum_value]
    rw [Request.duration, decode_fraction]

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem Plan.wordStiffness_capacity {request : Request} (plan : Plan request) :
    EncodingCapacity plan.wordStiffness 4197 := by
  constructor
  · dsimp only [wordStiffness]
    rw [show 4197 = 2098 + 2099 from rfl, pow_add]
    exact (Nat.mul_lt_mul_of_pos_right
      (Word.magnitude_bound _ (intervalWord request.interval).property.1) plan.kernel.rateSum.property).trans_le
      (Nat.mul_le_mul_left _ plan.kernel.rateSum_fits.le)
  · dsimp only [wordStiffness, wordDenominator]
    exact lt_of_eq_of_lt (pow_add 2 1074 1074).symm
      (Nat.pow_lt_pow_right (by decide) (show 1074 + 1074 < 4197 by decide))

def Plan.sourceEncoding {request : Request} (plan : Plan request) (scale : ScaleEncoding plan.scale)
    (i : Fin request.ring.cells) : UnitEncoding (plan.source i) :=
  UnitEncoding.ofFraction _ (Word.magnitude (request.source.word i).val * scale.denominator.val)
    ⟨wordDenominator.val * scale.numerator.val, Nat.mul_pos wordDenominator.property scale.numerator.property⟩
    (by
      change ((_ * _ : Nat) : ℚ) / (_ * _ : Nat) = request.source.rational i / plan.scale
      rw [Field.rational, decode_fraction]
      calc
        _ = ((Word.magnitude (request.source.word i).val : ℚ) / wordDenominator.val) /
            ((scale.numerator.val : ℚ) / scale.denominator.val) := by
          rw [Nat.cast_mul, Nat.cast_mul, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
        _ = _ := congrArg (fun q : ℚ => ((Word.magnitude (request.source.word i).val : ℚ) / wordDenominator.val) / q)
          scale.denotes)
    (plan.source_bounded i)

theorem Plan.sourceEncoding_raw_fits {request : Request} (plan : Plan request) (scale : ScaleEncoding plan.scale)
    {bits : Nat} (capacity : ScaleCapacity scale bits) (i : Fin request.ring.cells) :
    (plan.sourceEncoding scale i).numerator < 2 ^ (2098 + bits) := by
  change Word.magnitude (request.source.word i).val * scale.denominator.val < _
  calc
    _ < 2 ^ 2098 * scale.denominator.val := Nat.mul_lt_mul_of_pos_right
      (Word.magnitude_bound _ (request.source.word i).property.1) scale.denominator.property
    _ ≤ 2 ^ 2098 * 2 ^ bits := Nat.mul_le_mul_left _ capacity.denominator.le
    _ = _ := (pow_add _ _ _).symm

theorem Plan.sourceEncoding_denominator_fits {request : Request} (plan : Plan request) (scale : ScaleEncoding plan.scale)
    {bits : Nat} (capacity : ScaleCapacity scale bits) (i : Fin request.ring.cells) :
    (plan.sourceEncoding scale i).denominator.val < 2 ^ (1074 + bits) := by
  dsimp only [sourceEncoding, UnitEncoding.ofFraction, wordDenominator]
  simpa only [pow_add] using Nat.mul_lt_mul_of_pos_left capacity.numerator (Nat.two_pow_pos 1074)

theorem Plan.sourcePreparation_fits {request : Request} (plan : Plan request) (scale : ScaleEncoding plan.scale)
    {bits : Nat} (capacity : ScaleCapacity scale bits) (i : Fin request.ring.cells) :
    UnitOperandsFit (plan.sourceEncoding scale i) plan.grid (1074 + bits) :=
  (plan.sourceEncoding scale i).operands_fit plan.grid (plan.sourceEncoding_denominator_fits scale capacity i)

structure PreparationCapacity {request : Request} (plan : Plan request) (scale : ScaleEncoding plan.scale)
    (bits : Nat) : Prop where
  scaleFits : ScaleCapacity scale bits
  stiffness : EncodingCapacity plan.wordStiffness 4197
  right : UnitOperandsFit plan.kernel.rightEncoding plan.grid 2099
  left : UnitOperandsFit plan.kernel.leftEncoding plan.grid 2099
  sourceRaw : ∀ i, (plan.sourceEncoding scale i).numerator < 2 ^ (2098 + bits)
  source : ∀ i, UnitOperandsFit (plan.sourceEncoding scale i) plan.grid (1074 + bits)

theorem Plan.preparationCapacity {request : Request} (plan : Plan request) (scale : ScaleEncoding plan.scale)
    {bits : Nat} (capacity : ScaleCapacity scale bits) : PreparationCapacity plan scale bits :=
  ⟨capacity, plan.wordStiffness_capacity, plan.kernel.rightPreparation_fits plan.grid,
    plan.kernel.leftPreparation_fits plan.grid, plan.sourceEncoding_raw_fits scale capacity,
    plan.sourcePreparation_fits scale capacity⟩

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.wordDenominator' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.wordDenominator

/-- info: 'Navier.Endpoint.Uniformization.decode_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.decode_fraction

/-- info: 'Navier.Endpoint.Uniformization.Kernel.rateSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.rateSum

/-- info: 'Navier.Endpoint.Uniformization.Kernel.rateSum_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.rateSum_value

/-- info: 'Navier.Endpoint.Uniformization.Kernel.rightEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.rightEncoding

/-- info: 'Navier.Endpoint.Uniformization.Kernel.leftEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.leftEncoding

/-- info: 'Navier.Endpoint.Uniformization.Kernel.rateSum_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.rateSum_fits

/-- info: 'Navier.Endpoint.Uniformization.Kernel.rightPreparation_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.rightPreparation_fits

/-- info: 'Navier.Endpoint.Uniformization.Kernel.leftPreparation_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.leftPreparation_fits

/-- info: 'Navier.Endpoint.Uniformization.Plan.wordStiffness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.wordStiffness

/-- info: 'Navier.Endpoint.Uniformization.Plan.wordStiffness_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.wordStiffness_capacity

/-- info: 'Navier.Endpoint.Uniformization.Plan.sourceEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.sourceEncoding

/-- info: 'Navier.Endpoint.Uniformization.Plan.sourceEncoding_raw_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.sourceEncoding_raw_fits

/-- info: 'Navier.Endpoint.Uniformization.Plan.sourceEncoding_denominator_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.sourceEncoding_denominator_fits

/-- info: 'Navier.Endpoint.Uniformization.Plan.sourcePreparation_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.sourcePreparation_fits

/-- info: 'Navier.Endpoint.Uniformization.PreparationCapacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparationCapacity

/-- info: 'Navier.Endpoint.Uniformization.Plan.preparationCapacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.preparationCapacity
