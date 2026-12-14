import Navier.Endpoint.Dyadic

/-! A positive-divisor Euclidean contract fixes both rounding directions. -/

namespace Navier.Endpoint.Uniformization

abbrev PositiveDivisor := { value : Nat // 0 < value }

structure Division (numerator : Nat) (divisor : PositiveDivisor) where
  quotient : Nat
  remainder : Nat
  reconstruct : numerator = quotient * divisor.val + remainder
  reduced : remainder < divisor.val

def Division.compute (numerator : Nat) (divisor : PositiveDivisor) : Division numerator divisor where
  quotient := numerator / divisor.val
  remainder := numerator % divisor.val
  reconstruct := by simpa only [Nat.mul_comm] using (Nat.div_add_mod numerator divisor.val).symm
  reduced := Nat.mod_lt _ divisor.property

def Division.ceiling {numerator : Nat} {divisor : PositiveDivisor} (division : Division numerator divisor) : Nat :=
  division.quotient + if division.remainder = 0 then 0 else 1

theorem Division.floor_eq {numerator : Nat} {divisor : PositiveDivisor} (division : Division numerator divisor) :
    ⌊(numerator : ℚ) / divisor.val⌋₊ = division.quotient := by
  have positive : (0 : ℚ) < divisor.val := by exact_mod_cast divisor.property
  have reconstruction : (numerator : ℚ) = (division.quotient : ℚ) * divisor.val + division.remainder :=
    by exact_mod_cast division.reconstruct
  have reduced : (division.remainder : ℚ) < divisor.val := by exact_mod_cast division.reduced
  apply (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) positive.le)).mpr
  constructor
  · apply (le_div_iff₀ positive).mpr
    linarith [Nat.cast_nonneg division.remainder (α := ℚ)]
  · apply (div_lt_iff₀ positive).mpr
    nlinarith

theorem Division.ceiling_eq {numerator : Nat} {divisor : PositiveDivisor} (division : Division numerator divisor) :
    ⌈(numerator : ℚ) / divisor.val⌉₊ = division.ceiling := by
  have positive : (0 : ℚ) < divisor.val := by exact_mod_cast divisor.property
  have reconstruction : (numerator : ℚ) = (division.quotient : ℚ) * divisor.val + division.remainder :=
    by exact_mod_cast division.reconstruct
  have reduced : (division.remainder : ℚ) < divisor.val := by exact_mod_cast division.reduced
  by_cases exact : division.remainder = 0
  · have ratio : (numerator : ℚ) / divisor.val = division.quotient := by
      apply (div_eq_iff (ne_of_gt positive)).mpr
      simpa only [exact, Nat.cast_zero, add_zero] using reconstruction
    simp [Division.ceiling, exact, ratio]
  · have nonzero : division.ceiling ≠ 0 := by simp [Division.ceiling, exact]
    apply (Nat.ceil_eq_iff nonzero).mpr
    simp only [Division.ceiling, if_neg exact, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    constructor
    · apply (lt_div_iff₀ positive).mpr
      have remainder : (0 : ℚ) < division.remainder := by exact_mod_cast Nat.pos_of_ne_zero exact
      linarith
    · apply (div_le_iff₀ positive).mpr
      nlinarith

theorem Division.ceiling_le {numerator : Nat} {divisor : PositiveDivisor} (division : Division numerator divisor)
    (bound : Nat) : division.ceiling ≤ bound ↔ numerator ≤ bound * divisor.val := by
  rw [← division.ceiling_eq, Nat.ceil_le]
  have positive : (0 : ℚ) < divisor.val := by exact_mod_cast divisor.property
  rw [div_le_iff₀ positive]
  exact_mod_cast Iff.rfl

theorem Division.quotient_le_ceiling {numerator : Nat} {divisor : PositiveDivisor}
    (division : Division numerator divisor) : division.quotient ≤ division.ceiling := Nat.le_add_right _ _

theorem Division.ceiling_le_numerator {numerator : Nat} {divisor : PositiveDivisor}
    (division : Division numerator divisor) : division.ceiling ≤ numerator := by
  apply (division.ceiling_le numerator).mpr
  exact Nat.le_mul_of_pos_right _ divisor.property

theorem Division.fits {numerator : Nat} {divisor : PositiveDivisor}
    (division : Division numerator divisor) (width : Nat) (bounded : numerator < 2 ^ width) :
    division.quotient < 2 ^ width ∧ division.ceiling < 2 ^ width := by
  have ceiling := division.ceiling_le_numerator.trans_lt bounded
  exact ⟨division.quotient_le_ceiling.trans_lt ceiling, ceiling⟩

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.PositiveDivisor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PositiveDivisor

/-- info: 'Navier.Endpoint.Uniformization.Division' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division

/-- info: 'Navier.Endpoint.Uniformization.Division.compute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.compute

/-- info: 'Navier.Endpoint.Uniformization.Division.ceiling' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.ceiling

/-- info: 'Navier.Endpoint.Uniformization.Division.floor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.floor_eq

/-- info: 'Navier.Endpoint.Uniformization.Division.ceiling_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.ceiling_eq

/-- info: 'Navier.Endpoint.Uniformization.Division.ceiling_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.ceiling_le

/-- info: 'Navier.Endpoint.Uniformization.Division.quotient_le_ceiling' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.quotient_le_ceiling

/-- info: 'Navier.Endpoint.Uniformization.Division.ceiling_le_numerator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.ceiling_le_numerator

/-- info: 'Navier.Endpoint.Uniformization.Division.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.fits
