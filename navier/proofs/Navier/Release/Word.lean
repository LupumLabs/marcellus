import Navier.Release.Residual
import Navier.Endpoint.WordPreparation

/-! Admitted stored words supply one exact release subject, without native acquisition claims. -/

namespace Navier.Release

open Navier.SourceProofs
open Endpoint (NonnegativeWord decode)

structure WordSubject where
  cells : Nat
  minimum : 3 ≤ cells
  maximum : cells ≤ 64
  length : NonnegativeWord
  length_positive : 0 < Word.magnitude length.val
  position : NonnegativeWord
  position_inside : Word.magnitude position.val < Word.magnitude length.val
  stock : NonnegativeWord
  stock_positive : 0 < Word.magnitude stock.val
  source : Fin cells → NonnegativeWord
  candidate : Fin cells → NonnegativeWord

namespace WordSubject

def lattice (subject : WordSubject) : Lattice where
  cells := subject.cells
  minimum := subject.minimum
  scale := Endpoint.Uniformization.wordDenominator.val
  scale_positive := Endpoint.Uniformization.wordDenominator.property
  length := Word.magnitude subject.length.val
  length_positive := subject.length_positive
  position := ⟨Word.magnitude subject.position.val, subject.position_inside⟩

def sourceAmounts (subject : WordSubject) (cell : Fin subject.cells) : Nat :=
  Word.magnitude (subject.source cell).val

def candidateAmounts (subject : WordSubject) (cell : Fin subject.cells) : Nat :=
  Word.magnitude (subject.candidate cell).val

def numerator (subject : WordSubject) : Nat :=
  subject.lattice.numerator (Word.magnitude subject.stock.val) subject.sourceAmounts subject.candidateAmounts

def residual (subject : WordSubject) : ℚ :=
  (subject.numerator : ℚ) / (Endpoint.Uniformization.wordDenominator.val * Word.magnitude subject.length.val : Nat)

theorem left_six_bits (subject : WordSubject) : subject.lattice.left.val < 2 ^ 6 :=
  subject.lattice.left.isLt.trans_le subject.maximum

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem coordinate_fits (subject : WordSubject) :
    subject.cells * Word.magnitude subject.position.val < 2 ^ 2104 := by
  calc
    _ < subject.cells * Word.magnitude subject.length.val :=
      Nat.mul_lt_mul_of_pos_left subject.position_inside subject.lattice.cells_positive
    _ ≤ 64 * Word.magnitude subject.length.val := Nat.mul_le_mul_right _ subject.maximum
    _ < 64 * 2 ^ 2098 := Nat.mul_lt_mul_of_pos_left
      (Word.magnitude_bound _ subject.length.property.1) (by decide)
    _ = 2 ^ 2104 := by rw [show (64 : Nat) = 2 ^ 6 from rfl, ← pow_add]

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem denominator_fits (subject : WordSubject) :
    Endpoint.Uniformization.wordDenominator.val * Word.magnitude subject.length.val < 2 ^ 3172 := by
  have bound := Nat.mul_lt_mul_of_pos_left (Word.magnitude_bound _ subject.length.property.1)
    (Nat.two_pow_pos 1074)
  rw [← pow_add] at bound
  exact bound

noncomputable section

theorem domain_length (subject : WordSubject) : subject.lattice.domain.length = (decode subject.length.val : ℝ) := by
  simp only [Lattice.domain, lattice, Endpoint.Uniformization.decode_fraction, Rat.cast_div, Rat.cast_natCast]

theorem point_value (subject : WordSubject) : subject.lattice.point =
    ((decode subject.position.val : ℝ) : Spatial.Position subject.lattice.domain) := by
  simp only [Lattice.point, lattice, Endpoint.Uniformization.decode_fraction, Rat.cast_div, Rat.cast_natCast]

theorem source_values (subject : WordSubject) :
    subject.lattice.values subject.sourceAmounts = fun i => (decode (subject.source i).val : ℝ) := by
  funext i
  simp only [Lattice.values, sourceAmounts, lattice, Endpoint.Uniformization.decode_fraction,
    Rat.cast_div, Rat.cast_natCast]

theorem candidate_values (subject : WordSubject) :
    subject.lattice.values subject.candidateAmounts = fun i => (decode (subject.candidate i).val : ℝ) := by
  funext i
  simp only [Lattice.values, candidateAmounts, lattice, Endpoint.Uniformization.decode_fraction,
    Rat.cast_div, Rat.cast_natCast]

theorem stock_value (subject : WordSubject) :
    (subject.lattice.stockValue (Word.magnitude subject.stock.val) : ℝ) = (decode subject.stock.val : ℝ) := by
  rw [Endpoint.Uniformization.decode_fraction, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rfl

theorem residual_denotes (subject : WordSubject) :
    (subject.residual : ℝ) = Endpoint.distance (fun i => (decode (subject.candidate i).val : ℝ))
      ((subject.lattice.grid.barycentric subject.lattice.point).reset
        (subject.lattice.stockValue (Word.magnitude subject.stock.val))
        (fun i => (decode (subject.source i).val : ℝ))) := by
  rw [residual, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_mul]
  change (subject.lattice.numerator (Word.magnitude subject.stock.val)
    subject.sourceAmounts subject.candidateAmounts : ℝ) /
    ((subject.lattice.scale : ℝ) * subject.lattice.length) = _
  rw [subject.lattice.numerator_denotes, subject.source_values, subject.candidate_values]
  rfl

end

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem numerator_fits (subject : WordSubject) : subject.numerator < 2 ^ 4203 := by
  have estimate := subject.lattice.numerator_capacity (Word.magnitude subject.stock.val) (2 ^ 2098)
    subject.sourceAmounts subject.candidateAmounts (Nat.two_pow_pos _) subject.maximum
    (Word.magnitude_bound _ subject.length.property.1).le
    (Word.magnitude_bound _ subject.stock.property.1).le
    (fun i => (Word.magnitude_bound _ (subject.source i).property.1).le)
    (fun i => (Word.magnitude_bound _ (subject.candidate i).property.1).le)
  rw [show (128 : Nat) = 2 ^ 7 from rfl, ← pow_add, ← pow_add] at estimate
  exact estimate

end WordSubject
end Navier.Release

/-- info: 'Navier.Release.WordSubject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject

/-- info: 'Navier.Release.WordSubject.lattice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.lattice

/-- info: 'Navier.Release.WordSubject.sourceAmounts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.sourceAmounts

/-- info: 'Navier.Release.WordSubject.candidateAmounts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.candidateAmounts

/-- info: 'Navier.Release.WordSubject.numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.numerator

/-- info: 'Navier.Release.WordSubject.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.residual

/-- info: 'Navier.Release.WordSubject.left_six_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.left_six_bits

/-- info: 'Navier.Release.WordSubject.coordinate_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.coordinate_fits

/-- info: 'Navier.Release.WordSubject.denominator_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.denominator_fits

/-- info: 'Navier.Release.WordSubject.domain_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.domain_length

/-- info: 'Navier.Release.WordSubject.point_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.point_value

/-- info: 'Navier.Release.WordSubject.source_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.source_values

/-- info: 'Navier.Release.WordSubject.candidate_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.candidate_values

/-- info: 'Navier.Release.WordSubject.stock_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.stock_value

/-- info: 'Navier.Release.WordSubject.residual_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.residual_denotes

/-- info: 'Navier.Release.WordSubject.numerator_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.numerator_fits
