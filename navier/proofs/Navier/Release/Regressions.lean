import Navier.Release.Word

namespace Navier.Release.Regressions

private def origin : Lattice := ⟨3, by decide, 1, by decide, 3, by decide, ⟨0, by decide⟩⟩
private def seam : Lattice := ⟨3, by decide, 1, by decide, 6, by decide, ⟨5, by decide⟩⟩
private def center : Lattice := ⟨3, by decide, 1, by decide, 6, by decide, ⟨2, by decide⟩⟩
private def split : Lattice := ⟨3, by decide, 2, by decide, 6, by decide, ⟨1, by decide⟩⟩
private def remote : Lattice := ⟨4, by decide, 1, by decide, 4, by decide, ⟨0, by decide⟩⟩

theorem seam_coordinate : seam.left.val = 2 ∧ seam.right.val = 0 ∧ seam.remainder.val = 3 := by decide

theorem center_coordinate : center.left.val = 1 ∧ center.remainder.val = 0 := by decide

theorem seam_weights : seam.weight = ![3, 0, 3] := by
  funext i
  fin_cases i <;> decide

theorem absorbed_stock : origin.numerator 1 (fun _ => 2 ^ 54) (fun _ => 2 ^ 54) = 3 := by decide

theorem wrong_support : origin.numerator 1 (fun _ => 0) ![0, 1, 0] = 6 := by decide

theorem remote_mutation : remote.numerator 1 (fun _ => 0) ![1, 0, 0, 1] = 4 := by decide

theorem subquantum_split : split.numerator 1 (fun _ => 0) (fun _ => 0) = 6 := by decide

theorem zero_stock : origin.numerator 0 (fun _ => 7) (fun _ => 7) = 0 := by decide

theorem maximal_numerator (magnitude : Nat) (positive : 0 < magnitude) :
    (⟨64, by decide, 1, by decide, magnitude, positive, ⟨0, positive⟩⟩ : Lattice).numerator
      magnitude (fun _ => magnitude) (fun _ => 0) = 65 * magnitude ^ 2 := by
  rw [Lattice.numerator_empty_candidate]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

section

set_option exponentiation.threshold 8192
set_option maxRecDepth 16384

private def maximumWord : Endpoint.NonnegativeWord := ⟨9218868437227405311#u64, by unfold SourceProofs.Word.Admitted; decide⟩

private def zeroWord : Endpoint.NonnegativeWord := ⟨0#u64, by unfold SourceProofs.Word.Admitted; decide⟩

private def maximumMagnitude : Nat := (2 ^ 53 - 1) * 2 ^ 2045

private theorem maximum_word_magnitude : SourceProofs.Word.magnitude maximumWord.val = maximumMagnitude := by
  have exponent : SourceProofs.Word.exponent maximumWord.val = 2046 := by decide
  have fraction : SourceProofs.Word.fraction maximumWord.val = 2 ^ 52 - 1 := by decide
  rw [SourceProofs.Word.magnitude, exponent, if_neg (by decide), fraction]
  change (2 ^ 52 + (2 ^ 52 - 1)) * 2 ^ 2045 = (2 ^ 53 - 1) * 2 ^ 2045
  rw [show 2 ^ 52 + (2 ^ 52 - 1) = 2 ^ 53 - 1 by decide]

private theorem maximum_positive : 0 < SourceProofs.Word.magnitude maximumWord.val := by
  rw [maximum_word_magnitude]
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

private def maximumSubject : WordSubject where
  cells := 64
  minimum := by decide
  maximum := by decide
  length := maximumWord
  length_positive := maximum_positive
  position := zeroWord
  position_inside := maximum_positive
  stock := maximumWord
  stock_positive := maximum_positive
  source := fun _ => maximumWord
  candidate := fun _ => zeroWord

theorem maximum_word_numerator : maximumSubject.numerator = 65 * maximumMagnitude ^ 2 := by
  have candidate : maximumSubject.candidateAmounts = fun _ => 0 := by
    funext i
    change SourceProofs.Word.magnitude 0#u64 = 0
    decide
  have source : maximumSubject.sourceAmounts = fun _ => maximumMagnitude := by
    funext i
    exact maximum_word_magnitude
  have stock : SourceProofs.Word.magnitude maximumSubject.stock.val = maximumMagnitude := maximum_word_magnitude
  have length : maximumSubject.lattice.length = maximumMagnitude := maximum_word_magnitude
  erw [WordSubject.numerator, candidate, source, stock, Lattice.numerator_empty_candidate, length]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  change maximumMagnitude * (64 * maximumMagnitude + maximumMagnitude) = 65 * maximumMagnitude ^ 2
  generalize maximumMagnitude = amount
  ring

theorem maximum_requires_4203_bits : 2 ^ 4202 ≤ maximumSubject.numerator := by
  have lower : 255 * 2 ^ 2090 ≤ maximumMagnitude := by
    calc
      _ = (255 * 2 ^ 45) * 2 ^ 2045 := by rw [Nat.mul_assoc, ← pow_add]
      _ ≤ (2 ^ 53 - 1) * 2 ^ 2045 := Nat.mul_le_mul_right _ (by decide)
  have squared := Nat.mul_self_le_mul_self lower
  rw [maximum_word_numerator, pow_two]
  calc
    2 ^ 4202 = (2 ^ 22) * (2 ^ 2090 * 2 ^ 2090) := by rw [← pow_add, ← pow_add]
    _ ≤ (65 * (255 * 255)) * (2 ^ 2090 * 2 ^ 2090) := Nat.mul_le_mul_right _ (by decide)
    _ = 65 * ((255 * 2 ^ 2090) * (255 * 2 ^ 2090)) := by
      generalize (2 ^ 2090 : Nat) = scale
      ring
    _ ≤ 65 * (maximumMagnitude * maximumMagnitude) := Nat.mul_le_mul_left _ squared

end
end Navier.Release.Regressions

/-- info: 'Navier.Release.Regressions.seam_coordinate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.seam_coordinate

/-- info: 'Navier.Release.Regressions.center_coordinate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.center_coordinate

/-- info: 'Navier.Release.Regressions.seam_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.seam_weights

/-- info: 'Navier.Release.Regressions.absorbed_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.absorbed_stock

/-- info: 'Navier.Release.Regressions.wrong_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.wrong_support

/-- info: 'Navier.Release.Regressions.remote_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.remote_mutation

/-- info: 'Navier.Release.Regressions.subquantum_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.subquantum_split

/-- info: 'Navier.Release.Regressions.zero_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.zero_stock

/-- info: 'Navier.Release.Regressions.maximal_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.maximal_numerator

/-- info: 'Navier.Release.Regressions.maximum_word_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.maximum_word_numerator

/-- info: 'Navier.Release.Regressions.maximum_requires_4203_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Regressions.maximum_requires_4203_bits
