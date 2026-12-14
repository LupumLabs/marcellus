import Max.Remeshing.RemeshingWhitneyRotationResetBase

/-! The same remap acts on the electric circulation and magnetic flux amplitudes. -/

namespace Max.RemeshingWhitneyRotationReset

open NeutralQuadraticEnvelope (Label)
open scoped BigOperators

set_option autoImplicit false

noncomputable section

abbrev FieldAmplitude := Fin 3 → Fin 2 → ℝ

/-- Each output pair has equal entries. The channel matrix acts on their common value. -/
def fieldMix (l : Label) : FieldAmplitude →ₗ[ℝ] FieldAmplitude where
  toFun a i _ := ∑ k, channelMatrix l i k * ((2 / 5) * (a k 0 - a k 1))
  map_add' a b := by
    funext i j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  map_smul' r a := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem fieldMix_apply (l : Label) (a : FieldAmplitude) (i : Fin 3) (j : Fin 2) :
    fieldMix l a i j = ∑ k, channelMatrix l i k * ((2 / 5) * (a k 0 - a k 1)) := rfl

def electricAmpEnergy (a : FieldAmplitude) : ℝ := ∑ i, ((a i 0) ^ 2 + (a i 1) ^ 2)

def magneticAmpEnergy (a : FieldAmplitude) : ℝ := ∑ i, ((a i 0) ^ 2 + (7 / 2) * (a i 1) ^ 2)

/-- Rotation preserves the channel energy. Reset has the sharp squared bound `17/16`. -/
theorem channel_squares_le (l : Label) (a : Fin 3 → ℝ) :
    (∑ i, (∑ k, channelMatrix l i k * a k) ^ 2) ≤ (17 / 16 : ℝ) * ∑ i, (a i) ^ 2 := by
  cases l
  · norm_num [channelMatrix, Fin.sum_univ_three, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.cons_val_three]
    nlinarith only [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  · norm_num [channelMatrix, Fin.sum_univ_three, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.cons_val_three]
    nlinarith only [sq_nonneg (a 0 - a 2 / 4), sq_nonneg (a 1)]

private theorem fieldMix_weighted_le (l : Label) (a : FieldAmplitude) {m c : ℝ}
    (weight : 0 ≤ 1 + m)
    (localBound : ∀ x y : ℝ, (1 + m) * ((2 / 5) * (x - y)) ^ 2 ≤ c * (x ^ 2 + m * y ^ 2)) :
    (∑ i, ((fieldMix l a i 0) ^ 2 + m * (fieldMix l a i 1) ^ 2)) ≤
      ((17 / 16) * c) * ∑ i, ((a i 0) ^ 2 + m * (a i 1) ^ 2) := by
  let pair : Fin 3 → ℝ := fun i => (2 / 5) * (a i 0 - a i 1)
  have emit :
      (∑ i, ((fieldMix l a i 0) ^ 2 + m * (fieldMix l a i 1) ^ 2)) =
        (1 + m) * ∑ i, (∑ k, channelMatrix l i k * pair k) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [fieldMix_apply, pair]
    ring
  have pairBound : (1 + m) * ∑ i, (pair i) ^ 2 ≤ c * ∑ i, ((a i 0) ^ 2 + m * (a i 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => localBound (a i 0) (a i 1)
  rw [emit]
  calc
    _ ≤ (1 + m) * ((17 / 16) * ∑ i, (pair i) ^ 2) := mul_le_mul_of_nonneg_left
      (channel_squares_le l pair) weight
    _ = (17 / 16) * ((1 + m) * ∑ i, (pair i) ^ 2) := by ring
    _ ≤ (17 / 16) * (c * ∑ i, ((a i 0) ^ 2 + m * (a i 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left pairBound (by norm_num)
    _ = _ := by ring

theorem electric_fieldMix_le (l : Label) (a : FieldAmplitude) :
    electricAmpEnergy (fieldMix l a) ≤ (17 / 25 : ℝ) * electricAmpEnergy a := by
  have h := fieldMix_weighted_le l a (m := 1) (c := 16 / 25) (by norm_num) (by
    intro x y
    nlinarith only [sq_nonneg (x + y)])
  simpa [electricAmpEnergy, show (17 / 16 : ℝ) * (16 / 25) = 17 / 25 by norm_num] using h

theorem magnetic_fieldMix_le (l : Label) (a : FieldAmplitude) :
    magneticAmpEnergy (fieldMix l a) ≤ (1377 / 1400 : ℝ) * magneticAmpEnergy a := by
  have h := fieldMix_weighted_le l a (m := 7 / 2) (c := 162 / 175) (by norm_num) (by
    intro x y
    nlinarith only [sq_nonneg (2 * x + 7 * y)])
  simpa [magneticAmpEnergy, show (17 / 16 : ℝ) * (162 / 175) = 1377 / 1400 by norm_num] using h

private def resetProbe (pair : Fin 2 → ℝ) : FieldAmplitude :=
  fun i j => (![1 / 4, 0, 1] : Fin 3 → ℝ) i * pair j

def electricResetProbe : FieldAmplitude := resetProbe ![1, -1]

def magneticResetProbe : FieldAmplitude := resetProbe ![1, -2 / 7]

/-- The electric reset bound is attained on the circulation amplitudes. -/
theorem electric_reset_probe :
    electricAmpEnergy electricResetProbe = 17 / 8 ∧
    electricAmpEnergy (fieldMix .reset electricResetProbe) =
      (17 / 25) * electricAmpEnergy electricResetProbe := by
  constructor <;> norm_num [electricAmpEnergy, electricResetProbe, resetProbe, fieldMix_apply,
    channelMatrix, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two]

/-- The magnetic reset bound is attained on the flux amplitudes in their material metric. -/
theorem magnetic_reset_probe :
    magneticAmpEnergy magneticResetProbe = 153 / 112 ∧
    magneticAmpEnergy (fieldMix .reset magneticResetProbe) =
      (1377 / 1400) * magneticAmpEnergy magneticResetProbe := by
  constructor <;> norm_num [magneticAmpEnergy, magneticResetProbe, resetProbe, fieldMix_apply,
    channelMatrix, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two]

end

end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.electric_fieldMix_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.electric_fieldMix_le

/-- info: 'Max.RemeshingWhitneyRotationReset.magnetic_fieldMix_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.magnetic_fieldMix_le

/-- info: 'Max.RemeshingWhitneyRotationReset.electric_reset_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.electric_reset_probe

/-- info: 'Max.RemeshingWhitneyRotationReset.magnetic_reset_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.magnetic_reset_probe
