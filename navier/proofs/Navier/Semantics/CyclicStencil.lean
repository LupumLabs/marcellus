import Navier.Semantics.CyclicDecay

/-! Exact modal filtering by the existing adjacent-cell deposition stencil. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel

noncomputable section

variable {cells : ℕ} [NeZero cells]

theorem coefficient_single (ψ : AddChar (Fin cells) ℂ) (i : Fin cells) (stock : ℝ) :
    coefficient ψ (Pi.single i stock) = (stock : ℂ) * ψ i := by
  simp [coefficient_apply, Pi.single_apply, apply_ite, ite_mul]

theorem coefficient_adjacent (ψ : AddChar (Fin cells) ℂ) (i : Fin cells) (fraction : ℝ) :
    coefficient ψ (Pi.single i (1 - fraction) + Pi.single (finRotate cells i) fraction) =
      ψ i * ((1 - (fraction : ℂ)) + fraction * ψ 1) := by
  rw [map_add, coefficient_single, coefficient_single, finRotate_apply, ψ.map_add_eq_mul]
  push_cast
  ring

/-- The cell phase cancels even when the two neighbors coincide. -/
theorem adjacent_normSq (ψ : AddChar (Fin cells) ℂ) (i : Fin cells) (fraction : ℝ) :
    Complex.normSq (coefficient ψ
      (Pi.single i (1 - fraction) + Pi.single (finRotate cells i) fraction)) =
      1 - 2 * fraction * (1 - fraction) * (1 - (ψ 1).re) := by
  rw [coefficient_adjacent, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (ψ i), ψ.norm_apply, one_pow, one_mul]
  have square : (ψ 1).re ^ 2 + (ψ 1).im ^ 2 = 1 := by
    have unit := congrArg (fun x : ℝ => x ^ 2) (ψ.norm_apply 1)
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at unit
    simpa only [pow_two] using unit
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_add]
  nlinarith [sq_nonneg fraction]

theorem adjacent_transfer_error (ψ : AddChar (Fin cells) ℂ) (i : Fin cells)
    {fraction : ℝ} (lower : 0 ≤ fraction) (upper : fraction ≤ 1) :
    0 ≤ 1 - Complex.normSq (coefficient ψ
      (Pi.single i (1 - fraction) + Pi.single (finRotate cells i) fraction)) ∧
    1 - Complex.normSq (coefficient ψ
      (Pi.single i (1 - fraction) + Pi.single (finRotate cells i) fraction)) ≤
      (1 - (ψ 1).re) / 2 := by
  rw [adjacent_normSq]
  have gap : 0 ≤ 1 - (ψ 1).re := sub_nonneg.mpr
    ((Complex.re_le_norm _).trans_eq (ψ.norm_apply _))
  have product : 0 ≤ fraction * (1 - fraction) := mul_nonneg lower (sub_nonneg.mpr upper)
  constructor
  · nlinarith [mul_nonneg product gap]
  · nlinarith [mul_nonneg (sq_nonneg (fraction - 1 / 2)) gap]

theorem adjacent_frequency_error (k : Fin cells) (i : Fin cells)
    {fraction : ℝ} (lower : 0 ≤ fraction) (upper : fraction ≤ 1) :
    1 - Complex.normSq (coefficient (frequency k)
      (Pi.single i (1 - fraction) + Pi.single (finRotate cells i) fraction)) ≤
      (2 * Real.pi * (distance k : ℝ) / cells) ^ 2 / 4 := by
  have bound := (adjacent_transfer_error (frequency k) i lower upper).2
  rw [frequency_one, Complex.exp_ofReal_mul_I_re, frequency_cos_distance] at bound
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (distance k : ℝ) / cells)]

variable {L : ℝ} [Fact (0 < L)]

theorem deposit_normSq (ψ : AddChar (Fin cells) ℂ) (position : AddCircle L) :
    Complex.normSq (coefficient ψ (deposit (0 : Field cells) ⟨position, 1⟩)) =
      1 - 2 * Int.fract (coordinate cells position) *
        (1 - Int.fract (coordinate cells position)) * (1 - (ψ 1).re) := by
  simpa only [deposit, mul_one, zero_add] using
    adjacent_normSq ψ (Fin.intCast ⌊coordinate cells position⌋) (Int.fract (coordinate cells position))

theorem deposit_frequency_error (k : Fin cells) (position : AddCircle L) :
    0 ≤ 1 - Complex.normSq (coefficient (frequency k)
      (deposit (0 : Field cells) ⟨position, 1⟩)) ∧
    1 - Complex.normSq (coefficient (frequency k)
      (deposit (0 : Field cells) ⟨position, 1⟩)) ≤
      (2 * Real.pi * (distance k : ℝ) / cells) ^ 2 / 4 := by
  have lower := Int.fract_nonneg (coordinate cells position)
  have upper := (Int.fract_lt_one (coordinate cells position)).le
  constructor
  · simpa only [deposit, mul_one, zero_add] using
      (adjacent_transfer_error (frequency k) (Fin.intCast ⌊coordinate cells position⌋) lower upper).1
  · simpa only [deposit, mul_one, zero_add] using
      adjacent_frequency_error k (Fin.intCast ⌊coordinate cells position⌋) lower upper

end
end Navier.Semantics.CyclicSpectrum

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_single

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_adjacent

/-- info: 'Navier.Semantics.CyclicSpectrum.adjacent_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.adjacent_normSq

/-- info: 'Navier.Semantics.CyclicSpectrum.adjacent_transfer_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.adjacent_transfer_error

/-- info: 'Navier.Semantics.CyclicSpectrum.adjacent_frequency_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.adjacent_frequency_error

/-- info: 'Navier.Semantics.CyclicSpectrum.deposit_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.deposit_normSq

/-- info: 'Navier.Semantics.CyclicSpectrum.deposit_frequency_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.deposit_frequency_error
