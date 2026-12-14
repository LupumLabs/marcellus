import Navier.Semantics.CyclicSpectrum

/-! Integer frequencies for the exact cyclic spectrum. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel
open scoped Fin.IntCast

noncomputable section

variable {cells : ℕ} [NeZero cells]

def frequency : Fin cells ≃ AddChar (Fin cells) ℂ :=
  (ZMod.finEquiv cells).toEquiv |>.trans AddChar.zmodAddEquiv.toEquiv |>.trans {
    toFun (ψ : AddChar (ZMod cells) ℂ) :=
      ψ.compAddMonoidHom (ZMod.finEquiv cells).toAddEquiv.toAddMonoidHom
    invFun (ψ : AddChar (Fin cells) ℂ) :=
      ψ.compAddMonoidHom (ZMod.finEquiv cells).toAddEquiv.symm.toAddMonoidHom
    left_inv ψ := by ext j; simp
    right_inv ψ := by ext j; simp }

theorem frequency_zero : frequency (0 : Fin cells) = 0 := by
  ext j
  simp [frequency, AddChar.circleEquivComplex]

/-- Integer representatives retain their phase, including negative frequencies. -/
theorem frequency_intCast_one (k : ℤ) :
    frequency (k : Fin cells) 1 =
      Complex.exp (((2 * Real.pi * k / cells : ℝ) : ℂ) * Complex.I) := by
  change (AddChar.circleEquivComplex (AddChar.zmod cells (ZMod.finEquiv cells (k : Fin cells))))
    (ZMod.finEquiv cells 1) = _
  have cast : ZMod.finEquiv cells (k : Fin cells) = (k : ZMod cells) := by
    cases cells with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [map_one, cast]
  have values := AddChar.zmod_intCast cells k 1
  simp only [Int.cast_one, mul_one] at values
  rw [show (AddChar.circleEquivComplex (AddChar.zmod cells (k : ZMod cells))) 1 =
    (AddChar.zmod cells (k : ZMod cells) 1 : ℂ) by rfl, values, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem frequency_one (k : Fin cells) :
    frequency k 1 = Complex.exp (((2 * Real.pi * k.val / cells : ℝ) : ℂ) * Complex.I) := by
  simpa [Fin.intCast_def] using frequency_intCast_one (cells := cells) (k.val : ℤ)

theorem frequency_symbol_re (c : Coefficients) (k : Fin cells) :
    (symbol c (frequency k)).re = ((c.right : ℝ) + c.left) *
      (Real.cos (2 * Real.pi * k.val / cells) - 1) := by
  rw [symbol_re, frequency_one, Complex.exp_ofReal_mul_I_re]

theorem frequency_symbol_im (c : Coefficients) (k : Fin cells) :
    (symbol c (frequency k)).im = ((c.right : ℝ) - c.left) *
      Real.sin (2 * Real.pi * k.val / cells) := by
  rw [symbol_im, frequency_one, Complex.exp_ofReal_mul_I_im]

theorem spectralSum_frequencies (c : Coefficients) (t : ℝ) :
    spectralSum (cells := cells) c t = ∑ k : Fin cells,
      Real.exp (t * ((c.right : ℝ) + c.left) * (Real.cos (2 * Real.pi * k.val / cells) - 1)) := by
  rw [spectralSum, ← Equiv.sum_comp frequency]
  simp only [frequency_symbol_re, mul_assoc]

end
end Navier.Semantics.CyclicSpectrum

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_one

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_zero

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_symbol_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_symbol_re

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_symbol_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_symbol_im

/-- info: 'Navier.Semantics.CyclicSpectrum.spectralSum_frequencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.spectralSum_frequencies

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_intCast_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_intCast_one
