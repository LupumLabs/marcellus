import Navier.Semantics.CyclicTransport

/-! Explicit transport-symbol error under a resolved phase condition. -/

namespace Navier.Semantics.CyclicTransport

open CyclicSpectrum
open scoped NNReal

noncomputable section

private theorem sin_remainder {x : ℝ} (resolved : |x| ≤ 1) :
    |Real.sin x - x| ≤ (7 / 32 : ℝ) * |x| ^ 3 := by
  have triangle := abs_add_le (Real.sin x - (x - x ^ 3 / 6)) (-x ^ 3 / 6)
  have fourth : |x| ^ 4 ≤ |x| ^ 3 := by
    calc
      _ = |x| ^ 3 * |x| := by ring
      _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left resolved (by positivity)
      _ = _ := mul_one _
  have remainder := Real.sin_bound resolved
  have simplify : Real.sin x - (x - x ^ 3 / 6) + -x ^ 3 / 6 = Real.sin x - x := by ring
  rw [simplify, abs_div, abs_neg, abs_pow] at triangle
  norm_num at triangle
  linarith

private theorem cos_loss (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one x))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

variable {cells : ℕ} [NeZero cells]

theorem symbol_re_error (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h})
    (ψ : AddChar (Fin cells) ℂ) {ω : ℝ}
    (phase : ψ 1 = Complex.exp (((h * ω : ℝ) : ℂ) * Complex.I))
    (resolved : |(h : ℝ) * ω| ≤ 1) :
    |(CyclicSpectrum.symbol (coefficients D v h) ψ - continuumSymbol D v ω).re| ≤
      (5 / 48 : ℝ) * D * (h : ℝ) ^ 2 * ω ^ 4 + |v| * h * ω ^ 2 / 2 := by
  have positive := h.property
  have nonzero := ne_of_gt positive
  rw [Complex.sub_re, symbol_re D v h ψ phase]
  change |(2 * D / (h : ℝ) ^ 2 + |v| / h) * (Real.cos (h * ω) - 1) -
    (-(D : ℝ) * ω ^ 2)| ≤ _
  have decompose : (2 * D / (h : ℝ) ^ 2 + |v| / h) * (Real.cos (h * ω) - 1) -
      (-(D : ℝ) * ω ^ 2) =
      (2 * D / (h : ℝ) ^ 2) * (Real.cos (h * ω) - (1 - (h * ω) ^ 2 / 2)) +
        (|v| / h) * (Real.cos (h * ω) - 1) := by field_simp; ring
  rw [decompose]
  calc
    _ ≤ |(2 * D / (h : ℝ) ^ 2) * (Real.cos (h * ω) - (1 - (h * ω) ^ 2 / 2))| +
        |(|v| / h) * (Real.cos (h * ω) - 1)| := abs_add_le _ _
    _ ≤ (2 * D / (h : ℝ) ^ 2) * (|h * ω| ^ 4 * (5 / 96)) +
        (|v| / h) * ((h * ω) ^ 2 / 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (D : ℝ) / (h : ℝ) ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ |v| / (h : ℝ))]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.cos_bound resolved) (by positivity))
        (mul_le_mul_of_nonneg_left (cos_loss (h * ω)) (by positivity))
    _ = _ := by
      rw [abs_mul, abs_of_pos positive, mul_pow,
        show |ω| ^ 4 = ω ^ 4 by
          calc
            _ = |ω| ^ 2 * |ω| ^ 2 := by ring
            _ = ω ^ 2 * ω ^ 2 := by rw [sq_abs]
            _ = _ := by ring]
      field_simp
      ring

theorem symbol_im_error (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h})
    (ψ : AddChar (Fin cells) ℂ) {ω : ℝ}
    (phase : ψ 1 = Complex.exp (((h * ω : ℝ) : ℂ) * Complex.I))
    (resolved : |(h : ℝ) * ω| ≤ 1) :
    |(CyclicSpectrum.symbol (coefficients D v h) ψ - continuumSymbol D v ω).im| ≤
      (7 / 32 : ℝ) * |v| * (h : ℝ) ^ 2 * |ω| ^ 3 := by
  have positive := h.property
  have nonzero := ne_of_gt positive
  rw [Complex.sub_im, symbol_im D v h ψ phase]
  change |v / h * Real.sin (h * ω) - v * ω| ≤ _
  rw [show v / h * Real.sin (h * ω) - v * ω = v / h * (Real.sin (h * ω) - h * ω) by field_simp,
    abs_mul, abs_div, abs_of_pos positive]
  apply (mul_le_mul_of_nonneg_left (sin_remainder resolved) (by positivity : 0 ≤ |v| / (h : ℝ))).trans_eq
  rw [abs_mul, abs_of_pos positive]
  field_simp

def symbolError (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h}) (ω : ℝ) : ℝ :=
  (5 / 48 : ℝ) * D * (h : ℝ) ^ 2 * ω ^ 4 +
    |v| * h * ω ^ 2 / 2 + (7 / 32 : ℝ) * |v| * (h : ℝ) ^ 2 * |ω| ^ 3

theorem symbolError_nonnegative (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h}) (ω : ℝ) :
    0 ≤ symbolError D v h ω := by
  have positive := h.property
  unfold symbolError
  positivity

theorem symbol_error (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h})
    (ψ : AddChar (Fin cells) ℂ) {ω : ℝ}
    (phase : ψ 1 = Complex.exp (((h * ω : ℝ) : ℂ) * Complex.I))
    (resolved : |(h : ℝ) * ω| ≤ 1) :
    ‖CyclicSpectrum.symbol (coefficients D v h) ψ - continuumSymbol D v ω‖ ≤
      symbolError D v h ω := by
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (symbol_re_error D v h ψ phase resolved) (symbol_im_error D v h ψ phase resolved))

end
end Navier.Semantics.CyclicTransport

/-- info: 'Navier.Semantics.CyclicTransport.symbol_re_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.symbol_re_error

/-- info: 'Navier.Semantics.CyclicTransport.symbol_im_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.symbol_im_error

/-- info: 'Navier.Semantics.CyclicTransport.symbolError_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.symbolError_nonnegative

/-- info: 'Navier.Semantics.CyclicTransport.symbol_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.symbol_error
