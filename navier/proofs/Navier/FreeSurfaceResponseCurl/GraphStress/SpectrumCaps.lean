import Navier.FreeSurfaceResponseCurl.GraphStress.Spectrum

/-! A rational cap for the squared slope on the whole horizontal patch. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open GraphFlux.ExactSpectrum (value phases)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem phase_height_bound (k : Wavevector) (a : PhaseVector) (x : Horizontal) :
    |FreeSurfaceHorizontalRealization.height k a x| ≤ Real.sqrt 2 * (|a 0| + |a 1|) := by
  rw [height_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ |a 0 * Real.cos (angle k x)| + |a 1 * Real.sin (angle k x)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

namespace Operands

def slopeAmplitude (o : Operands) (i : Fin 2) : ℚ :=
  ∑ m, |Projection.waveQ o.parameters.fundamental m i| * (|o.height m 0| + |o.height m 1|)

def slopeCap (o : Operands) : ℚ := 2 * ∑ i, (o.slopeAmplitude i) ^ 2

theorem slopeAmplitude_nonneg (o : Operands) (i : Fin 2) : 0 ≤ o.slopeAmplitude i := by
  exact Finset.sum_nonneg fun _ _ => by positivity

private theorem slope_abs_le (o : Operands) (x : Horizontal) (i : Fin 2) :
    |o.slope x i| ≤ Real.sqrt 2 * (o.slopeAmplitude i : ℝ) := by
  let a (m : Fin 3) := phases (fun ph => Projection.waveQ o.parameters.fundamental m i *
    Stretching.quarterTurn (o.height m) ph)
  have hs : o.slope x i = bandHeight responseBand a (o.p.fundamental • x) := by
    apply Complex.ofReal_injective
    rw [← o.value_slope x i]
    exact GraphFlux.ExactSpectrum.value_band _ _
  simp only [hs, bandHeight, slopeAmplitude, Rat.cast_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro m _
  refine (phase_height_bound _ _ _).trans ?_
  simp only [a, phases, PiLp.toLp_apply, Stretching.quarterTurn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_neg, abs_mul, abs_neg]
  rw [← mul_add, add_comm |(o.height m 1 : ℝ)|]

theorem slopeSquare_le (o : Operands) (x : Horizontal) : slopeSquare (o.slope x) ≤ (o.slopeCap : ℝ) := by
  have component (i : Fin 2) : (o.slope x i) ^ 2 ≤ 2 * (o.slopeAmplitude i : ℝ) ^ 2 := by
    have amplitude : 0 ≤ (o.slopeAmplitude i : ℝ) := by exact_mod_cast o.slopeAmplitude_nonneg i
    calc
      _ ≤ (Real.sqrt 2 * (o.slopeAmplitude i : ℝ)) ^ 2 := by
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) amplitude)]
        exact o.slope_abs_le x i
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold slopeSquare slopeCap
  push_cast
  rw [Fin.sum_univ_two, mul_add]
  exact add_le_add (component 0) (component 1)

end Operands
end
end Navier.FreeSurfaceResponseCurl.GraphStress
