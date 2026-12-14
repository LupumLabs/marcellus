import Navier.Semantics.CyclicFrequencies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals

/-! Wrapped-frequency decay under explicit diffusive scaling. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel

noncomputable section

variable {cells : ℕ} [NeZero cells]

def distance (k : Fin cells) : ℕ := min k.val (cells - k.val)

theorem frequency_cos_distance (k : Fin cells) :
    Real.cos (2 * Real.pi * k.val / cells) =
      Real.cos (2 * Real.pi * (distance k : ℝ) / cells) := by
  have positive : 0 < (cells : ℝ) := Nat.cast_pos.mpr (NeZero.pos cells)
  by_cases half : k.val ≤ cells - k.val
  · rw [distance, min_eq_left half]
  · rw [distance, min_eq_right (le_of_not_ge half), Nat.cast_sub k.isLt.le]
    rw [show 2 * Real.pi * ((cells : ℝ) - k.val) / cells =
      2 * Real.pi - 2 * Real.pi * k.val / cells by field_simp]
    rw [Real.cos_two_pi_sub]

private theorem half_circle_gap {n k : ℝ} (positive : 0 < n) (nonnegative : 0 ≤ k)
    (half : 2 * k ≤ n) : 8 * k ^ 2 / n ^ 2 ≤ 1 - Real.cos (2 * Real.pi * k / n) := by
  have angle : |2 * Real.pi * k / n| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ positive).mpr
    nlinarith [Real.pi_pos]
  have bound := Real.cos_le_one_sub_mul_cos_sq angle
  have quadratic : 2 / Real.pi ^ 2 * (2 * Real.pi * k / n) ^ 2 = 8 * k ^ 2 / n ^ 2 := by
    field_simp
    ring
  rw [quadratic] at bound
  linarith

theorem frequency_gap (k : Fin cells) :
    8 * (distance k : ℝ) ^ 2 / (cells : ℝ) ^ 2 ≤
      1 - Real.cos (2 * Real.pi * k.val / cells) := by
  have positive : 0 < (cells : ℝ) := Nat.cast_pos.mpr (NeZero.pos cells)
  rw [frequency_cos_distance]
  by_cases half : k.val ≤ cells - k.val
  · rw [distance, min_eq_left half]
    exact half_circle_gap positive (Nat.cast_nonneg _) (by exact_mod_cast (show 2 * k.val ≤ cells by omega))
  · rw [distance, min_eq_right (le_of_not_ge half)]
    exact half_circle_gap positive (Nat.cast_nonneg _)
      (by exact_mod_cast (show 2 * (cells - k.val) ≤ cells by omega))

theorem frequency_decay (c : Coefficients) {d t : ℝ} (diffusion : 0 ≤ d) (time : 0 ≤ t)
    (scaling : d * (cells : ℝ) ^ 2 ≤ (c.right : ℝ) + c.left) (k : Fin cells) :
    Real.exp (t * ((c.right : ℝ) + c.left) * (Real.cos (2 * Real.pi * k.val / cells) - 1)) ≤
      Real.exp (-8 * d * t * (distance k : ℝ) ^ 2) := by
  apply Real.exp_le_exp.mpr
  have positive : 0 < (cells : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos cells)) _
  have gap := (div_le_iff₀ positive).mp (frequency_gap k)
  have gap_nonnegative : 0 ≤ 1 - Real.cos (2 * Real.pi * k.val / cells) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have lower := mul_le_mul_of_nonneg_left gap diffusion
  have scaled := mul_le_mul_of_nonneg_right scaling gap_nonnegative
  have total : 8 * d * (distance k : ℝ) ^ 2 ≤
      ((c.right : ℝ) + c.left) * (1 - Real.cos (2 * Real.pi * k.val / cells)) := by nlinarith
  have timed := mul_le_mul_of_nonneg_left total time
  nlinarith

private theorem folded_sum (f : ℕ → ℝ) (nonnegative : ∀ k, 0 ≤ f k) :
    (∑ k : Fin cells, f (distance k)) ≤ f 0 + 2 * ∑ k ∈ Ico 1 cells, f k := by
  have split : (∑ k ∈ range cells, f (min k (cells - k))) =
      f 0 + ∑ k ∈ Ico 1 cells, f (min k (cells - k)) := by
    simpa using (sum_range_add_sum_Ico (fun k => f (min k (cells - k)))
      (show 1 ≤ cells from NeZero.pos cells)).symm
  have reflect : (∑ k ∈ Ico 1 cells, f (cells - k)) = ∑ k ∈ Ico 1 cells, f k := by
    simpa using sum_Ico_reflect f 1 (m := cells) (n := cells) (by omega)
  simp only [distance]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (min k (cells - k))), split]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ Ico 1 cells, (f k + f (cells - k)) := by
      apply sum_le_sum
      intro k _
      by_cases half : k ≤ cells - k
      · rw [min_eq_left half]
        exact le_add_of_nonneg_right (nonnegative _)
      · rw [min_eq_right (le_of_not_ge half)]
        exact le_add_of_nonneg_left (nonnegative _)
    _ = _ := by rw [sum_add_distrib, reflect]; ring

theorem spectralSum_gaussian_tail (c : Coefficients) {d t : ℝ}
    (diffusion : 0 ≤ d) (time : 0 ≤ t)
    (scaling : d * (cells : ℝ) ^ 2 ≤ (c.right : ℝ) + c.left) :
    spectralSum (cells := cells) c t ≤
      1 + 2 * ∑ k ∈ Ico 1 cells, Real.exp (-8 * d * t * (k : ℝ) ^ 2) := by
  rw [spectralSum_frequencies]
  calc
    _ ≤ ∑ k : Fin cells, Real.exp (-8 * d * t * (distance k : ℝ) ^ 2) :=
      sum_le_sum (fun k _ => frequency_decay c diffusion time scaling k)
    _ ≤ _ := by
      have bound := folded_sum (cells := cells)
        (fun k => Real.exp (-8 * d * t * (k : ℝ) ^ 2)) (fun _ => (Real.exp_pos _).le)
      norm_num at bound
      simpa only [neg_mul] using bound

end
end Navier.Semantics.CyclicSpectrum

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_gap

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_decay

/-- info: 'Navier.Semantics.CyclicSpectrum.spectralSum_gaussian_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.spectralSum_gaussian_tail

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_cos_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_cos_distance
