import Mhd.Hall.Layer.Reconstruction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Combine circuit errors in the physical norm before summing over time. -/

noncomputable section

namespace Mhd.HallLayer.Cell

open Finset

variable {ι : Type*} [Fintype ι]

/-- The half weight is the same for staggered circuits and a single double cover. -/
def circuitNorm (v : ι → ℝ) : ℝ := √((∑ i, v i ^ 2) / 2)

private theorem circuitNorm_eq (v : ι → ℝ) :
    circuitNorm v = ‖WithLp.toLp 2 v‖ / √2 := by
  rw [circuitNorm, Real.sqrt_div (by positivity), EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The spatial multiplier is shared. Initial, per-step, and output errors
are combined across circuits with the same normalization as the physical field. -/
theorem physical_budget {N n : ℕ} {ε S : ℝ} {a : ι → Fin N → ℂ} {f : ι → ℝ → ℂ}
    {e b o : ι → ℝ} {r : ℕ → ι → ℝ} (hS : 0 ≤ S)
    (bound : ∀ i, errorSq ε (a i) (f i) (ε / 2) ≤
      (S * e i + b i + (∑ j ∈ range n, r j i) + o i) ^ 2) :
    physicalSq ε a f ≤
      (S * circuitNorm e + circuitNorm b +
        (∑ j ∈ range n, circuitNorm (r j)) + circuitNorm o) ^ 2 := by
  let v := S • e + b + (∑ j ∈ range n, r j) + o
  have hv : physicalSq ε a f ≤ circuitNorm v ^ 2 := by
    rw [physicalSq, circuitNorm, Real.sq_sqrt (by positivity)]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (by norm_num)
    simpa only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using bound i
  refine hv.trans (pow_le_pow_left₀ (show 0 ≤ circuitNorm v from Real.sqrt_nonneg _) ?_ 2)
  simp only [v, circuitNorm_eq, WithLp.toLp_add, WithLp.toLp_sum, WithLp.toLp_smul,
    ← mul_div_assoc, ← sum_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le ..).trans (add_le_add ?_ (norm_sum_le ..))
  rw [← norm_smul_of_nonneg hS]
  exact norm_add_le ..

end Mhd.HallLayer.Cell
