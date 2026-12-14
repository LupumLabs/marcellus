import Navier.Stokes3Analytic.TransientGain.Equilibrium.Model
import Navier.Stokes3Analytic.TransientGain.Sensitivity
import Mathlib.Analysis.Real.Sqrt

/-! The grouped witness form in the physical `ℓ²` norm. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

noncomputable section

/-- A bound for the Euclidean norm of the finite grouped covector controls the
witness form error by the full coefficient `ℓ²` distance. -/
theorem sparseForm_error_l2 (a b : Mode → RealRow) (C : ℝ) (hC : 0 ≤ C)
    (hpair : Real.pi ^ 2 * (∑ l ∈ witnessDifferences, ∑ j, (rowReal (convectionRowQ l) j) ^ 2) ≤ C ^ 2)
    (hs : Summable fun l => ‖imaginaryRow (a l - b l)‖ ^ 2) :
    |sparseForm a - sparseForm b| ≤ C * coefficientL2 (fun l => imaginaryRow (a l - b l)) := by
  let s : Finset (Mode × Fin 3) := witnessDifferences ×ˢ Finset.univ
  let c (p : Mode × Fin 3) := Real.pi * rowReal (convectionRowQ p.1) p.2
  let e (p : Mode × Fin 3) := (a p.1 - b p.1) p.2
  have hform : sparseForm a - sparseForm b = ∑ p ∈ s, c p * e p := by
    simp only [s, Finset.sum_product]
    rw [sparseForm_eq_convectionCoeff a, sparseForm_eq_convectionCoeff b, sub_sub_sub_cancel_right,
      ← mul_sub, convectionCoeff_eq_grouped a, convectionCoeff_eq_grouped b,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [rowDot, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (Real.pi * rowReal (convectionRowQ l) j) * (a l j - b l j)
    ring
  have hc : Real.sqrt (∑ p ∈ s, (c p) ^ 2) ≤ C := by
    apply (Real.sqrt_le_left hC).mpr
    simpa only [s, Finset.sum_product, c, mul_pow, ← Finset.mul_sum] using hpair
  have he : Real.sqrt (∑ p ∈ s, (e p) ^ 2) ≤ coefficientL2 (fun l => imaginaryRow (a l - b l)) := by
    change _ ≤ Real.sqrt (∑' l, ‖imaginaryRow (a l - b l)‖ ^ 2)
    apply Real.sqrt_le_sqrt
    simp only [s, Finset.sum_product, e, ← imaginaryRow_norm_sq]
    exact hs.sum_le_tsum witnessDifferences fun _ _ => sq_nonneg _
  rw [hform]
  calc
    _ ≤ ∑ p ∈ s, |c p| * |e p| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun p => c p * e p) s
    _ ≤ Real.sqrt (∑ p ∈ s, (c p) ^ 2) * Real.sqrt (∑ p ∈ s, (e p) ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s (fun p => |c p|) (fun p => |e p|)
    _ ≤ _ := mul_le_mul hc he (Real.sqrt_nonneg _) hC

end

end Navier.Stokes3Analytic.TransientGain
