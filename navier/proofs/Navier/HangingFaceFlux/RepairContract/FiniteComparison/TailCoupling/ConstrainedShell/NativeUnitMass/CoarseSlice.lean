import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactKernel

/-! The top horizontal monomial coefficients of a measured native field on the coarse cell
satisfy a divergence relation and two zero normal boundary values. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.CoarseSlice

open Finset Matrix Polynomial PhysicalRTk RangeCertificate

noncomputable section

/-- The coarse-cell monomial coefficient obtained from the actual compact conversion. -/
def coefficient {k : ℕ} (x : Slot k → ℝ) (c a b : ℕ) : ℝ :=
  ∑ s, (fc ((legendreToPadded k).col s) 0 c a b : ℝ) * x s

private theorem row_zero {k : ℕ} {x : Slot k → ℝ}
    (hz : evaluate k x ∈ RectangularSweep.RT0Weak.weakKernel)
    (row : PhysicalRTk.Row) (hr : row ∈ nativeRows five k) :
    ∑ s, (rowValue five k row ((legendreToPadded k).col s) : ℝ) * x s = 0 := by
  obtain ⟨j,rfl⟩ := List.get_of_mem hr
  obtain ⟨i,rfl⟩ := (rawRowIndex k).surjective j
  exact congrFun ((compactNativeMatrix_exact k x).2 hz) i

/-- Top-horizontal divergence and both coarse horizontal boundary conditions, extracted
from the repository's full weak-kernel equivalence. -/
theorem top_native {k : ℕ} {x : Slot k → ℝ} (hz : evaluate k x ∈ RectangularSweep.RT0Weak.weakKernel) :
    (∀ b < k+1, ((k:ℝ)+1)*coefficient x 0 (k+1) b +
      ((b:ℝ)+1)*coefficient x 1 k (b+1) = 0) ∧
    coefficient x 1 k 0 = 0 ∧ ∑ b ∈ range (k+2), coefficient x 1 k b = 0 := by
  have normal (side : Side) (hs : (0,side) ∈ five.exterior) :=
    row_zero hz (.normal 0 side k) (by
      apply List.mem_append_right
      simp only [normalRows, List.mem_flatMap, List.mem_map]
      exact ⟨(0,side),hs,k,List.mem_range.mpr (by omega),rfl⟩)
  constructor
  · intro b hb
    have hd := row_zero hz (.div 0 k b) (by
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      simp [divRows, five, List.mem_flatMap, List.mem_map]
      omega)
    simp only [rowValue_div k 0 k b (by decide) (by omega) hb, divC,
      show five.hx 0=1 by decide, show five.hy 0=1 by decide, div_one,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hd
    simpa only [coefficient, add_mul] using hd
  · refine ⟨?_,?_⟩
    · simpa only [coefficient, rowValue_normal k 0 k .south (by decide) (by omega)] using
        normal .south (by decide)
    · have hn := normal .north (by decide)
      simp only [rowValue_normal k 0 k .north (by decide) (by omega), Rat.cast_sum,
        Finset.sum_mul] at hn
      rw [Finset.sum_comm] at hn
      exact hn

private def slice (m : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ b ∈ range m, monomial b (a b)

private theorem slice_coeff (m : ℕ) (a : ℕ → ℝ) (b : ℕ) :
    (slice m a).coeff b = if b<m then a b else 0 := by
  simp [slice, coeff_monomial]

/-- The coefficient polynomials of s^(k+1) in v_x and s^k in v_y. -/
def Xtop {k : ℕ} (x : Slot k → ℝ) := slice (k+1) (coefficient x 0 (k+1))

def Ytop {k : ℕ} (x : Slot k → ℝ) := slice (k+2) (coefficient x 1 k)

theorem Xtop_coeff {k : ℕ} (x : Slot k → ℝ) (b : ℕ) :
    (Xtop x).coeff b = if b<k+1 then coefficient x 0 (k+1) b else 0 := slice_coeff ..

theorem Ytop_coeff {k : ℕ} (x : Slot k → ℝ) (b : ℕ) :
    (Ytop x).coeff b = if b<k+2 then coefficient x 1 k b else 0 := slice_coeff ..

theorem native_polynomial_slice {k : ℕ} {x : Slot k → ℝ}
    (hz : evaluate k x ∈ RectangularSweep.RT0Weak.weakKernel) :
    (Ytop x).derivative = -((k:ℝ)+1) • Xtop x ∧ (Ytop x).eval 0 = 0 ∧ (Ytop x).eval 1 = 0 := by
  obtain ⟨hdiv,h₀,h₁⟩ := top_native hz
  constructor
  · ext b
    simp only [Xtop, Ytop, coeff_derivative, coeff_smul, smul_eq_mul, slice_coeff]
    by_cases hb : b<k+1
    · rw [if_pos hb, if_pos (by omega)]
      linarith only [hdiv b hb]
    · simp [hb, show ¬ b+1<k+2 by omega]
  · constructor
    · simpa only [← coeff_zero_eq_eval_zero, Ytop, slice_coeff, if_pos (show 0<k+2 by omega)] using h₀
    · simpa only [Ytop, slice, eval_finsetSum, eval_monomial, one_pow, mul_one] using h₁

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.CoarseSlice
