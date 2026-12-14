import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactRows
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.RealKernel

/-! All-order real native-kernel identity for the rational compact five-cell matrix. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix PhysicalRTk PhysicalRTk.Analytic

/-- Converting compact coefficients preserves the entire measured field for arbitrary real input. -/
theorem evalRTkReal_compact (k : ℕ) (y : Slot k → ℝ) :
    evalRTkReal k ((legendreToPadded k).map (Rat.castHom ℝ) *ᵥ y) = evaluate k y := by
  have h : (legendreToPadded k).map (Rat.castHom ℝ) *ᵥ y =
      ∑ s, y s • (fun i => (((legendreToPadded k).col s i : ℚ) : ℝ)) := by
    funext i
    simp only [mulVec, dotProduct, map_apply, col_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
    rfl
  rw [h, map_sum]
  simp_rw [map_smul, evalRTkReal_cast, evalRTk_column]
  rfl

/-- This specific compact rational assembly detects precisely the physical weak kernel over ℝ,
at every order on the intact five-cell patch. The output rows retain their local monomial basis. -/
theorem compactNativeMatrix_exact (k : ℕ) : ExactNativeRows (compactNativeMatrix k) := by
  intro y
  rw [compact_rows_zero_iff_padded, nativeKernelReal_iff, evalRTkReal_compact]

/-- For rational compact inputs the exact rational matvec can be used directly. -/
theorem compactNativeMatrix_rat_iff (k : ℕ) (y : Slot k → ℚ) :
    compactNativeMatrix k *ᵥ y = 0 ↔
      evaluate k (fun s => (y s : ℝ)) ∈ RectangularSweep.RT0Weak.weakKernel := by
  rw [← compactNativeMatrix_exact k (fun s => (y s : ℝ))]
  constructor
  · intro h
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) _ _ i).symm.trans (by simp [h])
  · intro h
    funext i
    have hi : (((compactNativeMatrix k *ᵥ y) i : ℚ) : ℝ) = 0 :=
      (RingHom.map_mulVec (Rat.castHom ℝ) _ _ i).trans (congrFun h i)
    exact_mod_cast hi

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
