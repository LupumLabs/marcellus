import Navier.Semantics.FreeSurfaceResidualCompletion
import Navier.FreeSurfaceResponse.ResidualMoments

/-! Complete-Hilbert residual identity on the original duration chart. -/

namespace Navier.FreeSurfaceResponseResidualSource.RieszIdentity

open MeasureTheory
open Navier.Semantics
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def originalChart {F : Type*} (H : ℝ) (f : ℝ → F) (theta : ℝ) : F := f (H * theta)

theorem originalChart_at {F : Type*} (H : ℝ) (nonzero : H ≠ 0) (f : ℝ → F) (time : ℝ) :
    originalChart H f (time / H) = f time := by
  have same : H * (time / H) = time := by field_simp [nonzero]
  simp only [originalChart, same]

theorem originalChart_continuous {F : Type*} [TopologicalSpace F]
    (H : ℝ) (f : ℝ → F) (continuous : Continuous f) : Continuous (originalChart H f) :=
  continuous.comp (continuous_const.mul continuous_id)

def defect (R : StrongDual ℝ E) (z : E) : StrongDual ℝ E := R - innerSL ℝ z

def pairing (R : StrongDual ℝ E) (z : E) : ℝ := 2 * R z - ‖z‖ ^ 2

/-- Completeness supplies the Riesz representative through the accepted theorem. -/
theorem pointwise_identity [CompleteSpace E] (R : StrongDual ℝ E) (z : E) :
    ‖R‖ ^ 2 = pairing R z + ‖defect R z‖ ^ 2 := by
  simpa only [pairing, defect, FreeSurfaceResidualCompletion.lowerWitness] using
    FreeSurfaceResidualCompletion.completion_identity R z

theorem pairing_continuous (R : ℝ → StrongDual ℝ E) (z : ℝ → E)
    (hR : Continuous R) (hz : Continuous z) :
    Continuous (fun theta => pairing (R theta) (z theta)) := by
  unfold pairing
  fun_prop

theorem defect_continuous (R : ℝ → StrongDual ℝ E) (z : ℝ → E)
    (hR : Continuous R) (hz : Continuous z) :
    Continuous (fun theta => defect (R theta) (z theta)) := by
  exact hR.sub ((innerSL ℝ).continuous.comp hz)

def momentumIntegral (H : ℝ) (R : ℝ → StrongDual ℝ E) : ℝ :=
  ∫ time in (0 : ℝ)..H, ‖R (time / H)‖ ^ 2

def pairingIntegral (H : ℝ) (R : ℝ → StrongDual ℝ E) (z : ℝ → E) : ℝ :=
  ∫ time in (0 : ℝ)..H, pairing (R (time / H)) (z (time / H))

def remainderIntegral (H : ℝ) (R : ℝ → StrongDual ℝ E) (z : ℝ → E) : ℝ :=
  ∫ time in (0 : ℝ)..H, ‖defect (R (time / H)) (z (time / H))‖ ^ 2

/-- Physical-time residuals enter the normalized chart exactly once. -/
theorem momentumIntegral_originalChart (H : ℝ) (nonzero : H ≠ 0)
    (R : ℝ → StrongDual ℝ E) :
    momentumIntegral H (originalChart H R) = ∫ time in (0 : ℝ)..H, ‖R time‖ ^ 2 := by
  have same : (fun time : ℝ => ‖originalChart H R (time / H)‖ ^ 2) =
      fun time => ‖R time‖ ^ 2 := by
    funext time
    rw [originalChart_at H nonzero]
  unfold momentumIntegral
  rw [same]

theorem integral_identity [CompleteSpace E] (H : ℝ) (R : ℝ → StrongDual ℝ E) (z : ℝ → E)
    (hR : Continuous R) (hz : Continuous z) :
    momentumIntegral H R = pairingIntegral H R z + remainderIntegral H R z := by
  have hB : IntervalIntegrable
      (fun time : ℝ => pairing (R (time / H)) (z (time / H))) volume 0 H :=
    ((pairing_continuous R z hR hz).comp (continuous_id.div_const H)).intervalIntegrable 0 H
  have hS : IntervalIntegrable
      (fun time : ℝ => ‖defect (R (time / H)) (z (time / H))‖ ^ 2) volume 0 H :=
    (((defect_continuous R z hR hz).comp
      (continuous_id.div_const H)).norm.pow 2).intervalIntegrable 0 H
  have same : (fun time : ℝ => ‖R (time / H)‖ ^ 2) =
      fun time => pairing (R (time / H)) (z (time / H)) +
        ‖defect (R (time / H)) (z (time / H))‖ ^ 2 := by
    funext time
    exact pointwise_identity _ _
  unfold momentumIntegral pairingIntegral remainderIntegral
  rw [same, intervalIntegral.integral_add hB hS]

theorem momentumIntegral_nonnegative (H : ℝ) (nonnegative : 0 ≤ H)
    (R : ℝ → StrongDual ℝ E) : 0 ≤ momentumIntegral H R := by
  exact intervalIntegral.integral_nonneg_of_forall nonnegative (fun _ => sq_nonneg _)

theorem remainderIntegral_nonnegative (H : ℝ) (nonnegative : 0 ≤ H)
    (R : ℝ → StrongDual ℝ E) (z : ℝ → E) : 0 ≤ remainderIntegral H R z := by
  exact intervalIntegral.integral_nonneg_of_forall nonnegative (fun _ => sq_nonneg _)

end
end Navier.FreeSurfaceResponseResidualSource.RieszIdentity
