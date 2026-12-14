import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Defect
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Comparison
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Detection

/-! Physical weak and native minima for the five-cell RT₀ driver. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak

open FiniteComparison (affineMinimizer affineMinimizer_feasible affineMinimizer_residual
  minimumError minimumError_le)
open PhysicalComparison (native)
open PhysicalRT0 (Admits Coeff)
open Reflection (V)
open RT0Representation (anchorField localStreams runField runField_eq_anchorField targetField)
open RT0Schedule (PatchData Target)

noncomputable section

theorem weak_minimizer {d : PatchData} {a : Coeff} (ha : Admits d.childData a) (q : Broken V) :
    WeakFeasible d (affineMinimizer weakKernel (anchorField d a) q) ∧
      ∀ v, WeakFeasible d v → minimumError weakKernel (anchorField d a) q ≤ ‖q - v‖ :=
  ⟨(weakFeasible_iff ha _).mpr (affineMinimizer_feasible _ _ _),
    fun _ h => minimumError_le _ ((weakFeasible_iff ha _).mp h)⟩

theorem run_weakFeasible {d : PatchData} {a : Coeff} (ha : Admits d.childData a) (q : Target) :
    WeakFeasible d (runField d ⟨a, ha⟩ q) := by
  rw [runField_eq_anchorField]
  exact fun φ hφ => admitted_work (RT0Schedule.run_admits ⟨a, ha⟩ q) φ hφ

private def residualMap (Z : Submodule ℝ (Broken V)) [Z.HasOrthogonalProjection] :
    brokenRT0 →ₗ[ℝ] Broken V := brokenRT0.subtype - Z.starProjection.toLinearMap.comp brokenRT0.subtype

private theorem residualMap_zero (Z : Submodule ℝ (Broken V)) [Z.HasOrthogonalProjection]
    (w : brokenRT0) : residualMap Z w = 0 ↔ (w : Broken V) ∈ Z := by
  change (w : Broken V) - Z.starProjection w = 0 ↔ _
  rw [sub_eq_zero, eq_comm, Z.starProjection_eq_self_iff]

private theorem residualMap_error (Z : Submodule ℝ (Broken V)) [Z.HasOrthogonalProjection]
    {a q : Broken V} (h : q - a ∈ brokenRT0) :
    ‖residualMap Z ⟨q - a, h⟩‖ = minimumError Z a q := by
  rw [minimumError, affineMinimizer_residual]
  rfl

/-- The represented weak kernel is native, so the two distances differ by at most
one template constant on the whole represented space. -/
theorem exists_native_comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a q : Broken V, q - a ∈ brokenRT0 →
      minimumError (native localStreams) a q ≤ C * minimumError weakKernel a q := by
  have hker : LinearMap.ker (residualMap weakKernel) ≤
      LinearMap.ker (residualMap (native localStreams)) := by
    intro w h
    rw [LinearMap.mem_ker, residualMap_zero] at h ⊢
    exact weakKernel_mem_native w.property h
  obtain ⟨C, hC, bound⟩ := (FiniteComparison.exists_defect_bound_iff _ _).mpr hker
  exact ⟨C, hC, fun a q h => by simpa only [residualMap_error] using bound ⟨q - a, h⟩⟩

/-- For every represented target and admitted anchor, the actual sweep is uniformly
competitive with the minimum over all fluxes satisfying the weak equations. -/
theorem exists_run_weak_comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PatchData) (q : Target) (a : Coeff) (ha : Admits d.childData a),
      minimumError weakKernel (anchorField d a) (targetField q) ≤
        minimumError (native localStreams) (anchorField d a) (targetField q) ∧
      minimumError (native localStreams) (anchorField d a) (targetField q) ≤
        ‖targetField q - runField d ⟨a, ha⟩ q‖ ∧
      ‖targetField q - runField d ⟨a, ha⟩ q‖ ≤
        C * minimumError weakKernel (anchorField d a) (targetField q) := by
  obtain ⟨K, hK, hbound⟩ := exists_native_comparison
  have hfactor : 0 ≤ patchConstant 432 := by
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨patchConstant 432 * K, mul_nonneg hfactor hK, fun d q a ha => ?_⟩
  have htarget : targetField q - anchorField d a ∈ brokenRT0 :=
    brokenRT0.sub_mem (target_mem_brokenRT0 q) (target_mem_brokenRT0 ⟨d.coarse, a⟩)
  obtain ⟨hclosure, hmin, hrun⟩ := RT0Comparison.run_gluedCurlClosure_comparison q ha
  refine ⟨minimumError_le weakKernel (native_le_weakKernel (affineMinimizer_feasible _ _ _)),
    hmin, hrun.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hclosure.trans (hbound _ _ htarget)) hfactor

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak
