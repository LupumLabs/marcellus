import Navier.Semantics.FreeSurfaceHilbertTimeReconstruction
import Navier.Semantics.FreeSurfaceMeanWeakEnergy

/-! Concrete mean histories use the existing implicit-step and reconstruction machinery. -/
namespace Navier.Semantics.FreeSurfaceMeanEvolutionHistory
open Set MeasureTheory FreeSurfaceMeanState
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertDiscreteHistory (elapsed)
open FreeSurfaceHilbertTimeReconstruction (grid finish cellStart cellEnd cell mesh)
open scoped BigOperators Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev state (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : H p) : (m : ℕ) → m ≤ n → H p :=
  FreeSurfaceHilbertDiscreteHistory.state (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial


abbrev rightForm (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : H p) (a t : ℝ) : W p :=
  FreeSurfaceHilbertTimeReconstruction.rightForm (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a t


abbrev increment (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : H p) : Fin n → H p :=
  FreeSurfaceHilbertDiscreteHistory.increment (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial


abbrev loadEnergy (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p))
    (m : ℕ) (bound : m ≤ n) : ℝ :=
  FreeSurfaceHilbertDiscreteHistory.loadEnergy h f m bound


abbrev affineState (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : H p) (a t : ℝ) : H p :=
  FreeSurfaceHilbertTimeReconstruction.affineState (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a t


abbrev stepDual (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : H p) (a t : ℝ) : StrongDual ℝ (W p) :=
  FreeSurfaceHilbertTimeReconstruction.stepDual (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a t


abbrev defect (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : H p) (a t : ℝ) : StrongDual ℝ (W p) :=
  FreeSurfaceHilbertTimeReconstruction.defect (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a t


abbrev stepLoad (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p)) (a t : ℝ) :
    StrongDual ℝ (V p) := FreeSurfaceHilbertTimeReconstruction.stepLoad h f a t


theorem step_balance (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : H p) (a t : ℝ) :
    stepDual p h f initial a t =
      FreeSurfaceMeanWeakEnergy.evolutionRhs p (stepLoad p h f a) (rightForm p h f initial a) t :=
  FreeSurfaceHilbertTimeReconstruction.step_balance (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a t


theorem mismatch_bound (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : (H p)) (a : ℝ) :
    (∫ t, ‖affineState p h f initial a t - (stateInclusion p) (rightForm p h f initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) ≤
      mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl / 2) := by
  simpa only [FreeSurfaceMeanWeakEnergy.generic_pivot, FreeSurfaceMeanWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.mismatch_bound (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a


theorem test_defect_bound (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p)) (initial : (H p)) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    ‖∫ t, deriv θ t • defect p h f initial a t ∂timeMeasure a (finish h a)‖ ≤
      ‖(stateInclusion p)‖ * Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure a (finish h a)) *
        Real.sqrt (mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl / 2)) := by
  simpa only [FreeSurfaceMeanWeakEnergy.generic_pivot, FreeSurfaceMeanWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.test_defect_bound (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a θ smooth


theorem boundary_formula (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : (H p)) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • FreeSurfaceMeanWeakEnergy.formPivot p (rightForm p h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, θ t • stepDual p h f initial a t ∂timeMeasure a (finish h a)) =
      θ (finish h a) • FreeSurfaceMeanState.pivot p (state p h f initial n le_rfl) - θ a • FreeSurfaceMeanState.pivot p initial -
        (∫ t, deriv θ t • defect p h f initial a t ∂timeMeasure a (finish h a)) := by
  simpa only [FreeSurfaceMeanWeakEnergy.generic_pivot, FreeSurfaceMeanWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.boundary_formula (stateInclusion p) (formVelocity p) (coupledForm p)
    (coupledForm_self p) (shifted p) h f initial a θ smooth


end
end Navier.Semantics.FreeSurfaceMeanEvolutionHistory
