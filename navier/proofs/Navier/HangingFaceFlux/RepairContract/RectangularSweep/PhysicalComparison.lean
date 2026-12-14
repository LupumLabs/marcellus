import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection

/-! The five-cell energy argument with actual reflected comparison histories. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.PhysicalComparison

open Reflection
open FiniteComparison (minimumError)

noncomputable section

/-- Physical L² closure of cellwise C¹ stream curls with matching scalar traces
and zero exterior scalar trace. -/
def gluedCurlClosure : Submodule ℝ (Broken V) := (Glued.map field).topologicalClosure

instance : gluedCurlClosure.HasOrthogonalProjection := by
  letI : CompleteSpace gluedCurlClosure := (Glued.map field).isClosed_topologicalClosure.completeSpace_coe
  infer_instance

/-- The local polynomial spaces of the chosen order, restricted by the same exact traces. -/
def native (localStreams : Submodule ℝ State) : Submodule ℝ (Broken V) :=
  (Glued ⊓ localStreams).map field

theorem native_le_gluedCurlClosure (localStreams : Submodule ℝ State) :
    native localStreams ≤ gluedCurlClosure :=
  (Submodule.map_mono inf_le_left).trans (Glued.map field).le_topologicalClosure

/-- Each stage bounds its physical residual against every glued comparison that agrees
with the repair on earlier cells. -/
abbrev SquareBounds (A : ℝ) (target : Broken V) (repair : State) :=
  ∀ (i : Cell) (comparison : State), comparison ∈ Glued →
    (∀ c < i, comparison c = repair c) →
    ‖target i - field repair i‖ ≤ A * ‖target i - field comparison i‖

private def history (repair initial : State) : Cell → State :=
  Fin.induction initial (fun i comparison => advance i repair comparison)

private theorem history_glued (repair initial : State) (hr : repair ∈ Glued) (hi : initial ∈ Glued) :
    ∀ i, history repair initial i ∈ Glued ∧ ∀ c < i, history repair initial i c = repair c := by
  refine Fin.induction ?_ (fun i ih => ?_)
  · exact ⟨hi, fun _ h => (Fin.not_lt_zero _ h).elim⟩
  · have step : history repair initial i.succ =
        advance i repair (history repair initial i.castSucc) := by simp [history]
    rw [step]
    exact ⟨advance_mem hr ih.1 ih.2, fun c h =>
      advance_agrees ih.2 c (Fin.le_castSucc_iff.mpr h)⟩

/-- The comparison states are constructed by the four actual geometry updates. -/
def evidence {A : ℝ} {target : Broken V} {repair initial : State}
    (hr : repair ∈ Glued) (hi : initial ∈ Glued) (bounds : SquareBounds A target repair) :
    SweepEvidence gluedCurlClosure A target (field repair) (field initial) where
  comparison i := field (history repair initial i)
  starts := by simp [history]
  localErrorLe i := bounds i _ (history_glued _ _ hr hi i).1 (history_glued _ _ hr hi i).2
  reflection i := by
    have h := history_glued _ _ hr hi i.castSucc
    simpa only [gluedCurlClosure, history, Fin.induction_succ] using
      (reflectionEvidence (i := i) hr h.1 h.2)

/-- The energy bound extends from the actual glued runs to their L² closure. -/
theorem error_le_gluedCurlClosure {A : ℝ} {target comparison : Broken V} {repair : State}
    (hA : 0 ≤ A) (hr : repair ∈ Glued)
    (bounds : SquareBounds A target repair) (hc : comparison ∈ gluedCurlClosure) :
    ‖target - field repair‖ ≤ patchConstant A * ‖target - comparison‖ := by
  have all : (Glued.map field : Set (Broken V)) ⊆
      {c | ‖target - field repair‖ ≤ patchConstant A * ‖target - c‖} := by
    intro c h
    obtain ⟨initial, hi, rfl⟩ := Submodule.mem_map.mp h
    exact (evidence hr hi bounds).comparison_norm hA
  exact closure_minimal all
    (isClosed_le continuous_const (continuous_const.mul (continuous_const.sub continuous_id).norm)) hc

/-- With the local error bounds supplied, the actual reflected sweep bounds the
minimum over the affine glued-curl closure and is exact when that minimum is zero. -/
theorem gluedCurlClosure_minima (localStreams : Submodule ℝ State)
    [(native localStreams).HasOrthogonalProjection]
    {A : ℝ} {a q : Broken V} {repair : State}
    (hA : 0 ≤ A) (hr : repair ∈ Glued ⊓ localStreams)
    (bounds : SquareBounds A (q - a) repair) :
    minimumError gluedCurlClosure a q ≤ minimumError (native localStreams) a q ∧
      minimumError (native localStreams) a q ≤
        patchConstant A * minimumError gluedCurlClosure a q ∧
      (minimumError gluedCurlClosure a q = 0 → a + field repair = q) := by
  have hrN : a + field repair - a ∈ native localStreams := by
    rw [add_sub_cancel_left]
    exact Submodule.mem_map_of_mem hr
  have h := error_le_gluedCurlClosure hA hr.1 bounds
    (gluedCurlClosure.starProjection_apply_mem (q - a))
  rw [← FiniteComparison.affineMinimizer_residual, ← minimumError] at h
  have hres : q - a - field repair = q - (a + field repair) := by abel
  rw [hres] at h
  refine ⟨FiniteComparison.minimumError_le gluedCurlClosure
    (native_le_gluedCurlClosure localStreams (FiniteComparison.affineMinimizer_feasible _ _ _)),
    (FiniteComparison.minimumError_le _ hrN).trans h, ?_⟩
  intro hz
  rw [hz, mul_zero] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.PhysicalComparison
