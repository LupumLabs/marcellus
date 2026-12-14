import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation

/-! Glued-curl closure comparison for the exact RT₀ driver on the five-cell patch. -/

open Set
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Comparison

open Reflection RT0Bounds RT0Representation
open PhysicalComparison (gluedCurlClosure native SquareBounds)
open FiniteComparison (minimumError)
open PhysicalRT0 (Admits Coeff)
open FrozenTrace (Square)
open OldOptimum (Side)

noncomputable section

private theorem zeroEdges_of_prescribed (i : Fin 4) (w : Stream)
    (h : Prescribed i w) : ZeroEdges i.castSucc w := by
  intro s hs t ht
  have p := h t ht
  fin_cases i <;> cases s <;> norm_num [fixed, point, square, Square.right, Square.top,
    Prescribed] at hs p ⊢
  all_goals ring_nf at p ⊢
  all_goals tauto

private theorem last_zeroEdges {u : State} (h : u ∈ Glued)
    (earlier : ∀ c < (4 : Cell), u c = 0) : ZeroEdges 4 (u 4) := by
  intro s _ t ht
  have hw := h t ht 10
  have he := h t ht 13
  have hs := h t ht 14
  have hn := h t ht 8
  change (u 0).val ⟨1, 1/2+t/2⟩ - (u 4).val ⟨1, 1/2+t/2⟩ = 0 at hw
  change (u 3).val ⟨3/2, 1/2+t/2⟩ - (u 4).val ⟨3/2, 1/2+t/2⟩ = 0 at he
  change (u 1).val ⟨1+t/2, 1/2⟩ - (u 4).val ⟨1+t/2, 1/2⟩ = 0 at hs
  change (u 4).val ⟨1+t/2, 1⟩ = 0 at hn
  rw [earlier 0 (by decide)] at hw
  rw [earlier 3 (by decide)] at he
  rw [earlier 1 (by decide)] at hs
  simp only [Submodule.coe_zero, Pi.zero_apply, zero_sub, neg_eq_zero] at hw he hs
  have shape : square (4 : Cell) = ⟨1, 1/2, 1/2, by norm_num⟩ := rfl
  cases s <;> rw [shape] <;> norm_num [point, Square.right, Square.top] <;>
    ring_nf at hw he hs hn ⊢ <;> assumption

private theorem zeroEdges_of_earlier {u : State} (h : u ∈ Glued) (i : Cell)
    (prior : ∀ c < i, u c = 0) : ZeroEdges i (u i) := by
  revert prior
  refine Fin.lastCases (fun prior => last_zeroEdges h prior) (fun j prior => ?_) i
  apply zeroEdges_of_prescribed j
  have p := prescribed_of_glued (i := j) (comparison := 0) h Glued.zero_mem
    (fun c hc => (prior c hc).symm)
  simpa only [Pi.zero_apply, sub_zero] using p

/-- For any represented RT₀ target and admitted anchor, compare the driver with the
minimum over the anchor translated by `gluedCurlClosure`. The local estimate uses
physical norms. -/
theorem run_gluedCurlClosure_comparison {d : RT0Schedule.PatchData} (q : RT0Schedule.Target)
    {a : Coeff} (ha : Admits d.childData a) :
    minimumError gluedCurlClosure (anchorField d a) (targetField q) ≤
      minimumError (native localStreams) (anchorField d a) (targetField q) ∧
    minimumError (native localStreams) (anchorField d a) (targetField q) ≤
      ‖targetField q - runField d ⟨a, ha⟩ q‖ ∧
    ‖targetField q - runField d ⟨a, ha⟩ q‖ ≤
      patchConstant 432 * minimumError gluedCurlClosure (anchorField d a) (targetField q) := by
  let valid : d.Admissible := ⟨a, ha⟩
  have hA : (0 : ℝ) ≤ 432 := by norm_num
  let r := repairState d valid q a
  have hr : r ∈ Glued ⊓ localStreams := repairState_mem d valid q a
  have hrun : anchorField d a + field r = runField d valid q := anchor_add_repair ha q
  have bounds : SquareBounds 432 (targetField q - anchorField d a) r := by
    intro i c hc hp
    have hw := zeroEdges_of_earlier (Glued.sub_mem hc hr.1) i
      (fun j hj => sub_eq_zero.mpr (hp j hj))
    have hs : stationary i (residualFaces d valid q i) := by
      intro h
      subst i
      exact residual_stationary d valid q
    have hchange : (targetField q - anchorField d a) i - field c i =
        faceField i (residualFaces d valid q i) - fieldCell i ((c-r) i) := by
      rw [← local_residual ha q i, ← field_apply]
      simp only [map_sub, PiLp.sub_apply]
      abel
    rw [local_residual ha q i, hchange]
    exact local_bound i (residualFaces d valid q i) ((c-r) i) hs hw
  have hm := PhysicalComparison.gluedCurlClosure_minima localStreams hA hr bounds
  have hb := PhysicalComparison.error_le_gluedCurlClosure hA hr.1 bounds
    (gluedCurlClosure.starProjection_apply_mem (targetField q - anchorField d a))
  rw [← FiniteComparison.affineMinimizer_residual, ← minimumError] at hb
  have hd : targetField q - anchorField d a - field r = targetField q - runField d valid q := by
    rw [← hrun]; abel
  rw [hd] at hb
  have hf : runField d valid q - anchorField d a ∈ native localStreams := by
    rw [run_minus_anchor ha q]
    exact Submodule.mem_map_of_mem hr
  exact ⟨hm.1, FiniteComparison.minimumError_le _ hf, hb⟩

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Comparison
