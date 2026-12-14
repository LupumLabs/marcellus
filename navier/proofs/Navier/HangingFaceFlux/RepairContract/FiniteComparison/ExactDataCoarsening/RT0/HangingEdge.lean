import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.Projection
import Navier.HangingFaceFlux.Quadtree.RingCounterexamples

/-! An exact physical least-change projection destroys the bottom mesh's hanging-edge
constraint. The two global mesh projections do not commute. On the existing strong
diagonal ring fixture two nonzero, overlapping local ring edits do commute. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0

noncomputable section

/-- Midpoint value minus the average of the stream values at the endpoints of
`[1,2] × {1}`. The exterior endpoint is zero. The primitive fixes the boundary gauge. -/
def hangingDefect (q : Edges) : ℝ := primitive q 3 2 - primitive q 2 2 / 2

theorem hangingDefect_curl (v : Nodes) : hangingDefect (curl v) = v 2 1 - v 1 1 / 2 := by
  simp only [hangingDefect,primitive_curl]
  rfl

theorem bottom_defect_zero {q : Edges} (hd : retained q = 0) (hp : Fits .bottom q) :
    hangingDefect q = 0 := by
  obtain ⟨t,rfl⟩ := (exact_fiber .bottom q).mp ⟨hd,hp⟩
  rw [hangingDefect_curl]
  exact sub_self (t 0/2)

/-- The exact four-equation certificate for the physical projection of the bottom
hat onto the right mesh. It preserves every divergence and signed exterior normal.
The midpoint defect is exactly `-45/239` in the zero-boundary stream gauge. -/
theorem projected_hanging_edge :
    let q := curl (layoutNodes .right solution)
    project .right (project .bottom sourceField) = realize q ∧
    retained q = retained (curl sourceNodes) ∧ Fits .right q ∧
    hangingDefect q = -(45/239 : ℝ) := by
  dsimp only
  refine ⟨?_,(curl_retained _).trans (curl_retained _).symm,?_,?_⟩
  · rw [source_bottom,right_projection,fieldMap_apply]
  · exact ((exact_fiber .right _).mpr ⟨solution,rfl⟩).2
  · rw [hangingDefect_curl]
    change ((213/956 : ℝ)/2 + (-45/239)) - (213/956)/2 = -_
    norm_num

/-- Noncommutation on an actual conforming input in the common zero-data fiber. -/
theorem exact_projections_do_not_commute :
    project .right (project .bottom sourceField) ≠ project .bottom (project .right sourceField) := by
  obtain ⟨hr,_,_,hdef⟩ := projected_hanging_edge
  intro heq
  have hmem := (oldSpace .bottom).starProjection_apply_mem (project .right sourceField)
  change project .bottom (project .right sourceField) ∈ oldSpace .bottom at hmem
  rw [← heq,hr] at hmem
  obtain ⟨hz,hf⟩ := (mem_oldSpace_iff .bottom _).mp hmem
  have hzero := bottom_defect_zero hz hf
  linarith only [hzero,hdef]

open Quadtree in
/-- The east edit of the southwest parent and the south edit of the northeast parent
share a kept square. Both amplitudes are nonzero on the certified strong diagonal mesh. -/
theorem overlapping_ring_edits_commute :
    let e : Ring := (⟨2,1,1⟩,.east,⟨2,2,1⟩)
    let s : Ring := (⟨2,2,2⟩,.south,⟨2,2,1⟩)
    Strong 3 diagonalFreshMesh diagonalFresh ∧
    ringAmp diagonalFresh e = -1 ∧ ringAmp diagonalFresh s = (-1 : ℚ)/4 ∧
    ringProject (ringProject diagonalFresh e) s = ringProject (ringProject diagonalFresh s) e ∧
    ringProject (ringProject diagonalFresh e) s = diagonalFresh + jointDelta diagonalFresh [e,s] := by
  dsimp only
  obtain ⟨-, -, hs, -, -, -, -, -, -, -, -, -, -, amps, -, -⟩ := joint_changeSq_gt_eleven_thirds
  exact ⟨hs,congrArg (fun xs : List ℚ => xs[1]!) amps,
    congrArg (fun xs : List ℚ => xs[5]!) amps,ring_projections_commute (by decide) diagonalFresh⟩

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0
