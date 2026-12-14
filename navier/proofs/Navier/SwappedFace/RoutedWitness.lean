import Navier.SwappedFace.Frontier
import Navier.SwappedFace.NamedFinish
import Navier.SwappedFace.Clearance

/-! The affine calibration for the rational jets of the routed mask. -/

namespace Navier.SwappedFace

open Navier.ZeroNormalFace (Problem Trace)
open Set

noncomputable def routedJets : Jets where
  lowerAxial := ⟨2392046247 / 57822856, 1198848423 / 28911428⟩
  upperAxial := ⟨2195987385 / 57822856, 1151860665 / 28911428⟩

noncomputable def routedProblem : Problem := routedJets.problem (1 / 8)

theorem routed_ordered : routedJets.Ordered := by
  constructor <;> norm_num [routedJets]

theorem routed_determinant : routedJets.determinant = -530274600 / 7227857 := by
  norm_num [Jets.determinant, routedJets]

theorem routed_deadline : routedProblem.deadline =
    (79427 / 3228996) * Real.log (2369831 / 2100748) := by
  have meanRate : routedJets.mean.intercept = 3151122 / 79427 := by
    norm_num [routedJets, Jets.mean]
  have meanSlope : routedJets.mean.slope = 3228996 / 79427 := by
    norm_num [routedJets, Jets.mean]
  change affineClock routedJets.mean (1 / 8) = _
  rw [affineClock, if_neg (Jets.mean_slope_pos routed_ordered).ne', meanRate, meanSlope]
  have argument : 1 + (3228996 / 79427 : ℝ) * (1 / 8) / (3151122 / 79427) =
      2369831 / 2100748 := by norm_num
  rw [argument]
  ring

theorem routed_relaxed_hit :
    ∃ path : Trace routedJets.field, path.Hits routedProblem ∧
      path.stop = routedProblem.deadline ∧ path.y path.stop = routedProblem.gateLo ∧
      ∀ t, path.weight t = 1 / 2 := by
  have finishPos : (0 : ℝ) < 1 / 8 := by norm_num
  let path := Jets.referenceTrace routed_ordered finishPos
  have hit : path.Hits routedProblem := Jets.reference_hits routed_ordered finishPos (by norm_num)
  exact ⟨path, hit, rfl, hit.first.finishX, fun _ ↦ rfl⟩

theorem routed_no_named_hit {path : Trace routedJets.field} (named : path.Named) :
    ¬ path.Hits routedProblem :=
  Jets.no_named_hit routed_ordered (by rw [routed_determinant]; norm_num) (by norm_num) named

theorem routed_named_finish_below_gate :
    ∃ path : Trace routedJets.field, path.Named ∧ path.FirstFinish routedProblem ∧
      path.stop < routedProblem.deadline ∧ path.y path.stop < routedProblem.gateLo :=
  Jets.named_finish_below_gate routed_ordered (by norm_num) (by norm_num)

theorem routed_lateral_clearance (path : Trace routedJets.field)
    (startX : path.x 0 = 0) (startY : path.y 0 = 0)
    (slab : ∀ t ∈ Icc 0 path.stop, path.x t ≤ 1 / 8) :
    ∀ t ∈ Icc 0 path.stop, path.y t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
  Jets.lateral_clearance routed_ordered (by norm_num [routedJets]) (by norm_num) path startX startY slab

end Navier.SwappedFace
