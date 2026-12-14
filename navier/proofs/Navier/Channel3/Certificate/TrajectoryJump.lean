import Navier.Channel3.Certificate.TrajectorySlab

/-! One representation jump retains the same reference and incoming error. -/

open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryJump

open FaceTable PressureGraph TrajectoryPath TrajectorySlab
noncomputable section

variable {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
  {c : Axis3 → ℝ≥0} {positive : Positive c} {rate : Axis3 → ℝ≥0}
  {left right : ℝ} {force u : ℝ → Field grid}

theorem restrict_reference (reference : Reference grid admitted c positive rate left right force u)
    (start finish : ℝ) (start_bound : left ≤ start) (finish_bound : finish ≤ right) :
    Reference grid admitted c positive rate start finish force u where
  continuous := reference.continuous.mono (fun _ inside =>
    ⟨start_bound.trans inside.1, inside.2.trans finish_bound⟩)
  closed q inside := reference.closed q ⟨start_bound.trans inside.1, inside.2.trans finish_bound⟩
  derivative q inside := reference.derivative q ⟨start_bound.trans inside.1, inside.2.trans_le finish_bound⟩

theorem retained_jump (reference_value before after : Field grid) (radius jump : ℝ)
    (incoming : countedNorm grid (reference_value - Projection.P grid admitted c positive before) ≤ radius)
    (displacement : countedNorm grid (Projection.P grid admitted c positive after - Projection.P grid admitted c positive before) ≤ jump) :
    countedNorm grid (reference_value - Projection.P grid admitted c positive after) ≤ radius + jump := by
  have split : reference_value - Projection.P grid admitted c positive after =
      (reference_value - Projection.P grid admitted c positive before) -
        (Projection.P grid admitted c positive after - Projection.P grid admitted c positive before) := by abel
  rw [split]
  exact (StageResidual.counted_sub grid _ _).trans (add_le_add incoming displacement)

theorem jump_from_raw (before after : Field grid) (jump : ℝ)
    (bound : countedNorm grid (after - before) ≤ jump) :
    countedNorm grid (Projection.P grid admitted c positive after - Projection.P grid admitted c positive before) ≤ jump := by
  rw [← map_sub]
  exact (Projection.P_nonincreasing grid admitted c positive _).trans bound

theorem two_slab_radius (reference : Reference grid admitted c positive rate left right force u)
    (middle : ℝ) (first : left ≤ middle) (second : middle ≤ right)
    (before beforeDot after afterDot approximateBefore approximateAfter : ℝ → Field grid)
    (curveBefore : Curve grid left middle before beforeDot) (curveAfter : Curve grid middle right after afterDot)
    (boundsBefore : Bounds grid admitted c positive rate left middle before beforeDot force approximateBefore)
    (boundsAfter : Bounds grid admitted c positive rate middle right after afterDot force approximateAfter)
    (radius jump : ℝ)
    (initial : countedNorm grid (error grid admitted c positive u before left) ≤ radius)
    (displacement : countedNorm grid (Projection.P grid admitted c positive (after middle) -
      Projection.P grid admitted c positive (before middle)) ≤ jump) :
    ∀ q ∈ Set.Icc middle right, countedNorm grid (error grid admitted c positive u after q) ≤
      propagate (propagate radius boundsBefore.growth boundsBefore.eta (middle - left) + jump)
        boundsAfter.growth boundsAfter.eta (q - middle) := by
  have first_reference := restrict_reference reference left middle le_rfl second
  have first_bound := slab_radius first_reference curveBefore boundsBefore radius initial middle ⟨first, le_rfl⟩
  have inherited := retained_jump (admitted := admitted) (positive := positive)
    (u middle) (before middle) (after middle)
    (propagate radius boundsBefore.growth boundsBefore.eta (middle - left)) jump first_bound displacement
  exact slab_radius (restrict_reference reference middle right first le_rfl) curveAfter boundsAfter _ inherited

theorem two_slab_endpoint (reference : Reference grid admitted c positive rate left right force u)
    (middle : ℝ) (first : left ≤ middle) (second : middle ≤ right)
    (before beforeDot after afterDot approximateBefore approximateAfter : ℝ → Field grid)
    (curveBefore : Curve grid left middle before beforeDot) (curveAfter : Curve grid middle right after afterDot)
    (boundsBefore : Bounds grid admitted c positive rate left middle before beforeDot force approximateBefore)
    (boundsAfter : Bounds grid admitted c positive rate middle right after afterDot force approximateAfter)
    (radius jump : ℝ)
    (initial : countedNorm grid (error grid admitted c positive u before left) ≤ radius)
    (displacement : countedNorm grid (Projection.P grid admitted c positive (after middle) -
      Projection.P grid admitted c positive (before middle)) ≤ jump) :
    countedNorm grid (error grid admitted c positive u after right) ≤
      propagate (propagate radius boundsBefore.growth boundsBefore.eta (middle - left) + jump)
        boundsAfter.growth boundsAfter.eta (right - middle) :=
  two_slab_radius reference middle first second before beforeDot after afterDot approximateBefore approximateAfter
    curveBefore curveAfter boundsBefore boundsAfter radius jump initial displacement right ⟨second, le_rfl⟩

end
end Navier.Channel3.Certificate.TrajectoryJump
