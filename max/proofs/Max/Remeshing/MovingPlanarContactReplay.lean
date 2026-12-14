import Max.Remeshing.MovingPlanarBoundary

/-! Replay of an exact rational-time contact between nonincident edge identities. -/

namespace Max.MovingPlanar

set_option autoImplicit false

theorem Trajectory.position_cast (motion : Trajectory) (t : ℚ) :
    motion.position (t : ℝ) =
      (((motion.position t).1 : ℝ), ((motion.position t).2 : ℝ)) := by
  simp [Trajectory.position, segmentPoint]

def checkNonincidentContactAt {V : Type*} [DecidableEq V] (motion : V → Trajectory)
    (a b : V × V) (t : ℚ) : Bool :=
  decide (0 ≤ t ∧ t ≤ 1 ∧
    Nonincident a b ∧
    ClosedContact ((motion a.1).position t) ((motion a.2).position t)
      ((motion b.1).position t) ((motion b.2).position t))

theorem checkNonincidentContactAt_sound {V : Type*} [DecidableEq V] (motion : V → Trajectory)
    (a b : V × V) (t : ℚ) (passes : checkNonincidentContactAt motion a b t = true) :
    0 ≤ t ∧ t ≤ 1 ∧ ¬ PairGood motion a b (t : ℝ) := by
  simp only [checkNonincidentContactAt, decide_eq_true_eq] at passes
  obtain ⟨low, high, nonincident, contact⟩ := passes
  have intersection : Intersect ((motion a.1).position (t : ℝ)) ((motion a.2).position (t : ℝ))
      ((motion b.1).position (t : ℝ)) ((motion b.2).position (t : ℝ)) := by
    simp only [Trajectory.position_cast]
    exact (intersect_rational_iff_closedContact _ _ _ _).mpr contact
  exact ⟨low, high, fun good => (nonincident.pairGood_iff motion (t : ℝ)).mp good intersection⟩

end Max.MovingPlanar
