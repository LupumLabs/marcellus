import Navier.Semantics.MovingReconstruction

/-! Physical traces implied by the checker's polynomial join identities.

These are local reconstruction facts, not a distributional PDE gluing theorem.
-/

namespace Navier.Semantics.MovingReconstruction

noncomputable section

theorem spatial_join (s : Slab) (p q : Patch) (c d : Coefficients)
    (adjacent : p.left + p.width = q.left)
    (values : ∀ z, graph c z 1 = graph d z 0)
    (slopes : ∀ z, spaceSlope c z 1 * q.width = spaceSlope d z 0 * p.width)
    (t : ℝ) (ht : s.localTime t ∈ Set.Icc (0 : ℝ) 1) :
    let x := position s p t 1
    value s p c t x = value s q d t x ∧
      deriv (value s p c t) x = deriv (value s q d t) x := by
  have hl := ne_of_gt (s.length_pos ht)
  have hp := ne_of_gt p.width_pos
  have hq := ne_of_gt q.width_pos
  have shared : position s p t 1 = position s q t 0 := by
    simp only [position, mul_one, mul_zero, add_zero, adjacent]
  dsimp only
  constructor
  · rw [value_position s p c t 1 hl, shared, value_position s q d t 0 hl]
    exact values _
  · rw [(value_space_derivative s p c t _).deriv,
      (value_space_derivative s q d t _).deriv,
      coordinate_position s p t 1 hl, shared, coordinate_position s q t 0 hl]
    apply (div_eq_div_iff (mul_ne_zero hl hp) (mul_ne_zero hl hq)).2
    have h := slopes (s.localTime t)
    calc
      _ = s.length (s.localTime t) * (spaceSlope c (s.localTime t) 1 * q.width) := by ring
      _ = s.length (s.localTime t) * (spaceSlope d (s.localTime t) 0 * p.width) := by rw [h]
      _ = _ := by ring

theorem temporal_join (s r : Slab) (p : Patch) (c d : Coefficients)
    (clock : r.startTime = s.startTime + s.duration)
    (radius : s.endRadius = r.initialRadius)
    (outer : s.outerRadius = r.outerRadius)
    (trace : ∀ eta, graph c 1 eta = graph d 0 eta) :
    let t := s.startTime + s.duration
    value s p c t = value r p d t ∧
      deriv (value s p c t) = deriv (value r p d t) := by
  have hs : s.localTime (s.startTime + s.duration) = 1 := by
    simp [Slab.localTime, ne_of_gt s.duration_pos]
  have hr : r.localTime (s.startTime + s.duration) = 0 := by
    simp [Slab.localTime, clock]
  have hz : s.zero 1 = r.zero 0 := by simp [Slab.zero, Slab.radius, radius]
  have hl : s.length 1 = r.length 0 := by simp only [Slab.length, hz, outer]
  have same : value s p c (s.startTime + s.duration) =
      value r p d (s.startTime + s.duration) := by
    funext x
    simp only [value, coordinate, hs, hr, hz, hl]
    exact trace _
  exact ⟨same, congrArg deriv same⟩

end
end Navier.Semantics.MovingReconstruction

/-- info: 'Navier.Semantics.MovingReconstruction.spatial_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.spatial_join

/-- info: 'Navier.Semantics.MovingReconstruction.temporal_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingReconstruction.temporal_join
