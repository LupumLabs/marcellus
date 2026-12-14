import Navier.CyclicTail.RelaxationFive

/-! A necessary test for a common metric. Opposite amplitudes allow separate
chord lengths on the two checkerboard colors, without assuming that M preserves
either color. The test uses only the original norm. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def chordCost (m b t : ℝ) (x y : Lattice) : ℝ :=
  b * ‖x + t • y‖ ^ 2 - m * ‖x - t • y‖ ^ 2

variable {M : Lattice →L[ℝ] Lattice} {m b ρ : ℝ}

private theorem chord_bound (h : CommonMetric M m b ρ) (t : ℝ) (x y : Lattice) :
    4 * t * ⟪M x, y⟫_ℝ ≤ chordCost m b t x y := by
  have hi := (h.scale (x + t • y)).2
  have lo := (h.scale (x - t • y)).1
  have xy : ⟪M y, x⟫_ℝ = ⟪M x, y⟫_ℝ := by rw [h.symm, real_inner_comm]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, xy] at hi lo
  unfold chordCost
  linarith only [hi, lo]

/-- The two polarizations add to twice the sum of the original pairings.
Cross-multiplication avoids division by the free chord lengths. -/
theorem CommonMetric.two_color (h : CommonMetric M m b ρ) (x : Lattice)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let y := atAmplitude 20 x - ρ • x
    0 ≤ t * chordCost m b s (x + checker x) (y + checker y) +
      s * chordCost m b t (x - checker x) (y - checker y) := by
  intro y
  have flip : checker y = atAmplitude (-20) (checker x) - ρ • checker x := by
    simp only [y, atAmplitude, add_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_sub, map_add, map_smul, anticommute]
    module
  have a : 0 ≤ ⟪M x, y⟫_ℝ := h.dissipation 20 (by norm_num) x
  have b' : 0 ≤ ⟪M (checker x), checker y⟫_ℝ := by
    rw [flip]
    exact h.dissipation (-20) (by norm_num) _
  have u := mul_le_mul_of_nonneg_left (chord_bound h s (x + checker x) (y + checker y)) ht
  have v := mul_le_mul_of_nonneg_left (chord_bound h t (x - checker x) (y - checker y)) hs
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at u v
  linarith only [u, v, mul_nonneg (mul_nonneg hs ht) (add_nonneg a b')]

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.two_color' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.two_color
