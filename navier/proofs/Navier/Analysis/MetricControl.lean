import Navier.Analysis.MetricInverse

/-! Two-dimensional controls for the metric angle and the frequency mesh. -/

namespace Navier.Analysis.MetricControl

set_option autoImplicit false
noncomputable section

abbrev Point := ℝ × ℝ

def mass (x : Point) : ℝ := x.1 ^ 2 + x.2 ^ 2

def pair (x y : Point) : ℝ := x.1 * y.1 + 4 * x.2 * y.2

def generator (x : Point) : Point :=
  (x.1 - 6 / 5 * x.2, x.2 + 3 / 10 * x.1)

/-- The metric bounds hold at equality on the coordinate axes. Its dissipation
rate is one, yet dropping the cosine would give a false minimum modulus. -/
theorem angle_attained :
    (∀ x, mass x ≤ pair x x ∧ pair x x ≤ 4 * mass x ∧ pair x (generator x) = pair x x) ∧
    metricCosine 1 4 = 4 / 5 ∧
    mass (generator (2, 1)) = metricCosine 1 4 ^ 2 * mass (2, 1) ∧
    mass (generator (2, 1)) < mass (2, 1) := by
  have eq : metricCosine 1 4 = 4 / 5 := by
    norm_num [metricCosine, show Real.sqrt 4 = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
  refine ⟨fun x => ?_, eq, ?_⟩
  · simp only [mass, pair, generator]
    refine ⟨?_, ?_, by ring⟩
    · linarith only [sq_nonneg x.2]
    · linarith only [sq_nonneg x.1]
  · norm_num [eq, mass, generator]

/-- Squared response for H = I + 2J with J a quarter-turn. -/
def response (ω : ℝ) (x y : Point) : ℝ :=
  mass (x.1 - 2 * x.2 - ω * y.1, x.2 + 2 * x.1 - ω * y.2) +
  mass (y.1 - 2 * y.2 + ω * x.1, y.2 + 2 * y.1 + ω * x.2)

theorem resonance (ω : ℝ) (x y : Point) :
    response ω x y = (1 + (ω - 2) ^ 2) * (mass x + mass y) +
      4 * ω * ((x.1 - y.2) ^ 2 + (x.2 + y.1) ^ 2) := by
  unfold response mass
  ring

/-- Both endpoints have squared floor two. The midpoint has squared floor
one, attaining the entire charge (3 - 1)² / 4. -/
theorem mesh_loss_attained :
    (∀ ω ∈ ({1, 3} : Set ℝ), ∀ x y, 2 * (mass x + mass y) ≤ response ω x y) ∧
    (∀ x y, mass x + mass y ≤ response 2 x y) ∧
    response 2 (1, 0) (0, 1) = 2 := by
  have extra (x y : Point) : 0 ≤ (x.1 - y.2) ^ 2 + (x.2 + y.1) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, ?_, by norm_num [response, mass]⟩
  · intro ω h x y
    rcases (show ω = 1 ∨ ω = 3 from h) with rfl | rfl <;>
      rw [resonance] <;> linarith only [extra x y]
  · intro x y
    rw [resonance]
    linarith only [extra x y]

end
end Navier.Analysis.MetricControl

/-- info: 'Navier.Analysis.MetricControl.angle_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MetricControl.angle_attained

/-- info: 'Navier.Analysis.MetricControl.resonance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MetricControl.resonance

/-- info: 'Navier.Analysis.MetricControl.mesh_loss_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MetricControl.mesh_loss_attained
