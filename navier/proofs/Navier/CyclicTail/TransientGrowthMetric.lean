import Navier.CyclicTail.TransientGrowthSpeed
import Navier.CyclicTail.RelaxationGramian

/-!
# The cost of a quadratic metric for relaxation

In a dissipating metric the two vectors w ± t(H₂₀ − ρI)w have ordered
lengths. Comparing with their lengths in the ambient norm gives a lower
bound for the condition number. This argument requires no resolvent,
and uses just one direction of the Lyapunov inequality.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice
local notation "A" => atAmplitude 20
local notation "w" => Rayleigh.witness

variable {M : Op} {m b ρ : ℝ}

private theorem metric_chord (hM : IsSelfAdjoint M)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    {x y : Lattice} (hs : 0 ≤ ⟪M x, y⟫_ℝ) :
    0 ≤ (b - m) * (‖x‖ ^ 2 + ‖y‖ ^ 2) + (b + m) * 2 * ⟪x, y⟫_ℝ := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hM
  have low := (scale (x - y)).1
  have high := (scale (x + y)).2
  simp only [norm_sub_sq_real, norm_add_sq_real, map_add, map_sub, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, hM y x, real_inner_comm (M x) y] at low high
  linarith only [low, high, hs, real_inner_comm (M x) y]

/-- Necessary even for a single endpoint. The free parameter t can be
chosen close to ‖w‖ / ‖(H₂₀ − ρI)w‖. -/
theorem metric_test (hM : IsSelfAdjoint M)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (hs : 0 ≤ slack M ρ 20 w) {t : ℝ} (ht : 0 ≤ t) :
    (b + m) * 2 * t * (104239963674 + ρ * 2708697674166) ≤
      (b - m) * (2708697674166 + t ^ 2 *
        (32146899044886 + 2 * ρ * 104239963674 + ρ ^ 2 * 2708697674166)) := by
  have e : 0 ≤ ⟪M w, t • (A w - ρ • w)⟫_ℝ := by
    rw [real_inner_smul_right]
    exact mul_nonneg ht hs
  have h := metric_chord hM scale e
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (A w) w, energy, Rayleigh.mass] at h
  have hm := (scale w).1.trans (scale w).2
  rw [Rayleigh.mass] at hm
  linarith only [h, mul_le_mul_of_nonneg_left speed
    (mul_nonneg (show 0 ≤ b - m by linarith only [hm]) (sq_nonneg t))]

/-- Converting a quadratic decay estimate back to the ambient norm incurs
a prefactor above 1.026 at rate 1/20. -/
theorem metric_twentieth (hm : 0 < m) (hM : IsSelfAdjoint M)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (hs : 0 ≤ slack M (1 / 20) 20 w) :
    513 / 500 < Real.sqrt (b / m) := by
  have h := metric_test hM scale hs (by norm_num : (0 : ℝ) ≤ 29 / 100)
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ hm]
  linarith only [h, hm]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.metric_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.metric_test

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.metric_twentieth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.metric_twentieth
