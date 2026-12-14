import Navier.CyclicTail.MetricMargin

/-!
# A crossing estimate from the retained Schur test

The checkerboard preserves the crossing charge and reverses the drift pairing.
Testing both inputs therefore pays for the absolute drift and the crossing
simultaneously, using only the retained metric energy.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

private theorem exterior_reflect (N : ℕ) (x : Lattice) :
    exterior N (checker x) = checker (exterior N x) := by
  refine lp.ext (funext fun k => ?_)
  simp only [exterior_apply, checker_apply]
  split <;> simp

private theorem adjoint_drift_reflect (x : Lattice) :
    adjoint drift (checker x) = -checker (adjoint drift x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z, rfl⟩ : ∃ z, y = checker z := ⟨checker y, (checker_checker y).symm⟩
  rw [adjoint_inner_left, anticommute, inner_neg_right, checker.inner_map_map,
    inner_neg_left, checker.inner_map_map, adjoint_inner_left]

/-- The identity terms of both directed crossings vanish under the exterior cut. -/
theorem halfCrossing_checker {N : ℕ} {M : Op} (hs : IsSelfAdjoint M)
    (outside : ∀ q, exterior N q = q → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (p : Lattice) (hp : exterior N p = 0) :
    halfCrossing N M (checker p) = -checker (halfCrossing N M p) := by
  have hMp : exterior N (M p) = 0 := by
    rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
    apply ext_inner_right ℝ
    intro y
    rw [exterior_inner, hs, outside _ (exterior_idem N y), ← exterior_inner, hp]
  simp only [halfCrossing, atAmplitude, map_add, map_smul, adjoint_id, add_apply,
    id_apply, smul_apply, comm, adjoint_drift_reflect, anticommute, exterior_reflect,
    hp, hMp, map_zero, zero_add, map_neg, smul_neg, ← neg_add]

/-- Keeping the smaller of the two reflected slacks retains the absolute drift term. -/
theorem halfCrossing_budget {N : ℕ} {M : Op} {μ d ρ : ℝ}
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (core : ∀ p, exterior N p = 0 →
      μ * ‖p‖ ^ 2 + ‖halfCrossing N M p‖ ^ 2 / d ≤ slack M ρ 20 p)
    (p : Lattice) (hp : exterior N p = 0) :
    μ * ‖p‖ ^ 2 + ‖halfCrossing N M p‖ ^ 2 / d + |(20 / 6) * ⟪M p, drift p⟫_ℝ| ≤
      (1 - ρ) * ⟪M p, p⟫_ℝ := by
  have pos := core p hp
  have neg := core (checker p) (by rw [exterior_reflect, hp, map_zero])
  rw [halfCrossing_checker hs outside comm p hp, norm_neg, checker.norm_map,
    checker.norm_map] at neg
  simp only [slack, atAmplitude, add_apply, id_apply, smul_apply, inner_sub_right,
    inner_add_right, real_inner_smul_right, comm, anticommute, inner_neg_right,
    checker.inner_map_map] at pos neg
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith only [pos, neg]

/-- The original scale and Schur bounds give a crossing factor below 0.715. -/
theorem shear_metric_crossing_sq {N : ℕ} {M : Op}
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (scale : ∀ p, exterior N p = 0 →
      (1 - 70261 / 2500000) * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧
      ⟪M p, p⟫_ℝ ≤ (1 + 70261 / 2500000) * ‖p‖ ^ 2)
    (core : ∀ p, exterior N p = 0 →
      1 / 10000000 * ‖p‖ ^ 2 + ‖halfCrossing N M p‖ ^ 2 / (157 / 300) ≤
        slack M (1 / 20) 20 p)
    (p : Lattice) (hp : exterior N p = 0) :
    ‖halfCrossing N M p‖ ^ 2 ≤ 1277847963 / 2500000000 * ‖p‖ ^ 2 := by
  have h := halfCrossing_budget hs outside comm core p hp
  linarith only [h, (scale p hp).2, abs_nonneg ((20 / 6) * ⟪M p, drift p⟫_ℝ)]

/-- The strict common metric follows from the two retained tests alone. -/
theorem shear_metric_strict_of_core {N : ℕ} {M : Op} (hN : 5 ≤ N)
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior N q = q → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (scale : ∀ p, exterior N p = 0 →
      (1 - 70261 / 2500000) * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧
      ⟪M p, p⟫_ℝ ≤ (1 + 70261 / 2500000) * ‖p‖ ^ 2)
    (core : ∀ p, exterior N p = 0 →
      1 / 10000000 * ‖p‖ ^ 2 + ‖halfCrossing N M p‖ ^ 2 / (157 / 300) ≤
        slack M (1 / 20) 20 p) :
    (∀ a : ℝ, |a| ≤ 20 → ∀ x, 24649 / 2088490000000 * ‖x‖ ^ 2 ≤ slack M (1 / 20) a x) ∧
    CommonMetric M (1 - 70261 / 2500000) (1 + 70261 / 2500000) (1 / 20 + 1 / 100000000) ∧
    (∀ a : ℝ, |a| ≤ 20 → ∀ x, 79428560411 / 52212250000000000000 * ‖x‖ ^ 2 ≤
      slack M (1 / 20 + 1 / 100000000) a x) := by
  refine shear_metric_strict hN hs outside comm scale core fun p hp => ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (shear_metric_crossing_sq hs outside comm scale core p hp).trans
    (mul_le_of_le_one_left (sq_nonneg _) (by norm_num))

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.halfCrossing_checker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.halfCrossing_checker

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.halfCrossing_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.halfCrossing_budget

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core
