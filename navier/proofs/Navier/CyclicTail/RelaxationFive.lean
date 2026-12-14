import Navier.CyclicTail.ExteriorFloor
import Navier.CyclicTail.RelaxationGramian

/-! At radius five the exterior is already controlled. A rounded metric
can be checked directly without replaying the midpoint solve that proposed it. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open Navier.Analysis.Relaxation

set_option autoImplicit false

/-- A single energy on the full amplitude interval. The rate may be zero. -/
structure CommonMetric (M : Lattice →L[ℝ] Lattice) (m b ρ : ℝ) : Prop where
  positive : 0 < m
  ordered : m ≤ b
  selfAdjoint : IsSelfAdjoint M
  scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2
  dissipation : ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack M ρ a x

theorem CommonMetric.upper {M : Lattice →L[ℝ] Lattice} {m b ρ : ℝ}
    (h : CommonMetric M m b ρ) : 0 ≤ b :=
  h.positive.le.trans h.ordered

theorem CommonMetric.symm {M : Lattice →L[ℝ] Lattice} {m b ρ : ℝ}
    (h : CommonMetric M m b ρ) (x y : Lattice) : ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp h.selfAdjoint]

theorem CommonMetric.decay {M : Lattice →L[ℝ] Lattice} {m b ρ T a : ℝ}
    (h : CommonMetric M m b ρ) (_hr : 0 < ρ) (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) :=
  semigroup_bound h.positive h.upper h.selfAdjoint h.scale h.dissipation hT ha

private theorem shifted_floor (ρ : ℝ) :
    ∀ q, exterior 5 q = q →
      (43 / 75 - ρ) * ‖q‖ ^ 2 ≤ ⟪q, atAmplitude 20 q - ρ • q⟫_ℝ := by
  intro q hq
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  linarith only [StrongTest.exterior_floor (by norm_num : (0 : ℝ) ≤ 20) q hq]

/-- A checkerboard-even candidate needs only two scale tests and one dissipation test.
The directed crossings are added before squaring. -/
theorem five_even_metric {M : Lattice →L[ℝ] Lattice} {m b ρ : ℝ}
    (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior 5 q = q → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (scale : ∀ p, exterior 5 p = 0 →
      m * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧ ⟪M p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (core : ∀ p, exterior 5 p = 0 →
      ‖exterior 5 (ContinuousLinearMap.adjoint (atAmplitude 20) (M p) + atAmplitude 20 p)‖ ^ 2 /
        (4 * (43 / 75 - ρ)) ≤ slack M ρ 20 p) :
    CommonMetric M m b ρ := by
  have twice (p : Lattice) : pool M p = (2 : ℝ) • M p := by
    apply ext_inner_right ℝ
    intro y
    rw [pool_pair, comm, checker.inner_map_map, real_inner_smul_left]
    ring
  refine ⟨hm, hm'.trans hb, hs, ?_, ?_⟩
  · intro x
    have h := cube_scale hs outside hm' hb scale x
    rw [twice, real_inner_smul_left] at h
    constructor <;> linarith only [h]
  suffices h : ∀ a : ℝ, |a| ≤ 20 → ∀ x, 0 ≤ slack (pool M) ρ a x by
    intro a ha x
    have bound := h a ha x
    rw [slack, twice, real_inner_smul_left] at bound
    unfold slack
    linarith only [bound]
  refine cube_certificate (sub_pos.mpr gap) hs outside (shifted_floor ρ) ?_
  intro p hp
  have balance := pool_balance M ρ 20 p
  rw [show slack (pool M) ρ 20 p = 2 * slack M ρ 20 p by
    rw [slack, twice, real_inner_smul_left, slack]] at balance
  rw [crossing, twice, map_smul, ← smul_add, map_smul, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 2)]
  have rescale (x d : ℝ) : (2 * x) ^ 2 / (8 * d) = 2 * (x ^ 2 / (4 * d)) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div, ← mul_div_assoc]
    ring
  rw [rescale]
  linarith only [balance, core p hp]

theorem five_even_decay {M : Lattice →L[ℝ] Lattice} {m b ρ T a : ℝ}
    (_hr : 0 < ρ) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior 5 q = q → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (scale : ∀ p, exterior 5 p = 0 →
      m * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧ ⟪M p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (core : ∀ p, exterior 5 p = 0 →
      ‖exterior 5 (ContinuousLinearMap.adjoint (atAmplitude 20) (M p) + atAmplitude 20 p)‖ ^ 2 /
        (4 * (43 / 75 - ρ)) ≤ slack M ρ 20 p)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  exact (five_even_metric gap hm hm' hb hs outside comm scale core).decay _hr hT ha

theorem five_decay {n : ℕ} {R : Lattice →L[ℝ] Lattice} {t w m b ρ T a : ℝ}
    (ht : 0 < t) (_hr : 0 < ρ) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (cut : ∀ q, exterior 5 q = q → R q = 0)
    (solve : ∀ p, exterior 5 p = 0 → R (p + t • (atAmplitude 20 p - ρ • p)) = p)
    (scale : ∀ p, exterior 5 p = 0 →
      m * ‖p‖ ^ 2 ≤ ⟪cubeMetric 5 n w R p, p⟫_ℝ ∧
      ⟪cubeMetric 5 n w R p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (core : ∀ p, exterior 5 p = 0 →
      w * (‖(step R ^ n) p‖ ^ 2 - ‖(step R ^ n) (checker p)‖ ^ 2) +
        4 * t * (‖crossing 5 (cubeMetric 5 n w R) p‖ ^ 2 / (8 * (43 / 75 - ρ))) ≤
        8 * t * (1 - ρ) * ⟪cubeMetric 5 n w R (checker p), checker p⟫_ℝ)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  refine cube_semigroup_bound hm hm' hb cut scale
    (cube_history_certificate (sub_pos.mpr gap) ht n w cut solve ?_ core) hT ha
  exact shifted_floor ρ

end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.five_even_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.five_even_metric

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.five_even_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.five_even_decay

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.five_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.five_decay
