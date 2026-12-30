import Max.Hypotheses.PolyMax.Conditioned.Barrier
import Max.Hypotheses.PolyMax.Conditioned.Components.Patch

/-! # A normalized-field component separates a conditioned root

On the comparison sphere, the nearest distance at the boundary is at
most twice the nearest distance at the centre. This costs one extra bit
over the barrier measured at the centre's distance. The argument uses
connectedness and applies to the entire component even if it meets
other regions where derivative control has been lost.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Barrier

open Electrostatics Conditioned Set

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {τ : ℝ}

/-- Test the actual relative field with its nearest distance taken at y. -/
theorem boundary (h : SlopeResolved p q L x) (active : ∃ j, q j ≠ 0)
    (fine : τ ≤ ((2 : ℝ) ^ (2 * L + 17))⁻¹) {i : Fin n}
    (low : ∀ j, dist x (p i) ≤ dist x (p j))
    (edge : dist x y = radius L (dist x (p i))) : y ∉ smallField p q τ := by
  intro hy
  let r := dist x (p i)
  have hp : 0 < r := dist_pos.mpr (h.root.1 i)
  have near : radius L r ≤ r := div_le_self hp.le (one_le_pow₀ (by norm_num))
  have upper : dist y (p i) ≤ 2 * r := by
    refine (dist_triangle y x (p i)).trans ?_
    rw [dist_comm y x, edge, two_mul]
    exact add_le_add_left near _
  have hs := slope_pos active hy.1
  have distance : scale p q y ≤ 2 * r * Conditioned.slope p q y := by
    rw [scale_eq]
    exact mul_le_mul_of_nonneg_right
      ((Finset.inf'_le _ (Finset.mem_univ i)).trans upper) hs.le
  have nonneg : 0 ≤ scale p q y := by
    rw [scale_eq]
    exact mul_nonneg (Finset.le_inf' _ _ fun _ _ => dist_nonneg) hs.le
  have barrier := h.barrier active ⟨i, rfl⟩ low edge
  refine hy.2.not_ge ((mul_le_mul fine distance nonneg (by positivity)).trans ?_)
  rw [show 2 * L + 17 = 2 * L + 16 + 1 by omega, pow_succ]
  refine le_trans (le_of_eq ?_) barrier
  dsimp [r]
  field_simp

theorem root_mem (active : ∃ j, q j ≠ 0) (root : Equilibrium p q x) (pos : 0 < τ) :
    x ∈ smallField p q τ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
  refine ⟨root.1, ?_⟩
  rw [root.2, norm_zero, scale_eq, hi]
  exact mul_pos pos (mul_pos (dist_pos.mpr (root.1 i)) (slope_pos active root.1))

/-- A second equilibrium in this component must be the centre itself.
Only the centre needs a derivative estimate. -/
theorem isolated (h : SlopeResolved p q L x) (active : ∃ j, q j ≠ 0)
    (pos : 0 < τ) (fine : τ ≤ ((2 : ℝ) ^ (2 * L + 17))⁻¹)
    (same : y ∈ connectedComponentIn (smallField p q τ) x) (root : Equilibrium p q y) :
    y = x := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image Finset.univ (fun j => dist x (p j)) Finset.univ_nonempty
  have low (j) := hi j (Finset.mem_univ j)
  have centre := mem_connectedComponentIn (root_mem active h.root pos)
  have hr := radius_pos (L := L) (dist_pos.mpr (h.root.1 i))
  have short : dist x y < radius L (dist x (p i)) := by
    by_contra! far
    have cont : Continuous (fun z => dist x z) := continuous_const.dist continuous_id
    obtain ⟨z, hz, hit⟩ := isPreconnected_connectedComponentIn.intermediate_value
      centre same cont.continuousOn (show radius L (dist x (p i)) ∈ Icc (dist x x) (dist x y)
        from ⟨by rw [dist_self]; exact hr.le, far⟩)
    exact boundary h active fine low hit (connectedComponentIn_subset _ _ hz)
  exact h.exclusion active ⟨i, rfl⟩ low (by linarith only [short, hr]) root.2

theorem separated (active : ∃ j, q j ≠ 0) (pos : 0 < τ)
    (fine : τ ≤ ((2 : ℝ) ^ (2 * L + 17))⁻¹)
    (gain : ∀ x, Equilibrium p q x → SlopeResolved p q L x) :
    InjOn (connectedComponentIn (smallField p q τ)) {x | Equilibrium p q x} := by
  intro x hx y hy eq
  apply Eq.symm
  apply isolated (gain x hx) active pos fine _ hy
  rw [eq]
  exact mem_connectedComponentIn (root_mem active hy pos)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.Barrier
