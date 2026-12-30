import Max.Hypotheses.PolyMax.NeutralStability.Infinity
import Max.Hypotheses.Electrostatics.ExteriorStability

/-! # Global count stability under motion of neutral sites

Nonzero charges exclude equilibria near the moving sites. Given a uniform
outer radius, this yields a compact set on which the regular branches
account for every equilibrium. A nonzero dipole supplies the outer radius
for fixed neutral strengths.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics ExteriorStability Filter Topology

set_option autoImplicit false

variable {N : ℕ} {p : Fin N → Space} {q : Fin N → ℝ} {x : Space}

private theorem partial_smooth (q : Fin N → ℝ) {s : Finset (Fin N)}
    (away : ∀ i ∈ s, x ≠ p i) :
    ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space =>
      ∑ i ∈ s, weight z.1 q z.2 i • (z.2 - z.1 i)) (p,x) := by
  apply ContDiffAt.sum
  intro i hi
  have site : ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space => z.1 i) (p,x) := by fun_prop
  exact (contDiffAt_const.div ((contDiffAt_snd.dist ℝ site (away i hi)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i hi)))).smul (contDiffAt_snd.sub site)

/-- Joint regularity in the sites and observation point, off the poles. -/
theorem contDiffAt_site_field (q : Fin N → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space => field z.1 q z.2) (p,x) :=
  partial_smooth q (s := Finset.univ) fun i _ => away i

private theorem near_pole (hp : Function.Injective p) (i : Fin N) (nz : q i ≠ 0) :
    ∀ᶠ z : (Fin N → Space) × Space in 𝓝 (p,p i), ¬ Equilibrium z.1 q z.2 := by
  let rest (z : (Fin N → Space) × Space) :=
    ∑ j ∈ Finset.univ.erase i, weight z.1 q z.2 j • (z.2 - z.1 j)
  have hc : ContinuousAt rest (p,p i) :=
    (partial_smooth q (s := Finset.univ.erase i)
      (fun j hj => hp.ne (Finset.mem_erase.mp hj).1.symm)).continuousAt
  have hd : Continuous (fun z : (Fin N → Space) × Space => dist z.2 (z.1 i)) := by fun_prop
  have small := ((hd.continuousAt.pow 2).mul hc.norm).eventually
    (gt_mem_nhds (by simpa using norm_pos_iff.mpr nz :
      dist (p i) (p i)^2 * ‖rest (p,p i)‖ < ‖q i‖))
  filter_upwards [small] with z hz he
  have eq : weight z.1 q z.2 i • (z.2 - z.1 i) + rest z = 0 :=
    (Finset.univ.add_sum_erase _ (Finset.mem_univ i)).trans he.2
  apply hz.ne
  rw [Pi.mul_apply, eq_neg_of_add_eq_zero_right eq, norm_neg, norm_smul, ← dist_eq_norm,
    weight, norm_div, norm_pow, Real.norm_of_nonneg dist_nonneg]
  have ne := dist_ne_zero.mpr (he.1 i)
  field_simp

/-- A common outer radius gives uniform capture away from all moving sites. -/
theorem site_capture_of_bound (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0) {R : ℝ}
    (bound : ∀ᶠ u in 𝓝 p, ∀ x, Equilibrium u q x → ‖x‖ ≤ R) :
    ∃ K : Set Space, IsCompact K ∧ ∀ᶠ u in 𝓝 p,
      (∀ x ∈ K, ∀ i, x ≠ u i) ∧ ∀ x, Equilibrium u q x → x ∈ interior K := by
  let U := {z : (Fin N → Space) × Space | ¬ Equilibrium z.1 q z.2}
  have excl : ({p} : Set (Fin N → Space)) ×ˢ Set.range p ⊆ interior U := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    obtain rfl : u = p := hu
    obtain ⟨i,rfl⟩ := hx
    exact mem_interior_iff_mem_nhds.mpr (near_pole hp i (nz i))
  have finite := Set.finite_range p
  obtain ⟨A,B,ha,hb,hp',hs,avoid⟩ :=
    generalized_tube_lemma isCompact_singleton finite.isCompact isOpen_interior excl
  obtain ⟨K,hK,hin,hout⟩ := exists_compact_between
    ((isCompact_closedBall (0 : Space) R).diff hb) finite.isClosed.isOpen_compl
    (fun _ hx h => hx.2 (hs h))
  have away : ∀ᶠ u in 𝓝 p, ∀ i, u i ∉ K := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually
      (hK.isClosed.isOpen_compl.mem_nhds (fun h => hout h (Set.mem_range_self i)))
  refine ⟨K, hK, ?_⟩
  filter_upwards [ha.mem_nhds (hp' rfl), bound, away] with u hu h off
  refine ⟨fun x hx i e => off i (e ▸ hx), fun x hx => hin ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact h x hx
  exact fun hb' => interior_subset (avoid (a := (u,x)) ⟨hu,hb'⟩) hx

/-- A uniform outer radius promotes persistence of regular branches to
local constancy of the full count for moving sites. -/
theorem site_stability_of_bound (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0) {R : ℝ}
    (bound : ∀ᶠ u in 𝓝 p, ∀ x, Equilibrium u q x → ‖x‖ ≤ R)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    {x | Equilibrium p q x}.Finite ∧ ∀ᶠ u in 𝓝 p,
      {x | Equilibrium u q x}.Finite ∧
      {x | Equilibrium u q x}.ncard = {x | Equilibrium p q x}.ncard ∧
      ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  obtain ⟨K, hK, near⟩ := site_capture_of_bound hp nz bound
  obtain ⟨away, inside⟩ := near.self_of_nhds
  have identify : ∀ᶠ u in 𝓝 p, zeros K (field u q) = {x | Equilibrium u q x} := by
    filter_upwards [near] with u h
    ext x
    exact ⟨fun e => ⟨h.1 x e.1, e.2⟩, fun e => ⟨interior_subset (h.2 x e), e.2⟩⟩
  have hi : ∀ x ∈ zeros K (field p q), x ∈ interior K := by
    rw [identify.self_of_nhds]
    exact inside
  have hd : ∀ x ∈ K, ContDiffAt ℝ 1
      (Function.uncurry (fun u => field u q)) (p,x) :=
    fun x hx => contDiffAt_site_field q (away x hx)
  have hc := exact_count hK (fun x hx => (hd x hx).continuousAt) hi
    (fun x h => hd x h.1) (fun x h => (reg x ⟨away x h.1, h.2⟩).2)
  rw [identify.self_of_nhds] at hc
  refine ⟨hc.1, ?_⟩
  filter_upwards [identify,hc.2] with u hu h
  rw [hu] at h
  exact ⟨h.1, h.2.1, fun x hx => ⟨hx, (h.2.2 x hx).2⟩⟩

/-- Regular neutral configurations with nonzero dipole have locally
constant finite equilibrium count under perturbations of all sites. -/
theorem neutral_stability (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i = 0) (dip : (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    {x | Equilibrium p q x}.Finite ∧ ∀ᶠ u in 𝓝 p,
      {x | Equilibrium u q x}.Finite ∧
      {x | Equilibrium u q x}.ncard = {x | Equilibrium p q x}.ncard ∧
      ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  obtain ⟨_, _, bound⟩ := neutral_exclusion mass dip
  exact site_stability_of_bound hp nz bound reg

end Max.Hypotheses.PolyMax
