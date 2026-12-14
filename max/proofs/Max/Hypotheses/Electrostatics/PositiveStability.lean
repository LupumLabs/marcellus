import Max.Hypotheses.Electrostatics.ExteriorStability
import Max.Hypotheses.Electrostatics.PositiveLocalization

/-! # Exact stability for fixed positive sources

A compact pole-free neighborhood captures all nearby equilibria.
Intersecting it with a closed region allows a singular cluster outside
that region, provided no limiting equilibrium lies on its boundary.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
open ExteriorStability
open scoped Topology

variable {ι V : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {p : ι → V} {q : ι → ℝ}

/-- The full count in a closed region is locally constant at regular
configurations with no equilibria on its boundary. -/
theorem positive_exact_count_on_closed (distinct : Function.Injective p)
    (positive : ∀ i, 0 < q i) {S : Set V} (closed : IsClosed S)
    (inside : ∀ x ∈ S, Equilibrium p q x → x ∈ interior S)
    (regular : ∀ x ∈ S, Equilibrium p q x → Nondegenerate p q x) :
    {x ∈ S | Equilibrium p q x}.Finite ∧ ∀ᶠ r in 𝓝 q,
      {x ∈ S | Equilibrium p r x}.Finite ∧
      {x ∈ S | Equilibrium p r x}.ncard = {x ∈ S | Equilibrium p q x}.ncard ∧
      ∀ x ∈ S, Equilibrium p r x → x ∈ interior S ∧ Nondegenerate p r x := by
  haveI := FiniteDimensional.complete ℝ V
  obtain ⟨K, hK, away, capture⟩ := exists_compact_equilibrium_neighborhood distinct positive
  have identify : ∀ᶠ r in 𝓝 q, zeros (K ∩ S) (field p r) = {x ∈ S | Equilibrium p r x} := by
    filter_upwards [capture] with r hr
    ext x
    exact ⟨fun h => ⟨h.1.2, away x h.1.1, h.2⟩,
      fun h => ⟨⟨interior_subset (hr x h.2), h.1⟩, h.2.2⟩⟩
  have hi : ∀ x ∈ zeros (K ∩ S) (field p q), x ∈ interior (K ∩ S) := by
    rw [identify.self_of_nhds, interior_inter]
    exact fun x h => ⟨capture.self_of_nhds x h.2, inside x h.1 h.2⟩
  have hd : ∀ x ∈ K ∩ S, ContDiffAt ℝ 1 (Function.uncurry (field p)) (q, x) :=
    fun x h => contDiffAt_uncurry_field (away x h.1)
  have hc := exact_count (hK.inter_right closed) (fun x hx => (hd x hx).continuousAt)
    hi (fun x h => hd x h.1) (fun x h => (regular x h.1.2 ⟨away x h.1.1, h.2⟩).2)
  rw [identify.self_of_nhds] at hc
  refine ⟨hc.1, ?_⟩
  filter_upwards [identify, hc.2] with r hr h
  rw [hr, interior_inter] at h
  refine ⟨h.1, h.2.1, fun x hx he => ?_⟩
  have hx' := h.2.2 x ⟨hx, he⟩
  exact ⟨hx'.1.2, he, hx'.2⟩

/-- For fixed sites, the global count is locally constant at any positive
configuration whose equilibria are all nondegenerate. -/
theorem positive_exact_count (distinct : Function.Injective p)
    (positive : ∀ i, 0 < q i) (regular : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    {x | Equilibrium p q x}.Finite ∧ ∀ᶠ r in 𝓝 q,
      {x | Equilibrium p r x}.Finite ∧
      {x | Equilibrium p r x}.ncard = {x | Equilibrium p q x}.ncard ∧
      ∀ x, Equilibrium p r x → Nondegenerate p r x := by
  simpa only [Set.mem_univ, interior_univ, true_and, forall_const] using
    positive_exact_count_on_closed distinct positive isClosed_univ
      (fun _ _ _ => by simp) (fun x _ => regular x)

end Max.Hypotheses.Electrostatics
