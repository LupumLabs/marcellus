import Max.Hypotheses.PolyMax.Exterior
import Max.Hypotheses.PolyMax.WeightGeneric.Span.Outside

/-! # Rational regular strengths for signed configurations

Nonzero total charge excludes escape to infinity, uniformly for nearby
strengths. Each nonzero individual charge excludes approach to its pole.
On the remaining compact set, the regular equilibrium count persists.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics ExteriorStability Filter Topology MeasureTheory

set_option autoImplicit false

section Stability

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → Space} {q : ι → ℝ}

private theorem signed_compact (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i ≠ 0) :
    ∃ K : Set Space, IsCompact K ∧ (∀ x ∈ K, ∀ i, x ≠ p i) ∧
      ∀ᶠ r in 𝓝 q, ∀ x, Equilibrium p r x → x ∈ interior K := by
  obtain ⟨R, _, bound⟩ := exterior_exclusion p mass
  have fix : ContinuousAt (fun r => (p, r)) q := continuousAt_const.prodMk continuousAt_id
  let U := {z : (ι → ℝ) × Space | ¬ Equilibrium p z.1 z.2}
  have excl : ({q} : Set (ι → ℝ)) ×ˢ Set.range p ⊆ interior U := by
    rintro ⟨r, x⟩ ⟨hr, hx⟩
    obtain rfl : r = q := hr
    obtain ⟨i, rfl⟩ := hx
    exact mem_interior_iff_mem_nhds.mpr (eventually_not_equilibrium_near_site hp i (nz i))
  have finite := Set.finite_range p
  obtain ⟨A, B, ha, hb, hq, hs, avoid⟩ :=
    generalized_tube_lemma isCompact_singleton finite.isCompact isOpen_interior excl
  obtain ⟨K, hK, hin, hout⟩ := exists_compact_between
    ((isCompact_closedBall (0 : Space) R).diff hb) finite.isClosed.isOpen_compl
    (fun _ hx h => hx.2 (hs h))
  refine ⟨K, hK, fun x hx i he => hout hx ⟨i, he.symm⟩, ?_⟩
  filter_upwards [ha.mem_nhds (hq rfl), fix.eventually bound] with r hr h x hx
  refine hin ⟨?_, fun hb' => interior_subset (avoid (a := (r,x)) ⟨hr, hb'⟩) hx⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact h x hx

/-- With all strengths and their sum nonzero, the global count is locally
constant in the strengths at a regular configuration of distinct sites. -/
theorem signed_exact_count (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    {x | Equilibrium p q x}.Finite ∧ ∀ᶠ r in 𝓝 q,
      {x | Equilibrium p r x}.Finite ∧
      {x | Equilibrium p r x}.ncard = {x | Equilibrium p q x}.ncard ∧
      ∀ x, Equilibrium p r x → Nondegenerate p r x := by
  obtain ⟨K, hK, away, capture⟩ := signed_compact hp nz mass
  have identify : ∀ᶠ r in 𝓝 q, zeros K (field p r) = {x | Equilibrium p r x} := by
    filter_upwards [capture] with r hr
    ext x
    exact ⟨fun h => ⟨away x h.1, h.2⟩, fun h => ⟨interior_subset (hr x h), h.2⟩⟩
  have hd : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry (field p)) (q, x) :=
    fun x h => contDiffAt_uncurry_field (away x h)
  have interior_zero : ∀ x ∈ zeros K (field p q), x ∈ interior K := by
    rw [identify.self_of_nhds]
    exact capture.self_of_nhds
  have hc := exact_count hK (fun x hx => (hd x hx).continuousAt) interior_zero
    (fun x h => hd x h.1) (fun x h => (reg x ⟨away x h.1, h.2⟩).2)
  rw [identify.self_of_nhds] at hc
  refine ⟨hc.1, ?_⟩
  filter_upwards [identify, hc.2] with r hr h
  rw [hr] at h
  exact ⟨h.1, h.2.1, fun x hx => ⟨hx, (h.2.2 x hx).2⟩⟩

/-- Rational approximation preserves the exact equilibrium count and
global regularity. The sites may lie in a proper affine subspace. -/
theorem frequently_rational_signed_same_count (hp : Function.Injective p)
    (nz : ∀ i, q i ≠ 0) (mass : ∑ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ᶠ r in 𝓝 q, (∃ w : ι → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, r i ≠ 0) ∧ (∑ i, r i) ≠ 0 ∧ {x | Equilibrium p r x}.Finite ∧
      {x | Equilibrium p r x}.ncard = {x | Equilibrium p q x}.ncard ∧
      ∀ x, Equilibrium p r x → Nondegenerate p r x := by
  have dense : DenseRange (fun (w : ι → ℚ) i => (w i : ℝ)) :=
    DenseRange.piMap (f := fun _ : ι => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  have nonzero : ∀ᶠ r in 𝓝 q, ∀ i, r i ≠ 0 := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually_ne (nz i)
  have total : Continuous (fun r : ι → ℝ => ∑ i, r i) := by fun_prop
  exact (mem_closure_iff_frequently.mp (dense q)).and_eventually
    (nonzero.and ((total.continuousAt.eventually_ne mass).and (signed_exact_count hp nz mass reg).2))

end Stability

variable {n : ℕ}

/-- Rational strengths with nonzero entries and nonzero total mass,
having only finitely many equilibria, all regular, are dense at every
signed weight vector on fixed distinct noncollinear sites. -/
theorem frequently_regular_signed_of_noncollinear [NeZero n] {p : Fin n → Space}
    (span : ¬ Collinear ℝ (Set.range p))
    (hp : Function.Injective p) (q : Fin n → ℝ) :
    ∃ᶠ r in 𝓝 q, (∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, r i ≠ 0) ∧ (∑ i, r i) ≠ 0 ∧ {x | Equilibrium p r x}.Finite ∧
      ∀ x, Equilibrium p r x → Nondegenerate p r x := by
  have good := ae_nonzero_weights.and (ae_regular_weights_of_noncollinear span)
  rw [← frequently_frequently_nhds]
  refine (mem_closure_iff_frequently.mp (Measure.dense_of_ae good q)).mono ?_
  rintro r ⟨⟨nz, mass⟩, reg⟩
  refine (frequently_rational_signed_same_count hp nz mass reg).mono ?_
  rintro t ⟨rat, nt, mt, fin, _, rt⟩
  exact ⟨rat, nt, mt, fin, rt⟩

/-- Rational strengths with nonzero entries and nonzero total mass,
having only finitely many equilibria, all regular, are dense at every
signed weight vector on fixed distinct spanning sites. -/
theorem frequently_regular_signed_weights [NeZero n] {p : Fin n → Space}
    (span : ¬ Coplanar ℝ (Set.range p))
    (hp : Function.Injective p) (q : Fin n → ℝ) :
    ∃ᶠ r in 𝓝 q, (∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, r i ≠ 0) ∧ (∑ i, r i) ≠ 0 ∧ {x | Equilibrium p r x}.Finite ∧
      ∀ x, Equilibrium p r x → Nondegenerate p r x :=
  frequently_regular_signed_of_noncollinear (fun h => span h.coplanar) hp q

end Max.Hypotheses.PolyMax
