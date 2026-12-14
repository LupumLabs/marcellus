import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-! # Uniform localization for positive charges

The convex hull confines equilibria at infinity. At a pole, multiplying
the norm of the other terms by the squared distance gives a continuous
quantity that vanishes there and equals the charge magnitude at a zero.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section
open scoped Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {p : ι → V} {q : ι → ℝ} {x : V}

theorem Equilibrium.mem_convexHull [Nonempty ι] (h : Equilibrium p q x)
    (positive : ∀ i, 0 < q i) : x ∈ convexHull ℝ (Set.range p) := by
  have hw : ∀ i, 0 < weight p q x i := fun i =>
    div_pos (positive i) (pow_pos (dist_pos.mpr (h.1 i)) 3)
  have hs := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hc := Finset.univ.centerMass_mem_convexHull (fun i _ => (hw i).le)
    hs (fun i _ => Set.mem_range_self (f := p) i)
  have hz := h.2
  rw [field_eq, sub_eq_zero] at hz
  rwa [Finset.centerMass, ← hz, inv_smul_smul₀ hs.ne'] at hc

private theorem contDiffAt_partial_field {s : Finset ι} (away : ∀ i ∈ s, x ≠ p i) :
    ContDiffAt ℝ 1 (fun z : (ι → ℝ) × V =>
      ∑ i ∈ s, weight p z.1 z.2 i • (z.2 - p i)) (q, x) := by
  apply ContDiffAt.sum
  intro i hi
  have hd := dist_pos.mpr (away i hi)
  exact (((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt.div
    ((contDiff_snd.contDiffAt.dist ℝ contDiffAt_const (away i hi)).pow 3)
    (pow_ne_zero 3 hd.ne')).smul (contDiff_snd.contDiffAt.sub contDiffAt_const)

theorem contDiffAt_uncurry_field (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (Function.uncurry (field p)) (q, x) :=
  contDiffAt_partial_field (s := Finset.univ) fun i _ => away i

theorem eventually_not_equilibrium_near_site (distinct : Function.Injective p) (i : ι)
    (nonzero : q i ≠ 0) :
    ∀ᶠ z : (ι → ℝ) × V in 𝓝 (q, p i), ¬ Equilibrium p z.1 z.2 := by
  classical
  let rest := fun z : (ι → ℝ) × V =>
    ∑ j ∈ Finset.univ.erase i, weight p z.1 z.2 j • (z.2 - p j)
  have hc : ContinuousAt rest (q, p i) :=
    (contDiffAt_partial_field (s := Finset.univ.erase i) (q := q)
      (fun j hj => distinct.ne (Finset.mem_erase.mp hj).1.symm)).continuousAt
  have hd : Continuous fun z : (ι → ℝ) × V => dist z.2 (p i) :=
    continuous_snd.dist continuous_const
  have hq : Continuous fun z : (ι → ℝ) × V => ‖z.1 i‖ :=
    ((continuous_apply i).comp continuous_fst).norm
  have hlt := ((hd.continuousAt.pow 2).mul hc.norm).eventually_lt hq.continuousAt
    (by simpa using norm_pos_iff.mpr nonzero)
  filter_upwards [hlt] with z hz he
  have heq : weight p z.1 z.2 i • (z.2 - p i) + rest z = 0 :=
    (Finset.univ.add_sum_erase _ (Finset.mem_univ i)).trans he.2
  apply hz.ne
  rw [Pi.mul_apply, eq_neg_of_add_eq_zero_right heq, norm_neg, norm_smul, ← dist_eq_norm,
    weight, norm_div, norm_pow, Real.norm_of_nonneg dist_nonneg]
  have hne := (dist_pos.mpr (he.1 i)).ne'
  field_simp

/-- One compact pole-free neighborhood contains every equilibrium for all
sufficiently close strengths, with no regularity assumption on the zeros. -/
theorem exists_compact_equilibrium_neighborhood [Nonempty ι] [FiniteDimensional ℝ V]
    (distinct : Function.Injective p) (positive : ∀ i, 0 < q i) :
    ∃ K : Set V, IsCompact K ∧ (∀ x ∈ K, ∀ i, x ≠ p i) ∧
      ∀ᶠ q' in 𝓝 q, ∀ x, Equilibrium p q' x → x ∈ interior K := by
  let U := {z : (ι → ℝ) × V | ¬ Equilibrium p z.1 z.2}
  have hU : ({q} : Set (ι → ℝ)) ×ˢ Set.range p ⊆ interior U := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    obtain rfl : r = q := hr
    obtain ⟨i, rfl⟩ := hy
    exact mem_interior_iff_mem_nhds.mpr
      (eventually_not_equilibrium_near_site distinct i (positive i).ne')
  have hp := Set.finite_range p
  obtain ⟨A, B, ha, hb, hq, hs, hab⟩ :=
    generalized_tube_lemma isCompact_singleton hp.isCompact isOpen_interior hU
  obtain ⟨K, hK, hin, hout⟩ := exists_compact_between
    ((hp.isCompact_convexHull ℝ).diff hb) hp.isClosed.isOpen_compl
    (fun _ hx h => hx.2 (hs h))
  refine ⟨K, hK, fun y hy i he => hout hy ⟨i, he.symm⟩, ?_⟩
  have hpos : ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i :=
    Filter.eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (lt_mem_nhds (positive i))
  filter_upwards [ha.mem_nhds (hq rfl), hpos] with r hr hpos y he
  exact hin ⟨he.mem_convexHull hpos, fun hy =>
    interior_subset (hab (a := (r, y)) ⟨hr, hy⟩) he⟩

end
end Max.Hypotheses.Electrostatics
