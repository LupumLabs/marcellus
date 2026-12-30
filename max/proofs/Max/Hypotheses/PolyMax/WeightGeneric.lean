import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.WeightGeneric.Chart
import Max.Hypotheses.Electrostatics.PositiveStability
import Max.Hypotheses.PolyMax.Parametric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Generic strengths on fixed spanning sites

Apply the equal-dimensional critical-value theorem to a single endomorphism
of the weight space. The sites stay fixed. The measure statement permits
repetitions, arbitrary signs and equilibria of vanishing total inverse-cube
weight. For distinct sites, positive regular weights also admit rational
approximations preserving the full equilibrium count.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics WeightChart Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

/-- At a fixed spanning configuration, almost every choice of strengths
makes every physical equilibrium regular. -/
theorem ae_regular_weights_of_span {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {p : ι → V}
    (span : affineSpan ℝ (Set.range p) = ⊤) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → Nondegenerate p q x := by
  obtain ⟨L, hL⟩ := section_exists span
  let f := decode p L
  refine ae_iff.mpr (measure_mono_null ?_ (Parametric.critical_image volume f))
  intro q hq
  by_contra h
  apply hq
  intro x hx
  refine nondegenerate hL hx ?_
  by_contra hn
  exact h ⟨encode p L q x, ⟨diff_decode hL q hx.1, hn⟩, decode_at_root hL hx⟩

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem ae_nonzero (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (ne : L 1 ≠ 0) :
    ∀ᵐ r ∂volume, L r ≠ 0 := by
  have proper : L.ker ≠ ⊤ := by
    intro e
    exact ne (LinearMap.mem_ker.mp (e ▸ Submodule.mem_top))
  exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume _ proper)

/-- All charges and their sum are nonzero outside finitely many hyperplanes. -/
theorem ae_nonzero_weights [NeZero n] :
    ∀ᵐ r : Fin n → ℝ ∂volume, (∀ i, r i ≠ 0) ∧ ∑ i, r i ≠ 0 := by
  have entries : ∀ᵐ r : Fin n → ℝ ∂volume, ∀ i, r i ≠ 0 :=
    ae_all_iff.mpr fun i => ae_nonzero (LinearMap.proj i) one_ne_zero
  have total : ∀ᵐ r : Fin n → ℝ ∂volume, ∑ i, r i ≠ 0 := by
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have ne : L 1 ≠ 0 := by simp [L, LinearMap.sum_apply, NeZero.ne n]
    simpa only [L, LinearMap.sum_apply, LinearMap.proj_apply] using ae_nonzero L ne
  exact entries.and total

theorem ae_regular_weights (span : ¬ Coplanar ℝ (Set.range p)) :
    ∀ᵐ q : Fin n → ℝ, ∀ x, Equilibrium p q x → Nondegenerate p q x := by
  apply ae_regular_weights_of_span
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Space Space]
  by_contra h
  have lt := Submodule.finrank_lt h
  rw [show Module.finrank ℝ Space = 3 by simp [Space]] at lt
  exact span (coplanar_iff_finrank_le_two.mpr (by omega))

theorem frequently_regular_weights (span : ¬ Coplanar ℝ (Set.range p)) (q : Fin n → ℝ) :
    ∃ᶠ r in 𝓝 q, ∀ x, Equilibrium p r x → Nondegenerate p r x :=
  mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_regular_weights span) q)

private theorem eventually_positive (pos : ∀ i, 0 < q i) :
    ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (pos i))

/-- At a regular positive configuration one can rationalize the strengths
without changing the global count. This step permits coplanar sites. -/
theorem frequently_rational_same_count [NeZero n] (hp : Function.Injective p)
    (pos : ∀ i, 0 < q i) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ᶠ r in 𝓝 q, (∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, 0 < r i) ∧ {x | Equilibrium p r x}.Finite ∧
      {x | Equilibrium p r x}.ncard = {x | Equilibrium p q x}.ncard ∧
      ∀ x, Equilibrium p r x → Nondegenerate p r x := by
  have dense : DenseRange (fun (w : Fin n → ℚ) i => (w i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin n => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  exact (mem_closure_iff_frequently.mp (dense q)).and_eventually
    ((eventually_positive pos).and (positive_exact_count hp pos reg).2)

/-- Rational positive globally regular weights are dense among positive
weights for distinct noncoplanar sites. The initial zeros may be singular. -/
theorem frequently_regular_rational_weights [NeZero n] (span : ¬ Coplanar ℝ (Set.range p))
    (hp : Function.Injective p) (pos : ∀ i, 0 < q i) :
    ∃ᶠ r in 𝓝 q, (∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, 0 < r i) ∧ {x | Equilibrium p r x}.Finite ∧
      ∀ x, Equilibrium p r x → Nondegenerate p r x := by
  rw [← frequently_frequently_nhds]
  refine ((frequently_regular_weights span q).and_eventually (eventually_positive pos)).mono ?_
  intro r hr
  exact (frequently_rational_same_count hp hr.2 hr.1).mono fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

end
end Max.Hypotheses.PolyMax
