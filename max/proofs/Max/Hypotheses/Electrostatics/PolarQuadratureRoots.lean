import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring

/-! # Interior zeros of orthogonal polynomials

Removing an interior linear factor toggles its root in a set of nodes. The
nodal polynomial then cancels every sign change, and orthogonality forces
the set to have full cardinality.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial

private theorem fixed_sign (p : ℝ[X])
    (h : ¬ ∃ x ∈ Set.Ioo (-1 : ℝ) 1, p.IsRoot x) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ c * p.eval x := by
  by_cases hn : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x < 0
  · obtain ⟨x, hx, hneg⟩ := hn
    refine ⟨-1, by norm_num, fun y hy => ?_⟩
    rw [neg_one_mul, neg_nonneg]
    by_contra! hpos
    obtain ⟨z, hz, he⟩ := isPreconnected_Ioo.intermediate_value hx hy
      p.continuous.continuousOn (show 0 ∈ Set.Icc (p.eval x) (p.eval y) from ⟨hneg.le, hpos.le⟩)
    exact h ⟨z, hz, he⟩
  · exact ⟨1, one_ne_zero, fun x hx => by
      rw [one_mul]
      exact le_of_not_gt fun he => hn ⟨x, hx, he⟩⟩

private theorem cancel_sign_changes (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ (s : Finset ℝ) (c : ℝ), c ≠ 0 ∧
      (∀ a ∈ s, a ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.IsRoot a) ∧
      ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ (C c * Lagrange.nodal s id * p).eval x := by
  by_cases h : ∃ a ∈ Set.Ioo (-1 : ℝ) 1, p.IsRoot a
  · obtain ⟨a, ha, hroot⟩ := h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
    have hne : q ≠ 0 := by
      intro he
      exact hp (by rw [hq, he, mul_zero])
    obtain ⟨s, c, hc, hs, hsign⟩ := cancel_sign_changes q hne
    have sub (b : ℝ) (hb : b ∈ s) : b ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.IsRoot b := by
      refine ⟨(hs b hb).1, ?_⟩
      rw [hq, IsRoot.def, eval_mul, (hs b hb).2.eq_zero, mul_zero]
    by_cases ha' : a ∈ s
    · refine ⟨s.erase a, c, hc, fun b hb => sub b (Finset.mem_of_mem_erase hb), ?_⟩
      intro x hx
      have eq : C c * Lagrange.nodal (s.erase a) id * p =
          C c * Lagrange.nodal s id * q := by
        rw [hq, Lagrange.nodal_eq_mul_nodal_erase ha', id_eq]
        ring
      rw [eq]
      exact hsign x hx
    · refine ⟨insert a s, c, hc, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨ha, hroot⟩
        · exact sub b hb
      · intro x hx
        have eq : C c * Lagrange.nodal (insert a s) id * p =
            (X - C a)^2 * (C c * Lagrange.nodal s id * q) := by
          rw [hq, Lagrange.nodal_insert_eq_nodal ha', id_eq]
          ring
        rw [eq, eval_mul, eval_pow]
        exact mul_nonneg (sq_nonneg _) (hsign x hx)
  · obtain ⟨c, hc, hsign⟩ := fixed_sign p h
    refine ⟨∅, c, hc, by simp, ?_⟩
    simpa using hsign
termination_by p.natDegree
decreasing_by
  rw [hq, natDegree_mul (X_sub_C_ne_zero a) hne, natDegree_X_sub_C]
  omega

private theorem integral_pos_on_interior (p : ℝ[X]) (hp : p ≠ 0)
    (h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ p.eval x) :
    0 < ∫ x in (-1 : ℝ)..1, p.eval x := by
  have hle : Set.Icc (-1 : ℝ) 1 ⊆ {x | 0 ≤ p.eval x} := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact closure_minimal (fun x hx => h x hx) (isClosed_le continuous_const p.continuous)
  refine intervalIntegral.integral_pos (by norm_num) p.continuous.continuousOn
    (fun _ hx => hle (Set.Ioc_subset_Icc_self hx)) ?_
  by_contra! hn
  apply hp
  exact p.eq_zero_of_infinite_isRoot ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono
    fun x hx => le_antisymm (hn x hx) (hle hx))

/-- Orthogonality to all lower degrees gives a full set of distinct interior roots. -/
theorem orthogonal_roots {p : ℝ[X]} (hp : p ≠ 0)
    (ho : ∀ q : ℝ[X], q.natDegree < p.natDegree → (∫ x in (-1 : ℝ)..1, (q*p).eval x) = 0) :
    p.roots.toFinset.card = p.natDegree ∧
      ∀ a ∈ p.roots.toFinset, a ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨s, c, hc, hs, hsign⟩ := cancel_sign_changes p hp
  have lower : p.natDegree ≤ s.card := by
    by_contra! hlt
    have hpos := integral_pos_on_interior _
      (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) Lagrange.nodal_ne_zero) hp) hsign
    exact hpos.ne' (ho _ (by rw [natDegree_C_mul hc, Lagrange.natDegree_nodal]; exact hlt))
  have sub : s ⊆ p.roots.toFinset := fun a ha =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hs a ha).2)
  have upper := p.roots.toFinset_card_le.trans p.card_roots'
  have he := Finset.eq_of_subset_of_card_le sub (upper.trans lower)
  exact ⟨le_antisymm upper (lower.trans (Finset.card_le_card sub)),
    fun a ha => (hs a (he.symm ▸ ha)).1⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
