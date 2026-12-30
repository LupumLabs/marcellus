import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Basic
import Max.Hypotheses.PolyMax.Exterior
import Max.Hypotheses.PolyMax.NeutralStability

/-! # Distinct sites and a common outer radius during a split -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space}

theorem split_sum (q : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ j, split q i t j = ∑ j, q j := by
  simp only [split, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, balanced, Pi.sub_apply, Finset.sum_sub_distrib]
  simp [Pi.single_apply, Fin.sum_univ_succ]

theorem split_moment (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ j, split q i t j • duplicate p i j = ∑ j, q j • p j := by
  simp only [split, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
    smul_eq_mul, mul_smul, ← Finset.smul_sum, balanced, Pi.sub_apply, sub_smul,
    Finset.sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul]
  simp [duplicate, Fin.sum_univ_succ]

theorem shift_injective (hp : Function.Injective p) (i : Fin n) (he : ‖e‖ = 1) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), Function.Injective (shift p i e s) := by
  have sep : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ j, p i + s • e ≠ p j := by
    refine eventually_all.mpr fun j => ?_
    by_cases ne : i = j
    · subst j
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      exact fun eq => (smul_ne_zero hs (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)))
        (add_eq_left.mp eq)
    have h : Continuous fun s : ℝ => p i + s • e := by fun_prop
    exact (h.continuousAt.eventually_ne (x := 0) (by simpa using hp.ne ne)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [sep] with s hs
  exact Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => hs j hj.symm,hp⟩

theorem split_active (hq : ∀ j, q j ≠ 0) (i : Fin n) :
    ∀ᶠ t in atTop, ∀ j, split q i t j ≠ 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop (q i)] with t ht hi
  refine Fin.cases (by simpa using ht.ne') fun j => ?_
  rcases eq_or_ne j i with rfl|ne
  · rw [split_succ_self]
    exact sub_ne_zero.mpr hi.ne
  · rw [split_succ_of_ne q t ne]
    exact hq j

private theorem outer [NeZero n]
    (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ u in 𝓝 p, ∀ x, Equilibrium u q x → ‖x‖ ≤ R := by
  by_cases h : ∑ j, q j = 0
  · exact neutral_exclusion h (mass.resolve_left (not_not.mpr h))
  obtain ⟨R,pos,bound⟩ := exterior_exclusion p h
  have fixed : ContinuousAt (fun u => (u,q)) p := continuousAt_id.prodMk continuousAt_const
  exact ⟨R,pos,fixed.eventually bound⟩

theorem old_finite (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) (i : Fin n) :
    {x | Equilibrium p q x}.Finite := by
  letI : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  obtain ⟨_,_,bound⟩ := outer mass
  exact (site_stability_of_bound hp hq bound reg).1

theorem split_outer (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0)
    (i : Fin n) (e : Space) (t : ℝ) :
    ∃ R : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      Equilibrium (shift p i e s) (split q i t) x → ‖x‖ ≤ R := by
  obtain ⟨R,_,bound⟩ := outer (p := duplicate p i) (q := split q i t)
    (by rw [split_sum, split_moment]; exact mass)
  exact ⟨R,(shift_tendsto p i e).eventually bound⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
