import Max.Hypotheses.PolyMax.Meridian.Balance
import Max.Hypotheses.PolyMax.Meridian.Persistence

/-! # The off-axis count without genericity assumptions

The full regular count includes the axis. Any finite set of off-axis
zeros survives in disjoint neighborhoods on passage to generic strengths.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ} {x : ℝ × ℝ}

private theorem single (act : ∃ i, q i ≠ 0) [Subsingleton (Fin n)] (off : x.2 ≠ 0) :
    force a q x ≠ 0 := by
  obtain ⟨i, hi⟩ := act
  intro z
  have h := force_second a q x
  have one : total a q x = weight (axis ∘ a) q (plane x) i :=
    sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => (ne (Subsingleton.elim j i)).elim)
  rw [z, one] at h
  exact mul_ne_zero (div_ne_zero hi (pow_ne_zero _ (dist_ne_zero.mpr
    (Persistence.away (a := a) off i)))) off h.symm

/-- Fewer than n meridian points off the axis. In particular the number
of distinct equilibrium circles is at most ⌊(n−1)/2⌋. -/
theorem count {m : ℕ} (a q : Fin m → ℝ) (ha : Function.Injective a) (act : ∃ i, q i ≠ 0)
    (T : Finset (ℝ × ℝ)) (zeros : ∀ x ∈ T, x.2 ≠ 0 ∧ force a q x = 0) : T.card < m := by
  classical
  haveI : NeZero m := ⟨Nat.ne_of_gt (Fin.pos act.choose)⟩
  cases subsingleton_or_nontrivial (Fin m) with
  | inl hs =>
    have empty : T = ∅ := eq_empty_iff_forall_notMem.mpr fun x h =>
      single (a := a) act (zeros x h).1 (zeros x h).2
    rw [empty, card_empty]
    exact Fin.pos act.choose
  | inr hn =>
    obtain ⟨V, near, dis⟩ := T.finite_toSet.t2_separation
    have stable : ∀ᶠ t in 𝓝 q, ∀ x ∈ T,
        ∃ y ∈ V x, Equilibrium (axis ∘ a) t (plane y) := by
      refine (eventually_all_finset T).mpr fun x hx => ?_
      obtain ⟨off,zero⟩ := zeros x hx
      have U : V x ∩ {y | y.2 ≠ (0:ℝ)} ∈ 𝓝 x :=
        inter_mem ((near x).2.mem_nhds (near x).1) (continuousAt_snd.eventually_ne off)
      filter_upwards [persists ha act off zero U] with t h
      obtain ⟨y,⟨hy,nz⟩,z⟩ := h
      exact ⟨y,hy,Persistence.equilibrium nz z⟩
    obtain ⟨t,⟨⟨nz,mass⟩,reg⟩,pick⟩ := ((frequently_regular ha q).and_eventually stable).exists
    obtain ⟨B, mem, card⟩ := regular_count ha nz mass reg
    choose! f inside root using pick
    have le : T.card ≤ B.card := by
      refine card_le_card_of_injOn f (fun x hx => (mem _).mpr (root x hx)) ?_
      intro x hx y hy eq
      by_contra ne
      exact Set.disjoint_left.mp (dis hx hy ne) (inside x hx) (eq.symm ▸ inside y hy)
    omega

end
end Max.Hypotheses.PolyMax.Meridian
