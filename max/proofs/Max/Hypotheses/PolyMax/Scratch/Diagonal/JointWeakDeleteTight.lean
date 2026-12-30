import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLess

/-! # One matching works at every strictly enlarged comparison level

Even a tie of the two strengths in absolute value needs no spatial
exception. Both endpoints stay in the same component defined using
the exact full transfer, for every factor strictly greater than one.
No statement about an open component at factor one is implicit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTight

open Electrostatics Challenge Filter Set Topology
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteAdjust JointWeakDeleteTips
open JointWeakDeleteFit JointWeakDeleteRefine JointWeakDeleteIndex JointWeakDeletePartition
open JointWeakDeletePairs
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {t u : ℝ} {x y : Space}

def Tight (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x y : Space) :=
  ∀ t > 1, y ∈ connectedComponentIn (zone p q (merge q i j) t) x

theorem more (p : Fin n → Space) (q Q : Fin n → ℝ) (le : t ≤ u) :
    zone p q Q t ⊆ zone p q Q u := fun _ h =>
  ⟨h.1,sub_neg.mpr ((sub_neg.mp h.2).trans_le
    (mul_le_mul_of_nonneg_right le (norm_nonneg _)))⟩

theorem fix (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :
    ∃ t > 1, ∀ x ∈ T, ∀ y ∈ T,
      y ∈ connectedComponentIn (zone p q (merge q i j) t) x → Tight p q i j x y := by
  have fine : ∀ᶠ t in 𝓝 (1:ℝ), ∀ x ∈ T, ∀ y ∈ T,
      y ∈ connectedComponentIn (zone p q (merge q i j) t) x → Tight p q i j x y := by
    refine T.eventually_all.mpr fun x _ => T.eventually_all.mpr fun y _ => ?_
    by_cases h : Tight p q i j x y
    · exact Eventually.of_forall fun _ _ => h
    unfold Tight at h
    push Not at h
    obtain ⟨u,hi,out⟩ := h
    filter_upwards [gt_mem_nhds hi] with t hu hit
    exact (out (connectedComponentIn_mono x (more _ _ _ (show t < u from hu).le) hit)).elim
  exact Filter.nonempty_of_mem (inter_mem
    (self_mem_nhdsWithin : Ioi (1:ℝ) ∈ 𝓝[>] (1:ℝ)) (mem_nhdsWithin_of_mem_nhds fine))

structure Matching (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : ℕ) where
  f : Fin k → Space
  g : Fin k → Space
  left : Function.Injective f
  right : Function.Injective g
  apart : ∀ a b, f a ≠ g b
  roots : ∀ a, Equilibrium p q (f a) ∧ Equilibrium p q (g a)
  signs : ∀ a, 0 < jac p q (f a) ∧ jac p q (g a) < 0
  tight : ∀ a, Tight p q i j (f a) (g a)

theorem loss (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j) :
    ∃ k, Nonempty (Matching p q i j k) ∧
      (JointWeakDeleteIndex.all p q).card ≤ maxCount (n-1) + 2*k + 1 := by
  obtain ⟨t,big,stable⟩ := fix p q i j (JointWeakDeleteIndex.all p q)
  obtain ⟨a,fit,price⟩ := JointWeakDeleteLess.enough hn hp active mass r dir big
  obtain ⟨f,g,hf,hg,ne,loc⟩ := JointWeakDeleteLedger.pack p q (separate p q i j a)
  refine ⟨_,⟨⟨f,g,hf,hg,ne,?_,fun k => ⟨(loc k).1,(loc k).2.1⟩,?_⟩⟩,price⟩
  · intro k
    obtain ⟨l,h,u⟩ := (loc k).2.2
    exact ⟨((mem r).mp h).2,((mem r).mp u).2⟩
  intro k
  obtain ⟨l,h,u⟩ := (loc k).2.2
  exact stable _ (Finset.mem_filter.mp h).1 _ (Finset.mem_filter.mp u).1
    (same_cell hp active dir fit r l h u)

open JointWeakDeleteMaximum SignSpread

theorem forced (hn : 4 ≤ n) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (r : Regular p q) (full : DeleteStart.Full p q) (dir : Directed q i j) :
    ∃ k, Nonempty (Matching p q i j k) ∧ 2 ≤ k ∧
      maxCount n ≤ maxCount (n-1) + 2*k + 1 := by
  have low : 2 ≤ n := by omega
  obtain ⟨k,all,paid⟩ := loss low hp active (JointWeakDeleteMaximum.live low hp active full) r dir
  have eq : (JointWeakDeleteIndex.all p q).card = maxCount n :=
    (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full
  rw [eq] at paid
  exact ⟨k,all,by have := five hn; omega,paid⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTight
