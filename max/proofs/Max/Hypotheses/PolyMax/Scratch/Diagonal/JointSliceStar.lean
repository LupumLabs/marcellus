import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCluster
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetwork

/-! # Retest spatial populations within a prescribed family of transfers

All tests on a given component use the same donor and receiver. The
spatial populations refer to the input family of the current round.
The cost of retesting all donors is uniform in that family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceStar

open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedRegions JointMixedStar
  JointMixedNetwork JointSliceTests
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {F G H : Finset (Edge n)} {e : Edge n}

structure Step (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (M : ℕ)
    (G F : Finset (Edge n)) : Prop where
  sub : F ⊆ G
  pass : ∀ e ∈ F, Pass p q e.1 j M (slice G e.1) e.2

theorem Step.restrict (ok : Step p q j M G F) (sub : H ⊆ F) : Step p q j M G H :=
  ⟨sub.trans ok.sub,fun e he => ok.pass e (sub he)⟩

omit [NeZero n] in
theorem local_sub (sub : G ⊆ pool p q j T) (i : Fin n) :
    slice G i ⊆ JointMixedMinority.mixed p q i j T :=
  fun _ hc => (member.mp (sub (in_slice.mp hc))).2

theorem cost (M : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {G : Finset (Edge n)},
      Ready p q → Hub q j → G ⊆ pool p q j T →
      ∃ F : Finset (Edge n), Step p q j M G F ∧ G.card ≤ F.card + K*n^56 := by
  obtain ⟨K,test⟩ := JointSliceTests.cost M
  refine ⟨K,?_⟩
  intro n _ p q j T G r big sub
  let R (i) := JointSliceTests.remove p q i j M (slice G i)
  let all := (senders j).sigma R
  have bound : all.card ≤ K*n^56 := by
    rw [show all = (senders j).sigma R by rfl,Finset.card_sigma]
    refine (Finset.sum_le_sum (g := fun _ => K*n^55) ?_).trans ?_
    · intro i hi
      exact test r ⟨(Finset.mem_erase.mp hi).1,big i⟩ (local_sub sub i)
    rw [Finset.sum_const,smul_eq_mul,JointMixedStar.count]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans_eq (by ring)
  refine ⟨G \ all,⟨Finset.sdiff_subset,?_⟩,Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left bound _)⟩
  rintro ⟨i,C⟩ he
  obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp he
  by_contra bad
  exact no (Finset.mem_sigma.mpr ⟨(member.mp (sub mem)).1,
    Finset.mem_filter.mpr ⟨in_slice.mpr mem,bad⟩⟩)

/-- Both high-precision spatial alternatives apply to every observed
point of every surviving edge. -/
theorem physical :
    ∃ N : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {G F : Finset (Edge n)} {M : ℕ},
      Ready p q → Hub q j → G ⊆ pool p q j T → N ≤ M → Step p q j M G F →
      ∀ e ∈ F, ∀ w ∈ e.2,
        let b := JointWeakDeleteSpine.load q (JointWeakDeleteMerge.merge q e.1 j) w.1
        Resolution.BranchFlatPopulation.Exceptional p b w.2 (n^4) (n^4) ∧
        Resolution.BranchFlatPopulation.Exceptional p b w.2 (n^2) (n^5) := by
  obtain ⟨N,h⟩ := JointSliceCluster.uniform
  refine ⟨N,?_⟩
  intro n _ p q j T G F M r big sub large step e he
  have dir : Directed q e.1 j :=
    ⟨(Finset.mem_erase.mp (member.mp (sub (step.sub he))).1).1,big e.1⟩
  exact h r dir (local_sub sub _) (in_slice.mpr (step.sub he)) large (step.pass e he)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceStar
