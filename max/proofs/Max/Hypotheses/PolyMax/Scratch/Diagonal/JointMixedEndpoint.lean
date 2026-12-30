import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOutside

/-! # Price a component when even one endpoint fails the four-donor test

Count one unit for each missing incidence. A component with neither
endpoint on the list costs two. Every other component with a missing
endpoint costs one. All the donors use the very same retained set.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEndpoint

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedNetwork JointMixedReuse JointMixedMinority JointMixedOutside JointMixedStar
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j : Fin n} {T : Finset Space}

def absent (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (R : ℕ) (e : Edge n) := (starts T e.2).filter fun x => e.1 ∉ players p q j T R x

def uncovered (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (R : ℕ) (i : Fin n) :=
  (mixed p q i j T).filter fun C => ∃ x ∈ starts T C, i ∉ players p q j T R x

theorem incidences (r : Ready p q) (big : Hub q j) (T : Finset Space) (R : ℕ) :
    (∑ e ∈ pool p q j T, (absent p q j T R e).card) + JointMixedReuse.count p q j T R =
      2 * (pool p q j T).card := by
  let F := pool p q j T
  let A x := F.filter fun e => atRoot T x e ∧ e.1 ∉ players p q j T R x
  have one (x) : (donors T x F \ players p q j T R x).card = (A x).card := by
    have inj := Finset.card_image_iff.mp (JointMixedNetwork.distinct
      (Finset.Subset.refl (pool p q j T)) x)
    rw [Finset.sdiff_eq_filter,donors,Finset.filter_image,
      Finset.card_image_iff.mpr (inj.mono (Finset.filter_subset ..)),Finset.filter_filter]
  have sum : (∑ e ∈ F, (absent p q j T R e).card) = ∑ x ∈ T, (A x).card := by
    simp_rw [absent,starts,Finset.filter_filter,A,atRoot,starts,Finset.mem_filter,
      Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hx,true_and]
  rw [sum,JointMixedReuse.count,← Finset.sum_add_distrib,double r big (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← one]
  exact Finset.card_sdiff_add_card_eq_card (fun _ hi => actual hi)

theorem accounting (r : Ready p q) (big : Hub q j) (T : Finset Space) (R : ℕ) :
    (∑ i ∈ senders j, (uncovered p q j T R i).card) + (outside p q j T R).card +
      JointMixedReuse.count p q j T R = 2 * (pool p q j T).card := by
  let F := pool p q j T
  let miss (e : Edge n) := ∃ x ∈ starts T e.2, e.1 ∉ players p q j T R x
  let none (e : Edge n) := ∀ x ∈ starts T e.2, e.1 ∉ players p q j T R x
  have first : (senders j).sigma (uncovered p q j T R) = F.filter miss := by
    ext e
    simp only [Finset.mem_sigma,uncovered,F,pool,miss,Finset.mem_filter,and_assoc]
  rw [← incidences r big T R,← Finset.card_sigma,first]
  apply congrArg (· + JointMixedReuse.count p q j T R)
  change (F.filter miss).card + (F.filter none).card = _
  rw [Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨mem,mix⟩ := JointMixedNetwork.member.mp he
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp mem).1,big _⟩
  have two := JointMixedTrapped.two r d mix
  have full : none e ↔ absent p q j T R e = starts T e.2 := Finset.filter_eq_self.symm
  have yes : miss e ↔ 0 < (absent p q j T R e).card :=
    Finset.filter_nonempty_iff.symm.trans Finset.card_pos.symm
  split
  · rename_i h
    have pos := yes.mp h
    split
    · rename_i all
      rw [full.mp all,two]
    rename_i no
    have lt := Finset.card_lt_card (show absent p q j T R e ⊂ starts T e.2 from
      ⟨Finset.filter_subset ..,fun sub => no (full.mpr
        (Finset.Subset.antisymm (Finset.filter_subset ..) sub))⟩)
    omega
  rename_i no
  have low := mt yes.mpr no
  split
  · rename_i all
    rw [full.mp all,two] at low
    omega
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEndpoint
