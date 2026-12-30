import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleInventory

/-! # Credit final pairs in the same family of cycles

The original labels use exactly the prescribed retained set.
No deletions are performed on the shortened inventory.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleAccount

open Electrostatics Challenge SignSpread Level RaySurface JointWeakDeleteGeneric
open JointWeakDeleteTips JointMixedMinority JointMixedKept JointMixedStar JointTailCensus
open JointCycleEnds JointCyclePairing JointCycleComponent JointCycleCover JointCycleInventory Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j}
  {M : Matching r d} {T : Finset Space}

theorem initial_pair {a} (ha : a ∈ debit M univ) :
    edge r d a ∈ mixed p q i j (JointWeakDeleteIndex.all p q) := by
  obtain ⟨_,u,v⟩ := mem_filter.mp ha
  have from_start (e : Ends p q i j) (h : JointCycleInventory.initial e) :
      ∃ x, e = .inl x := by
    rcases e with b|b
    · exact ⟨b,rfl⟩
    exact (False.elim h)
  obtain ⟨x,hx⟩ := from_start _ u
  obtain ⟨y,hy⟩ := from_start _ v
  have along := last M a
  have plus := a.property
  have minus := (M.partner a).property
  rw [hx] at plus
  rw [hy] at minus along
  unfold JointCycleComponent.edge at along ⊢
  rw [hx] at along ⊢
  exact (JointMixedMinority.member r d).mpr ⟨_,x.property,_,y.property,
    (JointMixedComponent.link r d).mpr ⟨((before r).zeros _).mp x.property,plus,minus,along⟩,rfl⟩

theorem all_debits (M : Matching r d) :
    (debit M univ).card ≤ JointMixedPacking.count p q i j (JointWeakDeleteIndex.all p q) := by
  rw [cardinality r d,← card_image_of_injective _ (JointCycleComponent.injective r d)]
  apply card_le_card
  intro C hc
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  exact initial_pair ha

theorem net [NeZero m] (full : DeleteStart.Full p q)
    (M : Matching r d) (G : Finset (Plus p q i j)) :
    change (m+1) ≤ 2*((returned r d T G).card - (credit M G).card) +
      2*(JointWeakDeleteIndex.all p q \ T).card + 2*(univ \ G).card + 1 := by
  have old : (JointWeakDeleteIndex.all p q).card = maxCount (m+1) :=
    (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full
  let B := reduced p q i j
  have fres : (JointWeakDeleteIndex.all B.1 B.2).card ≤ maxCount m := by
    have le := JointWeakDeleteCount.regular_bound (NeZero.pos m)
      (y := fun x : finalRoots p q i j => x.val) Subtype.val_injective
      (fun x => (after r d).regular _ x.property)
    rwa [Fintype.card_coe] at le
  have cap : (credit M G).card ≤ (credit M univ).card :=
    card_le_card (filter_subset_filter _ (subset_univ G))
  have eq := account M
  rw [old] at eq
  obtain ⟨bundle⟩ := JointMixedPacking.maximum p q i j (JointWeakDeleteIndex.all p q)
  have le := (all_debits M).trans (JointMixedPacking.restrict bundle T)
  rw [cardinality r d] at le
  have due := JointCycleCover.fee r d T G
  unfold change
  rw [Nat.succ_sub_one]
  dsimp only [B] at fres
  omega

def excess (M : Matching r d) (T : Finset Space) (G : Finset (Plus p q i j)) :=
  (returned r d T G).card - (credit M G).card

theorem retained [NeZero m] (full : DeleteStart.Full p q)
    (M : Matching r d) (G : Finset (Plus p q i j)) {z : Fin (maxCount (m+1)) → Space}
    (s : Sample p q 0 z) (b : ℝ) (u : Plane) :
    change (m+1) ≤ 2*(excess M (kept s b 8 u) G + (univ \ G).card) +
      2*(dropped s b 8 u).card + 1 := by
  have h := net (T := kept s b 8 u) full M G
  rw [dropped,JointMixedReached.inventory r full s,excess]
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleAccount
