import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseInventory
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTrapped

/-! # Through ends rule out original losses

The exclusion covers every mixed component, including those outside
the prepared family. Credit only the final-to-final edges of the
chosen packing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDebit

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointMixedMinority JointMixedMate JointOrderStar
open JointBridgeEnd JointBridgeRequest Finset
open JointDoseInventory JointCycleEnds JointCyclePairing JointCycleInventory
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j l : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {e : Name n}

theorem disjoint (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (d : Directed q l j) :
    Disjoint (JointMixedTrapped.covered p q l j T) (saved p q j T F m l) := by
  refine disjoint_left.mpr ?_
  intro x hx s
  obtain ⟨z,g,_⟩ := reach r big sub good s
  obtain ⟨C,hc,a⟩ := mem_biUnion.mp hx
  have same := recover (mem_filter.mp hc).1 (mem_filter.mp a).2
  exact JointMixedTrapped.missing r d hc z (same.symm ▸ g.path)

theorem all_pairs (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (d : Directed q l j) :
    2*(mixed p q l j T).card + (saved p q j T F m l).card ≤ T.card := by
  have inc : JointMixedTrapped.covered p q l j T ⊆ T := by
    intro x hx
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp a).1
  have bound := card_le_card (union_subset inc (kept p q j T F m l))
  rwa [card_union_of_disjoint (disjoint r big sub good d),
    JointMixedTrapped.paired r d,cardinality r d] at bound

section Packing

variable {a : ℕ} {P : Fin (a+1) → Space} {Q : Fin (a+1) → ℝ}
  {b i : Fin (a+1)} {H : Finset (Edge (a+1))} {r : Ready P Q} {d : Directed Q i b}

theorem inventory (r : Ready P Q) (big : Hub Q b) (sub : H ⊆ pool P Q b T)
    (good : Good P Q b T m H) (d : Directed Q i b) (G : Finset (Plus P Q i b)) :
    2*(JointCycleCover.returned r d T G).card + (saved P Q b T H m i).card ≤ T.card :=
  le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (card_le_card inter_subset_left)) le_rfl)
    (all_pairs r big sub good d)

def deficit (M : Matching r d) (T : Finset Space) (G : Finset (Plus P Q i b))
    (H : Finset (Edge (a+1))) (m : ℕ) :=
  T.card - (saved P Q b T H m i).card - 2*(credit M G).card

theorem credited (big : Hub Q b) (sub : H ⊆ pool P Q b T)
    (good : Good P Q b T m H) (M : Matching r d) (G : Finset (Plus P Q i b)) :
    2*JointCycleAccount.excess M T G ≤ deficit M T G H m := by
  have h := inventory r big sub good d G
  unfold JointCycleAccount.excess deficit
  omega

end Packing

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDebit
