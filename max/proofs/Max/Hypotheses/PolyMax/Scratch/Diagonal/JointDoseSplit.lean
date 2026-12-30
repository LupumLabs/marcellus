import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDebit

/-! # The three outcomes on a fixed comparison donor

Count a completed pair even when the target edge did not survive
the rounds. The no-request set includes every start for which no
visible agreeing anchor comparison was made from either end.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSplit

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointMixedMinority JointMixedMate JointOrderStar
open JointBridgeEnd JointBridgeRequest Finset
open JointDoseInventory JointCycleEnds JointCyclePairing JointCycleInventory
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j l : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {e : Name n}

def unasked (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (l : Fin n) :=
  T \ labels (requests p q j T F m) l

def completed (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (l : Fin n) :=
  slice (JointBridgeAccount.realized p q j T F m) l

theorem split (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (l : Fin n) :
    T.card = (unasked p q j T F m l).card +
      2*(completed p q j T F m l).card + (saved p q j T F m l).card := by
  let S := requests p q j T F m
  let yes (e : Name n) := Paired p q e.1 j e.2.1 e.2.2
  have eq : (slice S l).card =
      (completed p q j T F m l).card + (slice (missed p q j T F m) l).card := by
    have h : completed p q j T F m l = (slice S l).filter yes := by
      ext e
      simp only [completed,JointBridgeAccount.realized,JointDoseInventory.slice,
        S,yes,mem_filter]
      exact and_right_comm
    have g : slice (missed p q j T F m) l = (slice S l).filter fun e => ¬yes e := by
      ext e
      simp only [missed,JointDoseInventory.slice,
        S,yes,mem_filter]
      exact and_right_comm
    rw [h,g,card_filter_add_card_filter_not]
  have h := card_sdiff_add_card_eq_card (JointDoseInventory.subset
    (S := S) (Subset.refl (requests p q j T F m)) l)
  rw [JointDoseInventory.card r big sub good (Subset.refl S) l,eq] at h
  rw [exact_count r big sub good,unasked]
  change T.card = (T \ labels S l).card + _ + _
  omega

theorem outside (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (l : Fin n) :
    T.card - (saved p q j T F m l).card =
      (unasked p q j T F m l).card + 2*(completed p q j T F m l).card := by
  exact Nat.sub_eq_of_eq_add (split r big sub good l)

theorem surcharge (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) :
    ∑ l : Fin n, ((completed p q j T F m l).filter fun e =>
      JointBridgeAccount.block p q j e ∉ F).card ≤ (pool p q j T \ F).card := by
  let S := JointBridgeAccount.realized p q j T F m
  let b := JointBridgeAccount.block p q j
  let V := S.filter fun e => b e ∉ F
  have key : V.card ≤ (pool p q j T \ F).card := by
    refine card_le_card_of_injOn b ?_ ?_
    · intro e he
      obtain ⟨yes,no⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨JointBridgeAccount.included r big (mem_image_of_mem _ yes),no⟩
    intro e he f hf eq
    exact JointBridgeAccount.unique r big sub good (mem_filter.mp he).1 (mem_filter.mp hf).1 eq
  rw [card_eq_sum_card_fiberwise (s := V) (t := univ)
    (show Set.MapsTo (fun e : Name n => e.1) ↑V
    ↑(univ : Finset (Fin n)) from fun _ _ => mem_univ _)] at key
  refine le_trans (sum_le_sum fun l _ => card_le_card ?_) key
  intro e he
  obtain ⟨a,c⟩ := mem_filter.mp he
  obtain ⟨b',d⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨b',c⟩,d⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSplit
