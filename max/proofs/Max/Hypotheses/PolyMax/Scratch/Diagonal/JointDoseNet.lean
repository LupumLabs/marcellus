import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseUncovered

/-! # Reduce both K306 terms without charging a removal twice

An incidence below the cap of three contributes to the capped
count. Above the cap it contributes to the excess, if the pair
is still payable. A single removal can decrease their sum by at
most one. The original thin-row and angular tests stay in force.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseNet

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedNetwork JointOrderScale JointOrderStar
open JointOrderReuse JointDoseAverage JointDoseDouble JointDoseInventory JointBridgeSection
open JointDoseOutside JointDoseScreen Finset
open JointOrderCapacity (linked)
open JointDoseUncovered
open JointDosePaid (remaining weak invisible crowded)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H R h L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)} {b : Bool}

def cappedAt (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (H : ℕ) (x y : Space) :=
  min 3 (rest p q j T F (2*n^17) H x y).card

def excessAt (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) (x y : Space) :=
  if linked p q j T F x y ∧ weak p q j T F R h x y then 0
    else (rest p q j T F (2*n^17) H x y).card - 3

def net (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) :=
  ∑ x ∈ T, ((∑ y ∈ T, cappedAt p q j T F H x y) - 6 +
    ∑ y ∈ T, excessAt p q j T F R h H x y)

theorem small (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (H : ℕ) (x y : Space) :
    (rest p q j T F (2*n^17) H x y).card ≤ (users p q j T F x y).card :=
  card_le_card sdiff_subset

theorem before (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) : net p q j T F R h H ≤ remaining p q j T F R h := by
  refine sum_le_sum fun x _ => Nat.add_le_add (Nat.sub_le_sub_right
    (sum_le_sum (fun y _ => min_le_min le_rfl (small p q j T F H x y))) _) ?_
  apply sum_le_sum
  intro y _
  have le := small p q j T F H x y
  unfold excessAt JointDosePaid.invisible crowded JointOrderCapacity.tally
  split_ifs <;> first | omega | tauto

theorem pair (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) (R h H : ℕ)
    (x y : Space) : min 3 (users p q j T F x y).card +
      (invisible p q j T F x y + crowded p q j T F R h x y) ≤
    (cappedAt p q j T F H x y + excessAt p q j T F R h H x y) +
      (left p q j T F (2*n^17) H x y + left p q j T F (2*n^17) H y x) := by
  have le := charge r big sub (2*n^17) H x y
  unfold cappedAt excessAt JointDosePaid.invisible crowded JointOrderCapacity.tally
  split_ifs <;> first | omega | tauto

theorem price (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T (2*n^17) F) (R h H : ℕ) :
    remaining p q j T F R h ≤ net p q j T F R h H + 12*H*T.card := by
  apply le_trans _ (Nat.add_le_add_left (JointDoseUncovered.total r big sub good H) _)
  rw [net,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have cap : (∑ y ∈ T, cappedAt p q j T F H x y) ≤ capped p q j T F x :=
    sum_le_sum fun y _ => min_le_min le_rfl (small p q j T F H x y)
  have le := sum_le_sum (s := T) fun y _ => pair r big sub R h H x y
  simp only [sum_add_distrib] at le ⊢
  unfold diverse
  unfold capped at cap ⊢
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseNet
