import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRows

/-! # Charge the newly controlled class within the original K306 allowance

This includes visible pairs with many chord-eligible senders when
only a bounded number can join a quartet supported repeatedly.
Separate the invisible pairs and the visible residual population.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePaid

open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate JointMixedColumns
open JointMixedGroup JointMixedGroupPrice JointOrderStar JointOrderReuse JointOrderFour
open JointOrderRows JointOrderCapacity JointDoseSender Finset
open JointDoseRows JointOrderAngle
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y z : Space} {d : Donors n}

def weak (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R H : ℕ) (x y : Space) :=
  (eligible p q j x y (2*n^17)).card ≤ 3 + H ∨
    Thin p q j T F (2*n^17) R H x y ∨ Thin p q j T F (2*n^17) R H y x

def paid (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R H : ℕ) (x y : Space) :=
  if linked p q j T F x y ∧ weak p q j T F R H x y then tally p q j T F x y else 0

def invisible (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x y : Space) :=
  if linked p q j T F x y then 0 else tally p q j T F x y

def crowded (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R H : ℕ) (x y : Space) :=
  if linked p q j T F x y ∧ ¬weak p q j T F R H x y then tally p q j T F x y else 0

def remaining (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R H : ℕ) :=
  ∑ x ∈ T, (diverse p q j T F x +
    ∑ y ∈ T, (invisible p q j T F x y + crowded p q j T F R H x y))

theorem account (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (R H : ℕ) :
    bill p q j T F = remaining p q j T F R H + ∑ x ∈ T, ∑ y ∈ T, paid p q j T F R H x y := by
  unfold JointOrderReuse.bill remaining
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [add_assoc,← sum_add_distrib,add_comm _ (diverse ..)]
  apply congrArg (fun z => diverse p q j T F x + z)
  refine sum_congr rfl fun y _ => ?_
  change tally p q j T F x y = _
  unfold invisible crowded paid
  split_ifs <;> first | omega | tauto

theorem reduces (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (R H : ℕ) :
    remaining p q j T F R H ≤ due p q j T F H := by
  have a := account p q j T F R H
  have b := JointOrderCapacity.account p q j T F H
  suffices le : (∑ x ∈ T, ∑ y ∈ T, JointOrderCapacity.paid p q j T F H x y) ≤
      ∑ x ∈ T, ∑ y ∈ T, paid p q j T F R H x y by omega
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold JointOrderCapacity.paid paid
  split
  · rename_i ok
    exact le_of_eq (if_pos ⟨ok.1,Or.inl ok.2⟩).symm
  exact Nat.zero_le _

theorem cost (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (H : ℕ) :
    (∑ x ∈ T, ∑ y ∈ T, paid p q j T F R H x y) ≤ 4*H*T.card := by
  apply limited r big h good H
  intro x y pos
  unfold paid at pos ⊢
  split
  · rename_i ok
    refine ⟨ok.1,?_⟩
    rcases ok.2 with lo|thin|thin
    · have le := (card_le_card (both r big h.family.mixed good x y)).trans lo
      unfold tally
      omega
    · exact cap r big h good thin
    rw [tally,JointOrderReuse.reverse r big h.family.mixed]
    exact cap r big h good thin
  rename_i no
  rw [if_neg no] at pos
  omega

theorem budget (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (H : ℕ) :
    bill p q j T F ≤ remaining p q j T F R H + 4*H*T.card := by
  rw [account p q j T F R H]
  exact Nat.add_le_add_left (cost r big h good H) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePaid
