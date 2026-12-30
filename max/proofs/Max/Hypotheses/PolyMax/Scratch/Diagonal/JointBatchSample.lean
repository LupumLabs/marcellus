import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedFraction

/-! # Uniform sampling without replacement on a row

At total price at most two a sample of size at most 9/32 of
the available senders has price below 3/4 at least one quarter
of the time. The availability set can be different on every row.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSample

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {α : Type*} {n k H : ℕ} {W : Finset α} {a : α} {c : α → ℝ}

def cheap (W : Finset α) (k : ℕ) (c : α → ℝ) :=
  (W.powersetCard k).filter fun b => (∑ i ∈ b, c i) < 3/4

theorem containing (ha : a ∈ W) (hk : 0 < k) :
    ((W.powersetCard k).filter fun b => a ∈ b).card = (W.card-1).choose (k-1) := by
  have eq : ((W.powersetCard k).filter fun b => a ∉ b) = (W.erase a).powersetCard k := by
    ext b
    simp only [mem_filter,mem_powersetCard,subset_erase]
    tauto
  have h := card_filter_add_card_filter_not (s := W.powersetCard k) fun b => a ∈ b
  rw [eq,card_powersetCard,card_powersetCard,card_erase_of_mem ha] at h
  have pos := card_pos.mpr ⟨a,ha⟩
  have e := Nat.choose_succ_succ' (W.card-1) (k-1)
  rw [Nat.sub_add_cancel pos,Nat.sub_add_cancel hk] at e
  omega

theorem total (W : Finset α) (hk : 0 < k) (c : α → ℝ) :
    ∑ b ∈ W.powersetCard k, ∑ i ∈ b, c i =
      ((W.card-1).choose (k-1) : ℝ) * ∑ i ∈ W, c i := by
  have eq (b) (hb : b ∈ W.powersetCard k) :
      ∑ i ∈ b, c i = ∑ i ∈ W, if i ∈ b then c i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hb).1]
  rw [sum_congr rfl eq,sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,containing hi hk]

theorem mean (hk : 0 < k) (frac : 32*k ≤ 9*W.card) (low : ∑ i ∈ W, c i ≤ 2) :
    16 * (∑ b ∈ W.powersetCard k, ∑ i ∈ b, c i) ≤ 9 * ((W.powersetCard k).card : ℝ) := by
  have pos : 0 < W.card := by omega
  have e := Nat.add_one_mul_choose_eq (W.card-1) (k-1)
  rw [Nat.sub_add_cancel pos,Nat.sub_add_cancel hk] at e
  have h : 32*(W.card-1).choose (k-1) ≤ 9*W.card.choose k := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = W.card.choose k * (32*k) := by rw [mul_left_comm, e]; ring
      _ ≤ W.card.choose k * (9*W.card) := Nat.mul_le_mul_left _ frac
      _ = _ := by ring
  rw [total W hk,card_powersetCard]
  have hr : 32*((W.card-1).choose (k-1) : ℝ) ≤ 9*(W.card.choose k : ℝ) := by exact_mod_cast h
  linarith only [hr,mul_le_mul_of_nonneg_left low
    (Nat.cast_nonneg (α := ℝ) ((W.card-1).choose (k-1)))]

theorem quarter (hk : 0 < k) (frac : 32*k ≤ 9*W.card)
    (nn : ∀ i ∈ W, 0 ≤ c i) (low : ∑ i ∈ W, c i ≤ 2) :
    W.card.choose k ≤ 4*(cheap W k c).card := by
  have le := mean hk frac low
  let bad := (W.powersetCard k).filter fun b => ¬ (∑ i ∈ b, c i) < 3/4
  have expensive : (bad.card : ℝ) * (3/4) ≤ ∑ b ∈ W.powersetCard k, ∑ i ∈ b, c i := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (s := bad) (g := fun b => ∑ i ∈ b, c i)
      fun b hb => le_of_not_gt (mem_filter.mp hb).2).trans
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b hb _ =>
      sum_nonneg fun i hi => nn i ((mem_powersetCard.mp hb).1 hi)
  have count : (cheap W k c).card + bad.card = (W.powersetCard k).card :=
    card_filter_add_card_filter_not _
  have le' : 4*(bad.card : ℝ) ≤ 3*((W.powersetCard k).card : ℝ) := by
    linarith only [expensive,le]
  have h : 4*bad.card ≤ 3*(W.powersetCard k).card := by exact_mod_cast le'
  rw [card_powersetCard] at h count
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSample
