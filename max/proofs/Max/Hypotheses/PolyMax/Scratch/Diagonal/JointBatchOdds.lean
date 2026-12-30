import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSample

/-! # One common collection of quarter deletions for every row

The batch size rounds up, with a second size for the pivot test.
Each of at most H omitted senders costs at most a factor of two.
A successful sample and the sample with a pivot adjoined are
counted only once even if both work.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchOdds

open Finset JointBatchSample
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {α : Type*} {n k H : ℕ} {W : Finset α} {a : α} {c : α → ℝ} {P : Finset α → Prop}

def count (n : ℕ) := (n+3)/4

def factor (H : ℕ) := 16*2^H

theorem avoid {w : ℕ} (k H : ℕ) (frac : 2*k ≤ w) :
    (w+H).choose k ≤ 2^H*w.choose k := by
  induction H with
  | zero => simp
  | succ H ih =>
    have pay : (w+H+1).choose k ≤ 2*(w+H).choose k := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < w+H+1-k by omega)
      rw [← Nat.choose_mul_succ_eq,show 2*(w+H).choose k * (w+H+1-k) =
        (w+H).choose k * (2*(w+H+1-k)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    exact pay.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [pow_succ]; ring))

variable (α) [Fintype α]

def trials (n : ℕ) := (univ : Finset α).powersetCard (count n) ∪
  univ.powersetCard (count n+1)

variable {α}

theorem mem {b : Finset α} : b ∈ trials α n ↔ b.card = count n ∨ b.card = count n+1 := by
  simp only [trials,mem_union,mem_powersetCard,subset_univ,true_and]

theorem number (hn : Fintype.card α ≤ n) :
    (trials α n).card ≤ 4*n.choose (count n) := by
  apply (card_union_le ..).trans
  rw [card_powersetCard,card_powersetCard,card_univ]
  have adj : n.choose (count n+1) ≤ 3*n.choose (count n) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (count n))
    rw [Nat.choose_succ_right_eq,show 3*n.choose (count n)*(count n+1) =
      n.choose (count n) * (3*(count n+1)) by ring]
    exact Nat.mul_le_mul_left _ (by unfold count; omega)
  exact (Nat.add_le_add (Nat.choose_le_choose _ hn)
    ((Nat.choose_le_choose _ hn).trans adj)).trans_eq (by ring)

theorem ratio (hn : Fintype.card α ≤ n) (big : 9*H + 24 ≤ n) (most : n ≤ W.card+H)
    (nn : ∀ i ∈ W, 0 ≤ c i) (low : ∑ i ∈ W, c i ≤ 2) :
    (trials α n).card ≤ factor H * (cheap W (count n) c).card := by
  have frac : 32 * count n ≤ 9 * W.card := by unfold count; omega
  have h := quarter (show 0 < count n by unfold count; omega) frac nn low
  have le := (Nat.choose_le_choose (count n) most).trans
    ((avoid _ _ (by omega)).trans (Nat.mul_le_mul_left _ h))
  exact (number hn).trans ((Nat.mul_le_mul_left 4 le).trans_eq (by unfold factor; ring))

theorem many (hn : Fintype.card α ≤ n) (big : 9*H+24 ≤ n) (most : n ≤ W.card+H)
    (nn : ∀ i ∈ W, 0 ≤ c i) (low : ∑ i ∈ W, c i ≤ 2)
    (ok : ∀ b ∈ cheap W (count n) c, P b) :
    (trials α n).card ≤ factor H * ((trials α n).filter P).card := by
  apply (ratio hn big most nn low).trans
  apply Nat.mul_le_mul_left
  exact card_le_card fun b hb => mem_filter.mpr
    ⟨mem.mpr (Or.inl (mem_powersetCard.mp (mem_filter.mp hb).1).2),ok b hb⟩

theorem toggle [DecidableEq α] (hn : Fintype.card α ≤ n) (big : 9*H+24 ≤ n) (most : n ≤ W.card+H)
    (nn : ∀ i ∈ W, 0 ≤ c i) (low : ∑ i ∈ W, c i ≤ 2) (ha : a ∉ W)
    (ok : ∀ b ∈ cheap W (count n) c, P b ∨ P (insert a b)) :
    (trials α n).card ≤ factor H * ((trials α n).filter P).card := by
  let f (b : Finset α) := if P b then b else insert a b
  have out (b) (hb : b ∈ cheap W (count n) c) : a ∉ b :=
    fun bad => ha ((mem_powersetCard.mp (mem_filter.mp hb).1).1 bad)
  have left (b) (hb : b ∈ cheap W (count n) c) : (f b).erase a = b := by
    unfold f
    split <;> simp [out b hb]
  apply (ratio hn big most nn low).trans
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn f ?_ fun b hb d hd eq =>
    (left b hb).symm.trans ((congrArg (fun u : Finset α => u.erase a) eq).trans (left d hd))
  intro b hb
  have card := (mem_powersetCard.mp (mem_filter.mp hb).1).2
  apply mem_filter.mpr
  unfold f
  split
  · exact ⟨mem.mpr (Or.inl card),by assumption⟩
  exact ⟨mem.mpr (Or.inr (by rw [card_insert_of_notMem (out b hb),card])),
    (ok b hb).resolve_left (by assumption)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchOdds
