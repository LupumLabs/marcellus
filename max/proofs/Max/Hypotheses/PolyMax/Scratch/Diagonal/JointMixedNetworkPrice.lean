import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetwork

/-! # One charge per retained start and per donor-specific fold region

The root charge is k times the original count, paid once for the
whole star. The region charge is O(n^56) including all n−1 donors.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetworkPrice

open Electrostatics Challenge Level RaySurface JointTailCensus
open JointMixedNetwork JointMixedStar JointMixedRegions JointMixedCrowded JointMixedKept
open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j : Fin n} {z : Fin (maxCount n) → Space}

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ T : Finset Space, ∀ k : ℕ,
      (pool p q j T).card ≤ (network p q j T k).card + (k*T.card + K*n^56) := by
  obtain ⟨K,h⟩ := linear_inventory
  refine ⟨K,?_⟩
  intro n _ p q j r big T k
  have boxes (i) (hi : i ∈ senders j) := h (p := p) (r.prepared.active i)
    (show Directed q i j from ⟨(Finset.mem_erase.mp hi).1,big i⟩)
  choose! A sz cover using boxes
  let B : Finset (Edge n) := (senders j).sigma A
  have size : B.card ≤ K*n^5 := by
    unfold B
    rw [Finset.card_sigma]
    calc
      _ ≤ ∑ _i ∈ senders j, K*n^4 := Finset.sum_le_sum sz
      _ = (n-1) * (K*n^4) := by rw [Finset.sum_const,smul_eq_mul,JointMixedStar.count]
      _ ≤ n * (K*n^4) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ = _ := by ring
  have labels (a) (e) (he : e ∈ pool p q j T) (use : uses p q j T a e) :
      a ∈ T.disjSum B := by
    cases a with
    | inl x => exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mp (show x ∈ starts T e.2 from use)).1
    | inr u =>
      obtain ⟨eq,g⟩ := (show atZone p q j u e from use)
      have hu : u.1 ∈ senders j := eq ▸ (JointMixedNetwork.member.mp he).1
      exact Finset.inr_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨hu,cover _ hu _ _ g⟩)
  apply (JointMixedPeel.count (uses p q j T) (quota n k) _ (T.disjSum B) labels).trans
  apply Nat.add_le_add_left
  rw [Finset.sum_disjSum]
  change (∑ _x ∈ T, k) + (∑ _u ∈ B, n^51) ≤ _
  rw [Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_comm T.card]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ size).trans_eq (by ring)) _

theorem population (r : Ready p q) (big : Hub q j) (s : Sample p q 0 z) (τ : ℝ) (a : Plane) :
    JointMixedMatch.total s τ j 8 a = (pool p q j (kept s τ 8 a)).card := by
  rw [pool,Finset.card_sigma]
  exact Finset.sum_congr rfl fun i hi => cardinality r ⟨(Finset.mem_erase.mp hi).1,big i⟩ _

theorem kept_le (s : Sample p q 0 z) (τ : ℝ) (a : Plane) :
    (kept s τ 8 a).card ≤ maxCount n :=
  (Finset.card_le_card (show kept s τ 8 a ⊆ rows s from
    fun _ h => (JointMixedKept.member s h).1)).trans_eq (JointTailCensus.count s)

theorem total :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {z : Fin (maxCount n) → Space}, Ready p q → Hub q j → ∀ (s : Sample p q 0 z)
      (τ : ℝ) (a : Plane) (k : ℕ),
      JointMixedMatch.total s τ j 8 a ≤
        (network p q j (kept s τ 8 a) k).card + (k*maxCount n + K*n^56) := by
  obtain ⟨K,cost⟩ := price
  refine ⟨K,?_⟩
  intro n _ p q j z r big s τ a k
  rw [population r big]
  exact (cost r big _ k).trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left k (kept_le s τ a)) _) _)

/-- The last copy paid in passing from n−1 to n costs at most M.
This avoids multiplying the entire coefficient of M by two. -/
theorem average (hn : 2 ≤ n) (s : Sample p q 0 z) (τ : ℝ) (a : Plane) (j : Fin n) :
    ∃ i ∈ senders j, n * JointMixedMatch.amount s τ i j 8 a ≤
      JointMixedMatch.total s τ j 8 a + maxCount n := by
  let P (i) := JointMixedMatch.amount s τ i j 8 a
  have ne : (senders j).Nonempty := Finset.card_pos.mp (by rw [JointMixedStar.count]; omega)
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image _ P ne
  have small : P i ≤ maxCount n :=
    (Nat.findGreatest_le _).trans (kept_le s τ a)
  have bound : (n-1)*P i ≤ JointMixedMatch.total s τ j 8 a := by
    have le : (∑ _l ∈ senders j, P i) ≤ ∑ l ∈ senders j, P l := Finset.sum_le_sum least
    rwa [Finset.sum_const,smul_eq_mul,JointMixedStar.count] at le
  refine ⟨i,hi,?_⟩
  have eq : n * P i = (n-1)*P i + P i := by
    rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  exact eq.le.trans (Nat.add_le_add bound small)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetworkPrice
