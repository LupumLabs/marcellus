import Max.Hypotheses.PolyMax.Scratch.SignSpread.Cube

/-! # Large populations with many destructive changes

The estimate needs control only above a chosen threshold T. If the initial
count exceeds 2^k times the average plus a padded allowance, some vertex
still has more than T objects and more than k/2 previously unused labels
each destroy a fraction greater than k/(2n). The losses are net losses of
cardinality, so they include any replacements at remote points.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Loss

open Finset Cube

set_option autoImplicit false
noncomputable section

variable {n k P T B : ℕ} {F : Vertex n → ℕ}

def pad (F : Vertex n → ℕ) (B : ℕ) (s : Vertex n) := F s + B

theorem invariant (F : Vertex n → ℕ) (B : ℕ) (s : Vertex n) :
    loss (pad F B) s = loss F s := by
  exact sum_congr rfl fun _ _ => Nat.add_sub_add_right _ _ _

theorem budget (avg : ∑ s, F s ≤ 2^n * P) (B : ℕ) :
    ∑ s, pad F B s ≤ 2^n * (P+B) := by
  simp only [pad,sum_add_distrib,sum_const,card_univ,Vertex,Fintype.card_finset,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_add]
  exact Nat.add_le_add_right avg _

theorem average (avg : ∑ s, F s ≤ 2^n * P) (h : Retains F k) :
    F ∅ ≤ 2^k * P := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(n-k) by positivity)
  rw [← mul_assoc,← pow_add]
  exact (total h).trans (avg.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show n ≤ n-k+k by omega))))

theorem cap (F : Vertex n → ℕ) (s : Vertex n) : loss F s ≤ n * F s := by
  have le : loss F s ≤ ∑ _i ∈ sᶜ, F s := sum_le_sum fun _ _ => Nat.sub_le _ _
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_compl,Fintype.card_fin] at le
  exact le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem padded (avg : ∑ s, F s ≤ 2^n * P)
    (h : ∀ s, s.card < n-k → loss F s ≤ k * (F s + B)) :
    F ∅ + B ≤ 2^k * (P+B) := by
  apply average (budget avg B)
  exact retain fun s hs => (invariant F B s).le.trans (h s hs)

/-- Control of relative loss is needed only at vertices with more than T objects. -/
theorem threshold (avg : ∑ s, F s ≤ 2^n * P) (hk : 0 < k)
    (h : ∀ s, s.card < n-k → T < F s → loss F s ≤ k * F s) :
    F ∅ ≤ 2^k * (P+n*T) := by
  refine (Nat.le_add_right (F ∅) (n*T)).trans (padded avg fun s hs => ?_)
  rw [mul_add]
  rcases le_or_gt (F s) T with small | big
  · exact (cap F s).trans ((Nat.mul_le_mul_left n small).trans
      ((Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_left _ _)))
  exact (h s hs big).trans (Nat.le_add_right _ _)

def costly (F : Vertex n → ℕ) (s : Vertex n) (k : ℕ) :=
  sᶜ.filter fun i => k * F s < 2*n*(F s - F (insert i s))

theorem numerous {s : Vertex n} (big : k * F s < loss F s) :
    k < 2 * (costly F s k).card := by
  have nonzero := big.trans_le (cap F s)
  have hn : 0 < n := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt nonzero)
  let a := costly F s k
  have each (i) (hi : i ∈ sᶜ) : 2*n*(F s - F (insert i s)) ≤
      k*F s + (if i ∈ a then 2*n*F s else 0) := by
    by_cases mem : i ∈ a
    · rw [if_pos mem]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_left _ _)
    rw [if_neg mem,add_zero]
    exact le_of_not_gt fun lt => mem (mem_filter.mpr ⟨hi,lt⟩)
  have b := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show a ⊆ sᶜ from filter_subset _ _),sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,card_compl,Fintype.card_fin] at b
  change 2*n*loss F s ≤ _ at b
  have lt := (Nat.mul_lt_mul_of_pos_left big (show 0 < 2*n by omega)).trans_le b
  have le := Nat.mul_le_mul_right (k*F s) (Nat.sub_le n s.card)
  apply Nat.lt_of_mul_lt_mul_right (a := n*F s)
  change k*(n*F s) < 2*a.card*(n*F s)
  refine Nat.lt_of_add_lt_add_left (show n*(k*F s) + k*(n*F s) <
    n*(k*F s) + 2*a.card*(n*F s) from ?_)
  calc
    _ = 2*n*(k*F s) := by ring
    _ < _ := lt
    _ ≤ n*(k*F s) + a.card*(2*n*F s) := Nat.add_le_add_right le _
    _ = _ := by ring

theorem destructive (avg : ∑ s, F s ≤ 2^n * P) (hk : 0 < k)
    (high : 2^k * (P+n*T) < F ∅) :
    ∃ s, s.card < n-k ∧ T < F s ∧ k < 2 * (costly F s k).card := by
  by_contra h
  apply high.not_ge
  exact threshold avg hk fun s hs large => le_of_not_gt fun bad =>
    h ⟨s,hs,large,numerous bad⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Loss
