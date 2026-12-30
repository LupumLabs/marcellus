import Max.Hypotheses.PolyMax.Scratch.SignSpread.Loss

/-! # A common set of failed tests

Each object carries a subset of n labels. If the average number of
labels is greater than k, we can keep t ≤ k/4 labels simultaneously,
at cost D^(t+1) in population for any D with D k ≥ 4 n.
The labels may be chosen only after the sets of failures are given.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Common

open Finset Cube

set_option autoImplicit false
noncomputable section

variable {X : Type*} {n D k t : ℕ} {S : Finset X} {B : X → Vertex n}

theorem incidence (S : Finset X) (B : X → Vertex n) :
    (∑ x ∈ S, (B x).card) = ∑ i : Fin n, (S.filter fun x => i ∈ B x).card := by
  simp only [Finset.card_filter]
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

theorem many (scale : 4*n ≤ D*k) (large : k * S.card < ∑ x ∈ S, (B x).card) :
    ∃ T ⊆ S, S.card < D*T.card ∧ ∀ x ∈ T, k < 2*(B x).card := by
  let T := S.filter fun x => k < 2*(B x).card
  refine ⟨T,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have h : 2 * (∑ x ∈ S, (B x).card) ≤ k * S.card + 2*n*T.card := by
    rw [mul_sum,Nat.mul_comm k,Nat.mul_comm (2*n),← Nat.nsmul_eq_mul,
      ← Nat.nsmul_eq_mul,← sum_const,← sum_const]
    unfold T
    rw [sum_filter,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have c := card_le_univ (B x)
    rw [Fintype.card_fin] at c
    split <;> omega
  have loss : k * S.card < 2*n*T.card := by omega
  have sm : 2*n*T.card ≤ k*(D*T.card) := by
    rw [← mul_assoc,Nat.mul_comm k]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.lt_of_mul_lt_mul_left (loss.trans_le sm)

theorem one (hn : 0 < n) (scale : 4*n ≤ D*k)
    (large : ∀ x ∈ S, k ≤ 4 * (B x).card) :
    ∃ i : Fin n, S.card ≤ D * (S.filter fun x => i ∈ B x).card := by
  by_contra! bad
  letI : NeZero n := ⟨hn.ne'⟩
  have sum := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin n)) fun i _ => bad i
  rw [← mul_sum,← incidence,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id] at sum
  have lo := sum_le_sum large
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,Nat.mul_comm S.card] at lo
  have a := Nat.mul_le_mul_left D lo
  rw [← mul_assoc,← mul_assoc D 4,Nat.mul_comm D 4,mul_assoc 4] at a
  have b := Nat.mul_le_mul_right S.card scale
  rw [mul_assoc 4] at b
  exact (Nat.mul_lt_mul_of_pos_left sum (by decide : 0 < 4)).not_ge (b.trans a)

theorem extend (hn : 0 < n) (scale : 4*n ≤ D*k)
    (small : 4*t ≤ k) (pos : S.Nonempty) (large : ∀ x ∈ S, k < 2*(B x).card) :
    ∃ (L : Vertex n) (T : Finset X), L.card = t ∧ T ⊆ S ∧
      S.card ≤ D^t*T.card ∧ ∀ x ∈ T, L ⊆ B x := by
  induction t with
  | zero => exact ⟨∅,S,rfl,Subset.rfl,by simp,fun _ _ => empty_subset _⟩
  | succ t ih =>
    obtain ⟨L,T,len,sub,big,good⟩ := ih (by omega)
    have fresh (x) (hx : x ∈ T) : k ≤ 4 * (B x \ L).card := by
      rw [card_sdiff_of_subset (good x hx),len]
      have := large x (sub hx)
      omega
    obtain ⟨i,some⟩ := one hn scale fresh
    let U := T.filter fun x => i ∈ B x \ L
    have le : S.card ≤ D^(t+1)*U.card := by
      rw [pow_succ,mul_assoc]
      exact big.trans (Nat.mul_le_mul_left _ some)
    have nz : U.Nonempty := card_pos.mp
      (Nat.pos_of_mul_pos_left ((card_pos.mpr pos).trans_le le))
    obtain ⟨x,hx⟩ := nz
    have outside := (mem_sdiff.mp (mem_filter.mp hx).2).2
    refine ⟨insert i L,U,by rw [card_insert_of_notMem outside,len],
      (filter_subset ..).trans sub,le,?_⟩
    intro y hy
    obtain ⟨hy,hi⟩ := mem_filter.mp hy
    exact insert_subset (mem_sdiff.mp hi).1 (good y hy)

theorem rectangle (hn : 0 < n) (scale : 4*n ≤ D*k)
    (small : 4*t ≤ k) (large : k * S.card < ∑ x ∈ S, (B x).card) :
    ∃ (L : Vertex n) (T : Finset X), L.card = t ∧ T ⊆ S ∧
      S.card < D^(t+1)*T.card ∧ ∀ x ∈ T, L ⊆ B x := by
  obtain ⟨A,sub,big,good⟩ := many scale large
  have ha := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt big))
  obtain ⟨L,T,len,below,bound,ok⟩ := extend hn scale small ha good
  refine ⟨L,T,len,below.trans sub,?_,ok⟩
  rw [pow_succ',mul_assoc]
  exact big.trans_le (Nat.mul_le_mul_left _ bound)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Common
