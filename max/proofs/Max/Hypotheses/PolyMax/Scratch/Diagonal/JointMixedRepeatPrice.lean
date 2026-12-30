import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeatRoots

/-! # Simultaneous budget for repeated configurations of actual pairs

The price polynomial depends on the fixed finite tests. Neither
the power of n nor the coefficient of the original population does.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeatPrice

open Electrostatics JointWeakDeleteGeneric JointMixedNetwork JointMixedStar
open JointMixedRepeat JointMixedScales JointMixedScaleBudget
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n a l r : ℕ} [NeZero n] {B : ℕ → Type} [∀ r, Fintype (B r)] {p : Fin n → Space}
  {q : Fin n → ℝ} {T : Finset Space} {I : Finset (Fin n)} {j : Fin n}

theorem paid {K : ℕ} (sz : (cells p q T l).card ≤ K * n * (bits n l+1)^3)
    (hz : (l,r) ∈ levels a) (B : ℕ → Type) [∀ r, Fintype (B r)] (I : Finset (Fin n)) :
    (keys p q T I B (l,r)).card * allowance n a l r ≤
      I.card * (K * 87^3 * Fintype.card (B r) * n^(order a+1)) := by
  have one : 1 ≤ n^l := Nat.one_le_pow _ _ (NeZero.pos n)
  have size : (cells p q T l).card ≤ K*n*(87*n^l)^3 := by
    refine sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    unfold bits
    omega
  have lim : 3*l+r ≤ order a := (Finset.mem_filter.mp hz).2
  have balance : n^(3*l+r)*allowance n a l r = n^(order a) := by
    rw [allowance,← pow_add,Nat.add_sub_of_le lim]
  simp only [keys,Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ I.card * (n^r * (K*n*(87*n^l)^3 * Fintype.card (B r))) * allowance n a l r := by gcongr
    _ = I.card * (K*87^3 * Fintype.card (B r) * n) * (n^(3*l+r)*allowance n a l r) := by ring
    _ = _ := by rw [balance]; ring

theorem budget (a : ℕ) (B : ℕ → Type) [∀ r, Fintype (B r)] :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      (T : Finset Space) (I : Finset (Fin n)), (∃ i, q i ≠ 0) →
      ∑ t ∈ labels p q T I B a, fee n a t ≤ I.card*(C*n^(order a+1)) := by
  obtain ⟨K,inv⟩ := JointMixedStationary.inventory
  refine ⟨∑ z ∈ levels a, K*87^3 * Fintype.card (B z.2),?_⟩
  intro n _ p q T I act
  rw [labels,Finset.sum_sigma,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  rintro ⟨l,r⟩ hz
  change ∑ _t ∈ keys p q T I B (l,r), allowance n a l r ≤ _
  rw [Finset.sum_const,smul_eq_mul]
  exact paid (p := p) (q := q) (T := T) (inv (p := p) act (bits n l) T) hz B I

theorem price (a : ℕ) (B : ℕ → Type) [∀ r, Fintype (B r)] :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (k : ℕ) (P : Rule n B), MonotoneRule P →
        ∃ F, Repeated p q j T I k a P F ∧
          (pairs p q j T I).card ≤ F.card + (k*T.card + I.card * (C*n^(order a+1))) := by
  obtain ⟨K,h⟩ := JointMixedScalePrice.extend
  obtain ⟨C,g⟩ := budget a B
  refine ⟨K * (2^3+(a+1)*97^3) + C,?_⟩
  intro n _ p q j I r big hi T k P mono
  have up : ∀ t, ∀ U V : Finset (Edge n), U ⊆ V → ∀ e,
      hit p q T P a t U e → hit p q T P a t V e := by
    rintro t U V sub e ⟨hz,eq,x,hx,lo,reg,ok⟩
    exact ⟨hz,eq,x,hx,lo,reg,mono _ _ _ _ _ _ _ _ sub ok⟩
  obtain ⟨F,s,d,le⟩ := h r big hi T k (tests n a) _ (fee n a) _ up (cover P a)
  refine ⟨F,JointMixedRepeatRoots.extract r s d,le.trans (Nat.add_le_add_left ?_ _)⟩
  have first := Nat.mul_le_mul_left (I.card*(K*n)) (JointMixedScaleBudget.budget n a)
  have next := g (p := p) T I ⟨0,r.prepared.active 0⟩
  exact (Nat.add_le_add (Nat.add_le_add_left first (k*T.card)) next).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeatPrice
