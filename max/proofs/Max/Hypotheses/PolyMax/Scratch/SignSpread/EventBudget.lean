import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTrim
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Rich

/-! # Two levels of precision in one sample

At depth e we can pay for a starting component at 2ᵉ bits and remove
all rows containing even one resolved exit at 2²ᵉ bits. We still
retain more than 2ᵉ starts with the original common labels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBudget

open Filter Electrostatics Challenge Cube Rates EventBarrier EventTrim FoldCap

set_option autoImplicit false
noncomputable section

variable {n d e : ℕ}

def price (C : ℕ) := 8 * (C+2+2*factor)

theorem room (C : ℕ) (h : price C*n ≤ 2^e) :
    C*n*(2^e+1)^3*2^e + 2*n + 2*factor*n*(2^(2*e)+1)^3*n ≤ 2^(8*e) := by
  have hn : n ≤ 2^e := (Nat.le_mul_of_pos_left _ (show 0 < price C by
    unfold price; omega)).trans h
  have a : 2^e+1 ≤ (2:ℕ)^(2*e)+1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
  have b : 2^(2*e)+1 ≤ (2:ℕ)^(2*e+1) := by
    rw [pow_succ]
    have : 1 ≤ (2:ℕ)^(2*e) := Nat.one_le_two_pow
    omega
  let D := (2^(2*e+1):ℕ)^3
  have cheap : 2*n ≤ 2*n*D*2^e := le_trans
    (Nat.le_mul_of_pos_right _ (show 0 < D by unfold D; positivity))
    (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ ≤ C*n*D*2^e + 2*n*D*2^e + 2*factor*n*D*2^e := by
      refine Nat.add_le_add (Nat.add_le_add ?_ cheap) ?_
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.trans b) 3))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 3)) hn
    _ = price C*n*2^(6*e)*2^e := by
      unfold price D
      rw [← pow_mul,show (2*e+1)*3 = 6*e+3 by omega,pow_add]
      ring
    _ ≤ 2^e*2^(6*e)*2^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = _ := by rw [← pow_add,← pow_add,show e+6*e+e = 8*e by omega]

def Deep (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^depth n d < T.card ∧
      Local.Together p q T (depth n d) ∧ Many.Block p q L T ∧
      ∀ x ∈ T, ∀ i ∈ L, (∃ t, Hits p q i t x) ∧ ¬ Easy p q i (2^(2*depth n d)) x

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Deep n d := by
  obtain ⟨C,select⟩ := Local.select
  filter_upwards [Rich.population hd,Rates.eventual (price C) hd] with n get rates
  intro high
  obtain ⟨p,q,L,T,data,len,big,block⟩ := get high
  have hn : 0 < n := by have := rates.1; omega
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U,sub,loss,hit⟩ := Trim.rectangle data block
  obtain ⟨V,sub',paid,hard⟩ := discard data L U (2^(2*depth n d))
  have old : Many.Block p q L V := fun x hx => block x (sub (sub' hx))
  have fit := (room C rates.2.2.2).trans_lt big
  have small : L.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have spent := paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
  obtain ⟨A,inc,many,h,one⟩ :=
    select p ⟨0,data.active 0⟩ old (depth n d) (by omega)
  refine ⟨hn,p,q,L,A,data,len,many,one,h,?_⟩
  exact fun x hx i hi => ⟨hit x (sub' (inc hx)) i hi,hard x (inc hx) i hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBudget
