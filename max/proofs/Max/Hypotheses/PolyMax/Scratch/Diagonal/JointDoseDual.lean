import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseFinal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBlock

/-! # Two physical comparison directions and reverse credit

Use the larger of the actual pair credit and the strong visible
reverse count. They may include the same roots. Their maximum
costs only a polynomial correction to the original deficit.
At any size the direct strong-block estimate may take over.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDual

open Electrostatics Challenge Level RaySurface Filter JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointOrderStar JointDoseInventory JointCycleStar JointCycleInventory
open JointDoseFinal JointDoseDouble JointDoseBlock JointDoseTarget Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m M k R a J K A B C E d : ℕ}

def allowance {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {j : Fin (m+1)}
    (b : ↥(senders j) → ℕ) (l : ↥(senders j)) :=
  max (2*b l) (bright p q l.val j (2*(m+1)^17)).card

theorem cover (J : ℕ) :
    ∃ D : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {j : Fin (m+1)} {r : Ready p q} {big : Hub q j} (P : Books r big (J*(m+1)^7))
      (l : ↥(senders j)),
      allowance (p := p) (q := q) (bonus P) l ≤ 2*bonus P l + D*(m+1)^52 := by
  obtain ⟨D,exc⟩ := JointCycleLargest.exceptions J 7
  obtain ⟨W,cap⟩ := JointDoseFinal.price
  refine ⟨2*D+27*W,?_⟩
  intro m _ p q j r big P l
  refine max_le (Nat.le_add_right ..) ?_
  have fee : (univ \ (P l).edges).card ≤ D*(m+1)^52 :=
    (exc (P l).largest).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  refine (cap (P l).pairing (P l).edges _).trans ?_
  rw [add_assoc,add_mul (2*D),mul_assoc 2 D]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left 2 fee)
    (cubic (Nat.succ_pos _) W)) _

def Test (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (j : Fin (m+1))
    (T : Finset Space) (F : Finset (Edge (m+1))) (b : ↥(senders j) → ℕ) (N : ℕ) :=
  ∃ S : Finset ↥(senders j), S.Nonempty ∧ ∃ c : Space → ℕ,
    (∀ x ∈ T, Two p q j T F (2*(m+1)^17) S x (c x)) ∧
      (m+1)*(∑ x ∈ T, c x) ≤ S.card*N +
        (m+1)*(∑ l ∈ S, allowance (p := p) (q := q) b l)

theorem choose {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {j : Fin (m+1)}
    {T : Finset Space} {F : Finset (Edge (m+1))} {b : ↥(senders j) → ℕ} {D N : ℕ}
    (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T (2*(m+1)^17) F)
    (h : Test p q j T F b N)
    (cap : ∀ l, allowance (p := p) (q := q) b l ≤ 2*b l + D*(m+1)^52) :
    ∃ l : ↥(senders j), (m+1)*(T.card -
      (saved p q j T F (2*(m+1)^17) l.val).card - 2*b l) ≤ N+D*(m+1)^53 := by
  obtain ⟨S,ne,c,test,budget⟩ := h
  have fee := sum_le_sum (s := S) fun l _ => cap l
  rw [sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum] at fee
  have e : ∀ n s v : ℕ, s*N + n*(2*v + s*(D*n^52)) = s*(N+D*n^53) + n*(2*v) := by
    intros
    ring
  have le := budget.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left (m+1) fee)
    (S.card*N)).trans_eq (e _ _ _))
  obtain ⟨l,_,pay⟩ := JointDoseDouble.select r big sub good ne b c test le
  exact ⟨l,pay⟩

def Target (M k R a J K A B C E d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], Choice m M k R a J K fun p q j T F b =>
    Mass p q j T F C E ∨ Test p q j T F b (A*maxCount (m+1)+B*(m+1)^d)

theorem reduce (h : Target M k R a J K A B C E d) :
    ∃ D, JointDoseTarget.Target M k R a J K A D (max d 56) := by
  obtain ⟨D,cap⟩ := cover J
  obtain ⟨W,fee⟩ := polynomial_fee
  refine ⟨B+D+(C*W+E),?_⟩
  filter_upwards [h] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,hit⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  have hn := Nat.succ_pos m
  rcases hit with direct|test
  · have le := JointDoseBlock.finite r b hf.large.1.sub hf.good direct (fee r b _)
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (senders j).card by
      rw [JointMixedStar.count,Nat.succ_sub_one]
      exact NeZero.pos m)
    refine ⟨⟨l,hl⟩,le_trans (Nat.mul_le_mul_left _
      ((Nat.sub_le ..).trans ((Nat.sub_le ..).trans le))) ?_⟩
    rw [mul_left_comm,← pow_succ']
    exact le_trans (Nat.mul_le_mul (Nat.le_add_left ..)
      (Nat.pow_le_pow_right hn (le_max_right d 56))) (Nat.le_add_left ..)
  obtain ⟨l,pay⟩ := choose r b hf.large.1.sub hf.good test (cap P)
  refine ⟨l,pay.trans ?_⟩
  rw [add_assoc]
  apply Nat.add_le_add_left
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left ..)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))

theorem degree (h : Target M k R a J K A B C E d) :
    ∃ L : ℕ, IsolatedBound (fun n => L*n^(max (max d 56) (A+50))) := by
  obtain ⟨_,test⟩ := reduce h
  simpa only [max_assoc,max_self] using JointDoseDegree.degree test

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDual
