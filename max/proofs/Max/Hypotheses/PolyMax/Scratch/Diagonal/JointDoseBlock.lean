import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseIncidence

/-! # A direct degree-55 exit from a block of strong senders

At most O(n^53) starts can have more strong senders
than the local unpaid price. A positive fraction of such starts,
up to polynomial losses, bounds the original maximum directly.
This also works for total incidence surplus on one fixed pool.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBlock

open Electrostatics Challenge Level RaySurface Filter JointWeakFloor JointWeakDeleteGeneric
open JointMixedStar JointMixedNetwork JointMixedKept JointOrderStar JointDoseIncidence
open JointPolynomialPrice JointDoseDouble Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m A B K M k R a J : ℕ}

def crowded [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (S : Finset ↥(senders j)) :=
  T.filter fun x => ∃ c, Two p q j T F (2*n^17) S x c ∧ c < (block p q j (2*n^17+26) S x).card

theorem cubic (hn : 0 < n) (K : ℕ) :
    K*n*(2*n^17+1)^3 ≤ 27*K*n^52 := by
  have h : 2*n^17+1 ≤ 3*n^17 := by have := Nat.one_le_pow 17 n hn; omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)).trans_eq (by ring)

theorem deep_cubic (hn : 0 < n) (K : ℕ) :
    K*n*(2*n^17+26+1)^3 ≤ 29^3*K*n^52 := by
  have h : 2*n^17+26+1 ≤ 29*n^17 := by have := Nat.one_le_pow 17 n hn; omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)).trans_eq (by ring)

theorem polynomial_fee :
    ∃ D : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ (T : Finset Space) (S : Finset ↥(senders j)),
        (∑ l ∈ S, (trips p q j (2*n^17+26) T l).card) ≤ D*n^53 := by
  obtain ⟨K,h⟩ := JointDoseIncidence.bound
  refine ⟨29^3*K,?_⟩
  intro n _ p q j r big T S
  have le : S.card ≤ n := by
    apply (card_le_univ S).trans
    rw [Fintype.card_coe,JointMixedStar.count]
    omega
  exact (h r big _ T S).trans ((Nat.mul_le_mul le (deep_cubic (NeZero.pos n) K)).trans_eq
    (by ring))

theorem retains [NeZero n] (hn : 200000000 ≤ n) {p : Fin n → Space} {q : Fin n → ℝ}
    {z : Fin (maxCount n) → Space} (s : Sample p q 0 z) {b : ℝ} {u : Plane}
    (r : Ready p q) (floor : Floor p q b) (obs : Cheap s b u) :
    maxCount n ≤ 2*(kept s b 8 u).card + 20*JointMixedCost.cost s := by
  have le := JointMixedDropped.priced hn r.prepared.inj r.prepared.active floor s obs
  have inv := JointDoseRate.inventory s b u
  have big : 100000000 ≤ linear n := by have := (JointPolynomialPrice.range n).2; omega
  have margin := Nat.mul_le_mul_right (maxCount n) big
  have eq := congrArg (fun t => linear n * t) inv
  rw [mul_add] at eq
  apply Nat.le_of_mul_le_mul_left _ (show 0 < linear n by omega)
  rw [mul_add,mul_left_comm (linear n) 2,mul_left_comm (linear n) 20]
  simp only [mul_assoc] at le
  omega

def Mass [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (A B : ℕ) :=
  ∃ S : Finset ↥(senders j),
    T.card ≤ A*(crowded p q j T F S).card + B*n^55 ∨
    ∃ c : Space → ℕ, (∀ x ∈ T, Two p q j T F (2*n^17) S x (c x)) ∧
      T.card ≤ A*((∑ x ∈ T, (block p q j (2*n^17+26) S x).card) - ∑ x ∈ T, c x) + B*n^55

theorem finite [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
    {T : Finset Space} {F : Finset (Edge n)} (r : Ready p q) (big : Hub q j)
    (sub : F ⊆ pool p q j T) (good : Good p q j T (2*n^17) F) (h : Mass p q j T F A B)
    {D : ℕ} (fee : ∀ S : Finset ↥(senders j),
      (∑ l ∈ S, (trips p q j (2*n^17+26) T l).card) ≤ D*n^53) :
    T.card ≤ (A*D+B)*n^55 := by
  obtain ⟨S,hit⟩ := h
  have hi := (fee S).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right
    (NeZero.pos n) (show 53 ≤ 55 by decide)))
  rw [add_mul,mul_assoc]
  rcases hit with many|⟨c,test,many⟩
  · exact many.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      ((sparse r big sub good le_rfl).trans hi)) _)
  have net := density r big sub good le_rfl test
  exact many.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.sub_le_iff_le_add'.mpr (net.trans (Nat.add_le_add_left hi _)))) _)

def Target (M k R a J K A B : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K
    fun p q j T F => Mass p q j T F A B

theorem degree (h : Target M k R a J K A B) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^55) := by
  obtain ⟨D,fee⟩ := polynomial_fee
  obtain ⟨W,cost⟩ := JointPolynomialCrowd.bounds
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  apply JointPolynomialGate.extend (c := 2*(A*D+B)+20*W)
  filter_upwards [eventually_ge_atTop (N+2),eventually_ge_atTop 200000000] with n hn high
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨p,q,z,s,τ,j,u,r,b,_,g,o,P,F,hf,hit⟩ := large m (by omega)
    have le := finite r b hf.large.1.sub hf.good hit (fee r b _)
    have small : JointMixedCost.cost s ≤ W*(m+1)^55 :=
      cost (by omega) ⟨0,r.prepared.active 0⟩ s
    exact (retains high s r g o).trans ((Nat.add_le_add (Nat.mul_le_mul_left 2 le)
      (Nat.mul_le_mul_left 20 small)).trans_eq (by
        rw [add_mul _ (20*W),mul_assoc 2,mul_assoc 20]))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBlock
