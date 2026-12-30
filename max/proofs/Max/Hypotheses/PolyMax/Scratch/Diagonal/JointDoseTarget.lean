import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSplit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleTarget

/-! # A single credited deficit after the prescribed choices

Count distinct starts and spend the original packing's final pairs.
The factor two in the inventory cancels the factor two in the step.
No parity rounding of A or uniformity over families is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedStar JointMixedNetwork JointMixedKept
open JointCycleEnds JointCycleInventory JointCycleStar JointOrderFamily JointDoseDebit
open JointPolynomialPrice JointCycleLargest
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m M k R a J K A B d : ℕ}

def bonus [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
    {j : Fin (m+1)} {r : Ready p q} {big : Hub q j} {L : ℕ}
    (P : Books r big L) (l : ↥(senders j)) :=
  (credit (P l).pairing (P l).edges).card

def Choice (m M k R a J K : ℕ) [NeZero m]
    (check : (Fin (m+1) → Space) → (Fin (m+1) → ℝ) → (j : Fin (m+1)) →
      Finset Space → Finset (Edge (m+1)) → (↥(senders j) → ℕ) → Prop) : Prop :=
  ∃ (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (z : Fin (maxCount (m+1)) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin (m+1)) (u : Plane) (r : Ready p q)
    (big : Hub q j), DeleteStart.Full p q ∧ Floor p q τ ∧ Cheap s τ u ∧
      ∃ (P : Books r big (J*(m+1)^7)), ∃ F, Prepared P (kept s τ 8 u) M k R a 2 K F ∧
        check p q j (kept s τ 8 u) F (bonus P)

def Target (M k R a J K A B d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], Choice m M k R a J K fun p q j T F b =>
    ∃ l : ↥(senders j), (m+1) *
      (T.card - (JointDoseInventory.saved p q j T F (2*(m+1)^17) l.val).card - 2*b l) ≤
        A*maxCount (m+1) + B*(m+1)^d

theorem available (M k R J : ℕ) :
    ∃ K : ℕ, ∀ m : ℕ, ∀ [NeZero m], 4 ≤ m+1 → ∀ a,
      Choice m M k R a J K (fun _ _ _ _ _ _ => True) := by
  obtain ⟨K,h⟩ := JointOrderTarget.available M k R J
  refine ⟨K,?_⟩
  intro m _ hn a
  obtain ⟨p,q,z,s,τ,j,u,r,big,f,hg,obs,P,F,hf,_⟩ := h m hn a
  exact ⟨p,q,z,s,τ,j,u,r,big,f,hg,obs,P,F,hf,trivial⟩

private theorem absorb {n v w C : ℕ} (hn : 0 < n)
    (low : n*(2*v) ≤ A*maxCount n + B*n^d) (fee : w ≤ C*n^50) :
    2000*linear n*(n*(v+w)) ≤ (1000*linear n*A+n)*maxCount n +
      2000*linear n*(B+2*C)*n^(max d 51) := by
  have h := combine hn low (Nat.mul_le_mul_left 2 fee |>.trans_eq (mul_assoc 2 C _).symm)
  rw [← mul_add] at h
  calc
    _ = 1000*linear n*(n*(2*(v+w))) := by ring
    _ ≤ 1000*linear n*(A*maxCount n+(B+2*C)*n^(max d 51)) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by
      rw [add_mul _ n (maxCount n)]
      nlinarith only [Nat.zero_le (n*maxCount n),Nat.zero_le
        (1000*linear n*(B+2*C)*n^(max d 51))]

theorem recurrence (h : Target M k R a J K A B d) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, 1000*linear n*n*change n ≤
      (1000*linear n*A+69305*n)*maxCount n + C*linear n*n^(max d 56) := by
  obtain ⟨D,small⟩ := exceptions J 7
  obtain ⟨W,cost⟩ := JointPolynomialCrowd.bounds
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  refine ⟨2000*(B+2*D)+20000*W+1000,?_⟩
  filter_upwards [eventually_ge_atTop (N+2),eventually_ge_atTop 200000000] with n hn high
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨p,q,z,s,τ,j,u,r,big,f,g,o,P,F,hf,l,low⟩ := large m (by omega)
    have cap := credited big hf.large.1.sub hf.good (P l).pairing (P l).edges
    have pay := (Nat.mul_le_mul_left (m+1) cap).trans low
    rw [show max d 56 = max (max d 51) 56 by omega]
    exact JointMixedRate.charge high s r g o (cost (by omega) ⟨0,r.prepared.active 0⟩ s)
      (JointCycleAccount.retained f (P l).pairing (P l).edges s τ u)
      (absorb (Nat.succ_pos m) pay (small (P l).largest))

theorem degree (h : Target M k R a J K A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max (max d 56) (A+100))) := by
  obtain ⟨_,inc⟩ := recurrence h
  exact JointMixedDegree.isolated inc

theorem polynomial (h : Target M k R a J K A B d) : PolynomialMaxwell := by
  obtain ⟨C,b⟩ := degree h
  exact ⟨C,_,b⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseTarget
