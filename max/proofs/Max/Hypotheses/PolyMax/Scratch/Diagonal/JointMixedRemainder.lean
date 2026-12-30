import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrowded

/-! # K231 with all sparsely shared fold regions paid

Keep the same maximizing witness, exclusions, common bearing and
weight cutoff. Only the mixed components surviving repeated removal
at their exact folds are charged to the new physical inequality.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRemainder

open Challenge Electrostatics Level RaySurface SignSpread Filter
open JointWeakFloor JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedKept JointMixedCrowded

set_option autoImplicit false
noncomputable section

variable {n A B d : ℕ}

def unpaid [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin (maxCount n) → Space}
    (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) (a : Plane) :=
  (crowded p q i j (kept s τ 8 a)).card

theorem compare :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} (s : Sample p q 0 z) {i j}, Ready p q → Directed q i j →
      ∀ (τ : ℝ) (a : Plane),
      n * JointMixedMatch.amount s τ i j 8 a ≤ n * unpaid s τ i j a + K*n^56 := by
  obtain ⟨K,cost⟩ := price
  refine ⟨K,?_⟩
  intro n _ p q z s i j r dir τ a
  rw [JointMixedMatch.amount,unpaid,JointMixedCrowded.split r dir,mul_add,add_comm]
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left n (cost r dir _)).trans_eq (by ring)

def Test (n A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a ∧
      ∃ i ∈ senders j, n * unpaid s τ i j a ≤ A*maxCount n + B*n^d

def Target (A B d : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n A B d

theorem weaken (h : JointMixedOne.Target 8 A B d) : Target A B d := by
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,cheap⟩ := test
  have dir : Directed q i j := ⟨(Finset.mem_erase.mp hi).1,b i⟩
  refine ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,le_trans (Nat.mul_le_mul_left _ ?_) cheap⟩
  rw [JointMixedMatch.amount,JointMixedCrowded.split r dir]
  exact Nat.le_add_left ..

theorem reduce (h : Target A B d) : ∃ C, JointMixedOne.Target 8 A C (max d 56) := by
  obtain ⟨K,cost⟩ := compare
  refine ⟨B+K,?_⟩
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,cheap⟩ := test
  have dir : Directed q i j := ⟨(Finset.mem_erase.mp hi).1,b i⟩
  refine ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,(cost s r dir τ a).trans ?_⟩
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [add_mul,← add_assoc]
  exact Nat.add_le_add
    (cheap.trans (Nat.add_le_add_left (Nat.mul_le_mul_left B
      (Nat.pow_le_pow_right hn (le_max_left d 56))) _))
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_right hn (le_max_right d 56)))

theorem polynomial (h : Target A B d) : PolynomialMaxwell := by
  obtain ⟨_,test⟩ := reduce h
  exact JointMixedOne.polynomial test

theorem degree (h : Target A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (4*(A+576)+2))) := by
  obtain ⟨_,test⟩ := reduce h
  obtain ⟨_,inc⟩ := JointMixedOne.recurrence test
  rw [max_eq_left (le_max_right d 56)] at inc
  rw [show 4*(A+576) = 2*(2*(A+64*(8+1))) by ring]
  exact JointWeakDeleteGrowth.isolated inc

theorem forced (no : ¬PolynomialMaxwell) (A B d : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → Cheap s τ a → ∀ i ∈ senders j,
          A*maxCount n + B*n^d < n * unpaid s τ i j a := by
  have fail : ¬Target A B d := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRemainder
