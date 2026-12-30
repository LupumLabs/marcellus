import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetworkPrice

/-! # A K231 reduction using reuse across donors

It suffices to bound subfamilies satisfying two simultaneous lower
bounds. Count donors at each start, and count actual mixed components
of the same donor at each fold region. Both counts are internal to
the subfamily. All starts are retained on one fixed bearing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetworkTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedStar JointMixedKept
open JointMixedNetwork JointMixedNetworkPrice JointMixedCrowded JointMixedMinority

open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k A B d : ℕ}

structure Supported [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (k : ℕ) (F : Finset (Edge n)) : Prop where
  mixed : F ⊆ pool p q j T
  roots : ∀ e ∈ F, ∀ x ∈ starts T e.2, k < (donors T x F).card
  folds : ∀ e ∈ F, ∀ U, hit p q e.1 j U e.2 →
    n^51 < ((slice F e.1).filter (hit p q e.1 j U)).card

theorem supported [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (k : ℕ) : Supported p q j T k (network p q j T k) :=
  ⟨JointMixedNetwork.sub,fun _ h _ hx => reuse h hx,fun _ h _ hu => share h hu⟩

def Test (n k A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a ∧
      ∀ F, Supported p q j (kept s τ 8 a) k F → F.card ≤ A*maxCount n + B*n^d

def Target (k A B d : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n k A B d

theorem sum (h : Target k A B d) :
    ∃ C, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
        Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a ∧
        JointMixedMatch.total s τ j 8 a ≤ (A+k)*maxCount n + C*n^(max d 56) := by
  obtain ⟨K,cost⟩ := JointMixedNetworkPrice.total
  refine ⟨B+K,?_⟩
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,pay⟩ := test
  have residual := pay _ (supported p q j (kept s τ 8 a) k)
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have lo := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hn (le_max_left d 56))
  have hi := Nat.mul_le_mul_left K (Nat.pow_le_pow_right hn (le_max_right d 56))
  refine ⟨p,q,z,s,τ,j,a,r,f,g,b,o,(cost r b s τ a k).trans ?_⟩
  rw [add_mul,add_mul]
  omega

theorem reduce (h : Target k A B d) : ∃ C, JointMixedOne.Target 8 (A+k+1) C (max d 56) := by
  obtain ⟨C,sums⟩ := sum h
  refine ⟨C,?_⟩
  filter_upwards [sums,eventually_ge_atTop 2] with n test hn
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,pay⟩ := test
  obtain ⟨i,hi,low⟩ := average hn s τ a j
  refine ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,low.trans ?_⟩
  exact (Nat.add_le_add_right pay _).trans_eq (by ring)

theorem polynomial (h : Target k A B d) : PolynomialMaxwell := by
  obtain ⟨_,test⟩ := reduce h
  exact JointMixedOne.polynomial test

theorem degree (h : Target k A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (4*(A+k+1+576)+2))) := by
  obtain ⟨_,test⟩ := reduce h
  obtain ⟨_,inc⟩ := JointMixedOne.recurrence test
  rw [max_eq_left (le_max_right d 56)] at inc
  rw [show 4*(A+k+1+576) = 2*(2*(A+k+1+64*(8+1))) by ring]
  exact JointWeakDeleteGrowth.isolated inc

/-- A refusal of Polynomial Maxwell must support both kinds of crowding
simultaneously, even with an arbitrarily large fixed reuse threshold. -/
theorem forced (no : ¬PolynomialMaxwell) (k A B d : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → Cheap s τ a →
        ∃ F, Supported p q j (kept s τ 8 a) k F ∧ A*maxCount n + B*n^d < F.card := by
  have fail : ¬Target k A B d := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetworkTarget
