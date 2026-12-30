import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleComparison

/-! # The residual inequality on one donor or on the common star

Choose a fixed walk length before n. The same maximizer, floor, hub and cheap bearing are used before
choosing which comparison to make. In the star comparison charge
kM for reuse and another M to pass from n−1 donors to n copies.
For l = 18 the polynomial allowance and the coefficient of M are
exactly the ones in the original degree statement.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedKept JointMixedStar
open JointMixedScales JointMixedScaleBudget JointMixedScaleComparison

set_option autoImplicit false
noncomputable section

variable {n l A B d : ℕ}

def Bound [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (l m N : ℕ) :=
  (∃ i ∈ senders j, ∀ F, JointMixedWalk.Family p q j T {i} 0 l m F → n*F.card ≤ N) ∨
    (∃ k, ∀ F, JointMixedWalk.Family p q j T (senders j) k l m F →
      F.card + (k+1)*maxCount n ≤ N)

def Test (n l m A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a ∧
      Bound p q j (kept s τ 8 a) l m (A*maxCount n + B*n^d)

def Target (l A B d : ℕ) := ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n l m A B d

theorem weaken (h : JointMixedOne.Target 8 A B d) (l : ℕ) : Target l A B d := by
  refine ⟨2,?_⟩
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,cheap⟩ := test
  have dir : JointWeakDeleteTips.Directed q i j := ⟨(Finset.mem_erase.mp hi).1,b i⟩
  refine ⟨p,q,z,s,τ,j,a,r,f,g,b,o,Or.inl ⟨i,hi,fun F hF => ?_⟩⟩
  have le := Finset.card_le_card hF.mixed
  rw [JointMixedScales.singleton,← JointMixedMinority.cardinality r dir] at le
  exact (Nat.mul_le_mul_left n le).trans cheap

theorem choose (l m : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, 2 ≤ n → Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (τ : ℝ) (a : Plane) (N : ℕ),
      Bound p q j (kept s τ 8 a) l m N →
        ∃ i ∈ senders j, n * JointMixedMatch.amount s τ i j 8 a ≤ N + K*n^(max 56 (3*l+2)) := by
  obtain ⟨K,h⟩ := JointMixedScaleComparison.one l m
  obtain ⟨L,g⟩ := JointMixedScaleComparison.star l m
  refine ⟨K+L,?_⟩
  intro n _ p q z j hn r big s τ a N test
  rcases test with ⟨i,hi,pay⟩ | ⟨k,pay⟩
  · obtain ⟨F,hF,le⟩ := h r big hi s τ a
    exact ⟨i,hi,le.trans (Nat.add_le_add (pay F hF) (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))⟩
  obtain ⟨F,hF,le⟩ := g r big s τ a k
  obtain ⟨i,hi,avg⟩ := JointMixedNetworkPrice.average hn s τ a j
  have small := pay F hF
  rw [add_mul,one_mul] at small
  refine ⟨i,hi,?_⟩
  rw [add_mul]
  omega

theorem reduce (h : Target l A B d) :
    ∃ C, JointMixedOne.Target 8 A C (max d (max 56 (3*l+2))) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨K,price⟩ := choose l m
  refine ⟨B+K,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with n test hn
  intro _
  obtain ⟨p,q,z,s,τ,j,a,r,f,g,b,o,pay⟩ := test
  obtain ⟨i,hi,le⟩ := price hn r b s τ a _ pay
  refine ⟨p,q,z,s,τ,j,a,r,f,g,b,o,i,hi,le.trans ?_⟩
  rw [add_mul,add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))) _

theorem polynomial (h : Target l A B d) : PolynomialMaxwell := by
  obtain ⟨_,test⟩ := reduce h
  exact JointMixedOne.polynomial test

theorem degree (h : Target 18 A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (4*(A+576)+2))) := by
  obtain ⟨_,test⟩ := reduce h
  obtain ⟨_,inc⟩ := JointMixedOne.recurrence test
  rw [show max 56 (3*18+2) = 56 by decide,max_eq_left (le_max_right d 56)] at inc
  rw [show 4*(A+576) = 2*(2*(A+64*(8+1))) by ring]
  exact JointWeakDeleteGrowth.isolated inc

/-- These two tests fail together on every eligible witness at the
same arbitrarily large sizes if Polynomial Maxwell fails. -/
theorem forced (no : ¬PolynomialMaxwell) (l m k A B d : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → Cheap s τ a →
        (∀ i ∈ senders j, ∃ F, JointMixedWalk.Family p q j (kept s τ 8 a) {i} 0 l m F ∧
          A*maxCount n + B*n^d < n*F.card) ∧
        (∃ F, JointMixedWalk.Family p q j (kept s τ 8 a) (senders j) k l m F ∧
          A*maxCount n + B*n^d < F.card) := by
  have fail : ¬(∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n l m (A+(k+1)) B d) :=
    fun h => no (polynomial (l := l) (A := A+(k+1)) (B := B) (d := d) ⟨m,h⟩)
  unfold Test Bound at fail
  push Not at fail
  refine fail.mono fun n bad => ?_
  obtain ⟨inst,h⟩ := bad
  refine ⟨inst,?_⟩
  intro p q z s τ j a r f g b o
  obtain ⟨each,all⟩ := h p q z s τ j a r f g b o
  constructor
  · intro i hi
    obtain ⟨F,hF,gt⟩ := each i hi
    rw [add_mul] at gt
    exact ⟨F,hF,by omega⟩
  obtain ⟨F,hF,gt⟩ := all k
  rw [add_mul] at gt
  exact ⟨F,hF,by omega⟩

/-- The common choices before selecting a donor always exist. -/
theorem witness (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
      (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
      Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a := by
  obtain ⟨⟨p,q⟩,z,r,f,s⟩ := JointWeakDeleteGeneric.maximum hn
  obtain ⟨τ,g⟩ := exists_floor r.prepared.inj r.prepared.active r.net
  obtain ⟨j,b⟩ := JointMixedStar.choose q
  obtain ⟨a,o⟩ := exists_cheap r.prepared.inj r.prepared.active s τ
  exact ⟨p,q,z,s,τ,j,a,r,f,g,b,o⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleTarget
