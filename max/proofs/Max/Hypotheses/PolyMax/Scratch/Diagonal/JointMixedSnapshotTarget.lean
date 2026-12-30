import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSnapshot
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDegree

/-! # A sufficient estimate using distinct points and initial sign counts

After the original cheap bearing one may use any nonempty subset
of the donors. A singleton and the full star are allowed. Prices
are expressed in the units of K231, with no factor for donors that
give the same spatial point.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSnapshotTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedKept JointMixedStar
open JointMixedSnapshot JointMixedConfinement JointMixedSectionPrice

set_option autoImplicit false
noncomputable section

variable {n A B d : ℕ}

def Bound [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (N : ℕ) :=
  ∃ I : Finset (Fin n), I.Nonempty ∧ I ⊆ senders j ∧
    ∃ l ≤ 18, ∃ τ : ℝ, 0 < τ ∧ τ ≤ JointMixedConfinement.level n l ∧
      ∀ S : Finset Space, (∀ z ∈ S, Spot p q j I l τ z) →
        n * (S.card + I.card * charge p q T 18 l) ≤ I.card * N

def Test (n A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (b : ℝ) (j : Fin n) (u : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q b ∧ Hub q j ∧ Cheap s b u ∧
      Bound p q j (kept s b 8 u) (A*maxCount n + B*n^d)

def Target (A B d : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n A B d

theorem choose :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {N : ℕ}, Ready p q → Hub q j → Bound p q j T N →
      ∃ i ∈ senders j, n * JointMixedPacking.count p q i j T ≤ N + K*n^56 := by
  obtain ⟨K,cost⟩ := JointMixedSnapshot.subset
  refine ⟨K,?_⟩
  rintro n _ p q j T N r big ⟨I,live,hi,l,le,τ,tp,small,price⟩
  obtain ⟨S,hit,pay⟩ := cost r big hi T l le τ tp small
  let f (i) := JointMixedPacking.count p q i j T
  obtain ⟨i,mem,best⟩ := I.exists_min_image f live
  have avg : (∑ _a ∈ I, f i) ≤ ∑ a ∈ I, f a := Finset.sum_le_sum best
  rw [Finset.sum_const,smul_eq_mul] at avg
  refine ⟨i,hi mem,le_of_mul_le_mul_left ?_ (Finset.card_pos.mpr live)⟩
  calc
    _ = n * (I.card * f i) := mul_left_comm ..
    _ ≤ n * (S.card + I.card * charge p q T 18 l + I.card * (K*n^55)) :=
      Nat.mul_le_mul_left _ (avg.trans pay)
    _ ≤ I.card * N + n * (I.card * (K*n^55)) := by
      rw [mul_add n (_ + _)]
      exact Nat.add_le_add_right (price S hit) _
    _ = _ := by ring

theorem reduce (h : Target A B d) : ∃ C, JointMixedOne.Target 8 A C (max d 56) := by
  obtain ⟨K,best⟩ := choose
  refine ⟨B+K,?_⟩
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,b,j,u,r,f,g,big,obs,lim⟩ := test
  obtain ⟨i,mem,pay⟩ := best r big lim
  refine ⟨p,q,z,s,b,j,u,r,f,g,big,obs,i,mem,pay.trans ?_⟩
  rw [add_mul,add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (NeZero.pos n) (le_max_left ..)))
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (NeZero.pos n) (le_max_right ..)))) _

theorem degree (h : Target A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d 56) (2*A+100))) := by
  obtain ⟨_,one⟩ := reduce h
  simpa only [max_eq_left (le_max_right d 56)] using JointMixedDegree.one one

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSnapshotTarget
