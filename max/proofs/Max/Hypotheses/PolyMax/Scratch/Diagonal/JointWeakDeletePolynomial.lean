import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialContact

/-! # A conditional polynomial bound by a single common merge

At each n ≥ 4 it suffices to choose one full generic maximizing
array and one directed edge. Every family of disjoint opposite
pairs joined on that same moving zero set must have size ≤ C n^a.
This geometric estimate remains open. It would give unsigned loss
at most 2 C n^a + 1 and an isolated-root bound of degree a+1.

A sufficient test is a polynomial list of original observations
meeting all those pairs, including pairs joined via several events.
No bound on the number of distinct moving components alone would
justify this payment.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomial

open Electrostatics Challenge SignSpread
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteContact
open JointWeakDeletePolynomialContact JointWeakDeletePolynomialStep

set_option autoImplicit false
noncomputable section

variable {C a n L : ℕ}

def Test (n L : ℕ) : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n),
    Ready p q ∧ DeleteStart.Full p q ∧ Directed q i j ∧
      ∀ k, Packed p q i j k → k ≤ L

def Criterion (C a : ℕ) := ∀ n, 4 ≤ n → Test n (C * n^a)

def Marked (C a : ℕ) := ∀ n, 4 ≤ n →
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (S : Finset Space),
    Ready p q ∧ DeleteStart.Full p q ∧ Directed q i j ∧ S.card ≤ C * n^a ∧
      ∀ x y, Link p q i j x y → x ∈ S ∨ y ∈ S

theorem charge (h : Marked C a) : Criterion C a := by
  intro n hn
  obtain ⟨p,q,i,j,S,r,full,d,le,cover⟩ := h n hn
  exact ⟨p,q,i,j,r,full,d,fun _ f => (JointWeakDeletePolynomialContact.cover f cover).trans le⟩

theorem pay {B : ℕ} (hn : 2 ≤ n) (test : Test n L) (cost : 2 * L + 1 ≤ B) :
    Paid n B := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨p,q,i,j,r,full,d,le⟩ := test
    have h := le _ (packing r d)
    exact ⟨p,q,i,j,r,full,d,actual (by omega) r d (by omega)⟩

theorem recurrence (hn : 4 ≤ n) (test : Test n (C * n^a)) :
    maxCount n ≤ maxCount (n-1) + 2 * (C * n^a) + 1 := by
  rw [Nat.add_assoc]
  exact step (by omega) (pay (by omega) test le_rfl)

theorem budget (h : Criterion C a) : Budget (2*C+1) a := by
  intro n hn
  apply pay (by omega) (h n hn)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.one_le_pow a n (by omega)) _

theorem isolated (h : Criterion C a) :
    IsolatedBound (fun n => (maxCount 3 + (2*C+1)) * n^(a+1)) :=
  polynomial (budget h)

theorem sufficient (h : Criterion C a) : PolynomialMaxwell := maxwell (budget h)

theorem marked (h : Marked C a) : PolynomialMaxwell := sufficient (charge h)

theorem edge (q : Fin n → ℝ) (hn : 2 ≤ n) : ∃ i j, Directed q i j := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have ne : u ≠ v := fun eq => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val eq)
  rcases le_total |q u| |q v| with le | le
  · exact ⟨u,v,ne,le⟩
  · exact ⟨v,u,ne.symm,le⟩

/-- A bound on all isolated equilibria also pays the test, by marking
every old root. This converse keeps the original degree. -/
theorem necessary (h : IsolatedBound (fun n => C * n^a)) : Marked C a := by
  intro n hn
  obtain ⟨p,q,r,full⟩ := JointWeakDeleteGeneric.full hn
  obtain ⟨i,j,d⟩ := edge q (by omega)
  refine ⟨p,q,i,j,JointWeakDeleteIndex.all p q,r,full,d,?_,?_⟩
  · exact h n (by omega) p q r.prepared.inj r.prepared.active _
      (fun _ hx => JointWeakDeleteIndex.mem_all.mp hx)
  exact fun _ _ link => .inl ((JointWeakDeletePartition.member r.prepared.initial).mpr link.1)

theorem iff_criterion : PolynomialMaxwell ↔ ∃ C a, Criterion C a :=
  ⟨fun ⟨C,a,h⟩ => ⟨C,a,charge (necessary h)⟩,fun ⟨_,_,h⟩ => sufficient h⟩

theorem iff_budget : PolynomialMaxwell ↔ ∃ C a, Budget C a :=
  ⟨fun ⟨C,a,h⟩ => ⟨2*C+1,a,budget (charge (necessary h))⟩,fun ⟨_,_,h⟩ => maxwell h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomial
