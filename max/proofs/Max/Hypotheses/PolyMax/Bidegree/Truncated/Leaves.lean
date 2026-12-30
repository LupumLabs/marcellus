import Max.Hypotheses.PolyMax.Bidegree.Linear
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Split
import Mathlib.Data.Nat.Choose.Basic

/-! # Terminal budgets for the two blocks

An overfull block kills the quotient whenever at least one degree is
available there. If no second-block degree is left, use only the
spatial equations already chosen. A further hyperplane cut gives the
usual binomial dimension of polynomials on an affine subspace.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

open Set

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β] {t : ι → ℝ} {s u : Finset ι}
    {S : Rows α β} {x h k : ℕ}

omit [Fintype α] [Fintype β] in
private theorem block {V : Submodule ℝ (Form α β)} {γ : Type} [Fintype γ]
    (z : γ → Form α β) (inj : Function.Injective t) (size : Fintype.card γ ≤ s.card)
    {d e a : Degree} (le : a + e ≤ d) (eq : level α β a = linear z)
    (rows : ∀ i ∈ s, ∃ b ∈ S, b.d = a ∧ b.f = affine z (t i))
    (rel : Contains V d S) (prev : Fintype.card γ = s.card → level α β e ≤ V) :
    level α β (a+e) ≤ V := by
  rw [add,eq,Submodule.mul_le]
  intro f hf g hg
  apply affine_span z inj size (V.comap (LinearMap.mulRight ℝ g)) _ _ hf
  · intro eq
    change 1 * g ∈ V
    rw [one_mul]
    exact prev eq hg
  intro i hi
  obtain ⟨b,hb,rfl,h⟩ := rows i hi
  change affine z (t i) * g ∈ V
  rw [← h]
  exact rel b hb e le g hg

omit [Fintype β] in
theorem excess_x (inj : Function.Injective t) (size : Fintype.card α < s.card)
    (rows : ∀ i ∈ s, xrow (t i) ∈ S) :
    ReducesAt S (x+1,h) 0 := by
  refine ⟨∅,le_rfl,fun V rel _ => ?_⟩
  rw [show (x+1,h) = (1,0)+(x,h) from Prod.ext (Nat.add_comm x 1) (Nat.zero_add h).symm]
  exact block left inj size.le (by simp [add_comm]) l1
    (fun i hi => ⟨_,rows i hi,rfl,rfl⟩) rel fun e => (size.ne e).elim

omit [Fintype α] in
theorem excess_y (inj : Function.Injective t) (size : Fintype.card β < u.card)
    (rows : ∀ i ∈ u, yrow (t i) ∈ S) :
    ReducesAt S (x,h+1) 0 := by
  refine ⟨∅,le_rfl,fun V rel _ => ?_⟩
  rw [show (x,h+1) = (0,1)+(x,h) from Prod.ext (Nat.zero_add x).symm (Nat.add_comm h 1)]
  exact block right inj size.le (by simp [add_comm]) r1
    (fun i hi => ⟨_,rows i hi,rfl,rfl⟩) rel fun e => (size.ne e).elim

theorem full (inj : Function.Injective t) (sx : Fintype.card α = s.card)
    (hx : ∀ i ∈ s, xrow (t i) ∈ S)
    (hy : h = 0 ∨ ∃ u : Finset ι, Fintype.card β = u.card ∧ ∀ i ∈ u, yrow (t i) ∈ S) :
    ReducesAt S (x,h) 1 := by
  classical
  refine ⟨{1},by simp,fun V rel base => ?_⟩
  suffices all : ∀ a b : ℕ, a ≤ x → b ≤ h → level α β (a,b) ≤ V from
    all _ _ le_rfl le_rfl
  intro a b ha hb
  induction a with
  | succ a ih =>
    rw [show (a+1,b) = (1,0)+(a,b) from Prod.ext (Nat.add_comm a 1) (Nat.zero_add b).symm]
    exact block left inj sx.le ⟨by change 1+a ≤ _; omega, by simpa⟩ l1
      (fun i hi => ⟨_,hx i hi,rfl,rfl⟩) rel fun _ => ih (by omega)
  | zero =>
    induction b with
    | succ b ih =>
      rcases hy with e|⟨u,sy,hu⟩
      · omega
      rw [show (0,b+1) = (0,1)+(0,b) from Prod.ext rfl (Nat.add_comm b 1)]
      exact block right inj sy.le ⟨ha,by change 1+b ≤ _; omega⟩ r1
        (fun i hi => ⟨_,hu i hi,rfl,rfl⟩) rel fun _ => ih (by omega)
    | zero =>
      rw [zero,Submodule.one_le]
      exact base _ (by simp)

theorem spatial [Fintype ι] (inj : Function.Injective t)
    (enough : Fintype.card α ≤ Fintype.card ι) (sx : Fintype.card α = s.card + k)
    (hx : ∀ i ∈ s, xrow (t i) ∈ S) :
    ReducesAt S (x,0) ((x+k).choose k) := by
  classical
  induction x generalizing k s S with
  | zero =>
    rw [Nat.zero_add,Nat.choose_self]
    refine ⟨{1},by simp,fun V _ base => ?_⟩
    rw [zero,Submodule.one_le]
    exact base _ (by simp)
  | succ x ih =>
    induction k generalizing s S with
    | zero =>
      rw [Nat.choose_zero_right]
      exact full inj sx hx (.inl rfl)
    | succ k inner =>
      obtain ⟨i,_,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show s.card < (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
      rw [show x+1+(k+1) = (x+(k+1))+1 by omega,Nat.choose_succ_succ']
      apply ReducesAt.cut (a := xrow (t i)) (d := (x+1,0)) (e := (x,0))
        (Prod.ext (Nat.add_comm 1 x) rfl)
      · rw [show x+(k+1) = x+1+k by omega]
        apply inner (s := insert i s) (by rw [Finset.card_insert_of_notMem fresh]; omega)
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|m
        · exact mem_insert _ _
        exact mem_insert_of_mem _ (hx _ m)
      exact ih sx hx

end
end Max.Hypotheses.PolyMax.Bidegree.Truncated
