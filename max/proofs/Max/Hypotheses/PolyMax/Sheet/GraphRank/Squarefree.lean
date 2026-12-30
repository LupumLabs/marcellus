import Max.Hypotheses.PolyMax.Sheet.GraphRank.Powers

/-! # Reduction by a common denominator

Suppose the square of each second-block variable is rational in the base
samples with common denominator Q. Every repeated label can be paired
and cleared by one more copy of Q. Keep track of the pairs separately
from the remaining squarefree product.
-/

namespace Max.Hypotheses.PolyMax.Sheet.GraphRank

open Bidegree Set

set_option autoImplicit false
noncomputable section

variable {J α β : Type} {z : J → Point α β} {L : Submodule ℝ (J → ℝ)}
    {A B a h : ℕ} {Q : J → ℝ}

private theorem advance {ι : Type} {U V : Set (Form α β)}
    {M : Submodule ℝ (Form α β)} (slot : ι → Form α β)
    (base : M ≤ Submodule.span ℝ U) (inc : U ⊆ V)
    (step : ∀ f ∈ U, ∀ i, f * slot i ∈ V) :
    M * linear slot ≤ Submodule.span ℝ V := by
  rw [Submodule.mul_le]
  intro f hf g hg
  let T := Submodule.span ℝ V
  have left : Submodule.span ℝ U ≤ T.comap (LinearMap.mulRight ℝ g) := by
    apply Submodule.span_le.mpr
    intro y hy
    have right : linear slot ≤ T.comap (LinearMap.mulLeft ℝ y) := by
      refine sup_le (Submodule.one_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · change y * 1 ∈ T
        rw [mul_one]
        exact Submodule.subset_span (inc hy)
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (step _ hy i)
    exact right hg
  exact left (base hf)

def reduced (z : J → Point α β) (L : Submodule ℝ (J → ℝ)) (Q : J → ℝ)
    (A B a h : ℕ) : Set (Form α β) :=
  {f | ∃ (s : Finset β) (k : ℕ) (p : J → ℝ), s.card + 2*k ≤ h ∧
    p ∈ L^(A*a+B*k) ∧ Q^k * eval z f = p * ∏ i ∈ s, eval z (right i)}

private theorem spatial (one : 1 ∈ L) (hx : ∀ i, eval z (left i) ∈ L^A)
    (base : level α β (a,h) ≤ Submodule.span ℝ (reduced z L Q A B a h)) :
    level α β (a+1,h) ≤ Submodule.span ℝ (reduced z L Q A B (a+1) h) := by
  rw [show ((a+1,h) : Degree) = (a,h) + (1,0) by rfl,add,l1]
  refine advance _ base ?_ ?_
  · rintro f ⟨s,k,p,sz,mem,eq⟩
    refine ⟨s,k,p,sz,grow one ?_ mem,eq⟩
    rw [Nat.mul_succ]
    omega
  rintro f ⟨s,k,p,sz,mem,eq⟩ i
  refine ⟨s,k,p * eval z (left i),sz,?_,?_⟩
  · rw [Nat.mul_succ,add_right_comm]
    exact times mem (hx i)
  change Q^k * (eval z f * eval z (left i)) = _
  rw [← mul_assoc,eq]
  ac_rfl

private theorem radial (hy : ∀ i, Q * eval z (right i)^2 ∈ L^B)
    (base : level α β (a,h) ≤ Submodule.span ℝ (reduced z L Q A B a h)) :
    level α β (a,h+1) ≤ Submodule.span ℝ (reduced z L Q A B a (h+1)) := by
  classical
  rw [show ((a,h+1) : Degree) = (a,h) + (0,1) by rfl,add,r1]
  refine advance _ base ?_ ?_
  · rintro f ⟨s,k,p,sz,mem,eq⟩
    exact ⟨s,k,p,by omega,mem,eq⟩
  rintro f ⟨s,k,p,sz,mem,eq⟩ i
  by_cases hi : i ∈ s
  · refine ⟨s.erase i,k+1,p * (Q * eval z (right i)^2),
      by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i,hi⟩; omega,?_,?_⟩
    · rw [Nat.mul_succ,← add_assoc]
      exact times mem (hy i)
    change Q^(k+1) * (eval z f * eval z (right i)) = _
    rw [pow_succ,show Q^k * Q * (eval z f * eval z (right i)) =
      (Q^k * eval z f) * (Q * eval z (right i)) by ac_rfl,eq,
      ← Finset.mul_prod_erase _ _ hi,pow_two]
    ac_rfl
  refine ⟨insert i s,k,p,by rw [Finset.card_insert_of_notMem hi]; omega,mem,?_⟩
  change Q^k * (eval z f * eval z (right i)) = _
  rw [← mul_assoc,eq,Finset.prod_insert hi]
  ac_rfl

theorem reduce (one : 1 ∈ L) (hx : ∀ i, eval z (left i) ∈ L^A)
    (hy : ∀ i, Q * eval z (right i)^2 ∈ L^B) (a h : ℕ) :
    level α β (a,h) ≤ Submodule.span ℝ (reduced z L Q A B a h) := by
  induction a with
  | succ a ih => exact spatial one hx ih
  | zero =>
    induction h with
    | succ h ih => exact radial hy ih
    | zero =>
      rw [zero,Submodule.one_le]
      exact Submodule.subset_span ⟨∅,0,1,by simp,by simp [Submodule.one_le.mp
        (le_refl (1 : Submodule ℝ (J → ℝ)))],by simp; rfl⟩

end
end Max.Hypotheses.PolyMax.Sheet.GraphRank
