import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchInventory
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSupport

/-! # Distinct regular roots on one shortened array

The selected support and all original claims precede the choice
of the new strengths. We then discard only the extremal starts
for that one simultaneous transfer.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPay

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar
open JointBatchThrough JointBatchLimit JointBatchSupport
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m t : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)}

theorem common :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → 4 ≤ I.card → I.card < n →
      (∀ i ∉ I, Q i = 0) → ∀ (m : ℕ) (T X : Finset Space),
      X ⊆ T → ∃ (e : Fin I.card ↪ Fin n) (v : Fin I.card → ℝ) (U : Finset Space),
        Set.range e = I ∧ JointWeakDeleteIndex.Regular (p ∘ e) v ∧ U ⊆ hits p q Q j m X ∧
        (hits p q Q j m X).card ≤ U.card + K*n^2*(m+1)^3 ∧
        ∃ f : U → Space, Function.Injective f ∧ (∀ x, Nondegenerate (p ∘ e) v (f x)) ∧
          ∀ x z, Reach p q (pad e v) x.val z ↔ z = f x := by
  obtain ⟨K,h⟩ := JointBatchInventory.price
  refine ⟨K,?_⟩
  intro n _ p q Q j I r big large small off m T X inT
  let e := (I.orderEmbOfFin rfl).toEmbedding
  have rng : Set.range e = I := I.range_orderEmbOfFin rfl
  have van : ∀ i ∉ Set.range e, Q i = 0 := by rw [rng]; exact off
  obtain ⟨v,reg,act,inc⟩ := perturb r large small van j m T
  have keep : hits p q Q j m X ⊆ hits p q (pad e v) j m T :=
    (Finset.filter_subset_filter _ inT).trans inc
  obtain ⟨U,sub,le,f,inj,ok,reach⟩ := h r big act (regular reg) keep
  exact ⟨e,v,U,rng,reg,sub,le,f,inj,fun x => remove (ok x),reach⟩

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → 4 ≤ I.card → I.card < n →
      (∀ i ∉ I, Q i = 0) → ∀ (m : ℕ) (T : Finset Space),
      (hits p q Q j m T).card ≤ maxCount I.card + K*n^2*(m+1)^3 := by
  obtain ⟨K,h⟩ := common
  refine ⟨K,?_⟩
  intro n _ p q Q j I r big large small off m T
  obtain ⟨e,v,U,_,_,_,le,f,inj,ok,_⟩ := h r big large small off m T T (by exact fun _ hx => hx)
  have cap := JointWeakDeleteCount.regular_bound (by omega) inj ok
  rw [Fintype.card_coe] at cap
  exact le.trans (Nat.add_le_add_right cap _)

def depth (n : ℕ) := 2*n^17+n+2

omit [NeZero n] in
theorem fee (K : ℕ) (hn : 0 < n) :
    K*n^2*(depth n+1)^3 ≤ 216*K*n^53 := by
  have le : depth n + 1 ≤ 6*n^17 := by
    have h : n ≤ n^17 := Nat.le_self_pow (by decide) n
    unfold depth
    omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPay
