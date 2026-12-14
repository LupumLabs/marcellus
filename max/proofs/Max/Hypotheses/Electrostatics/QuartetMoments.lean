import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Vandermonde

/-! # Weighted profiles on a quartet

Group equal values before applying Vandermonde. Four vanishing moments
then rule out singletons, and every function of the profile has zero sum
against the weights.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {ι K : Type*} [Fintype ι] [CommRing K] [IsDomain K]
  {α x : ι → K} {i₀ : ι}

def fiber (x : ι → K) (a : K) : Finset ι := univ.filter fun i => x i = a

omit [IsDomain K] in
private theorem grouped (α x : ι → K) (f : K → K) :
    ∑ i, α i * f (x i) = ∑ a ∈ univ.image x, (∑ i ∈ fiber x a, α i) * f a := by
  rw [← sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem x (mem_univ i))
    (fun i => α i * f (x i))]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Only as many moments as distinct values are needed. -/
theorem fiber_sum_zero {n : ℕ} (size : (univ.image x).card ≤ n)
    (mom : ∀ m : ℕ, m < n → ∑ i, α i * x i ^ m = 0) {a : K} (ha : a ∈ univ.image x) :
    ∑ i ∈ fiber x a, α i = 0 := by
  let s := univ.image x
  let e := (Fintype.equivFin s).symm
  let w (b : K) := ∑ i ∈ fiber x b, α i
  have van : (fun j => w (e j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j => (e j).val) (Subtype.val_injective.comp e.injective)
    intro m
    have hm : m.val < n := lt_of_lt_of_le m.isLt (by simpa [s] using size)
    exact (e.sum_comp (fun b : s => w b * b.val ^ m.val)).trans
      ((sum_coe_sort s (fun b => w b * b ^ m.val)).trans
        ((grouped α x (fun b => b ^ m.val)).symm.trans (mom m hm)))
  simpa [w] using congrFun van (e.symm ⟨a, ha⟩)

theorem sum_comp_zero (card : Fintype.card ι = 4)
    (mom : ∀ m : ℕ, m < 4 → ∑ i, α i * x i ^ m = 0) (f : K → K) :
    ∑ i, α i * f (x i) = 0 := by
  rw [grouped]
  apply sum_eq_zero
  intro a ha
  rw [fiber_sum_zero (card_image_le.trans (by rw [card_univ, card])) mom ha, zero_mul]

theorem four_iff (card : Fintype.card ι = 4) :
    (∀ m : ℕ, m < 4 → ∑ i, α i * x i ^ m = 0) ↔
      ∀ i, ∑ t ∈ fiber x (x i), α t = 0 := by
  constructor
  · intro mom i
    exact fiber_sum_zero (card_image_le.trans (by rw [card_univ, card])) mom
      (mem_image_of_mem _ (mem_univ i))
  intro mass m _
  rw [grouped α x (fun a => a ^ m)]
  apply sum_eq_zero
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  rw [mass, zero_mul]

structure Doubletons (α x : ι → K) : Prop where
  zero : ∃ i, x i = 0
  values : ∃ j, x j ≠ 0 ∧ ∀ i, x i = 0 ∨ x i = x j
  pair : ∀ i, (fiber x (x i)).card = 2 ∧ ∑ t ∈ fiber x (x i), α t = 0

/-- The anchor fixes the constant profile, or one of the two pair values, at zero. -/
theorem classify (card : Fintype.card ι = 4) (hα : ∀ i, α i ≠ 0) (anchor : x i₀ = 0)
    (mom : ∀ m : ℕ, m < 4 → ∑ i, α i * x i ^ m = 0) :
    x = 0 ∨ Doubletons α x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have mass := (four_iff card).mp mom
  have two (i) : 2 ≤ (fiber x (x i)).card := by
    have pos := card_pos.mpr (show (fiber x (x i)).Nonempty from
      ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
    by_contra! small
    obtain ⟨k, hk⟩ := card_eq_one.mp (show (fiber x (x i)).card = 1 by omega)
    exact hα k (by simpa [hk] using mass i)
  have dj : Disjoint (fiber x 0) (fiber x (x j)) := by
    apply disjoint_left.mpr
    intro i h₀ h₁
    exact hj ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₀).2)
  have size := card_le_univ (fiber x 0 ∪ fiber x (x j))
  rw [card_union_of_disjoint dj, card] at size
  have h₀ := two i₀
  rw [anchor] at h₀
  have h₁ := two j
  have cover : fiber x 0 ∪ fiber x (x j) = univ :=
    eq_univ_of_card _ (by rw [card_union_of_disjoint dj, card]; omega)
  have values (i) : x i = 0 ∨ x i = x j := by
    have hi : i ∈ fiber x 0 ∪ fiber x (x j) := cover.symm ▸ mem_univ i
    simpa [fiber] using hi
  refine Or.inr ⟨⟨i₀, anchor⟩, ⟨j, hj, values⟩, fun i => ⟨?_, mass i⟩⟩
  rcases values i with hi | hi <;> rw [hi] <;> omega

/-- The first three moments alone allow four distinct values. -/
theorem three_insufficient :
    ∃ α x : Fin 4 → ℤ, (∀ i, α i ≠ 0) ∧ x 0 = 0 ∧
      (∀ m : ℕ, m < 3 → ∑ i, α i * x i ^ m = 0) ∧
      (∑ i, α i * x i ^ 3) = 6 ∧ x ≠ 0 ∧ ¬ Doubletons α x := by
  let α : Fin 4 → ℤ := ![-1, 3, -3, 1]
  let x : Fin 4 → ℤ := ![0, 1, 2, 3]
  refine ⟨α, x, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · decide
  · intro m hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  · decide
  · exact fun eq => (by decide : x 1 ≠ 0) (congrFun eq 1)
  · intro h
    obtain ⟨j, _, hj⟩ := h.values
    exact (by decide : x 1 ≠ x 2) (((hj 1).resolve_left (by decide)).trans
      ((hj 2).resolve_left (by decide)).symm)

end
end Max.Hypotheses.Electrostatics.Quartet
