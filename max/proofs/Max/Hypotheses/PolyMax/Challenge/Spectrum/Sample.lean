import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

/-! # Simultaneous product bounds by finite averaging -/

namespace Max.Hypotheses.PolyMax.Challenge.Spectrum

open Finset

set_option autoImplicit false

variable {J S : Type*} [Fintype J] [Fintype S]

/-- Choose a list in advance for a finite family of loss functions.
Sampling with replacement allows repetitions. -/
theorem sample [Nonempty S] (L : ℕ) (cost : J → S → ℕ) {B : ℕ}
    (mean : ∀ j, (∑ s, cost j s) ≤ Fintype.card S * B) :
    ∃ f : Fin L → S, ∀ j, (∏ i, cost j (f i)) ≤ Fintype.card J * B^L := by
  classical
  let W (f : Fin L → S) := ∑ j, ∏ i, cost j (f i)
  have total : (∑ f, W f) ≤ Fintype.card (Fin L → S) * (Fintype.card J * B^L) := by
    unfold W
    rw [sum_comm]
    have bound (j : J) : (∑ f : Fin L → S, ∏ i, cost j (f i)) ≤
        (Fintype.card S * B)^L := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin L => S) (fun _ => cost j)]
      simpa using Nat.pow_le_pow_left (mean j) L
    refine (sum_le_sum (s := univ) fun j _ => bound j).trans_eq ?_
    simp [mul_pow,mul_left_comm]
  obtain ⟨f,_,low⟩ := exists_min_image univ W univ_nonempty
  have le := (sum_le_sum (s := univ) low).trans total
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at le
  exact ⟨f,fun j => (single_le_sum (f := fun i => ∏ k, cost i (f k))
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (Nat.le_of_mul_le_mul_left le Fintype.card_pos)⟩

/-- A large factor in many slots consumes the product budget. -/
theorem tail {L A M t : ℕ} (a : 0 < A) {w : Fin L → ℕ}
    (floor : ∀ i, A ≤ w i) (budget : (∏ i, w i) ≤ A^L * M) :
    t ^ #{i | A*t ≤ w i} ≤ M := by
  let p (i) := A*t ≤ w i
  have entry (i) : A * (if p i then t else 1) ≤ w i := by
    split
    · assumption
    simpa using floor i
  have le := (prod_le_prod' (s := univ) fun i _ => entry i).trans budget
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← prod_filter p (fun _ => t),prod_const] at le
  exact Nat.le_of_mul_le_mul_left le (Nat.pow_pos a)

end Max.Hypotheses.PolyMax.Challenge.Spectrum
