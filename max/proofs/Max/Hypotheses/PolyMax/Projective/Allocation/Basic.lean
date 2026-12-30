import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

/-! # Allocating distinct labels at repeated slots -/

namespace Max.Hypotheses.PolyMax.Projective

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {b : ℕ}

/-- Label the slot at u by an integer between 0 and L u − 1. -/
def words (z : Fin b → ℂ) (L : ℂ → ℕ) : Finset (Fin b → ℂ × ℕ) :=
  Fintype.piFinset fun i => (range (L (z i))).image (fun j => (z i,j))

@[simp] theorem mem_words {z : Fin b → ℂ} {L : ℂ → ℕ} {y : Fin b → ℂ × ℕ} :
    y ∈ words z L ↔ ∀ i, (y i).1 = z i ∧ (y i).2 < L (z i) := by
  rw [words,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,eq⟩
    rw [← eq]
    exact ⟨rfl,mem_range.mp hj⟩
  rintro ⟨eq,lt⟩
  exact ⟨_,mem_range.mpr lt,Prod.ext eq.symm rfl⟩

/-- Number of independent unordered choices of labels at the distinct values. -/
def multiplicity (z : Fin b → ℂ) (L : ℂ → ℕ) :=
  ∏ u ∈ univ.image z, (L u).choose ((univ.filter fun i => z i = u).card)

/-- The distinct orderings of the multiset of slots. -/
def arrangements (z : Fin b → ℂ) :=
  univ.image (fun e : Equiv.Perm (Fin b) => z ∘ e)

end
end Max.Hypotheses.PolyMax.Projective
