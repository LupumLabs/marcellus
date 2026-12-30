import Max.Hypotheses.PolyMax.Bidegree.Model
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # One factor per row and the bidegree coefficient -/

namespace Max.Hypotheses.PolyMax.Bidegree.Arrangement

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type} (D : ι → Degree)

/-- Factor labels in one row. -/
abbrev Slot (i : ι) := Fin (D i).1 ⊕ Fin (D i).2

/-- A choice selects one factor in every row. -/
abbrev Choice := ∀ i, Slot D i

/-- Every occurrence receives a separate interpolation parameter. -/
abbrev Label := Σ i, Slot D i

variable {D}

def mark (w : Choice D) : ι ↪ Label D :=
  ⟨fun i => ⟨i,w i⟩,fun _ _ h => congrArg Sigma.fst h⟩

variable [Fintype ι]

def first (w : Choice D) := univ.filter (fun i => (w i).isLeft)
def second (w : Choice D) := univ.filter (fun i => ¬ (w i).isLeft)

theorem split (w : Choice D) : (first w).card + (second w).card = Fintype.card ι := by
  rw [first,second,card_filter_add_card_filter_not,card_univ]

abbrev Allocation (D : ι → Degree) (r : ℕ) := {w : Choice D // r = (first w).card}

variable (D)

theorem count [DecidableEq ι] (r : ℕ) : Fintype.card (Allocation D r) = budget D r := by
  let M (i : ι) (a : Slot D i) := if a.isLeft then (X : ℕ[X]) else 1
  have row (i : ι) : factor (D i) = ∑ a, M i a := by
    rw [Fintype.sum_sum_type]
    simp [factor,M]
  have expand : ∏ i, factor (D i) = ∑ w : Choice D, (X : ℕ[X]) ^ (first w).card := by
    simp_rw [row]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [M,prod_ite,prod_const,one_pow,mul_one,first]
  rw [budget,expand,finsetSum_coeff,Fintype.card_subtype,card_filter]
  simp only [coeff_X_pow]

end
end Max.Hypotheses.PolyMax.Bidegree.Arrangement
