import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalPartition

/-! # A lower bound on local minority counts at any prescribed precision

A label may group many small-field components. The partition can be
chosen after the retained subset. Each omitted root costs one unit of
imbalance, irrespective of its location.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalMinority

open Electrostatics JointWallDegree JointGlobalPartition Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Finset Space} {α : Type*} {f : Space → α}

def fiber (T : Finset Space) (f : Space → α) (a : α) := T.filter fun x => f x = a

def smaller (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (f : Space → α) :=
  ∑ a ∈ T.image f, Index.minorityCount p q (fiber T f a)

theorem imbalance (h : Inventory p q S) (sub : T ⊆ S) (sat : Constant p q S L f) :
    ∑ a ∈ T.image f, |balance (field p q) (fiber T f a)| ≤ (cost n L : ℝ) + (S \ T).card := by
  let w (x) := 0 ≤ balance (field p q) (fiber T f (f x))
  have same : Constant p q S L w :=
    fun x hx y hy path => by unfold w; rw [sat x hx y hy path]
  have le := retained h sub same
  rw [← sum_fiberwise_of_maps_to (t := T.image f) (g := f)
    (fun _ hx => mem_image_of_mem _ hx)] at le
  refine le_of_eq_of_le (sum_congr rfl fun a _ => ?_) le
  let v (x) := Index.orientation (fderiv ℝ (field p q) x).det
  by_cases pos : 0 ≤ balance (field p q) (fiber T f a)
  · rw [abs_of_nonneg pos,balance]
    refine sum_congr rfl fun x hx => ?_
    exact (if_pos (show w x by unfold w; rw [(mem_filter.mp hx).2]; exact pos) :
      score p q w x = v x).symm
  rw [abs_of_neg (not_le.mp pos),balance,← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  exact (if_neg (show ¬w x by unfold w; rw [(mem_filter.mp hx).2]; exact pos) :
    score p q w x = -v x).symm

theorem majority (h : Inventory p q S) (sub : T ⊆ S) (sat : Constant p q S L f) :
    T.card ≤ 2 * smaller p q T f + cost n L + (S \ T).card := by
  have eq (a) (_ : a ∈ T.image f) :
      ((fiber T f a).card : ℝ) = 2 * (Index.minorityCount p q (fiber T f a) : ℝ) +
        |balance (field p q) (fiber T f a)| :=
    Index.card_eq_minority_add_imbalance _ fun _ hx => h.regular _ (sub (mem_filter.mp hx).1)
  have total := sum_congr rfl eq
  have add : ∑ a ∈ T.image f, (fiber T f a).card = T.card :=
    (card_eq_sum_card_fiberwise (f := f) (s := T) (t := T.image f)
      (fun _ hx => mem_image_of_mem _ hx)).symm
  rw [← Nat.cast_sum,add,sum_add_distrib,← mul_sum,← Nat.cast_sum] at total
  have le := imbalance h sub sat
  unfold smaller
  suffices (T.card : ℝ) ≤ 2 * ((∑ a ∈ T.image f, Index.minorityCount p q (fiber T f a) : ℕ) : ℝ)
      + cost n L + (S \ T).card by exact_mod_cast this
  linarith only [total,le]

theorem full (h : Inventory p q S) (sub : T ⊆ S) (sat : Constant p q S L f) :
    S.card ≤ 2 * smaller p q T f + cost n L + 2 * (S \ T).card := by
  have := majority h sub sat
  have := card_sdiff_add_card_eq_card sub
  omega

theorem component (h : Inventory p q S) (sub : T ⊆ S) (L : ℕ) :
    let f := connectedComponentIn (smallField p q ((2:ℝ)^L)⁻¹)
    S.card ≤ 2 * smaller p q T f + cost n L + 2 * (S \ T).card :=
  full (L := L) h sub fun _ _ _ _ hit => connectedComponentIn_eq hit

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalMinority
