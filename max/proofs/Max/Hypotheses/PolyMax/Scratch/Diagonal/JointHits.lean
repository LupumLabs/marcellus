import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCharge

/-! # Counting the columns meeting a set chosen after observing the rows

Each selected column may contribute a different row. The cap counts
columns meeting the set anywhere. An arbitrary subcollection of the
old sample lying in it can be used to reduce the starting dimension.
The statement allows nonlinear loci cut by a linear space of tests.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHits

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I J : Finset κ} {V U B S : Finset Space} {g : κ → Space → Space} {F : ℕ → Tests}

variable {Z : Set Space} {d : ℕ}

def Cut (E : Tests) (Z : Set Space) :=
  ∀ x : Space, (∀ f ∈ E, (∀ y ∈ Z, f y = 0) → f x = 0) → x ∈ Z

theorem subset {E : Tests} (h : Cut E Z) (sub : (S : Set Space) ⊆ Z) :
    zeros E S ⊆ Z :=
  fun x hx => h x fun _ hf eq => measured hx hf fun y hy => eq y (sub hy)

def hits (U : Finset Space) (g : κ → Space → Space) (I : Finset κ) (Z : Set Space) :=
  I.filter fun j => ∃ x ∈ U, g j x ∈ Z

theorem budget (h : Charged p q F B I U g) (cut : Cut (F d) Z)
    (thin : Absent p q Z) (old : S ⊆ B) (inside : (S : Set Space) ⊆ Z) :
    (hits U g I Z).card ≤ JointSpan.room (F d) S := by
  let J := hits U g I Z
  have one (j) (hj : j ∈ J) : ∃ z ∈ U.image (g j), z ∈ Z := by
    obtain ⟨_,x,hx,hit⟩ := Finset.mem_filter.mp hj
    exact ⟨_,Finset.mem_image_of_mem _ hx,hit⟩
  choose! z selected lie using one
  have all : (↑(S ∪ J.image z) : Set Space) ⊆ Z := by
    intro x hx
    rcases Finset.mem_union.mp hx with prior|new
    · exact inside prior
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp new
    exact lie _ hj
  exact (Nat.le_add_right ..).trans (h d S old J (Finset.filter_subset ..) z selected
    (JointCurve.mono thin (subset cut all)))

theorem cost (h : Charged p q F B I U g) (cut : Cut (F d) Z)
    (thin : Absent p q Z) (fd : FiniteDimensional ℝ (F d)) :
    (hits U g I Z).card ≤ finrank ℝ (F d) :=
  (budget h cut thin (Finset.empty_subset B) (by simp)).trans (start _)

theorem sum {α : Type*} [Fintype α] {D : α → ℕ} {T : α → Set Space}
    (h : Charged p q F B I U g) (cover : ∀ j ∈ I, ∃ x ∈ U, g j x ∈ ⋃ i, T i)
    (cut : ∀ i, Cut (F (D i)) (T i)) (thin : ∀ i, Absent p q (T i))
    (fd : ∀ d, FiniteDimensional ℝ (F d)) : I.card ≤ ∑ i, finrank ℝ (F (D i)) := by
  have sub : I ⊆ Finset.univ.biUnion fun i => hits U g I (T i) := by
    intro j hj
    obtain ⟨x,hx,mem⟩ := cover j hj
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hj,x,hx,hi⟩⟩
  exact (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => cost h (cut i) (thin i) (fd _)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHits
