import Max.Hypotheses.PolyMax.Annulus.Asymptotic
import Max.Hypotheses.PolyMax.Annulus.Distance.Geometry

/-! # Subexponential bounds for the signed Maxwell problem

See `selected` for the bound at an arbitrary scale, `all_labels` for
the full margin, and `subexponential` for polynomial scales. Here we
state the obstruction to exponential growth as a count of bad labels. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

open scoped Classical in
/-- Labels that lack either the required strength or the geometric margin. -/
def bad (p : Fin n → Space) (q : Fin n → ℝ) (M : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j =>
    ¬ (Distance.Marked p M j ∧ q j ≠ 0 ∧ ∀ i, |q i| ≤ M * |q j|)

private theorem select_complement {p : Fin n → Space} {q : Fin n → ℝ} {M : ℝ}
    (two : 2 ≤ M) (size : (n:ℝ) ≤ M) (sites : ∀ i, ‖p i‖ ≤ M) :
    ∃ u : Fin (n-(bad p q M).card) ↪ Fin n, Controlled p q u M := by
  classical
  let S := (bad p q M)ᶜ
  have card : S.card = n-(bad p q M).card := by simp [S,Finset.card_compl]
  let u := (Finset.equivFinOfCardEq card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (j) : u j ∈ S := ((Finset.equivFinOfCardEq card).symm j).property
  have ok (j) : Distance.Marked p M (u j) ∧ q (u j) ≠ 0 ∧ ∀ i, |q i| ≤ M*|q (u j)| := by
    simpa only [S,bad,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,not_not]
      using mem j
  exact ⟨u,two,size,sites,fun j => (ok j).1,fun j => (ok j).2.1,fun i j => (ok j).2.2 i⟩

/-- Exponentially many isolated roots force a linear number of bad
labels at every scale in the indicated range. -/
theorem many_bad {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {M : ℝ},
      0 < n → Function.Injective p → 2 ≤ M → (n:ℝ) ≤ M → (∀ i, ‖p i‖ ≤ M) →
      Real.log M ≤ δ*(n:ℝ)^((1:ℝ)/3) →
      (⌊Real.exp (ε*n)⌋₊ : ℕ∞) < (isolatedLocus p q).encard →
      δ*n < ((bad p q M).card : ℝ) := by
  obtain ⟨η,pos,cmp⟩ := threshold hε
  refine ⟨min η (1/2),by positivity,?_⟩
  intro n p q M hn hp two size sites small many
  by_contra! few
  obtain ⟨u,h⟩ := select_complement (q := q) two size sites
  have lt : (bad p q M).card < n := by
    have le := few.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
    exact Nat.cast_lt (α := ℝ) |>.mp (by linarith [show (0:ℝ) < n by positivity])
  apply many.not_ge
  apply cmp (Nat.sub_pos_of_lt lt) hp h
  · rw [Nat.sub_sub_self lt.le]
    exact few.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  exact small.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))

end
end Max.Hypotheses.PolyMax.Annulus
