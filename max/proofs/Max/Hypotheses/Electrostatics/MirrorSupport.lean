import Max.Hypotheses.Electrostatics.MirrorArc
import Mathlib.Tactic.LinearCombination

/-! # Spanning support and the lower bound for exceptional curves -/

namespace Max.Hypotheses.Electrostatics.MirrorArc

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

variable (x y z : Fin 3 → ℝ)

private def frame : Fin 3 ⊕ Unit → Point :=
  Sum.elim (fun i => sites x y z (.inl i)) (fun _ => sites x y z (.inr 0))

private theorem independent (pos : ∀ i, 0 < z i)
    (area : (x 1 - x 0) * (y 2 - y 0) ≠ (x 2 - x 0) * (y 1 - y 0)) :
    AffineIndependent ℝ (frame x y z) := by
  apply (affineIndependent_iff_of_fintype ..).mpr
  intro w hs hw i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0 : Point),
    Finset.weightedVSubOfPoint_apply] at hw
  simp only [vsub_eq_sub, sub_zero, Fintype.sum_sum_type, Fintype.sum_unique,
    Fin.sum_univ_three] at hs hw
  have h (j : Fin 3) := congrArg (fun v : Point => v j) hw
  have hx := h 0
  have hy := h 1
  have hz := h 2
  norm_num [frame, sites] at hx hy hz
  have det := sub_ne_zero.mpr area
  have h1 : w (.inl 1) = 0 := by
    apply mul_left_cancel₀ det
    linear_combination (y 2 - y 0) * hx - (x 2 - x 0) * hy +
      (x 2 * y 0 - x 0 * y 2) * hs
  have h2 : w (.inl 2) = 0 := by
    apply mul_left_cancel₀ det
    linear_combination (x 1 - x 0) * hy - (y 1 - y 0) * hx +
      (x 0 * y 1 - x 1 * y 0) * hs
  rw [h1, h2] at hs hz
  have h0 : w (.inl 0) = 0 := by
    apply mul_left_cancel₀ (pos 0).ne'
    linear_combination (hz + z 0 * hs) / 2
  rcases i with i|⟨⟩
  · fin_cases i <;> assumption
  · linarith

theorem support (pos : ∀ i, 0 < z i)
    (area : (x 1 - x 0) * (y 2 - y 0) ≠ (x 2 - x 0) * (y 1 - y 0)) :
    Function.Injective (sites x y z) ∧ affineSpan ℝ (Set.range (sites x y z)) = ⊤ ∧
      ∀ i, |signs i| = 1 := by
  have ind := independent x y z pos area
  have upper : Function.Injective (fun i => sites x y z (.inl i)) :=
    fun i j h => Sum.inl.inj (ind.injective (a₁ := .inl i) (a₂ := .inl j) h)
  have cross (i j) : sites x y z (.inl i) ≠ sites x y z (.inr j) := by
    intro he
    have h : z i = -z j := congrArg (fun p : Point => p 2) he
    linarith [pos i, pos j]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (upper he)
    · exact (cross _ _ he).elim
    · exact (cross _ _ he.symm).elim
    · apply congrArg Sum.inr
      apply upper
      ext k
      have h := congrArg (fun p : Point => p k) he
      fin_cases k <;> simpa [sites] using h
  · apply top_unique
    rw [← ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)]
    apply affineSpan_mono
    rintro _ ⟨i|⟨⟩, rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr 0, rfl⟩
  · rintro (i|i) <;> fin_cases i <;> norm_num [signs]

/-- The lower bound allows arbitrary nonzero real strengths. -/
theorem lower_bound {ι : Type*} [Fintype ι] {p : ι → Point} {q : ι → ℝ}
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {u | Exceptional p q u}) : 6 ≤ Fintype.card ι := by
  haveI : Nontrivial ι := by
    by_contra! h
    have n := (affineIndependent_of_subsingleton ℝ p).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp
      span
    have small := Fintype.card_le_one_iff_subsingleton.mpr h
    simp at n
    omega
  by_contra! h
  have count := exceptional_encard_le_two hp hq span (by simp; omega)
  rw [inf.encard_eq] at count
  norm_num at count

end

/- Common coordinates for the native witness and its geometric controls. -/
namespace Example

noncomputable def x : Fin 3 → ℝ := ![2, -2, 1]
noncomputable def y : Fin 3 → ℝ := ![2, 2, -2]
noncomputable def z : Fin 3 → ℝ := ![1, 1, 2]

end Example
end Max.Hypotheses.Electrostatics.MirrorArc
