import Navier.Analysis.ShearFourierProduction

/-!
# Positive production on four modes

A streak and a roll with opposite signs, together with their reflected
partners, disprove dissipativity even on real mean-zero solenoidal fields.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

private def modes : Finset Wave := {(0, 1, 1), (0, -1, -1), (0, 1, 0), (0, -1, 0)}

private def witness (l : Wave) : Vec :=
  if l = (0, 1, 1) ∨ l = (0, -1, -1) then !₂[1, 0, 0] else
  if l = (0, 1, 0) ∨ l = (0, -1, 0) then !₂[0, 0, -1] else 0

private theorem witness_off (l : Wave) (hl : l ∉ modes) : witness l = 0 := by
  simp [modes] at hl
  simp [witness, hl]

private theorem witness_real (l : Wave) (i : Fin 3) :
    witness (-l) i = conj (witness l i) := by
  have h : witness (-l) = witness l := by
    simp [witness, neg_eq_iff_eq_neg, or_comm]
  rw [h]
  unfold witness
  split_ifs <;> fin_cases i <;> simp

private theorem witness_solenoidal (l : Wave) :
    (l.1 : ℂ) * witness l 0 + (l.2.1 : ℂ) * witness l 1 + (l.2.2 : ℂ) * witness l 2 = 0 := by
  unfold witness
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp
  · simp

private theorem witness_rate : production witness = 3 := by
  have hd : (∑' l, weight l * ‖witness l‖^2) = 6 := by
    rw [tsum_eq_sum (s := modes) (by intro l hl; simp [witness_off l hl])]
    norm_num [modes, witness, Prod.ext_iff, weight, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Matrix.cons_val_two]
  have hs : (∑' l, shearTerm witness l) = -2 := by
    rw [tsum_eq_sum (s := modes) (by intro l hl; simp [shearTerm, witness_off l hl])]
    change (∑ l ∈ modes, (conj (witness l 0) * (witness (l - (0, 0, 1)) 2 +
      witness (l + (0, 0, 1)) 2)).re) = -2
    norm_num [modes, witness, Prod.ext_iff, Matrix.cons_val_two]
  rw [production, hd, hs]
  norm_num

theorem production_positive :
    ∃ y : Wave → Vec, Summable (fun l => ‖y l‖^2) ∧
      Summable (fun l => weight l * ‖y l‖^2) ∧ y 0 = 0 ∧
      (∀ l i, y (-l) i = conj (y l i)) ∧
      (∀ l, (l.1 : ℂ) * y l 0 + (l.2.1 : ℂ) * y l 1 + (l.2.2 : ℂ) * y l 2 = 0) ∧
      0 < production y := by
  refine ⟨witness, ?_, ?_, witness_off 0 (by decide +revert), witness_real,
    witness_solenoidal, by rw [witness_rate]; norm_num⟩
  · apply summable_of_ne_finset_zero (s := modes)
    intro l hl
    simp [witness_off l hl]
  · apply summable_of_ne_finset_zero (s := modes)
    intro l hl
    simp [witness_off l hl]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.production_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.production_positive
