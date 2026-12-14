import Max.Remeshing.RemeshingQuadraticEnvelopeStationary
import Max.Remeshing.RemeshingQuadraticEnvelopeRationalViolation
import Max.BackwardEuler.OneModeEnvelopeData

/-! # A valid second generator must preserve the original fixed line -/

namespace Max.OneModeEnvelope

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix

set_option autoImplicit false

/-- If a generator has a nonzero stationary state and makes every row of the
fixed list valid, its metric symmetry forces the original physical axis to
remain stationary. -/
theorem second_kernel_contains_original_axis (g : Form Coord)
    (symmetric : ((gram * g).map (Rat.castHom ℝ)).IsSymm)
    (fixed : ∃ x : Coord → ℝ, x ≠ 0 ∧ g.map (Rat.castHom ℝ) *ᵥ x = 0)
    (valid : ∀ i y, (∀ j, eval (pieces j) y ≤ eval (pieces i) y) →
      eval (generatorDerivative g (pieces i)) y ≤ 0) :
    (g.map (Rat.castHom ℝ) *ᵥ Pi.single 0 1) = 0 := by
  obtain ⟨x, nonzero, hx⟩ := fixed
  have stationary : (liftGenerator g).map (Rat.castHom ℝ) *ᵥ augment x 0 = 0 := by
    change (liftGenerator g).map (Rat.castHom ℝ) *ᵥ Sum.elim x (fun _ => 0) = 0
    rw [liftGenerator_apply, hx, neg_zero]
    funext k
    cases k <;> rfl
  have anchor := generatorDerivative_nonpos_of_strict_stationary stationary
    (fun i hi => anchor_strict_at_zero_multiplier x nonzero i hi) (valid 4)
  rw [anchor_eq] at anchor
  have annihilates := anchor_read_annihilates_generator_of_derivative_nonpos g gram load anchor
  let G := g.map (Rat.castHom ℝ)
  have rowZero (j : Coord) : G 0 j = 0 := by
    have h := annihilates (Pi.single j 1)
    rw [mulVec_single_one] at h
    change _ ⬝ᵥ (fun i => G i j) = 0 at h
    norm_num [load, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two] at h
    linarith only [h]
  have columnZero (j : Coord) : G j 0 = 0 := by
    have contact := (symmetric.apply j 0).symm
    rw [Matrix.map_mul, gram, diagonal_map (map_zero (Rat.castHom ℝ)),
      diagonal_mul, diagonal_mul] at contact
    change _ * G j 0 = _ * G 0 j at contact
    rw [rowZero, mul_zero] at contact
    fin_cases j <;>
      norm_num [Matrix.cons_val, Matrix.cons_val_two] at contact ⊢ <;> linarith only [contact]
  rw [mulVec_single_one]
  exact funext columnZero

/-- A rank-two mode with a distinct fixed line cannot complete the fixed list. -/
theorem no_distinct_second_kernel (g : Form Coord)
    (symmetric : ((gram * g).map (Rat.castHom ℝ)).IsSymm)
    (fixed : ∃ x : Coord → ℝ, x ≠ 0 ∧ g.map (Rat.castHom ℝ) *ᵥ x = 0)
    (distinct : g.map (Rat.castHom ℝ) *ᵥ Pi.single 0 1 ≠ 0) :
    ¬ (∀ i y, (∀ j, eval (pieces j) y ≤ eval (pieces i) y) →
      eval (generatorDerivative g (pieces i)) y ≤ 0) := by
  intro valid
  exact distinct (second_kernel_contains_original_axis g symmetric fixed valid)

/-- Damping the first and third coordinates gives an exact active violation
at the anchor with the multiplier held fixed. -/
theorem diagonal_second_mode_violation :
    checkRationalGeneratorViolation (diagonal ![1, 0, 1]) pieces 4
      (Sum.elim ![-1/4, 1, 0] (fun _ => 1)) = true := by
  decide +kernel

/-- info: 'Max.OneModeEnvelope.no_distinct_second_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_distinct_second_kernel

end Max.OneModeEnvelope
