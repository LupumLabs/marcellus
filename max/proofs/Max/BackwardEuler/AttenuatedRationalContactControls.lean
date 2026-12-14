import Max.BackwardEuler.AttenuatedRationalContact
import Mathlib.NumberTheory.Real.Irrational

/-! # Exact controls for real Ito contact

The four denominator triples use the orders and angular brackets in the attenuated polygon
data. These arithmetic controls exclude all real parameters at the stated points.
The order and the identification of the boundary arc are separate spectral facts.
-/

namespace Max.AttenuatedRationalContact

noncomputable section
set_option autoImplicit false

/-- Four dyadic cases where the divisibility condition excludes contact,
including the 2690-state order at 32 bits. -/
theorem excluded_farey_triples :
    (∀ α : ℝ, ¬ Ito (point 18) α 61 149 3) ∧
    (∀ α : ℝ, ¬ Ito (point 20) α 61 271 4) ∧
    (∀ α : ℝ, ¬ Ito (point 21) α 61 332 5) ∧
    (∀ α : ℝ, ¬ Ito (point 32) α 393 2690 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro α h
  all_goals
    have necessary := dvd_twice_denominator_of_ito (by decide) (by decide) (by decide) h
    norm_num at necessary

/-- At five bits the correct denominator triple passes `d ∣ 2s`. Its unique
complex candidate has strictly positive imaginary part. -/
theorem five_bit_false_converse :
    (1 : ℕ) ∣ 2 * 7 ∧ (∀ α : ℝ, ¬ Ito (point 5) α 6 7 1) := by
  refine ⟨by decide, ?_⟩
  intro α h
  have candidate := congrArg Complex.im (parameter_eq_of_ito_one (by decide) (by decide) h)
  have z : point 5 = ⟨93 / 160, -(31 / 40)⟩ := by
    apply Complex.ext <;> norm_num [point, radius, Max.NeutralQuadraticEnvelope.generator_coordinates,
      Complex.mul_re, Complex.mul_im]
  have im : (((point 5) ^ 6 - 1) / ((point 5) ^ 6 / (point 5) ^ 7 - 1)).im =
      (266471621033 : ℝ) / 2097152000000 := by
    rw [z]
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  rw [Complex.ofReal_im, im] at candidate
  norm_num at candidate

/-- On the same Gaussian direction a different rational radius has an exact
interior Ito parameter. Here the endpoint denominators are 1 and 4. -/
theorem contact_at_five_sevenths :
    Ito (((5 / 7 : ℝ) : ℂ) * star (Max.NeutralQuadraticEnvelope.generator : ℂ)) (4 / 7) 1 4 4 := by
  rw [Ito, Max.NeutralQuadraticEnvelope.generator_coordinates]
  apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im]

/-- An irrational real parameter is compatible with the general line theorem.
Its squared radius is exactly four. -/
theorem irrational_line_control :
    Irrational (Real.sqrt 3) ∧
    (1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ^ 3 = (-8 : ℂ) ∧
    Complex.normSq (1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) = 4 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨by simpa using (show Nat.Prime 3 by decide).irrational_sqrt, ?_, ?_⟩
  · apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [sq, congrArg (fun x : ℝ => Real.sqrt 3 * x) sq]
  · norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

end
end Max.AttenuatedRationalContact

/-- info: 'Max.AttenuatedRationalContact.excluded_farey_triples' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.excluded_farey_triples

/-- info: 'Max.AttenuatedRationalContact.five_bit_false_converse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.five_bit_false_converse

/-- info: 'Max.AttenuatedRationalContact.contact_at_five_sevenths' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.contact_at_five_sevenths

/-- info: 'Max.AttenuatedRationalContact.irrational_line_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalContact.irrational_line_control
