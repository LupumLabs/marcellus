import Navier.CyclicTail.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# Exact three-dimensional norm caps

Test the leading minors of `(d p)² I - 10¹² Mᵀ M` over the integers.
Positive first and second pivots suffice for a division-free completion
of squares, even when the last pivot vanishes.
-/

namespace Navier.CyclicTail

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ

noncomputable def matVec (M : Mat3) (v : Vec) : Vec :=
  WithLp.toLp 2 ((M.map (fun z => (z : ℝ))).mulVec (fun i => v i))

private def scaledGram (M : Mat3) (i j : Fin 3) : ℤ :=
  1000000000000 * (M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j)

private def leadingMinors (a b c x y z : ℤ) : Bool :=
  let r := a * b - x * x
  decide (0 < a) && decide (0 < r) && decide (a * z * z + b * y * y ≤ r * c + 2 * x * y * z)

/-- Sufficient test for a norm cap of `p` millionths on `M / d`.
Any strict upper bound with positive denominator passes the pivot tests. -/
def gramFits (M : Mat3) (d p : ℕ) : Bool :=
  let t : ℤ := ↑(d * p)
  let s := t * t
  decide (0 < d) && leadingMinors
    (s - scaledGram M 0 0) (s - scaledGram M 1 1) (s - scaledGram M 2 2)
    (-scaledGram M 0 1) (-scaledGram M 0 2) (-scaledGram M 1 2)

theorem gramFits_pos {M : Mat3} {d p : ℕ} (h : gramFits M d p = true) : 0 < d := by
  simp only [gramFits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem leadingMinors_sound {a b c x y z : ℤ}
    (h : leadingMinors a b c x y z = true) (u v w : ℝ) :
    0 ≤ a * u ^ 2 + b * v ^ 2 + c * w ^ 2 +
      2 * (x * u * v + y * u * w + z * v * w) := by
  simp only [leadingMinors, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : 0 < (a : ℝ) := by exact_mod_cast h.1.1
  have hr : 0 < (a : ℝ) * b - x * x := by exact_mod_cast h.1.2
  have hd : (a : ℝ) * z * z + b * y * y ≤ (a * b - x * x) * c + 2 * x * y * z := by
    exact_mod_cast h.2
  -- Multiply the form by a times the second leading minor to clear both pivots.
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hr)
  apply (add_nonneg
    (add_nonneg (mul_nonneg hr.le (sq_nonneg (a * u + x * v + y * w)))
      (sq_nonneg ((a * b - x * x) * v + (a * z - x * y) * w)))
    (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hd)) (sq_nonneg w))).trans_eq
  ring

/-- A successful integer check bounds the action on the ambient Euclidean space. -/
theorem gramFits_sound (M : Mat3) (d p : ℕ) (h : gramFits M d p = true) (v : Vec) :
    (1000000 : ℝ) * ‖matVec M v‖ ≤ (d : ℝ) * p * ‖v‖ := by
  simp only [gramFits, Bool.and_eq_true] at h
  have hq := leadingMinors_sound h.2 (v 0) (v 1) (v 2)
  apply le_of_sq_le_sq _ (by positivity)
  apply sub_nonneg.mp
  apply hq.trans_eq
  simp [scaledGram, mul_pow, EuclideanSpace.real_norm_sq_eq, matVec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

-- The row has length three. Equality is attained, with determinant zero.
private def signedRow : Mat3 := !![1, -2, 2; 0, 0, 0; 0, 0, 0]

example : gramFits signedRow 6 500000 = true := by decide +kernel
example : gramFits signedRow 6 499999 = false := by decide +kernel
example : gramFits 0 0 1 = false := by decide +kernel

-- Both determinants are positive. The first and second pivot fail, respectively.
example : gramFits !![2, 0, 0; 0, 2, 0; 0, 0, 0] 1 1000000 = false := by decide +kernel
example : gramFits !![0, 0, 0; 0, 2, 0; 0, 0, 2] 1 1000000 = false := by decide +kernel

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.gramFits_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.gramFits_sound
