import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Navier.Semantics.PlaneElimination.Shear

/-! # Elimination certificates on named curves

Polar points (`p = ∂p/∂Y = 0`) located by an explicit `Eliminant`, with the cofactors written
out. The second polynomial of each pair is `∂p/∂Y` in closed form, with numerals written as
constants `C (C k)`; the `*_derivative` lemmas check it against `derivative p`, and the
`*_polar` corollaries are stated for `derivative p`. Coefficients are rational, points real.

* cusp `y² = s³`: over `s = 0`;
* node `y² = s² (s + 1)`: over `s = 0` or `s = -1`;
* vertical inflection `s = y³`: over `s = 0`;
* `y² = 2 s²`, irreducible over `ℚ` and a pair of lines over `ℝ`: over `s = 0`;
* hyperbola `s y = 1`, whose leading coefficient in `y` vanishes at `s = 0`: none.

The point count itself, where two common zeros share a fibre: the parabola `y² = s` meets the
line `s = 1` in exactly `2 = 2 * 1` real points (`parabola_line`), so `commonZeros_encard_le`
is attained and its shear is exercised.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination.Regressions

theorem two_ne : (C 2 : ℚ[X]) ≠ 0 := C_ne_zero.2 two_ne_zero

theorem cusp : Eliminant (Y ^ 2 - C (X ^ 3) : ℚ[X][Y]) (C (C 2) * Y) (C 2 * X ^ 3) := by
  refine ⟨mul_ne_zero two_ne (pow_ne_zero 3 X_ne_zero),
    -(C (C 2) : Polynomial (Polynomial ℚ)), Y, ?_⟩
  rw [C_mul]
  ring

theorem cusp_derivative : derivative (Y ^ 2 - C (X ^ 3) : ℚ[X][Y]) = C (C 2) * Y := by
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  norm_num [map_ofNat]

theorem cusp_polar {x y : ℝ} (h : (x, y) ∈ commonZeros (Y ^ 2 - C (X ^ 3) : ℚ[X][Y])
    (derivative (Y ^ 2 - C (X ^ 3) : ℚ[X][Y])) ℝ) : x = 0 := by
  rw [cusp_derivative] at h
  have := cusp.aeval_eq_zero h.1 h.2
  simpa using this

theorem node : Eliminant (Y ^ 2 - C (X ^ 2 * (X + 1)) : ℚ[X][Y]) (C (C 2) * Y)
    (C 2 * (X ^ 2 * (X + 1))) := by
  refine ⟨mul_ne_zero two_ne (mul_ne_zero (pow_ne_zero 2 X_ne_zero) (X_add_C_ne_zero 1)),
    -(C (C 2) : Polynomial (Polynomial ℚ)), Y, ?_⟩
  rw [C_mul (a := C 2)]
  ring

theorem node_derivative :
    derivative (Y ^ 2 - C (X ^ 2 * (X + 1)) : ℚ[X][Y]) = C (C 2) * Y := by
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  norm_num [map_ofNat]

theorem node_polar {x y : ℝ} (h : (x, y) ∈ commonZeros (Y ^ 2 - C (X ^ 2 * (X + 1)) : ℚ[X][Y])
    (derivative (Y ^ 2 - C (X ^ 2 * (X + 1)) : ℚ[X][Y])) ℝ) : x = 0 ∨ x = -1 := by
  rw [node_derivative] at h
  have := node.aeval_eq_zero h.1 h.2
  simp only [map_mul, map_ofNat, map_pow, aeval_X, map_add, map_one, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, pow_eq_zero_iff, ne_eq, not_false_eq_true] at this
  exact this.imp id eq_neg_of_add_eq_zero_left

theorem inflection : Eliminant (C X - Y ^ 3 : ℚ[X][Y]) (-(C (C 3) * Y ^ 2)) (C 3 * X) := by
  refine ⟨mul_ne_zero (C_ne_zero.2 three_ne_zero) X_ne_zero,
    (C (C 3) : Polynomial (Polynomial ℚ)), -(Y : Polynomial (Polynomial ℚ)), ?_⟩
  rw [C_mul]
  ring

theorem inflection_derivative :
    derivative (C X - Y ^ 3 : ℚ[X][Y]) = -(C (C 3) * Y ^ 2) := by
  rw [derivative_sub, derivative_C, zero_sub, derivative_X_pow]
  norm_num [map_ofNat]

theorem inflection_polar {x y : ℝ} (h : (x, y) ∈ commonZeros (C X - Y ^ 3 : ℚ[X][Y])
    (derivative (C X - Y ^ 3 : ℚ[X][Y])) ℝ) : x = 0 := by
  rw [inflection_derivative] at h
  have := inflection.aeval_eq_zero h.1 h.2
  simpa using this

theorem crossedLines :
    Eliminant (Y ^ 2 - C (C 2 * X ^ 2) : ℚ[X][Y]) (C (C 2) * Y) (C 2 * (C 2 * X ^ 2)) := by
  refine ⟨mul_ne_zero two_ne (mul_ne_zero two_ne (pow_ne_zero 2 X_ne_zero)),
    -(C (C 2) : Polynomial (Polynomial ℚ)), Y, ?_⟩
  rw [C_mul (a := C 2), C_mul (a := C 2), C_mul (a := C 2)]
  ring

theorem crossedLines_derivative :
    derivative (Y ^ 2 - C (C 2 * X ^ 2) : ℚ[X][Y]) = C (C 2) * Y := by
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  norm_num [map_ofNat]

theorem crossedLines_polar {x y : ℝ} (h : (x, y) ∈ commonZeros
    (Y ^ 2 - C (C 2 * X ^ 2) : ℚ[X][Y]) (derivative (Y ^ 2 - C (C 2 * X ^ 2) : ℚ[X][Y])) ℝ) :
    x = 0 := by
  rw [crossedLines_derivative] at h
  have := crossedLines.aeval_eq_zero h.1 h.2
  simpa using this

theorem hyperbola : Eliminant (C X * Y - 1 : ℚ[X][Y]) (C X) 1 := by
  refine ⟨one_ne_zero, -(1 : Polynomial (Polynomial ℚ)), Y, ?_⟩
  rw [map_one]
  ring

theorem hyperbola_derivative : derivative (C X * Y - 1 : ℚ[X][Y]) = C X := by
  simp

/-- The hyperbola has no polar point, although its leading coefficient vanishes at `s = 0`. -/
theorem hyperbola_polar : commonZeros (C X * Y - 1 : ℚ[X][Y])
    (derivative (C X * Y - 1 : ℚ[X][Y])) ℝ = ∅ := by
  rw [hyperbola_derivative]
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have := hyperbola.aeval_eq_zero h.1 h.2
  simp at this

/-- Eisenstein at `X`. -/
theorem parabola_irreducible : Irreducible (Y ^ 2 - C X : ℚ[X][Y]) := by
  have hmonic : (Y ^ 2 - C X : ℚ[X][Y]).Monic := monic_X_pow_sub_C X (by norm_num)
  have hdeg : (Y ^ 2 - C X : ℚ[X][Y]).degree = 2 := degree_X_pow_sub_C (by norm_num) X
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {(X : ℚ[X])})
    ((Ideal.span_singleton_prime X_ne_zero).2 prime_X) ?_ ?_ ?_ ?_ hmonic.isPrimitive
  · rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => (prime_X (R := ℚ)).not_unit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hdeg] at hn
    have hn' : n < 2 := by exact_mod_cast hn
    interval_cases n
    · simp
    · simp [coeff_X_pow]
  · rw [hdeg]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro h
    have := h 1 (by norm_num)
    simp at this

/-- The parabola `y² = s` and the line `s = 1` meet in exactly two real points, both on the
fibre `s = 1`: the bound `d e = 2 * 1` of `commonZeros_encard_le` is attained. -/
theorem parabola_line :
    (commonZeros (Y ^ 2 - C X : ℚ[X][Y]) (C X - 1) ℝ).encard = 2 := by
  have hd : TotalDegLE (Y ^ 2 - C X : ℚ[X][Y]) 2 :=
    (by simpa using (TotalDegLE.Y (R := ℚ)).pow 2 : TotalDegLE (Y ^ 2 : ℚ[X][Y]) 2).sub
      (TotalDegLE.C_X.mono one_le_two)
  have he : TotalDegLE (C X - 1 : ℚ[X][Y]) 1 :=
    TotalDegLE.C_X.sub (TotalDegLE.one.mono zero_le_one)
  have hq : (C X - 1 : ℚ[X][Y]) = C (X - 1) := by simp
  have hndvd : ¬(Y ^ 2 - C X : ℚ[X][Y]) ∣ C X - 1 := by
    intro h
    have h0 : (C X - 1 : ℚ[X][Y]) ≠ 0 := by
      rw [hq]
      exact C_ne_zero.2 (X_sub_C_ne_zero 1)
    have := natDegree_le_of_dvd h h0
    rw [natDegree_X_pow_sub_C, hq, natDegree_C] at this
    omega
  refine le_antisymm
    (by simpa using commonZeros_encard_le (A := ℝ) parabola_irreducible hndvd hd he) ?_
  have hsub : ({((1 : ℝ), (1 : ℝ)), (1, -1)} : Set (ℝ × ℝ)) ⊆
      commonZeros (Y ^ 2 - C X : ℚ[X][Y]) (C X - 1) ℝ := by
    rintro z (rfl | rfl) <;> constructor <;> simp
  refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
  rw [Set.encard_pair]
  intro h
  have := congrArg Prod.snd h
  norm_num at this

end Navier.Semantics.PlaneElimination.Regressions

/-- info: 'Navier.Semantics.PlaneElimination.Regressions.parabola_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.Regressions.parabola_line

/-- info: 'Navier.Semantics.PlaneElimination.Regressions.node_polar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.Regressions.node_polar
