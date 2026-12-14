import Max.Frontiers.CubicCatalecticant
import Max.Frontiers.SixthMomentSeparatorRegressions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A sparse sextic with strict slack and cubic squares can have an indefinite canonical pairing. -/

namespace Max.CubicCatalecticantRegressions

open Max.CubicCatalecticant
open Max.SixthMomentSeparatorRegressions (leftPatch rightPatch)
open scoped BigOperators Matrix

set_option autoImplicit false

noncomputable section

private def exponents (a b c d : ℕ) : Exponent :=
  Finsupp.onFinset Finset.univ ![a, b, c, d] (fun i _ => Finset.mem_univ i)

private theorem exponents_add (a b c d a' b' c' d' : ℕ) :
    exponents a b c d + exponents a' b' c' d' = exponents (a + a') (b + b') (c + c') (d + d') := by
  ext i
  fin_cases i <;> simp [exponents]

private theorem exponents_eq (a b c d a' b' c' d' : ℕ) :
    exponents a b c d = exponents a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro eq
    exact ⟨by simpa [exponents] using congrArg (fun e : Exponent => e 0) eq,
      by simpa [exponents] using congrArg (fun e : Exponent => e 1) eq,
      by simpa [exponents] using congrArg (fun e : Exponent => e 2) eq,
      by simpa [exponents] using congrArg (fun e : Exponent => e 3) eq⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private def term (a b c d : ℕ) (coefficient : ℝ) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.monomial (exponents a b c d) coefficient

private theorem eval_term (a b c d : ℕ) (coefficient x y s t : ℝ) :
    MvPolynomial.eval ![x, y, s, t] (term a b c d coefficient) =
      coefficient * (x ^ a * (y ^ b * (s ^ c * t ^ d))) := by
  rw [term, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  · simp [exponents, Fin.prod_univ_succ]
  · intro i
    exact pow_zero _

/-- The exact cubic catalecticant control in the same `x, y, s, t` order as the pairing. -/
def abstractSextic : MvPolynomial (Fin 4) ℝ :=
  term 2 0 4 0 1 + term 2 0 2 2 1 + term 1 0 5 0 (-2) + term 6 0 0 0 (1 / 10000) +
    term 0 2 4 0 1 + term 0 2 2 2 1 + term 0 1 4 1 (-2) + term 0 0 6 0 (1 + 1 / 10000) +
    term 0 6 0 0 (1 / 10000) + term 0 0 0 6 (1 / 10000)

theorem abstractSextic_eval (x y s t : ℝ) :
    MvPolynomial.eval ![x, y, s, t] abstractSextic = leftPatch x s t + rightPatch y s t := by
  simp only [abstractSextic, map_add, eval_term, leftPatch, rightPatch]
  ring

private theorem mixed_coeff_term_zero {d : Exponent} (hx : 0 < d 0) (hy : 0 < d 1)
    (a b c e : ℕ) (coefficient : ℝ) (unmixed : a = 0 ∨ b = 0) :
    (term a b c e coefficient).coeff d = 0 := by
  have hne : exponents a b c e ≠ d := by
    intro eq
    rw [← eq] at hx hy
    simp [exponents] at hx hy
    omega
  simp [term, MvPolynomial.coeff_monomial, hne]

theorem abstractSextic_noMixedCoefficients : NoMixedCoefficients abstractSextic := by
  intro d _ hx hy
  simp [abstractSextic, mixed_coeff_term_zero hx hy]

private def traceCube : CubicIndex :=
  ⟨exponents 0 0 3 0, by norm_num [Finsupp.degree_eq_sum, Fin.sum_univ_succ, exponents]⟩

private def traceSquaredPrivate : CubicIndex :=
  ⟨exponents 1 0 2 0, by norm_num [Finsupp.degree_eq_sum, Fin.sum_univ_succ, exponents]⟩

private theorem first_diagonal : pairing abstractSextic traceCube traceCube = 1 + 1 / 10000 := by
  simp only [pairing, normalizedCoefficient, traceCube, exponents_add, abstractSextic, term,
    MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, exponents_eq]
  norm_num [Fin.prod_univ_succ, exponents]

private theorem mixed_entry : pairing abstractSextic traceCube traceSquaredPrivate = -1 / 3 := by
  simp only [pairing, normalizedCoefficient, traceCube, traceSquaredPrivate, exponents_add, abstractSextic,
    term, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, exponents_eq]
  norm_num [Fin.prod_univ_succ, exponents]

private theorem second_diagonal : pairing abstractSextic traceSquaredPrivate traceSquaredPrivate = 1 / 15 := by
  simp only [pairing, normalizedCoefficient, traceSquaredPrivate, exponents_add, abstractSextic,
    term, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, exponents_eq]
  norm_num [Fin.prod_univ_succ, exponents]

/-- The principal quadratic along `s³ + 2xs²` is strictly negative. -/
theorem abstractSextic_canonical_not_psd : ¬ (pairing abstractSextic).PosSemidef := by
  intro psd
  let v : CubicIndex → ℝ := Pi.single traceCube 1 + Pi.single traceSquaredPrivate 2
  have h := psd.dotProduct_mulVec_nonneg v
  have transposeEntry := (pairing_symmetric abstractSextic traceSquaredPrivate traceCube).trans mixed_entry
  simp only [star_trivial, v, Matrix.mulVec_add, Matrix.mulVec_single, add_dotProduct, single_dotProduct,
    Pi.add_apply, Pi.smul_apply, Matrix.col, Matrix.transpose_apply,
    first_diagonal, mixed_entry, transposeEntry, second_diagonal] at h
  norm_num at h

end

section CharacteristicFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/--
error: failed to synthesize instance of type class
  CharZero (ZMod 5)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
#check pairing (MvPolynomial.X 0 ^ 6 : MvPolynomial (Fin 4) (ZMod 5))

end CharacteristicFive

end Max.CubicCatalecticantRegressions
