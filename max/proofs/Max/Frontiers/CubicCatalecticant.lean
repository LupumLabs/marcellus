import Max.Contact.OrderThreeTraceKernel
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The canonical cubic pairing of a quaternary sextic in adapted directions. -/

namespace Max.CubicCatalecticant

open scoped BigOperators Matrix

set_option autoImplicit false

abbrev Exponent := Fin 4 →₀ ℕ
abbrev CubicIndex := {d : Exponent // d.degree = 3}

noncomputable instance : Fintype CubicIndex :=
  ((Finsupp.finite_of_degree_le (σ := Fin 4) 3).subset fun _ h => h.le).fintype

variable {K : Type*} [Field K]

/-- Multiply a degree-six coefficient by the reciprocal of its multinomial weight.
Characteristic zero keeps the factorial normalization invertible. -/
noncomputable def normalizedCoefficient [CharZero K] (p : MvPolynomial (Fin 4) K) (d : Exponent) : K :=
  p.coeff d * (∏ i : Fin 4, (d i).factorial : ℕ) / 720

theorem normalizedCoefficient_eq_zero_iff [CharZero K] (p : MvPolynomial (Fin 4) K) (d : Exponent) :
    normalizedCoefficient p d = 0 ↔ p.coeff d = 0 := by
  have factor : (∏ i : Fin 4, ((d i).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d i))
  simp [normalizedCoefficient, div_eq_mul_inv, factor]

/-- The polar pairing is fixed by the sextic coefficients and the cubic index order. -/
noncomputable def pairing [CharZero K] (p : MvPolynomial (Fin 4) K) : Matrix CubicIndex CubicIndex K :=
  fun a b => normalizedCoefficient p (a.val + b.val)

theorem pairing_symmetric [CharZero K] (p : MvPolynomial (Fin 4) K) (a b : CubicIndex) :
    pairing p a b = pairing p b a := by simp [pairing, add_comm]

private noncomputable def privateFactor : Exponent := Finsupp.single 0 1 + Finsupp.single 1 1

private theorem privateFactor_degree : privateFactor.degree = 2 := by
  simp [privateFactor]

/-- The four rows indexed by a product of both private directions and one more direction. -/
noncomputable def mixedRow (i : Fin 4) : CubicIndex :=
  ⟨privateFactor + Finsupp.single i 1, by rw [map_add, privateFactor_degree, Finsupp.degree_single]⟩

theorem mixedRow_injective : Function.Injective mixedRow := by
  intro i j h
  have eq := add_left_cancel (congrArg Subtype.val h)
  by_contra different
  have atI := congrArg (fun d : Exponent => d i) eq
  simp [different] at atI

/-- This test refers only to degree-six coefficients, in the chart with private indices zero and one. -/
def NoMixedCoefficients (p : MvPolynomial (Fin 4) K) : Prop :=
  ∀ d : Exponent, d.degree = 6 → 0 < d 0 → 0 < d 1 → p.coeff d = 0

private theorem split_mixed {d : Exponent} (degree : d.degree = 6) (x : 0 < d 0) (y : 0 < d 1) :
    ∃ (i : Fin 4) (rest : CubicIndex), (mixedRow i).val + rest.val = d := by
  have factorLe : privateFactor ≤ d := by
    intro i
    fin_cases i <;> simp [privateFactor] <;> omega
  have remainder : privateFactor + (d - privateFactor) = d := add_tsub_cancel_of_le factorLe
  have remainingDegree : (d - privateFactor).degree = 4 := by
    have h := congrArg Finsupp.degree remainder
    rw [map_add, privateFactor_degree, degree] at h
    omega
  have part : ∃ i, 0 < (d - privateFactor) i := by
    by_contra! noPart
    have zero : d - privateFactor = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero (noPart i)
    rw [zero, map_zero] at remainingDegree
    omega
  obtain ⟨i, hi⟩ := part
  have rowLe : (mixedRow i).val ≤ d := by
    rw [← remainder]
    exact add_le_add le_rfl (Finsupp.single_le_iff.mpr hi)
  have split : (mixedRow i).val + (d - (mixedRow i).val) = d := add_tsub_cancel_of_le rowLe
  have restDegree : (d - (mixedRow i).val).degree = 3 := by
    have h := congrArg Finsupp.degree split
    rw [map_add, (mixedRow i).property, degree] at h
    omega
  exact ⟨i, ⟨_, restDegree⟩, split⟩

/-- Exactly the mixed sextic coefficients vanish iff the four distinguished cubic rows vanish. -/
theorem noMixedCoefficients_iff_zero_rows [CharZero K] (p : MvPolynomial (Fin 4) K) :
    NoMixedCoefficients p ↔ ∀ i j, pairing p (mixedRow i) j = 0 := by
  constructor
  · intro sparse i j
    apply (normalizedCoefficient_eq_zero_iff p _).mpr
    apply sparse
    · rw [map_add, (mixedRow i).property, j.property]
    · simp [mixedRow, privateFactor, Finsupp.single_apply]
    · simp [mixedRow, privateFactor, Finsupp.single_apply]
  · intro rows d degree x y
    obtain ⟨i, j, rfl⟩ := split_mixed degree x y
    exact (normalizedCoefficient_eq_zero_iff p _).mp (rows i j)

/-- For a homogeneous sextic these rows detect every monomial involving both private variables. -/
theorem homogeneous_no_mixed_iff_zero_rows [CharZero K] {p : MvPolynomial (Fin 4) K}
    (homogeneous : p.IsHomogeneous 6) :
    (∀ d : Exponent, 0 < d 0 → 0 < d 1 → p.coeff d = 0) ↔
      ∀ i j, pairing p (mixedRow i) j = 0 := by
  rw [← noMixedCoefficients_iff_zero_rows]
  constructor
  · intro sparse d _
    exact sparse d
  · intro sparse d x y
    by_cases degree : d.degree = 6
    · exact sparse d degree x y
    · exact homogeneous.coeff_eq_zero degree

/-- The same rows are independent basis vectors of the kernel when mixed coefficients vanish. -/
theorem noMixedCoefficients_iff_kernel_vectors [CharZero K] (p : MvPolynomial (Fin 4) K) :
    NoMixedCoefficients p ↔ ∀ i, pairing p *ᵥ Pi.single (mixedRow i) 1 = 0 := by
  rw [noMixedCoefficients_iff_zero_rows]
  simp only [Matrix.mulVec_single_one, funext_iff, Pi.zero_apply, Matrix.col, Matrix.transpose_apply]
  constructor <;> intro h i j <;> rw [pairing_symmetric] <;> exact h i j

theorem mixed_kernel_vectors_independent :
    LinearIndependent K (fun i => (Pi.single (mixedRow i) 1 : CubicIndex → K)) := by
  exact (Pi.linearIndependent_single_one CubicIndex K).comp mixedRow mixedRow_injective

open Max.OrderThreeTraceKernel (Cubic cubicRot)

private noncomputable def cubicCoefficients : Cubic K →ₗ[K] (CubicIndex → K) :=
  LinearMap.pi fun d => (MvPolynomial.lcoeff K d.val).comp (Cubic K).subtype

/-- The canonical matrix on the actual cubic direction polynomials. -/
noncomputable def polynomialPairing [CharZero K] (p : MvPolynomial (Fin 4) K) : Cubic K →ₗ[K] Cubic K →ₗ[K] K :=
  (Matrix.toBilin' (pairing p)).compl₁₂ cubicCoefficients cubicCoefficients

/-- The monomial with coefficient one at this cubic index. -/
noncomputable def monomialCubic (d : CubicIndex) : Cubic K :=
  ⟨MvPolynomial.monomial d.val 1, MvPolynomial.isHomogeneous_monomial 1 d.property⟩

private theorem cubicCoefficients_monomial (d : CubicIndex) :
    cubicCoefficients (monomialCubic d : Cubic K) = Pi.single d 1 := by
  funext j
  simp [cubicCoefficients, monomialCubic, MvPolynomial.coeff_monomial, Pi.single_apply,
    Subtype.ext_iff, eq_comm]

theorem polynomialPairing_monomial [CharZero K] (p : MvPolynomial (Fin 4) K) (d e : CubicIndex) :
    polynomialPairing p (monomialCubic d) (monomialCubic e) = pairing p d e := by
  rw [polynomialPairing, LinearMap.compl₁₂_apply, cubicCoefficients_monomial, cubicCoefficients_monomial,
    Matrix.toBilin'_apply', Matrix.mulVec_single_one, single_dotProduct]
  exact one_mul _

/-- A nonsingular fixed block of the invariant canonical pairing rules out a quadratic
factor whose products with all linear directions lie in the radical. -/
theorem fixed_block_excludes_products [CharZero K] (p : MvPolynomial (Fin 4) K)
    (invariant : ∀ u v, polynomialPairing p (cubicRot K u) (cubicRot K v) = polynomialPairing p u v)
    (fixedBlock : ∀ u, cubicRot K u = u →
      (∀ v, cubicRot K v = v → polynomialPairing p u v = 0) → u = 0)
    {q : MvPolynomial (Fin 4) K} (nonzero : q ≠ 0) (degree : q.IsHomogeneous 2) :
    ∃ i : Fin 4, polynomialPairing p ⟨q * MvPolynomial.X i,
      degree.mul (MvPolynomial.isHomogeneous_X _ _)⟩ ≠ 0 :=
  Max.OrderThreeTraceKernel.invariant_pairing_excludes_products K (polynomialPairing p)
    invariant fixedBlock nonzero degree

end Max.CubicCatalecticant
