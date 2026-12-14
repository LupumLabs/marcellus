import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Order-three symmetry on four direction variables. The first two carry
the rational rotation plane and the last two are fixed. -/

namespace Max.OrderThreeTraceKernel

open MvPolynomial

set_option autoImplicit false

noncomputable section

abbrev Poly (F : Type*) [CommRing F] := MvPolynomial (Fin 4) F

variable (F : Type*) [Field F]

/-- Substitution in the symmetric algebra on directions. -/
def rot : Poly F →ₐ[F] Poly F := aeval ![X 1, -X 0 - X 1, X 2, X 3]

@[simp] theorem rot_a : rot F (X 0) = X 1 := by rw [rot, aeval_X]; rfl
@[simp] theorem rot_b : rot F (X 1) = -X 0 - X 1 := by rw [rot, aeval_X]; rfl
@[simp] theorem rot_c : rot F (X 2) = X 2 := by rw [rot, aeval_X]; rfl
@[simp] theorem rot_d : rot F (X 3) = X 3 := by rw [rot, aeval_X]; rfl

theorem rotate_three (p : Poly F) : rot F (rot F (rot F p)) = p := by
  have h : (rot F).comp ((rot F).comp (rot F)) = AlgHom.id F (Poly F) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp <;> ring
  exact AlgHom.congr_fun h p

theorem rotate_homogeneous {n : ℕ} {p : Poly F} (hp : p.IsHomogeneous n) :
    (rot F p).IsHomogeneous n := by
  unfold rot
  rw [← one_mul n]
  apply hp.aeval
  intro i
  fin_cases i
  · exact isHomogeneous_X _ _
  · exact ((isHomogeneous_X _ _).neg).sub (isHomogeneous_X _ _)
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _

/-- The sum of the three translates is three times Reynolds averaging. -/
def orbitSum : Poly F →ₗ[F] Poly F :=
  LinearMap.id + (rot F).toLinearMap + (rot F).toLinearMap.comp (rot F).toLinearMap

theorem orbitSum_apply (p : Poly F) : orbitSum F p = p + rot F p + rot F (rot F p) := rfl

theorem orbitSum_fixed (p : Poly F) : rot F (orbitSum F p) = orbitSum F p := by
  simp only [orbitSum_apply, map_add, rotate_three]
  ring

/-- The three multipliers a, b, c detect every nonzero polynomial, in every
degree. The elimination determinant after cancelling c is 3(a²+ab+b²). -/
theorem eq_zero_of_orbitSum_products [CharZero F] {q : Poly F}
    (ha : orbitSum F (q * X 0) = 0) (hb : orbitSum F (q * X 1) = 0)
    (hc : orbitSum F (q * X 2) = 0) : q = 0 := by
  simp only [orbitSum_apply, map_mul, rot_a, rot_b, map_sub, map_neg, rot_c] at ha hb hc
  have s : q + rot F q + rot F (rot F q) = 0 := by
    rw [← add_mul, ← add_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_right (X_ne_zero _)
  let a : Poly F := X 0
  let b : Poly F := X 1
  have n : (3 * (a ^ 2 + a * b + b ^ 2)) * q = 0 := by
    change q * a + rot F q * b + rot F (rot F q) * (-a - b) = 0 at ha
    change q * b + rot F q * (-a - b) + rot F (rot F q) * (-b - (-a - b)) = 0 at hb
    linear_combination (2 * a + b) * ha + (a + 2 * b) * hb + (a ^ 2 + a * b + b ^ 2) * s
  apply (mul_eq_zero.mp n).resolve_left
  intro h
  have e := congrArg (MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → F)) h
  norm_num [a, b] at e

/-- A nonzero polynomial has a product with a linear direction whose
normalized Reynolds average is nonzero. -/
theorem exists_nonzero_reynolds_product [CharZero F] {q : Poly F} (hq : q ≠ 0) :
    ∃ i : Fin 4, (3 : F)⁻¹ • orbitSum F (q * X i) ≠ 0 := by
  by_contra! h
  have zero (i : Fin 4) : orbitSum F (q * X i) = 0 :=
    (smul_eq_zero.mp (h i)).resolve_left (inv_ne_zero (by norm_num))
  exact hq (eq_zero_of_orbitSum_products F (zero 0) (zero 1) (zero 2))

/-- Any invariant subspace containing q times every direction contains a
nonzero fixed vector. Neither a dimension bound nor a factorization of q is needed. -/
theorem exists_fixed_of_contains_products [CharZero F] (K : Submodule F (Poly F))
    (stable : ∀ p ∈ K, rot F p ∈ K) {q : Poly F} (hq : q ≠ 0)
    (products : ∀ i, q * X i ∈ K) : ∃ p ∈ K, rot F p = p ∧ p ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_reynolds_product F hq
  have h := products i
  refine ⟨orbitSum F (q * X i), K.add_mem (K.add_mem h (stable _ h)) (stable _ (stable _ h)),
    orbitSum_fixed F _, fun hz => hi ?_⟩
  rw [hz, smul_zero]

abbrev Cubic := homogeneousSubmodule (Fin 4) F 3

/-- The induced action on genuine homogeneous cubic direction polynomials. -/
def cubicRot : Cubic F →ₗ[F] Cubic F :=
  (rot F).toLinearMap.restrict (fun _ h => rotate_homogeneous F h)

theorem cubicRot_three (p : Cubic F) : cubicRot F (cubicRot F (cubicRot F p)) = p :=
  Subtype.ext (rotate_three F _)

/-- The left kernel of an invariant bilinear form on cubics is invariant.
The third power identity gives a preimage for every test cubic. -/
theorem invariant_pairing_kernel (B : Cubic F →ₗ[F] Cubic F →ₗ[F] F)
    (invariant : ∀ p r, B (cubicRot F p) (cubicRot F r) = B p r)
    {p : Cubic F} (hp : p ∈ LinearMap.ker B) : cubicRot F p ∈ LinearMap.ker B := by
  ext r
  change B (cubicRot F p) r = 0
  calc
    _ = B (cubicRot F p) (cubicRot F (cubicRot F (cubicRot F r))) := by rw [cubicRot_three]
    _ = B p (cubicRot F (cubicRot F r)) := invariant _ _
    _ = 0 := LinearMap.congr_fun hp _

/-- Nonsingularity of the restriction to the fixed cubics excludes every
nonzero quadratic product family from the radical of an invariant pairing. -/
theorem invariant_pairing_excludes_products [CharZero F] (B : Cubic F →ₗ[F] Cubic F →ₗ[F] F)
    (invariant : ∀ p r, B (cubicRot F p) (cubicRot F r) = B p r)
    (fixedBlock : ∀ p, cubicRot F p = p →
      (∀ r, cubicRot F r = r → B p r = 0) → p = 0)
    {q : Poly F} (hq : q ≠ 0) (degree : q.IsHomogeneous 2) :
    ∃ i : Fin 4, B ⟨q * X i, degree.mul (isHomogeneous_X _ _)⟩ ≠ 0 := by
  by_contra! hall
  let K := (LinearMap.ker B).map (Cubic F).subtype
  have stable (p : Poly F) (hp : p ∈ K) : rot F p ∈ K := by
    obtain ⟨r, hr, rfl⟩ := hp
    exact ⟨cubicRot F r, invariant_pairing_kernel F B invariant hr, rfl⟩
  have products (i : Fin 4) : q * X i ∈ K :=
    ⟨⟨q * X i, degree.mul (isHomogeneous_X _ _)⟩, hall i, rfl⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, fixed, nonzero⟩ := exists_fixed_of_contains_products F K stable hq products
  have hz := fixedBlock p (Subtype.ext fixed) (fun r _ => LinearMap.congr_fun hp r)
  exact nonzero (by rw [hz]; rfl)

end

end Max.OrderThreeTraceKernel

/-- info: 'Max.OrderThreeTraceKernel.invariant_pairing_excludes_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OrderThreeTraceKernel.invariant_pairing_excludes_products
