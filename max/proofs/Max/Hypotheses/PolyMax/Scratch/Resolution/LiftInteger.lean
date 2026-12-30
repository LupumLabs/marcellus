import Max.Hypotheses.PolyMax.Scratch.Resolution.Lift
import Max.Hypotheses.PolyMax.Discrete.Basic
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Integer equations for the normalized spatial determinant

The unknowns consist of three coordinates, n inverse distances and one
reciprocal scale. The observable occupies the extra output slot. Its
determinant uses the spatial derivative of the physical field, including
the derivatives of the inverse distances.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.LiftInteger

open MvPolynomial Finset Height Lift
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ)

def invDist (i : Fin n) : Poly (Slot n) := X (some (.inr i))

def delta (i : Fin n) (j : Fin 3) : Poly (Slot n) := X (some (.inl j)) - C (a i j)

def residual : Index n → Poly (Slot n) :=
  Sum.elim (fun j => ∑ i, C (q i) * invDist i ^ 3 * delta a i j)
    (fun i => invDist i ^ 2 * (∑ j, delta a i j ^ 2) - 1)

def scale : Poly (Slot n) := ∑ i, C |q i| * invDist i ^ 3

def spatial : Matrix (Fin 3) (Fin 3) (Poly (Slot n)) :=
  Matrix.of fun j k => ∑ i, C (q i) *
    (invDist i ^ 3 * (if j = k then 1 else 0) -
      C 3 * invDist i ^ 5 * delta a i k * delta a i j)

def system (o : Option (Slot n)) : Poly (Slot n) :=
  o.elim (X none ^ 3 * (spatial a q).det)
    fun i => i.elim (X none * scale q - 1) (residual a q)

def charges (i : Fin n) : ℝ := q i

def sites := latticeSite ∘ a

theorem equations (z : Slot n → ℝ) (i : Slot n) :
    value (system a q (some i)) z =
      Floor.augmented (realSystem (sites a) (charges q)) (mass (charges q)) z i := by
  rcases i with _ | j
  · simp [system, Floor.augmented, Floor.adjoin, scale, invDist, mass, charges,
      value_eq_aeval]
  rcases j with j | i <;>
    simp [system, Floor.augmented, Floor.adjoin, residual, realSystem, delta,
      invDist, sites, latticeSite, charges, value_eq_aeval]

open Electrostatics in
theorem matrix {x : Space} (off : ∀ i, x ≠ sites a i) :
    value (spatial a q).det (center (sites a) (charges q) x) =
      (fderiv ℝ (field (sites a) (charges q)) x).det := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := fderiv ℝ (field (sites a) (charges q)) x
  rw [Quadratic.value_det]
  change _ = LinearMap.det L.toLinearMap
  rw [← LinearMap.det_toMatrix e]
  congr 1
  ext j k
  have coeff : LinearMap.toMatrix e e L.toLinearMap j k =
      ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single j 1⟫ := by
    simp [e, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]
  rw [Matrix.of_apply, spatial, Matrix.of_apply, value_sum, coeff,
    show L = _ from fderiv_field (q := charges q) off, jacobian_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  have cj (i j) : sites a i j = (a i j : ℝ) := rfl
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  by_cases hk : j = k <;> simp only [hk, if_true, if_false, value_mul, value_C, value_sub,
    value_pow,
    value_one, value_zero, invDist, delta, value_X, center, Floor.adjoin, Option.elim_some,
    graph, Sum.elim_inl, Sum.elim_inr,
    EuclideanSpace.inner_single_right, PiLp.single_apply, conj_trivial, one_mul, PiLp.sub_apply,
    Int.cast_ofNat, cj, charges, dist_eq_norm, div_eq_mul_inv, inv_pow] <;>
    ring

open Electrostatics Conditioned in
theorem observable {x : Space} (off : ∀ i, x ≠ sites a i) :
    value (system a q none) (center (sites a) (charges q) x) =
      (slope (sites a) (charges q) x)⁻¹ ^ 3 *
        (fderiv ℝ (field (sites a) (charges q)) x).det := by
  rw [system, Option.elim_none, value_mul, matrix a q off, value_pow, value_X]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.LiftInteger
