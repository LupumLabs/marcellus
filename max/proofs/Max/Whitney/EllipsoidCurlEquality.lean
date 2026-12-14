import Max.Whitney.EllipsoidCurlAdmission
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-!
# Algebraic degree of an upper equality multiplier

For the affine pencil with coefficients `A,J`, an active maximizing witness
`v` is in the kernel at the multiplier and is isotropic for `J`. Replacing
one column by the pencil applied to `v` exhibits a linear factor in the
determinant. After extracting that factor, the same vector is in the left
kernel at the multiplier, which exhibits a second factor.
-/

namespace Max.EllipsoidCurlEquality

open Matrix Polynomial
open scoped Matrix Polynomial

set_option autoImplicit false

noncomputable section

/-- A real double root of a nonzero rational polynomial contributes two
copies of its rational minimal polynomial. -/
theorem minpoly_sq_dvd_of_double_root {p : ℚ[X]} {t : ℝ} (hp : p ≠ 0)
    (hroot : aeval t p = 0) (hderiv : aeval t p.derivative = 0) :
    (minpoly ℚ t) ^ 2 ∣ p := by
  have hi : IsIntegral ℚ t := IsAlgebraic.isIntegral ⟨p, hp, hroot⟩
  have hd := (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ t)
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ t hroot
  rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at hderiv
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ t ((mul_eq_zero.mp hderiv).resolve_left hd)
  exact ⟨r, by rw [hq, hr, pow_two, mul_assoc]⟩

/-- The algebraic degree of a double root is at most half the polynomial degree. -/
theorem degree_le_half_of_double_root {p : ℚ[X]} {t : ℝ} (hp : p ≠ 0)
    (hroot : aeval t p = 0) (hderiv : aeval t p.derivative = 0) :
    (minpoly ℚ t).natDegree ≤ p.natDegree / 2 := by
  have h := natDegree_le_of_dvd (minpoly_sq_dvd_of_double_root hp hroot hderiv) hp
  rw [natDegree_pow] at h
  omega

/-- Each repeated real root of a nonzero rational polynomial of degree at
most three is itself rational. -/
theorem rational_of_double_root_of_degree_le_three {p : ℚ[X]} {t : ℝ} (hp : p ≠ 0)
    (hroot : aeval t p = 0) (hderiv : aeval t p.derivative = 0) (hdeg : p.natDegree ≤ 3) :
    ∃ q : ℚ, (q : ℝ) = t := by
  have h := degree_le_half_of_double_root hp hroot hderiv
  have hi : IsIntegral ℚ t := IsAlgebraic.isIntegral ⟨p, hp, hroot⟩
  have hpos := minpoly.natDegree_pos hi
  exact minpoly.natDegree_eq_one_iff.mp (by omega)

variable {ι K : Type*} [Field K]

/-- The affine pencil `A + XJ` as a matrix of polynomials. -/
def pencil (A J : Matrix ι ι K) : Matrix ι ι K[X] :=
  (X : K[X]) • J.map C + A.map C

variable [Fintype ι] [DecidableEq ι]

private theorem det_updateCol_mulVec (P : Matrix ι ι K[X]) (k : ι) (w : ι → K[X]) :
    (P.updateCol k (P *ᵥ w)).det = w k * P.det := by
  change (P.updateCol k (fun i => ∑ j, P i j * w j)).det = _
  simpa only [smul_eq_mul, mul_comm] using P.det_updateCol_sum k w

omit [DecidableEq ι] in
private theorem pencil_mulVec_factor (A J : Matrix ι ι K) (t : K) (v : ι → K)
    (hker : (t • J + A) *ᵥ v = 0) :
    pencil A J *ᵥ (C ∘ v) = (X - C t) • (C ∘ (J *ᵥ v)) := by
  rw [add_mulVec, smul_mulVec] at hker
  funext i
  have hi := congrFun hker i
  change t * (J *ᵥ v) i + (A *ᵥ v) i = 0 at hi
  have ha : (A *ᵥ v) i = -(t * (J *ᵥ v) i) := eq_neg_of_add_eq_zero_right hi
  simp only [pencil, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← C.map_mulVec, Function.comp_apply, ha, map_neg, map_mul]
  ring

/-- For a symmetric pencil at `t`, a normalized kernel vector isotropic
for the slope matrix forces `(X - t)²` to divide the determinant. -/
theorem sq_dvd_pencil_det (A J : Matrix ι ι K) (t : K) (v : ι → K) (k : ι)
    (hk : v k = 1) (hsymm : (t • J + A).IsSymm)
    (hker : (t • J + A) *ᵥ v = 0) (hiso : v ⬝ᵥ (J *ᵥ v) = 0) :
    (X - C t) ^ 2 ∣ (pencil A J).det := by
  let P := pencil A J
  let B := P.updateCol k (C ∘ (J *ᵥ v))
  have hcol : P.det = (X - C t) * B.det := by
    have h := det_updateCol_mulVec P k (C ∘ v)
    rw [Function.comp_apply, hk, map_one, one_mul] at h
    rw [← h, pencil_mulVec_factor A J t v hker, det_updateCol_smul]
  have heval : P.map (eval t) = t • J + A := by
    ext i j
    simp [P, pencil, smul_eq_mul]
    exact mul_comm _ _
  have hevalB : B.map (eval t) = (t • J + A).updateCol k (J *ᵥ v) := by
    rw [show B = P.updateCol k (C ∘ (J *ᵥ v)) from rfl, map_updateCol, heval]
    congr 1
    funext i
    simp
  have hleft : v ᵥ* (t • J + A) = 0 := by
    rwa [← hsymm.eq, vecMul_transpose]
  have hleftB : v ᵥ* (B.map (eval t)) = 0 := by
    rw [hevalB]
    funext j
    by_cases hj : j = k
    · subst j
      simpa only [vecMul, dotProduct, updateCol_self, Pi.zero_apply] using hiso
    · simpa only [vecMul, dotProduct, updateCol_ne hj] using congrFun hleft j
  have hzero : (B.det).eval t = 0 := by
    change evalRingHom t B.det = 0
    rw [RingHom.map_det]
    by_contra hne
    have hv := Matrix.eq_zero_of_vecMul_eq_zero hne hleftB
    simpa [hk] using congrFun hv k
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show B.det.IsRoot t from hzero)
  exact ⟨r, by rw [hcol, hr, pow_two, mul_assoc]⟩

/-- If the slope is nonsingular the determinant polynomial is nonzero
and has degree equal to the pencil size. -/
theorem pencil_det_degree (A J : Matrix ι ι K) (hJ : J.det ≠ 0) :
    (pencil A J).det ≠ 0 ∧ (pencil A J).det.natDegree = Fintype.card ι := by
  have hc : (pencil A J).det.coeff (Fintype.card ι) ≠ 0 := by
    rwa [pencil, coeff_det_X_add_C_card]
  refine ⟨fun h => hc (by simp [h]), ?_⟩
  exact (natDegree_det_X_add_C_le J A).antisymm (le_natDegree_of_ne_zero hc)

private theorem map_pencil_det {L : Type*} [Field L] (f : K →+* L) (A J : Matrix ι ι K) :
    (pencil A J).det.map f = (pencil (A.map f) (J.map f)).det := by
  change mapRingHom f (pencil A J).det = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change ((X * C (J i j) + C (A i j)).map f) = X * C (f (J i j)) + C (f (A i j))
  simp

/-- Real evaluation of the rational affine pencil at a multiplier. -/
def realPencilAt (A J : Matrix ι ι ℚ) (t : ℝ) : Matrix ι ι ℝ :=
  t • J.map (algebraMap ℚ ℝ) + A.map (algebraMap ℚ ℝ)

/-- A normalized equality witness forces both the determinant and its
formal derivative to vanish at the given real multiplier. -/
theorem pencil_det_double_root (A J : Matrix ι ι ℚ) (t : ℝ) (v : ι → ℝ) (k : ι)
    (hk : v k = 1) (hsymm : (realPencilAt A J t).IsSymm)
    (hker : realPencilAt A J t *ᵥ v = 0)
    (hiso : v ⬝ᵥ (J.map (algebraMap ℚ ℝ) *ᵥ v) = 0) :
    aeval t (pencil A J).det = 0 ∧ aeval t (pencil A J).det.derivative = 0 := by
  obtain ⟨r, hr⟩ := sq_dvd_pencil_det _ _ t v k hk hsymm hker hiso
  rw [← map_pencil_det] at hr
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← derivative_map, hr]
  simp [derivative_mul, derivative_pow]

/-- An active upper equality witness for a regular rational pencil bounds
the multiplier degree by half the matrix size, rounded down. -/
theorem equality_degree_le_half (A J : Matrix ι ι ℚ) (t : ℝ) (v : ι → ℝ) (k : ι)
    (hk : v k = 1) (hsymm : (realPencilAt A J t).IsSymm)
    (hker : realPencilAt A J t *ᵥ v = 0)
    (hiso : v ⬝ᵥ (J.map (algebraMap ℚ ℝ) *ᵥ v) = 0) (hp : (pencil A J).det ≠ 0) :
    IsAlgebraic ℚ t ∧ (minpoly ℚ t).natDegree ≤ Fintype.card ι / 2 := by
  obtain ⟨hr, hd⟩ := pencil_det_double_root A J t v k hk hsymm hker hiso
  exact ⟨⟨_, hp, hr⟩, (degree_le_half_of_double_root hp hr hd).trans
    (Nat.div_le_div_right (natDegree_det_X_add_C_le J A))⟩

/-- For an augmented matrix of size at most three (effective uncertainty
rank at most two), zero and all active equality multipliers are rational. -/
theorem equality_rational_of_size_le_three (A J : Matrix ι ι ℚ) (t : ℝ) (v : ι → ℝ) (k : ι)
    (hk : v k = 1) (hsymm : (realPencilAt A J t).IsSymm)
    (hker : realPencilAt A J t *ᵥ v = 0)
    (hactive : t = 0 ∨ v ⬝ᵥ (J.map (algebraMap ℚ ℝ) *ᵥ v) = 0)
    (hJ : J.det ≠ 0) (hsize : Fintype.card ι ≤ 3) :
    ∃ q : ℚ, (q : ℝ) = t := by
  obtain rfl | hiso := hactive
  · exact ⟨0, Rat.cast_zero⟩
  obtain ⟨hr, hd⟩ := pencil_det_double_root A J t v k hk hsymm hker hiso
  exact rational_of_double_root_of_degree_le_three (pencil_det_degree A J hJ).1 hr hd
    ((natDegree_det_X_add_C_le J A).trans hsize)


section Admission

open Max.EllipsoidCurlAdmission (upperPencil active_kernel_of_upperPencil)
open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `some` coordinates are ellipsoid parameters and `none` is the
homogeneous coordinate of the admission pencil. -/
def splitCoordinates (x : Option ι → ℝ) : (ι → ℝ) × ℝ :=
  (fun i => x (some i), x none)

/-- The rational matrices represent the entire affine pencil on homogeneous
coordinate vectors, including off-diagonal bilinear evaluations. -/
def RepresentsUpperPencil (A J : Matrix (Option ι) (Option ι) ℚ)
    (D : BilinForm ℝ (ι → ℝ)) (E : BilinForm ℝ V) (lift : (ι → ℝ) × ℝ →ₗ[ℝ] V)
    (budget : ℝ) : Prop :=
  ∀ (s : ℝ) (x y : Option ι → ℝ),
    x ⬝ᵥ (realPencilAt A J s *ᵥ y) =
      upperPencil D E lift budget s (splitCoordinates x) (splitCoordinates y)

omit [DecidableEq ι] in
private theorem slope_pairing {A J : Matrix (Option ι) (Option ι) ℚ}
    {D : BilinForm ℝ (ι → ℝ)} {E : BilinForm ℝ V} {lift : (ι → ℝ) × ℝ →ₗ[ℝ] V}
    {budget : ℝ} (rep : RepresentsUpperPencil A J D E lift budget) (x y : Option ι → ℝ) :
    x ⬝ᵥ (J.map (algebraMap ℚ ℝ) *ᵥ y) =
      D (splitCoordinates x).1 (splitCoordinates y).1 - x none * y none := by
  have hone := rep 1 x y
  have hzero := rep 0 x y
  simp only [realPencilAt, one_smul, zero_smul, zero_add, add_mulVec, dotProduct_add] at hone hzero
  change _ = 1 * D _ _ + (budget - 1) * (x none * y none) - E _ _ at hone
  change _ = 0 * D _ _ + (budget - 0) * (x none * y none) - E _ _ at hzero
  simp only [LinearMap.fst_apply] at hone hzero
  linear_combination hone - hzero

private theorem slope_det_ne_zero {A J : Matrix (Option ι) (Option ι) ℚ}
    {D : BilinForm ℝ (ι → ℝ)} {E : BilinForm ℝ V} {lift : (ι → ℝ) × ℝ →ₗ[ℝ] V}
    {budget : ℝ} (rep : RepresentsUpperPencil A J D E lift budget)
    (positiveMetric : ∀ w ≠ 0, 0 < D w w) : J.det ≠ 0 := by
  intro hdet
  have hz : (J.map (algebraMap ℚ ℝ)).det = 0 := by
    change ((algebraMap ℚ ℝ).mapMatrix J).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨w, hw, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have test (x : Option ι → ℝ) :
      D (splitCoordinates x).1 (splitCoordinates w).1 - x none * w none = 0 := by
    rw [← slope_pairing rep, hker, dotProduct_zero]
  have ht := test (fun j => j.elim 1 (fun _ => 0))
  change D 0 (splitCoordinates w).1 - 1 * w none = 0 at ht
  have hlast : w none = 0 := by simpa using ht
  have hparam : (splitCoordinates w).1 = 0 := by
    by_contra hne
    have hd := test w
    rw [hlast, zero_mul, sub_zero] at hd
    exact (positiveMetric _ hne).ne' hd
  apply hw
  funext j
  cases j with
  | none => exact hlast
  | some i => exact congrFun hparam i

/-- A rational upper-equality certificate exists in effective parameter rank
at most two. An attaining feasible lift and a real positive-semidefinite
upper pencil suffice once its rational coordinate representation is known. -/
theorem admission_rational_multiplier_of_rank_le_two
    {D : BilinForm ℝ (ι → ℝ)} {E : BilinForm ℝ V} {lift : (ι → ℝ) × ℝ →ₗ[ℝ] V}
    {budget : ℚ} {multiplier : ℝ} {z : ι → ℝ}
    {A J : Matrix (Option ι) (Option ι) ℚ}
    (rep : RepresentsUpperPencil A J D E lift (budget : ℝ))
    (positiveMetric : ∀ w ≠ 0, 0 < D w w)
    (rankBound : Fintype.card ι ≤ 2) (sign : 0 ≤ multiplier)
    (upper : (upperPencil D E lift (budget : ℝ) multiplier).IsPosSemidef)
    (inside : D z z ≤ 1) (attained : E (lift (z, 1)) (lift (z, 1)) = (budget : ℝ)) :
    ∃ q : ℚ, (q : ℝ) = multiplier ∧ 0 ≤ q ∧
      (upperPencil D E lift (budget : ℝ) (q : ℝ)).IsPosSemidef := by
  have rational : ∃ q : ℚ, (q : ℝ) = multiplier := by
    rcases sign.eq_or_lt with heq | hpos
    · exact ⟨0, Rat.cast_zero.trans heq⟩
    obtain ⟨hactive, hnull⟩ := active_kernel_of_upperPencil hpos upper inside attained
    let v : Option ι → ℝ := fun j => j.elim 1 z
    have hsplit : splitCoordinates v = (z, 1) := rfl
    have hsymm : (realPencilAt A J multiplier).IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      have h := (rep multiplier (Pi.single j 1) (Pi.single i 1)).trans
        ((upper.isSymm.eq _ _).trans (rep multiplier (Pi.single i 1) (Pi.single j 1)).symm)
      simpa only [single_one_dotProduct, mulVec_single_one, col_apply] using h
    have hk : realPencilAt A J multiplier *ᵥ v = 0 := by
      funext i
      have h := (rep multiplier (Pi.single i 1) v).trans (upper.isSymm.eq _ _)
      rw [hsplit, LinearMap.mem_ker.mp hnull] at h
      simpa only [single_one_dotProduct, LinearMap.zero_apply, Pi.zero_apply] using h
    have hiso : v ⬝ᵥ (J.map (algebraMap ℚ ℝ) *ᵥ v) = 0 := by
      rw [slope_pairing rep]
      change D z z - 1 * 1 = 0
      simp [hactive]
    apply equality_rational_of_size_le_three A J multiplier v none rfl hsymm hk (.inr hiso)
      (slope_det_ne_zero rep positiveMetric)
    rw [Fintype.card_option]
    omega
  obtain ⟨q, hq⟩ := rational
  refine ⟨q, hq, ?_, hq.symm ▸ upper⟩
  exact_mod_cast (hq.symm ▸ sign : 0 ≤ (q : ℝ))

end Admission

end

end Max.EllipsoidCurlEquality

/-- info: 'Max.EllipsoidCurlEquality.minpoly_sq_dvd_of_double_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlEquality.minpoly_sq_dvd_of_double_root

/-- info: 'Max.EllipsoidCurlEquality.rational_of_double_root_of_degree_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlEquality.rational_of_double_root_of_degree_le_three

/-- info: 'Max.EllipsoidCurlEquality.sq_dvd_pencil_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlEquality.sq_dvd_pencil_det

/-- info: 'Max.EllipsoidCurlEquality.pencil_det_double_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlEquality.pencil_det_double_root

/-- info: 'Max.EllipsoidCurlEquality.equality_degree_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlEquality.equality_degree_le_half

/-- info: 'Max.EllipsoidCurlEquality.equality_rational_of_size_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlEquality.equality_rational_of_size_le_three

/-- info: 'Max.EllipsoidCurlEquality.admission_rational_multiplier_of_rank_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlEquality.admission_rational_multiplier_of_rank_le_two
