import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Ring

/-! The target-independent divisibility obstruction for second-order apolarity. -/

namespace Max.ApolarDivisibility

open MvPolynomial
open scoped BigOperators Matrix

set_option autoImplicit false

noncomputable section

variable {ι R : Type*} [CommRing R]

/-- Formal partial derivatives commute on all multivariate polynomials. -/
theorem pderiv_comm (i j : ι) (p : MvPolynomial ι R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  have h : ⁅pderiv (R := R) i, pderiv (R := R) j⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply, Derivation.zero_apply]
    split_ifs <;> simp
  exact sub_eq_zero.mp <| by
    rw [← Derivation.commutator_apply, h, Derivation.zero_apply]

/-- Symmetric matrices are the parameter space for quadratic operators. -/
def symmetricMatrices (ι R : Type*) [CommRing R] : Submodule R (Matrix ι ι R) where
  carrier := {B | B.IsSymm}
  zero_mem' := by rfl
  add_mem' hA hB := Matrix.IsSymm.add hA hB
  smul_mem' c _ hB := Matrix.IsSymm.smul hB c

/-- The independent entries of a symmetric matrix are indexed by unordered pairs. -/
def symmetricEntries (ι R : Type*) [CommRing R] :
    symmetricMatrices ι R ≃ₗ[R] (Sym2 ι → R) where
  toFun B := Sym2.lift ⟨B.val, fun i j => (show B.val.IsSymm from B.property).apply j i⟩
  invFun c := ⟨fun i j => c (Sym2.mk i j),
    Matrix.IsSymm.ext fun _ _ => congrArg c Sym2.eq_swap⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun s => Sym2.inductionOn s fun _ _ => rfl
  map_add' _ _ := funext fun s => Sym2.inductionOn s fun _ _ => rfl
  map_smul' _ _ := funext fun s => Sym2.inductionOn s fun _ _ => rfl

@[simp] theorem symmetricEntries_apply (B : symmetricMatrices ι R) (i j : ι) :
    symmetricEntries ι R B (Sym2.mk i j) = B.val i j := rfl

@[simp] theorem symmetricEntries_symm_apply (c : Sym2 ι → R) (i j : ι) :
    ((symmetricEntries ι R).symm c).val i j = c (Sym2.mk i j) := rfl

theorem four_operator_coordinates : Fintype.card (Sym2 (Fin 4)) = 10 := by
  rw [Sym2.card]
  decide

variable [Fintype ι]

/-- Apply the constant-coefficient operator with symbol `ξᵀ B ξ`. For symmetric `B`
the ordinary coefficient of `ξᵢ²` is `B i i`, and that of `ξᵢ ξⱼ` for distinct
indices is `2 * B i j`. -/
def quadApply (B : Matrix ι ι R) : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  ∑ i, ∑ j, B i j • (pderiv i).toLinearMap.comp (pderiv j).toLinearMap

theorem quadApply_apply (B : Matrix ι ι R) (p : MvPolynomial ι R) :
    quadApply B p = ∑ i, ∑ j, B i j • pderiv i (pderiv j p) := by
  simp only [quadApply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe]

private def matrixOperator : Matrix ι ι R →ₗ[R] (MvPolynomial ι R →ₗ[R] MvPolynomial ι R) where
  toFun := quadApply
  map_add' B D := by
    apply LinearMap.ext
    intro p
    simp only [quadApply_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' a B := by
    apply LinearMap.ext
    intro p
    simp only [RingHom.id_apply, quadApply_apply, Matrix.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, LinearMap.smul_apply]

/-- A single matrix entry acts by the corresponding second derivative. -/
theorem quadApply_single [DecidableEq ι] (i j : ι) (c : R) (p : MvPolynomial ι R) :
    quadApply (Matrix.single i j c) p = c • pderiv i (pderiv j p) := by
  simp [quadApply_apply, Matrix.single_apply, ite_and, ite_smul]

/-- A symmetric pair of distinct matrix entries gives twice the entry as its ordinary
mixed-derivative coefficient. -/
theorem quadApply_symmetric_pair [DecidableEq ι] (i j : ι) (c : R) (p : MvPolynomial ι R) :
    quadApply (Matrix.single i j c + Matrix.single j i c) p = (2 * c) • pderiv i (pderiv j p) := by
  change matrixOperator (Matrix.single i j c + Matrix.single j i c) p = _
  rw [map_add, LinearMap.add_apply]
  change quadApply (Matrix.single i j c) p + quadApply (Matrix.single j i c) p = _
  rw [quadApply_single, quadApply_single, pderiv_comm j i p, ← add_smul, two_mul]

theorem quadApply_homogeneous (B : Matrix ι ι R) {p : MvPolynomial ι R} {n : ℕ}
    (hp : p.IsHomogeneous n) : (quadApply B p).IsHomogeneous (n - 1 - 1) := by
  rw [quadApply_apply]
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact (hp.pderiv.pderiv).C_mul (B i j)

/-- The homogeneous quotient test as a linear map in the operator and the proposed quotient. -/
def divisibilityScreen (E Phi : MvPolynomial ι R) :
    (symmetricMatrices ι R × homogeneousSubmodule ι R 2) →ₗ[R] MvPolynomial ι R where
  toFun x := matrixOperator x.1.val Phi - E * x.2.val
  map_add' x y := by
    change matrixOperator (x.1.val + y.1.val) Phi - E * (x.2.val + y.2.val) =
      (matrixOperator x.1.val Phi - E * x.2.val) + (matrixOperator y.1.val Phi - E * y.2.val)
    rw [map_add, LinearMap.add_apply, mul_add]
    ring
  map_smul' c x := by
    change matrixOperator (c • x.1.val) Phi - E * (c • x.2.val) =
      c • (matrixOperator x.1.val Phi - E * x.2.val)
    simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_sub]

theorem divisibilityScreen_apply (E Phi : MvPolynomial ι R)
    (x : symmetricMatrices ι R × homogeneousSubmodule ι R 2) :
    divisibilityScreen E Phi x = quadApply x.1.val Phi - E * x.2.val := rfl

theorem divisibilityScreen_homogeneous {E Phi : MvPolynomial ι R}
    (hE : E.IsHomogeneous 2) (hPhi : Phi.IsHomogeneous 6)
    (x : symmetricMatrices ι R × homogeneousSubmodule ι R 2) :
    (divisibilityScreen E Phi x).IsHomogeneous 4 :=
  (quadApply_homogeneous x.1.val hPhi).sub (hE.mul x.2.property)

omit [Fintype ι] in
private theorem pderiv_pderiv_X_mul_X [DecidableEq ι] (a b i j : ι) :
    pderiv a (pderiv b (X i * X j : MvPolynomial ι R)) =
      (if i = b then if j = a then 1 else 0 else 0) +
      (if j = b then if i = a then 1 else 0 else 0) := by
  simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

/-- Evaluating on a quadratic monomial recovers twice the corresponding operator entry. -/
theorem quadApply_X_mul_X {B : Matrix ι ι R} (hB : B.IsSymm) (i j : ι) :
    quadApply B (X i * X j) = C (2 * B i j) := by
  classical
  simp_rw [quadApply_apply, pderiv_pderiv_X_mul_X, smul_add, Finset.sum_add_distrib,
    smul_ite, smul_zero]
  simp [smul_eq_C_mul, hB.apply, two_mul]

theorem quadApply_injective_on_symmetric [IsDomain R] [NeZero (2 : R)] :
    Function.Injective (fun B : symmetricMatrices ι R => quadApply B.val) := by
  intro B D h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hEntry := LinearMap.congr_fun h (X i * X j)
  rw [quadApply_X_mul_X B.property, quadApply_X_mul_X D.property] at hEntry
  exact mul_left_cancel₀ (NeZero.ne (2 : R)) (C_injective ι R hEntry)

/-- Over a domain of characteristic different from two, each independent matrix entry
gives an independent differential operator. -/
theorem linearIndependent_quadApply [DecidableEq ι] [IsDomain R] [NeZero (2 : R)] :
    LinearIndependent R (fun s : Sym2 ι =>
      quadApply ((symmetricEntries ι R).symm (Pi.single s 1)).val) := by
  let operator : (Sym2 ι → R) →ₗ[R] (MvPolynomial ι R →ₗ[R] MvPolynomial ι R) :=
    matrixOperator.comp ((symmetricMatrices ι R).subtype.comp (symmetricEntries ι R).symm.toLinearMap)
  have hOperator : Function.Injective operator := by
    intro c d h
    change quadApply ((symmetricEntries ι R).symm c).val =
      quadApply ((symmetricEntries ι R).symm d).val at h
    exact (symmetricEntries ι R).symm.injective
      (quadApply_injective_on_symmetric (ι := ι) (R := R) h)
  change LinearIndependent R (operator ∘ fun s => Pi.single s 1)
  exact (Pi.linearIndependent_single_one (Sym2 ι) R).map' operator
    (LinearMap.ker_eq_bot.mpr hOperator)

/-- The factor after removing one copy of the energy from its differentiated cube. -/
def cubeQuotient (B : Matrix ι ι R) (E : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ i, ∑ j, B i j • (6 * (pderiv i E * pderiv j E) + 3 * (E * pderiv i (pderiv j E)))

omit [Fintype ι] in
theorem pderiv_pderiv_cube (i j : ι) (E : MvPolynomial ι R) :
    pderiv i (pderiv j (E ^ 3)) =
      E * (6 * (pderiv i E * pderiv j E) + 3 * (E * pderiv i (pderiv j E))) := by
  rw [show E ^ 3 = E * (E * E) by ring]
  simp only [pderiv_mul, map_add]
  ring

theorem quadApply_cube (B : Matrix ι ι R) (E : MvPolynomial ι R) :
    quadApply B (E ^ 3) = E * cubeQuotient B E := by
  rw [quadApply_apply, cubeQuotient]
  simp_rw [pderiv_pderiv_cube, Finset.mul_sum, mul_smul_comm]

theorem cubeQuotient_homogeneous (B : Matrix ι ι R) {E : MvPolynomial ι R}
    (hE : E.IsHomogeneous 2) : (cubeQuotient B E).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  have hi : (pderiv i E).IsHomogeneous 1 := hE.pderiv
  have hj : (pderiv j E).IsHomogeneous 1 := hE.pderiv
  have hij : (pderiv i (pderiv j E)).IsHomogeneous 0 := hj.pderiv
  simpa only [smul_eq_C_mul, map_ofNat] using
    ((((hi.mul hj).C_mul 6).add ((hE.mul hij).C_mul 3)).C_mul (B i j))

/-- Cancellation specifies the quotient by the energy, including its target scalar. -/
theorem derivative_eq_energy_mul_of_cancellation (B : Matrix ι ι R)
    (E Phi : MvPolynomial ι R) {K : R} (h : quadApply B (K • E ^ 3 - Phi) = 0) :
    quadApply B Phi = E * (K • cubeQuotient B E) := by
  rw [map_sub, map_smul, quadApply_cube, ← mul_smul_comm, sub_eq_zero] at h
  exact h.symm

/-- A necessary condition for cancellation that can be checked without choosing a target. -/
theorem energy_dvd_derivative_of_cancellation (B : Matrix ι ι R)
    (E Phi : MvPolynomial ι R) {K : R} (h : quadApply B (K • E ^ 3 - Phi) = 0) :
    E ∣ quadApply B Phi :=
  ⟨K • cubeQuotient B E, derivative_eq_energy_mul_of_cancellation B E Phi h⟩

/-- A quadratic energy gives a homogeneous quadratic quotient under cancellation. -/
theorem exists_quadratic_quotient_of_cancellation (B : Matrix ι ι R)
    (E Phi : MvPolynomial ι R) (hE : E.IsHomogeneous 2) {K : R}
    (h : quadApply B (K • E ^ 3 - Phi) = 0) :
    ∃ H : MvPolynomial ι R, H.IsHomogeneous 2 ∧ quadApply B Phi = E * H := by
  refine ⟨K • cubeQuotient B E, ?_, derivative_eq_energy_mul_of_cancellation B E Phi h⟩
  rw [smul_eq_C_mul]
  exact (cubeQuotient_homogeneous B hE).C_mul K

/-- A zero kernel for the divisibility equations excludes all nonzero symmetric
quadratic operators for every target. The quotient test uses homogeneous quadratics. -/
theorem excludes_cancellation_of_screen (E Phi : MvPolynomial ι R)
    (hE : E.IsHomogeneous 2)
    (screen : ∀ (B : Matrix ι ι R) (H : MvPolynomial ι R),
      B.IsSymm → H.IsHomogeneous 2 → quadApply B Phi = E * H → B = 0)
    {B : Matrix ι ι R} (hB : B.IsSymm) {K : R} (h : quadApply B (K • E ^ 3 - Phi) = 0) :
    B = 0 := by
  obtain ⟨H, hH, hdvd⟩ := exists_quadratic_quotient_of_cancellation B E Phi hE h
  exact screen B H hB hH hdvd

/-- Injectivity of the divisibility screen excludes a nonzero cancellation operator
uniformly in the target. -/
theorem excludes_cancellation_of_screen_injective (E Phi : MvPolynomial ι R)
    (hE : E.IsHomogeneous 2) (hInjective : Function.Injective (divisibilityScreen E Phi))
    {B : Matrix ι ι R} (hB : B.IsSymm) {K : R} (h : quadApply B (K • E ^ 3 - Phi) = 0) :
    B = 0 := by
  refine excludes_cancellation_of_screen E Phi hE ?_ hB h
  intro U H hU hH hEq
  let x : symmetricMatrices ι R × homogeneousSubmodule ι R 2 := (⟨U, hU⟩, ⟨H, hH⟩)
  have hx : x = 0 := by
    apply hInjective
    change quadApply U Phi - E * H = divisibilityScreen E Phi 0
    rw [hEq, sub_self, map_zero]
  exact congrArg (fun x => x.1.val) hx

/-- The polynomial `zᵀ A z` with formal coordinates `X i`. -/
def quadraticForm (A : Matrix ι ι R) : MvPolynomial ι R :=
  ∑ i, ∑ j, A i j • (X i * X j)

theorem quadraticForm_homogeneous (A : Matrix ι ι R) : (quadraticForm A).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact ((isHomogeneous_X R i).mul (isHomogeneous_X R j)).C_mul (A i j)

private def rowLinear (A : Matrix ι ι R) (i : ι) : MvPolynomial ι R :=
  ∑ j, A i j • X j

private theorem pderiv_rowLinear (A : Matrix ι ι R) (i j : ι) :
    pderiv j (rowLinear A i) = C (A i j) := by
  classical
  simp [rowLinear, map_sum, pderiv_X, Pi.single_apply, smul_eq_C_mul]

private theorem pderiv_quadraticForm {A : Matrix ι ι R} (hA : A.IsSymm) (i : ι) :
    pderiv i (quadraticForm A) = 2 * rowLinear A i := by
  classical
  have left : (∑ a, ∑ b, A a b • (pderiv i (X a) * X b)) = rowLinear A i := by
    rw [Finset.sum_comm]
    simp [rowLinear, pderiv_X, Pi.single_apply, ite_mul, smul_ite]
  have right : (∑ a, ∑ b, A a b • (X a * pderiv i (X b))) = rowLinear A i := by
    simp [rowLinear, pderiv_X, Pi.single_apply, mul_ite, smul_ite, hA.apply]
  simp only [quadraticForm, map_sum, Derivation.map_smul, pderiv_mul, smul_add,
    Finset.sum_add_distrib, left, right, two_mul]

private theorem pderiv_pderiv_quadraticForm {A : Matrix ι ι R} (hA : A.IsSymm) (i j : ι) :
    pderiv i (pderiv j (quadraticForm A)) = 2 * C (A i j) := by
  rw [pderiv_quadraticForm hA j, ← map_ofNat (C : R →+* MvPolynomial ι R),
    pderiv_C_mul, pderiv_rowLinear, map_ofNat, hA.apply i j]

private theorem sum_eq_dotProduct (M : Matrix ι ι R) (v : ι → MvPolynomial ι R) :
    (∑ i, ∑ j, M i j • (v i * v j)) = v ⬝ᵥ (M.map C *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem matrix_contraction {A : Matrix ι ι R} (hA : A.IsSymm) (B : Matrix ι ι R) :
    (∑ i, ∑ j, B i j • (rowLinear A i * rowLinear A j)) = quadraticForm (A * B * A) := by
  have vector : rowLinear A = A.map C *ᵥ (X : ι → MvPolynomial ι R) := by
    funext i
    simp only [rowLinear, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_C_mul]
  have symmetry : (A.map (C : R →+* MvPolynomial ι R)).IsSymm := hA.map C
  rw [sum_eq_dotProduct, vector, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, symmetry.eq, ← Matrix.dotProduct_mulVec, quadraticForm, sum_eq_dotProduct]
  simp only [Matrix.map_mul, Matrix.mul_assoc]

private theorem matrix_trace_contraction {A : Matrix ι ι R} (hA : A.IsSymm) (B : Matrix ι ι R) :
    (∑ i, ∑ j, B i j * A i j) = Matrix.trace (A * B) := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA.apply i j, mul_comm]

/-- For the quadratic energy `zᵀ A z`, the quotient is
`6 * (tr(A B) * E + 4 * zᵀ A B A z)`. -/
theorem cubeQuotient_quadraticForm {A : Matrix ι ι R} (hA : A.IsSymm) (B : Matrix ι ι R) :
    cubeQuotient B (quadraticForm A) =
      6 * (C (Matrix.trace (A * B)) * quadraticForm A + 4 * quadraticForm (A * B * A)) := by
  calc
    _ = ∑ i, ∑ j, (6 * (C (B i j * A i j) * quadraticForm A) +
        24 * (B i j • (rowLinear A i * rowLinear A j))) := by
      simp only [cubeQuotient, smul_eq_C_mul, map_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [pderiv_pderiv_quadraticForm hA, pderiv_quadraticForm hA i, pderiv_quadraticForm hA j]
      ring
    _ = _ := by
      rw [← matrix_trace_contraction hA B, ← matrix_contraction hA B]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← map_sum (C : R →+* MvPolynomial ι R)]
      ring

end

end Max.ApolarDivisibility
