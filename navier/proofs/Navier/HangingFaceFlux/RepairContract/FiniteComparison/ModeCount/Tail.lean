import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The exceptional-channel step: a positive-definite channel equation whose tail rows do not
couple to the low block, with zero load on the tail and zero gate values, has zero tail.
The tensor energy splits into channel equations and bounds the active rows. -/

open scoped Matrix Kronecker

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tail rows of `A` vanish on every index outside the tail and the gate. This is the only
sparsity used: low indices are those in neither set. -/
def NoTailLowCoupling (A : Matrix ι ι ℝ) (tail gate : Set ι) : Prop :=
  ∀ t ∈ tail, ∀ j, j ∉ tail → j ∉ gate → A t j = 0

omit [DecidableEq ι] in
private theorem tail_row_eq {A : Matrix ι ι ℝ} {tail gate : Set ι}
    (sparse : NoTailLowCoupling A tail gate) {u : ι → ℝ} (hgate : ∀ g ∈ gate, u g = 0)
    {t : ι} (ht : t ∈ tail) :
    (A *ᵥ tail.indicator u) t = (A *ᵥ u) t := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ tail
  · rw [Set.indicator_of_mem hj]
  · rw [Set.indicator_of_notMem hj, mul_zero]
    by_cases hg : j ∈ gate
    · rw [hgate j hg, mul_zero]
    · rw [sparse t ht j hj hg, zero_mul]

/-- Exceptional-channel step. If `(A + μ I) u = f` with `A` positive definite, `μ ≥ 0`, no
tail-to-low coupling, zero load on the tail and zero gate values, the tail of `u` vanishes. -/
theorem tail_eq_zero_of_gate {A : Matrix ι ι ℝ} (hA : A.PosDef) {μ : ℝ} (hμ : 0 ≤ μ)
    {tail gate : Set ι} (sparse : NoTailLowCoupling A tail gate) {u f : ι → ℝ}
    (hsolve : (A + μ • (1 : Matrix ι ι ℝ)) *ᵥ u = f) (hload : ∀ t ∈ tail, f t = 0)
    (hgate : ∀ g ∈ gate, u g = 0) :
    ∀ t ∈ tail, u t = 0 := by
  classical
  set v := tail.indicator u
  have hrow (t : ι) (ht : t ∈ tail) : (A *ᵥ v) t = -μ * v t := by
    have h := congrFun hsolve t
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hload t ht] at h
    rw [tail_row_eq sparse hgate ht, show v t = u t from Set.indicator_of_mem ht u]
    linarith
  have hterm (i : ι) : v i * (A *ᵥ v) i = -μ * v i ^ 2 := by
    by_cases hi : i ∈ tail
    · rw [hrow i hi]
      ring
    · simp [v, Set.indicator_of_notMem hi]
  have henergy : v ⬝ᵥ (A *ᵥ v) = -μ * ∑ i, v i ^ 2 := by
    simp only [dotProduct, hterm, Finset.mul_sum]
  have hv : v = 0 := by
    by_contra hv
    have hpos := hA.dotProduct_mulVec_pos hv
    rw [star_trivial, henergy] at hpos
    have hsq : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    nlinarith
  intro t ht
  have h := congrFun hv t
  rwa [Pi.zero_apply, show v t = u t from Set.indicator_of_mem ht u] at h

variable {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]

/-- Coefficient vector of a tensor coefficient matrix, rows indexed by `x` modes. -/
def tensorVec (U : Matrix ιx ιy ℝ) : ιx × ιy → ℝ := fun p => U p.1 p.2

omit [DecidableEq ιy] in
theorem kronecker_one_left_mulVec (Ay : Matrix ιy ιy ℝ) (U : Matrix ιx ιy ℝ) :
    ((1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U = tensorVec (U * Ayᵀ) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, tensorVec, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp only [if_true]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq ιx] in
theorem kronecker_one_right_mulVec (Ax : Matrix ιx ιx ℝ) (U : Matrix ιx ιy ℝ) :
    (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ)) *ᵥ tensorVec U = tensorVec (Ax * U) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, tensorVec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
  simp

/-- Projecting the tensor equation on an eigenvector of `Ay` gives the channel equation. -/
theorem channel_equation {Ax : Matrix ιx ιx ℝ} {Ay : Matrix ιy ιy ℝ} (hAy : Ay.IsSymm)
    {U Fm : Matrix ιx ιy ℝ}
    (hsolve : (Ax ⊗ₖ (1 : Matrix ιy ιy ℝ) + (1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U =
      tensorVec Fm) {φ : ιy → ℝ} {μ : ℝ} (hφ : Ay *ᵥ φ = μ • φ) :
    (Ax + μ • (1 : Matrix ιx ιx ℝ)) *ᵥ (U *ᵥ φ) = Fm *ᵥ φ := by
  rw [Matrix.add_mulVec, kronecker_one_right_mulVec, kronecker_one_left_mulVec] at hsolve
  have hF : Ax * U + U * Ayᵀ = Fm := by
    ext i j
    exact congrFun hsolve (i, j)
  rw [← hF, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hAy.eq, hφ, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec]

omit [DecidableEq ιy] in
/-- The transverse energy `uᵀ (I ⊗ Ay) u` is the sum of the row energies. -/
theorem transverseEnergy_eq (Ay : Matrix ιy ιy ℝ) (U : Matrix ιx ιy ℝ) :
    tensorVec U ⬝ᵥ (((1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U) =
      ∑ i, U i ⬝ᵥ (Ay *ᵥ U i) := by
  rw [kronecker_one_left_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, tensorVec, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, mul_comm]

omit [DecidableEq ιy] in
/-- Rows that lie where `Ay` is at least `τ` have total squared norm at most the transverse
energy over `τ`; the other rows contribute nonnegatively. -/
theorem activeRows_le_energy {Ay : Matrix ιy ιy ℝ} (hAy : Ay.PosSemidef) (U : Matrix ιx ιy ℝ)
    (active : Finset ιx) {τ : ℝ}
    (hrow : ∀ i ∈ active, τ * (U i ⬝ᵥ U i) ≤ U i ⬝ᵥ (Ay *ᵥ U i)) :
    τ * ∑ i ∈ active, U i ⬝ᵥ U i ≤
      tensorVec U ⬝ᵥ (((1 : Matrix ιx ιx ℝ) ⊗ₖ Ay) *ᵥ tensorVec U) := by
  rw [transverseEnergy_eq, Finset.mul_sum]
  calc ∑ i ∈ active, τ * (U i ⬝ᵥ U i)
      ≤ ∑ i ∈ active, U i ⬝ᵥ (Ay *ᵥ U i) := Finset.sum_le_sum hrow
    _ ≤ ∑ i, U i ⬝ᵥ (Ay *ᵥ U i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
        simpa using hAy.dotProduct_mulVec_nonneg (U i)

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
