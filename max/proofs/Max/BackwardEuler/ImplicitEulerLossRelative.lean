import Max.BackwardEuler.LossRelative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Implicit Euler transfer for a real positive semidefinite generator

The exact exponential and the implicit Euler resolvent have real multipliers in the same
orthonormal eigenbasis. For a step of length `h` and a spectral upper bound `M`, the scalar
gap is at most `h * M` times either multiplier's energy loss. Summing the resulting
inequalities gives the mixed bilinear estimate in both directions, including stationary directions.
-/

namespace Max.LossRelative

open scoped Matrix Matrix.Norms.Operator InnerProductSpace NNReal
open Matrix
open Max.RemeshingProjectionPowers (drop)

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}

/-- The exact matrix exponential as an endomorphism of the physical Euclidean space. -/
def exactFlow (L : Matrix ι ι ℝ) (h : ℝ≥0) : Module.End ℝ (EuclideanSpace ℝ ι) :=
  (NormedSpace.exp ((-(h : ℝ)) • L)).toEuclideanLin

/-- The matrix inverse in the backward Euler step. -/
def implicitEuler (L : Matrix ι ι ℝ) (h : ℝ≥0) : Module.End ℝ (EuclideanSpace ℝ ι) :=
  ((1 + (h : ℝ) • L)⁻¹).toEuclideanLin

/-- Repeat the eigenvector in each column to exponentiate the matrix intertwining identity. -/
private theorem matrix_exp_eigenvector {A : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ}
    (hv : A *ᵥ v = μ • v) : NormedSpace.exp A *ᵥ v = Real.exp μ • v := by
  have hc : SemiconjBy (replicateCol ι v) (algebraMap ℝ (Matrix ι ι ℝ) μ) A := by
    change _ = _
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, ← replicateCol_mulVec,
      hv, replicateCol_smul]
  have he := hc.exp_right.eq
  rw [← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    ← replicateCol_mulVec, ← replicateCol_smul, ← Real.exp_eq_exp_ℝ] at he
  funext i
  exact congrArg (fun M : Matrix ι ι ℝ => M i i) he.symm

theorem exactFlow_apply_of_eigen (h : ℝ≥0) {μ : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : L.toEuclideanLin x = μ • x) :
    exactFlow L h x = Real.exp (-((h : ℝ) * μ)) • x := by
  have hx' : L *ᵥ x.ofLp = μ • x.ofLp := congrArg WithLp.ofLp hx
  apply WithLp.ofLp_injective 2
  apply matrix_exp_eigenvector
  change ((-(h : ℝ)) • L) *ᵥ x.ofLp = (-((h : ℝ) * μ)) • x.ofLp
  rw [Matrix.smul_mulVec, hx', smul_smul, neg_mul]

omit [Fintype ι] in
private theorem euler_posDef (hL : L.PosSemidef) (h : ℝ≥0) : (1 + (h : ℝ) • L).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hL.smul h.coe_nonneg)

theorem exactFlow_isSymmetric (hL : L.PosSemidef) (h : ℝ≥0) :
    (exactFlow L h).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr ((hL.isHermitian.smul (IsSelfAdjoint.all _)).exp)

theorem implicitEuler_isSymmetric (hL : L.PosSemidef) (h : ℝ≥0) :
    (implicitEuler L h).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (euler_posDef hL h).inv.isHermitian

theorem implicitEuler_solves (hL : L.PosSemidef) (h : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    (1 + (h : ℝ) • L).toEuclideanLin (implicitEuler L h x) = x := by
  apply WithLp.ofLp_injective 2
  change (1 + (h : ℝ) • L) *ᵥ ((1 + (h : ℝ) • L)⁻¹ *ᵥ x.ofLp) = x.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (euler_posDef hL h).isUnit), Matrix.one_mulVec]

/-- The resolvent gives the unique solution of the implicit Euler equation. -/
theorem implicitEuler_solve_iff (hL : L.PosSemidef) (h : ℝ≥0) (x z : EuclideanSpace ℝ ι) :
    (1 + (h : ℝ) • L).toEuclideanLin z = x ↔ z = implicitEuler L h x := by
  constructor
  · intro hz
    apply WithLp.ofLp_injective 2
    apply Matrix.mulVec_injective_of_isUnit (euler_posDef hL h).isUnit
    exact congrArg WithLp.ofLp (hz.trans (implicitEuler_solves hL h x).symm)
  · rintro rfl
    exact implicitEuler_solves hL h x

theorem implicitEuler_apply_of_eigen (hL : L.PosSemidef) (h : ℝ≥0) {μ : ℝ} (hμ : 0 ≤ μ)
    {x : EuclideanSpace ℝ ι} (hx : L.toEuclideanLin x = μ • x) :
    implicitEuler L h x = (1 + (h : ℝ) * μ)⁻¹ • x := by
  symm
  apply (implicitEuler_solve_iff hL h x _).mp
  have hp : 0 < 1 + (h : ℝ) * μ := by positivity
  rw [map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hx, smul_smul]
  rw [show ((1 : Matrix ι ι ℝ).toEuclideanLin) x = x by simp [Matrix.toEuclideanLin]]
  rw [show x + ((h : ℝ) * μ) • x = (1 + (h : ℝ) * μ) • x by rw [add_smul, one_smul],
    smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

@[simp] theorem exactFlow_zero (L : Matrix ι ι ℝ) : exactFlow L 0 = 1 := by
  simp [exactFlow, Matrix.toEuclideanLin, Module.End.one_eq_id]

@[simp] theorem implicitEuler_zero (L : Matrix ι ι ℝ) : implicitEuler L 0 = 1 := by
  simp [implicitEuler, Matrix.toEuclideanLin, Module.End.one_eq_id]

theorem exactFlow_fixed_of_mem_kernel (h : ℝ≥0) {x : EuclideanSpace ℝ ι}
    (hx : L.toEuclideanLin x = 0) : exactFlow L h x = x := by
  simpa using exactFlow_apply_of_eigen h (μ := 0) (by simpa using hx)

theorem implicitEuler_fixed_of_mem_kernel (hL : L.PosSemidef) (h : ℝ≥0) {x : EuclideanSpace ℝ ι}
    (hx : L.toEuclideanLin x = 0) : implicitEuler L h x = x := by
  simpa using implicitEuler_apply_of_eigen hL h (μ := 0) le_rfl (by simpa using hx)

private theorem generator_eigenvector (hL : L.PosSemidef) (i : ι) :
    L.toEuclideanLin (hL.isHermitian.eigenvectorBasis i) =
      hL.isHermitian.eigenvalues i • hL.isHermitian.eigenvectorBasis i :=
  WithLp.ofLp_injective 2 (hL.isHermitian.mulVec_eigenvectorBasis i)

/-- The scalar gap is bounded by the scaled energy loss of the Euler multiplier. -/
theorem implicitEuler_scalar_gap {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (1 + u)⁻¹ ∧ (1 + u)⁻¹ ≤ 1 ∧
    (1 + u)⁻¹ - Real.exp (-u) ≤ u * (1 - ((1 + u)⁻¹) ^ 2) := by
  have hp : 0 < 1 + u := by linarith
  have hb : (1 + u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, hb, ?_⟩
  · rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hp).2 (by linarith [Real.add_one_le_exp u])
  · have hprod := inv_mul_cancel₀ hp.ne'
    have hb2 : ((1 + u)⁻¹) ^ 2 ≤ (1 + u)⁻¹ := by
      nlinarith only [mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr hb)]
    calc
      (1 + u)⁻¹ - Real.exp (-u) ≤ u * (1 - (1 + u)⁻¹) := by
        nlinarith only [Real.add_one_le_exp (-u), hprod]
      _ ≤ u * (1 - ((1 + u)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hb2 1) hu

private structure ModeEstimate (a b ε : ℝ) : Prop where
  exact_sq : a ^ 2 ≤ 1
  euler_sq : b ^ 2 ≤ 1
  gap_euler : |a - b| ≤ ε * (1 - b ^ 2)
  gap_exact : |a - b| ≤ ε * (1 - a ^ 2)

private theorem modeEstimate {u ε : ℝ} (hu : 0 ≤ u) (hε : u ≤ ε) :
    ModeEstimate (Real.exp (-u)) (1 + u)⁻¹ ε := by
  obtain ⟨hab, hb, hgap⟩ := implicitEuler_scalar_gap hu
  let a := Real.exp (-u)
  let b := (1 + u)⁻¹
  change a ≤ b at hab
  change b ≤ 1 at hb
  change b - a ≤ u * (1 - b ^ 2) at hgap
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hb0 := ha0.trans hab
  have hab2 := (sq_le_sq₀ ha0 hb0).2 hab
  have hb2 : b ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hb0 zero_le_one).2 hb
  have hd : |a - b| ≤ ε * (1 - b ^ 2) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hgap.trans (mul_le_mul_of_nonneg_right hε (sub_nonneg.mpr hb2))
  exact ⟨hab2.trans hb2, hb2, hd,
    hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hab2 1) (hu.trans hε))⟩

section Coordinates

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private structure DiagonalAction (v : OrthonormalBasis ι ℝ E) (T : Module.End ℝ E) (f : ι → ℝ) :
    Prop where
  symmetric : T.IsSymmetric
  on_basis : ∀ i, T (v i) = f i • v i

variable {v : OrthonormalBasis ι ℝ E} {A B : Module.End ℝ E} {a b : ι → ℝ}

private theorem DiagonalAction.drop_eq (ha : DiagonalAction v A a) (x : E) :
    drop A x = ∑ i, (1 - a i ^ 2) * ⟪x, v i⟫_ℝ ^ 2 := by
  rw [drop, ← v.sum_sq_inner_left x, ← v.sum_sq_inner_left (A x), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha.symmetric, ha.on_basis, real_inner_smul_right]
  ring

private theorem DiagonalAction.drop_nonneg (ha : DiagonalAction v A a) (hs : ∀ i, a i ^ 2 ≤ 1)
    (x : E) : 0 ≤ drop A x := by
  rw [ha.drop_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hs i)) (sq_nonneg _)

private theorem pair_le {a b ε : ℝ}
    (hb : |a - b| ≤ ε * (1 - b ^ 2)) (ha : |a - b| ≤ ε * (1 - a ^ 2)) (x y : ℝ) :
    2 * ((a * x - b * x) * y) ≤ ε * ((1 - b ^ 2) * x ^ 2 + (1 - a ^ 2) * y ^ 2) := by
  calc
    2 * ((a * x - b * x) * y) ≤ |a - b| * x ^ 2 + |a - b| * y ^ 2 := by
      rcases le_total 0 (a - b) with h | h
      · rw [abs_of_nonneg h]
        nlinarith only [mul_nonneg h (sq_nonneg (x - y))]
      · rw [abs_of_nonpos h]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x + y))]
    _ ≤ ε * (1 - b ^ 2) * x ^ 2 + ε * (1 - a ^ 2) * y ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
        (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    _ = _ := by ring

private theorem DiagonalAction.rel (ha : DiagonalAction v A a) (hb : DiagonalAction v B b)
    {ε : ℝ} (hs : ∀ i, |a i - b i| ≤ ε * (1 - b i ^ 2) ∧ |a i - b i| ≤ ε * (1 - a i ^ 2)) :
    Rel ε A B A := by
  intro x y
  rw [← v.sum_inner_mul_inner (A x - B x) y, hb.drop_eq, ha.drop_eq, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [inner_sub_left, ha.symmetric, hb.symmetric, ha.on_basis, hb.on_basis,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm (v i) y]
  exact pair_le (hs i).1 (hs i).2 _ _

end Coordinates

private theorem exactFlow_diagonal (hL : L.PosSemidef) (h : ℝ≥0) :
    DiagonalAction hL.isHermitian.eigenvectorBasis (exactFlow L h)
      (fun i => Real.exp (-((h : ℝ) * hL.isHermitian.eigenvalues i))) :=
  ⟨exactFlow_isSymmetric hL h, fun i => exactFlow_apply_of_eigen h (generator_eigenvector hL i)⟩

private theorem implicitEuler_diagonal (hL : L.PosSemidef) (h : ℝ≥0) :
    DiagonalAction hL.isHermitian.eigenvectorBasis (implicitEuler L h)
      (fun i => (1 + (h : ℝ) * hL.isHermitian.eigenvalues i)⁻¹) :=
  ⟨implicitEuler_isSymmetric hL h, fun i =>
    implicitEuler_apply_of_eigen hL h (hL.eigenvalues_nonneg i) (generator_eigenvector hL i)⟩

theorem exactFlow_drop_nonneg (hL : L.PosSemidef) (h : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    0 ≤ drop (exactFlow L h) x :=
  (exactFlow_diagonal hL h).drop_nonneg (fun i =>
    (modeEstimate (mul_nonneg h.coe_nonneg (hL.eigenvalues_nonneg i)) le_rfl).exact_sq) x

theorem implicitEuler_drop_nonneg (hL : L.PosSemidef) (h : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    0 ≤ drop (implicitEuler L h) x :=
  (implicitEuler_diagonal hL h).drop_nonneg (fun i =>
    (modeEstimate (mul_nonneg h.coe_nonneg (hL.eigenvalues_nonneg i)) le_rfl).euler_sq) x

private theorem modeEstimate_of_cap (hL : L.PosSemidef) (h : ℝ≥0) {M ε : ℝ}
    (hM : ∀ i, hL.isHermitian.eigenvalues i ≤ M) (hstep : (h : ℝ) * M ≤ ε) (i : ι) :
    ModeEstimate (Real.exp (-((h : ℝ) * hL.isHermitian.eigenvalues i)))
      (1 + (h : ℝ) * hL.isHermitian.eigenvalues i)⁻¹ ε :=
  modeEstimate (mul_nonneg h.coe_nonneg (hL.eigenvalues_nonneg i))
    ((mul_le_mul_of_nonneg_left (hM i) h.coe_nonneg).trans hstep)

/-- The exact flow and its Euler replacement share a loss-relative bound at a nonnegative step. -/
theorem exactFlow_rel_implicitEuler (hL : L.PosSemidef) (h : ℝ≥0) {M ε : ℝ}
    (hM : ∀ i, hL.isHermitian.eigenvalues i ≤ M) (hstep : (h : ℝ) * M ≤ ε) :
    Rel ε (exactFlow L h) (implicitEuler L h) (exactFlow L h) := by
  apply (exactFlow_diagonal hL h).rel (implicitEuler_diagonal hL h)
  intro i
  have hi := modeEstimate_of_cap hL h hM hstep i
  exact ⟨hi.gap_euler, hi.gap_exact⟩

/-- Interchanging the exact and Euler maps gives the same relative constant. -/
theorem implicitEuler_rel_exactFlow (hL : L.PosSemidef) (h : ℝ≥0) {M ε : ℝ}
    (hM : ∀ i, hL.isHermitian.eigenvalues i ≤ M) (hstep : (h : ℝ) * M ≤ ε) :
    Rel ε (implicitEuler L h) (exactFlow L h) (implicitEuler L h) := by
  apply (implicitEuler_diagonal hL h).rel (exactFlow_diagonal hL h)
  intro i
  have hi := modeEstimate_of_cap hL h hM hstep i
  rw [abs_sub_comm]
  exact ⟨hi.gap_exact, hi.gap_euler⟩

end

end Max.LossRelative

/-- info: 'Max.LossRelative.implicitEuler_solve_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LossRelative.implicitEuler_solve_iff

/-- info: 'Max.LossRelative.exactFlow_rel_implicitEuler' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LossRelative.exactFlow_rel_implicitEuler

/-- info: 'Max.LossRelative.implicitEuler_rel_exactFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LossRelative.implicitEuler_rel_exactFlow
