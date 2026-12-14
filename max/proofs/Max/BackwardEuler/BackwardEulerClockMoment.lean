import Max.BackwardEuler.BackwardEulerClockAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Second moments under an exponential clock

For a real accretive generator scaled by the physical step length, the flow has
Euclidean operator norm at most one. Integrating its weighted congruence gives
the unique solution of the shifted Lyapunov equation on arbitrary input matrices.
-/

namespace Max.BackwardEulerClock

open Matrix MeasureTheory Filter Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

set_option autoImplicit false
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def flow (A : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := NormedSpace.exp ((-s) • A)

private theorem flow_hasDerivAt (A : Matrix ι ι ℝ) (s : ℝ) :
    HasDerivAt (flow A) (-(A * flow A s)) s := by
  change HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • A)) _ s
  simpa only [flow, neg_smul, smul_neg, neg_mul] using hasDerivAt_exp_smul_const' (-A) s

private abbrev asOp (A : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A

private def applyAt (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  ((LinearMap.applyₗ (R := ℝ) x).comp Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap

private theorem orbit_hasDerivAt (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    HasDerivAt (fun t => asOp (flow A t) x)
      (-(asOp A (asOp (flow A s) x))) s := by
  have hd := (applyAt x).hasFDerivAt.comp_hasDerivAt s (flow_hasDerivAt A s)
  change HasDerivAt (fun t => asOp (flow A t) x)
    (asOp (-(A * flow A s)) x) s at hd
  simpa only [asOp, map_neg, map_mul, _root_.neg_apply, mul_apply_eq_comp] using hd

private theorem accretive_inner {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪x, asOp A x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM]
  have h := ha.dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec] at h
  linarith

/-- The exact flow of a real accretive matrix contracts the Euclidean norm at every
nonnegative duration. -/
theorem norm_clockFlow_le_one {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp ((-t) • A)‖ ≤ 1 := by
  change ‖flow A t‖ ≤ 1
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let f (s : ℝ) := asOp (flow A s) x
  have hd (s : ℝ) : HasDerivAt (fun t => ‖f t‖ ^ 2) (-(2 * ⟪f s, asOp A (f s)⟫_ℝ)) s := by
    simpa only [f, inner_neg_right, mul_neg] using (orbit_hasDerivAt A x s).norm_sq
  have anti : Antitone (fun s => ‖f s‖ ^ 2) := antitone_of_deriv_nonpos
    (fun s => (hd s).differentiableAt) fun s => by
      rw [(hd s).deriv]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (accretive_inner ha _))
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (anti ht)
  simpa only [f, asOp, flow, neg_zero, zero_smul, NormedSpace.exp_zero, map_one,
    one_apply_eq_self, one_mul] using h

private def transposeCLE : Matrix ι ι ℝ ≃L[ℝ] Matrix ι ι ℝ :=
  (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toContinuousLinearEquiv

/-- Propagate a matrix by the same exact clock time on its two sides. -/
def clockCongruence (A : Matrix ι ι ℝ) (s : ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let F := NormedSpace.exp ((-s) • A)
  F * X * Fᵀ

/-- A deterministic state remains an outer product under the sampled flow. -/
theorem clockCongruence_vecMulVec (A : Matrix ι ι ℝ) (s : ℝ) (x : ι → ℝ) :
    clockCongruence A s (Matrix.vecMulVec x x) =
      let y := NormedSpace.exp ((-s) • A) *ᵥ x
      Matrix.vecMulVec y y := by
  simp only [clockCongruence, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Congruence by an accretive flow contracts the Euclidean operator norm, including
for a nonsymmetric input matrix. -/
theorem norm_clockCongruence_le {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (X : Matrix ι ι ℝ) :
    ‖clockCongruence A t X‖ ≤ ‖X‖ := by
  let F := flow A t
  have bound : ‖F‖ ≤ 1 := norm_clockFlow_le_one ha ht
  have htr : ‖Fᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial F, Matrix.l2_opNorm_conjTranspose]
    exact bound
  calc
    ‖F * X * Fᵀ‖ ≤ (‖F‖ * ‖X‖) * ‖Fᵀ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖X‖) * 1 := by gcongr
    _ = _ := by simp

/-- Second-moment congruence at scaled time `s`, including its unit exponential
probability density. For an input `X = x xᵀ` this records the outer product of the evolved state. -/
def clockIntegrand (A X : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  Real.exp (-s) • clockCongruence A s X

/-- The weighted congruence integral for a unit exponential clock. The scaled
generator `A` includes the physical step length. Accretivity guarantees
integrability, so this integral gives the expected second moment. -/
def clockMoment (A X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∫ s in Ioi (0 : ℝ), clockIntegrand A X s

private theorem norm_clockIntegrand_le {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (X : Matrix ι ι ℝ) :
    ‖clockIntegrand A X t‖ ≤ Real.exp (-t) * ‖X‖ := by
  rw [clockIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_clockCongruence_le ha ht X) (Real.exp_pos _).le

private theorem clockIntegrand_hasDerivAt (A X : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (clockIntegrand A X) (-shifted A (clockIntegrand A X t)) t := by
  have d := flow_hasDerivAt A t
  have tr : HasDerivAt (fun s => (flow A s)ᵀ) (-(A * flow A t))ᵀ t :=
    (transposeCLE (ι := ι)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  have weight : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa only [Pi.neg_apply, mul_neg_one] using ((hasDerivAt_id' t).neg.exp : HasDerivAt
      (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t)
  have dw := weight.fun_smul ((d.mul_const X).fun_mul tr)
  apply dw.congr_deriv
  change _ = -shifted A (Real.exp (-t) • (flow A t * X * (flow A t)ᵀ))
  simp only [shifted, Matrix.transpose_neg, Matrix.transpose_mul, mul_neg, neg_mul,
    smul_add, smul_neg, neg_smul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
  abel

theorem integrableOn_clockIntegrand {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    (X : Matrix ι ι ℝ) : IntegrableOn (clockIntegrand A X) (Ioi (0 : ℝ)) := by
  have hExp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hc : Continuous (clockIntegrand A X) :=
    continuous_iff_continuousAt.mpr fun t => (clockIntegrand_hasDerivAt A X t).continuousAt
  apply (hExp.mul_const ‖X‖).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact norm_clockIntegrand_le ha ht.le X

private theorem clockIntegrand_tendsto_zero {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    (X : Matrix ι ι ℝ) : Tendsto (clockIntegrand A X) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht => norm_clockIntegrand_le ha ht X)
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖X‖

/-- The shifted Lyapunov operator as a continuous linear map. -/
def shiftedCLM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  (show Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ from
    { toFun := shifted A
      map_add' := shifted_add A
      map_smul' := fun r X => shifted_smul A X r }).toContinuousLinearMap

omit [DecidableEq ι] in
@[simp] theorem shiftedCLM_apply (A X : Matrix ι ι ℝ) : shiftedCLM A X = shifted A X := rfl

/-- The clock second moment satisfies the shifted Lyapunov equation for every input.
The boundary term at time zero is `X` and exponential weighting makes the boundary
term at infinity vanish. -/
theorem shifted_clockMoment {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    (X : Matrix ι ι ℝ) : shifted A (clockMoment A X) = X := by
  have hi := integrableOn_clockIntegrand ha X
  have hi' : IntegrableOn (fun s => -shiftedCLM A (clockIntegrand A X s)) (Ioi (0 : ℝ)) :=
    ((shiftedCLM A).integrable_comp hi).neg
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => clockIntegrand_hasDerivAt A X s)
    hi' (clockIntegrand_tendsto_zero ha X)
  change (∫ s in Ioi (0 : ℝ), -(shiftedCLM A (clockIntegrand A X s))) = 0 - clockIntegrand A X 0 at ftc
  rw [integral_neg, (shiftedCLM A).integral_comp_comm hi, zero_sub, neg_inj] at ftc
  simpa only [clockMoment, shiftedCLM_apply, clockIntegrand, clockCongruence, neg_zero, Real.exp_zero,
    zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    one_smul] using ftc

/-- Symmetry of the clock moment holds for every symmetric input. -/
theorem clockMoment_isHermitian {A X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    (clockMoment A X).IsHermitian := by
  have hx := (Matrix.isHermitian_iff_isSymm.mp hX).eq
  apply Matrix.isHermitian_iff_isSymm.mpr
  change (clockMoment A X)ᵀ = clockMoment A X
  have ht := (transposeCLE (ι := ι)).integral_comp_comm (μ := volume.restrict (Ioi (0 : ℝ)))
    (clockIntegrand A X)
  change (∫ s in Ioi (0 : ℝ), (clockIntegrand A X s)ᵀ) = (clockMoment A X)ᵀ at ht
  rw [← ht, clockMoment]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp [clockIntegrand, clockCongruence, Matrix.transpose_mul, hx, Matrix.mul_assoc]

/-- Positive semidefinite inputs give positive semidefinite clock moments. -/
theorem clockMoment_psd {A X : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef) (hX : X.PosSemidef) :
    (clockMoment A X).PosSemidef := by
  apply psd_of_shifted_psd (clockMoment_isHermitian hX.isHermitian) ha
  rwa [shifted_clockMoment ha]

/-- info: 'Max.BackwardEulerClock.shifted_clockMoment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_clockMoment

/-- info: 'Max.BackwardEulerClock.clockMoment_psd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockMoment_psd

end
end Max.BackwardEulerClock
