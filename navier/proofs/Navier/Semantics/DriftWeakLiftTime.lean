import Navier.Semantics.DriftWeakLift

/-! Time regularity from the slope energy and the same anchored speed. No weak
wave energy representative is used to obtain the bounded-height premise. -/

namespace Navier.Semantics.DriftWeakLift

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceModeFamily FreeSurfaceModeTraction FreeSurfaceCellCertificate
open DriftKernel DriftLoad
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 400000

noncomputable section

private theorem bounded_application_memLp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {B : ℝ → E →L[ℝ] F} {x : ℝ → E} {M : ℝ}
    (hB : MemLp B 2 μ) (hx : AEStronglyMeasurable x μ)
    (bound : ∀ᵐ t ∂μ, ‖x t‖ ≤ M) : MemLp (fun t => B t (x t)) 2 μ := by
  refine hB.of_le_mul (c := M)
    ((ContinuousLinearMap.apply ℝ F).aestronglyMeasurable_comp₂ hx hB.1) ?_
  filter_upwards [bound] with t ht
  exact (B t).le_opNorm (x t) |>.trans (by nlinarith [norm_nonneg (B t)])

private theorem dual_pairing_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {F : ℝ → StrongDual ℝ E} {v : ℝ → E}
    (hF : MemLp F 2 μ) (hv : MemLp v 2 μ) : Integrable (fun t => F t (v t)) μ := by
  refine (hF.norm.integrable_mul hv.norm).mono'
    ((ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hv.1 hF.1) ?_
  exact Eventually.of_forall fun t => (F t).le_opNorm (v t)

/-- Strong measurability of the full spatial squared speed, rather than only
measurability of finitely many scalar pairings. -/
theorem squareSpeed_aestronglyMeasurable (p : Point) {μ : Measure ℝ} {g : ℝ → L2}
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun t => squareSpeed p (g t)) μ :=
  mulL.aestronglyMeasurable_comp₂
    ((speedInfty p).continuous.comp_aestronglyMeasurable hg)
    ((speedL2 p).continuous.comp_aestronglyMeasurable hg)

/-- The anchor and the kinetic energy bound turn the nonlinear entry into an
`L2` time path using only the `L2` time slope energy. -/
theorem squareSpeed_memLp (p : Point) {μ : Measure ℝ} {g : ℝ → L2} {A : ℝ}
    (hg : MemLp g 2 μ) (bounded : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    MemLp (fun t => squareSpeed p (g t)) 2 μ := by
  refine hg.of_le_mul (c := p.1.depth * A) (squareSpeed_aestronglyMeasurable p hg.1) ?_
  filter_upwards [bounded] with t ht
  calc
    ‖squareSpeed p (g t)‖ ≤ p.1.depth * ‖g t‖ * ‖speedL2 p (g t)‖ := squareSpeed_norm_le p _
    _ ≤ p.1.depth * ‖g t‖ * A :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg p.2.depth.le (norm_nonneg _))
    _ = p.1.depth * A * ‖g t‖ := by ring

/-- The exact energy-plus-anchor estimate (T1), on any original-time measure. -/
theorem integral_squareSpeed_norm_sq_le (p : Point) {μ : Measure ℝ} {g : ℝ → L2} {A : ℝ}
    (hg : MemLp g 2 μ)
    (bounded : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    (∫ t, ‖squareSpeed p (g t)‖ ^ 2 ∂μ) ≤
      p.1.depth ^ 2 * A ^ 2 * ∫ t, ‖g t‖ ^ 2 ∂μ := by
  have hs := squareSpeed_memLp p hg bounded
  calc
    _ ≤ ∫ t, (p.1.depth * A) ^ 2 * ‖g t‖ ^ 2 ∂μ := by
      apply integral_mono_ae (hs.integrable_norm_pow (by norm_num))
        ((hg.integrable_norm_pow (by norm_num)).const_mul _)
      filter_upwards [bounded] with t ht
      have point : ‖squareSpeed p (g t)‖ ≤ p.1.depth * A * ‖g t‖ := by
        calc
          _ ≤ p.1.depth * ‖g t‖ * ‖speedL2 p (g t)‖ := squareSpeed_norm_le p _
          _ ≤ p.1.depth * ‖g t‖ * A :=
            mul_le_mul_of_nonneg_left ht (mul_nonneg p.2.depth.le (norm_nonneg _))
          _ = _ := by ring
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) point 2
    _ = _ := by rw [integral_const_mul, mul_pow]

/-- The full height-to-viscous-dual operator is `L2` in original time. The
only profile hypotheses are slope energy and bounded anchored kinetic energy. -/
theorem weakLift_memLp (p : Point) (k : Frequency) {μ : Measure ℝ} {g : ℝ → L2} {A : ℝ}
    (hg : MemLp g 2 μ) (bounded : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    MemLp (fun t => weakLift p k (g t)) 2 μ :=
  ((linearLift p k).comp_memLp' hg).add
    ((nonlinearLift p k).comp_memLp' (squareSpeed_memLp p hg bounded))

/-- An explicit conservative operator envelope, with all dimensional factors
retained in the two fixed operators. -/
def operatorEnvelope (p : Point) (k : Frequency) (A : ℝ) : ℝ :=
  ‖linearLift p k‖ + ‖nonlinearLift p k‖ * p.1.depth * A

theorem weakLift_norm_le (p : Point) (k : Frequency) (g : L2) {A : ℝ}
    (bounded : ‖speedL2 p g‖ ≤ A) :
    ‖weakLift p k g‖ ≤ operatorEnvelope p k A * ‖g‖ := by
  calc
    _ ≤ ‖linearLift p k g‖ + ‖nonlinearLift p k (squareSpeed p g)‖ := norm_add_le _ _
    _ ≤ ‖linearLift p k‖ * ‖g‖ + ‖nonlinearLift p k‖ * ‖squareSpeed p g‖ := by
      gcongr <;> apply ContinuousLinearMap.le_opNorm
    _ ≤ ‖linearLift p k‖ * ‖g‖ +
        ‖nonlinearLift p k‖ * (p.1.depth * ‖g‖ * A) := by
      gcongr
      exact (squareSpeed_norm_le p g).trans
        (mul_le_mul_of_nonneg_left bounded (mul_nonneg p.2.depth.le (norm_nonneg g)))
    _ = _ := by unfold operatorEnvelope; ring

/-- A quantitative `L2` operator bound on the same time interval. -/
theorem integral_weakLift_norm_sq_le (p : Point) (k : Frequency)
    {μ : Measure ℝ} {g : ℝ → L2} {A : ℝ} (hg : MemLp g 2 μ)
    (bounded : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    (∫ t, ‖weakLift p k (g t)‖ ^ 2 ∂μ) ≤
      operatorEnvelope p k A ^ 2 * ∫ t, ‖g t‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae ((weakLift_memLp p k hg bounded).integrable_norm_pow (by norm_num))
    ((hg.integrable_norm_pow (by norm_num)).const_mul _)
  filter_upwards [bounded] with t ht
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (weakLift_norm_le p k (g t) ht) 2

/-- Bounded measurable height gives the actual `L2(V*)` forcing. This premise
is independent of any energy representative theorem for the forced wave. -/
theorem weakLift_height_memLp (p : Point) (k : Frequency) {μ : Measure ℝ}
    {g : ℝ → L2} {ξ : ℝ → PhaseVector} {A M : ℝ} (hg : MemLp g 2 μ)
    (boundedSpeed : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A)
    (height : AEStronglyMeasurable ξ μ) (boundedHeight : ∀ᵐ t ∂μ, ‖ξ t‖ ≤ M) :
    MemLp (fun t => weakLift p k (g t) (ξ t)) 2 μ :=
  bounded_application_memLp (weakLift_memLp p k hg boundedSpeed) height boundedHeight

/-- Quantitative bounded-height application of the operator estimate (T3). -/
theorem integral_weakLift_height_norm_sq_le (p : Point) (k : Frequency) {μ : Measure ℝ}
    {g : ℝ → L2} {ξ : ℝ → PhaseVector} {A M : ℝ} (hg : MemLp g 2 μ)
    (boundedSpeed : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A)
    (height : AEStronglyMeasurable ξ μ) (boundedHeight : ∀ᵐ t ∂μ, ‖ξ t‖ ≤ M) :
    (∫ t, ‖weakLift p k (g t) (ξ t)‖ ^ 2 ∂μ) ≤
      M ^ 2 * ∫ t, ‖weakLift p k (g t)‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae
    ((weakLift_height_memLp p k hg boundedSpeed height boundedHeight).integrable_norm_pow
      (by norm_num))
    (((weakLift_memLp p k hg boundedSpeed).integrable_norm_pow (by norm_num)).const_mul _)
  filter_upwards [boundedHeight] with t ht
  have bound : ‖weakLift p k (g t) (ξ t)‖ ≤ M * ‖weakLift p k (g t)‖ := by
    calc
      _ ≤ ‖weakLift p k (g t)‖ * ‖ξ t‖ := (weakLift p k (g t)).le_opNorm _
      _ ≤ ‖weakLift p k (g t)‖ * M := by gcongr
      _ = _ := mul_comm _ _
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) bound 2

/-- The weak lift can pair with every `L2` viscous velocity path in time. -/
theorem weakLift_work_integrable (p : Point) (k : Frequency) {μ : Measure ℝ}
    {g : ℝ → L2} {ξ : ℝ → PhaseVector} {v : ℝ → V p k} {A M : ℝ}
    (hg : MemLp g 2 μ) (boundedSpeed : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A)
    (height : AEStronglyMeasurable ξ μ) (boundedHeight : ∀ᵐ t ∂μ, ‖ξ t‖ ≤ M)
    (hv : MemLp v 2 μ) : Integrable (fun t => weakLift p k (g t) (ξ t) (v t)) μ :=
  dual_pairing_integrable (weakLift_height_memLp p k hg boundedSpeed height boundedHeight) hv

end
end Navier.Semantics.DriftWeakLift
