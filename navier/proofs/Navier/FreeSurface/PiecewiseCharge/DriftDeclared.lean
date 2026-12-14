import Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows
import Navier.Semantics.DriftDeclared

/-! A drift cell measured against a declared kinetic load.

The reference's stepper declares `λ ∈ H`, its representer of the drift on the reference. The
residual is measured against the load plus `massDual λ`; the allowance is the time-`L2` norm of
the tangential traction on the reference (`tractionRoot`) plus the integral of the mismatch
`‖driftChannel - poloidalH λ‖` (`declaredMismatch`). One cell gives two forms.
* Traction inside the root (`drift_declared_root_bound`):
  `g (√(X ^ 2 + (√I + T) ^ 2) + K + Z)`.
* Traction outside (`drift_declared_bound`): `g (√(X ^ 2 + I) + K + (T + Z))`, the shape of
  `drift_reference_bound`, which is its case `λ = 0` (`drift_reference_bound_of_declared`).
Since `√(X ^ 2 + (√I + T) ^ 2) ≤ √(X ^ 2 + I) + T`, with equality only at `X = 0` or `T = 0`, the
root form is the sharper one mode at a time. Over the three modes the root form aggregates the
traction and the mismatch separately, `√(∑ T_m ^ 2) / √2` inside the root and `√(∑ Z_m ^ 2) / √2`
outside (`drift_declared_root_cell_bound`), the outside form their sum `√(∑ (T_m + Z_m) ^ 2) / √2`
(`drift_declared_cell_bound`); neither joint form dominates the other.

The mismatch with surrogate coefficients `c̃` is at most the reference allowance of `c - c̃`
plus the projection remainder (`declaredMismatch_le_surrogate`), so the allowance rows apply
verbatim to the difference at its layer words (`cellMismatch_le_of_rows`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftDeclared

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.FreeSurfaceModeDissipativePort
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort
open Navier.Semantics.DriftTube Navier.Semantics.DriftRows Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DriftDeclared
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open TensorCell PhysicalModeAdapter ModalCandidate ModalMoments EnergyHistory
open WindEnvelope DriftEnvelope DriftAllowanceRows

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The declared allowance -/

/-- The time-`L2` norm of the tangential traction of the drift on a reference over `[a, b]`. -/
def tractionRoot (p : Point) (k : Frequency) (a b : ℝ) (c : ℝ → DriftCoefficients)
    (C : ℝ → W p k) : ℝ :=
  Real.sqrt (∫ x in a..b, ‖tangential p k (surface (c x)) (formPhysicalHeight p k (C x))‖ ^ 2)

/-- The mismatch of a declared kinetic load `λ` over `[a, b]`: the integral of the kinetic channel
of the drift on the reference less the poloidal part of `λ`. -/
def declaredMismatch (p : Point) (k : Frequency) (a b : ℝ) (c : ℝ → DriftCoefficients)
    (C : ℝ → W p k) (lam : ℝ → H p k) : ℝ :=
  ∫ x in a..b, ‖driftChannel p k (c x) (C x) - poloidalH p k (lam x)‖

/-- The drift on a reference left over by a declared load: the traction root plus the mismatch. -/
def declaredAllowance (p : Point) (k : Frequency) (a b : ℝ) (c : ℝ → DriftCoefficients)
    (C : ℝ → W p k) (lam : ℝ → H p k) : ℝ :=
  tractionRoot p k a b c C + declaredMismatch p k a b c C lam

/-- With no declared load the declared allowance is the reference allowance. -/
theorem declaredAllowance_zero (p : Point) (k : Frequency) (a b : ℝ) (c : ℝ → DriftCoefficients)
    (C : ℝ → W p k) : declaredAllowance p k a b c C (fun _ => 0) = referenceAllowance p k a b c C := by
  unfold declaredAllowance tractionRoot declaredMismatch referenceAllowance
  simp only [map_zero, sub_zero]

/-- The residual against the load plus a square integrable declared load is square integrable. -/
theorem declared_residual_memLp (p : Point) (k : Frequency) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p k)} {lam : ℝ → H p k} {C dC : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hlam : MemLp lam 2 (timeMeasure a b))
    (continuousC : Continuous C) (continuousDC : Continuous dC) :
    MemLp (fun x => actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x)) 2
      (timeMeasure a b) := by
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have hDC : MemLp dC 2 (timeMeasure a b) := continuous_time_memLp continuousDC
  have hDual : MemLp (fun t => massDual p k (lam t)) 2 (timeMeasure a b) :=
    (massDualMap p k).comp_memLp' hlam
  exact (((hf.add hDual).sub ((massDualMap p k).comp_memLp'
    ((inclusion p k).comp_memLp' ((formVelocity p k).comp_memLp' hDC)))).sub
      ((innerSL ℝ).comp_memLp' ((formVelocity p k).comp_memLp' hC))).sub
    ((normalLoad p k).comp_memLp' ((restoringWeight p k • formPhysicalHeight p k).comp_memLp' hC))

/-- A charge on the whole cell bounds every prefix. -/
theorem prefix_of_whole {E : Type*} [NormedAddCommGroup E] {a b t I : ℝ} {R : ℝ → E}
    (ht : t ∈ Icc a b) (hR : MemLp R 2 (timeMeasure a b))
    (whole : ∫ x in a..b, ‖R x‖ ^ 2 ≤ I) : ∫ x in a..t, ‖R x‖ ^ 2 ≤ I := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hb : b ∈ Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ fun _ => sq_nonneg _)
    (intervalIntegrable_of_time hR.norm.integrable_sq ha hb)).trans whole

/-! ### One mode over one cell -/

private theorem root_add_le {X a b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt (X ^ 2 + (a + b) ^ 2) ≤ Real.sqrt (X ^ 2 + a ^ 2) + b := by
  have root := Real.sq_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg a))
  have lower : a ≤ Real.sqrt (X ^ 2 + a ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg X])
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith

/-- **One checked cell against a declared load, traction inside the root.** For a smooth reference
`C` with rate `dC`, the background `f` and a square integrable declared load `λ`, with the residual
against `f + massDual λ` below `I` on the prefix: the poloidal error grows by the growth word, the
traction root enters with the residual root inside the square root and the mismatch outside. -/
theorem drift_declared_root_bound (p : Point) (k : Frequency) {a b ε κ g Cc I Kw : ℝ}
    (ordered : a < b) {c : ℝ → DriftCoefficients} (cell : CellPort p k c a b ε κ g)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    {f τ : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (Uu : ℝ → X p k) (C dC : ℝ → W p k)
    (lam : ℝ → H p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b)) (hlam : MemLp lam 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0)
    (continuousU : ContinuousOn Uu (Icc a b))
    (aeU : Uu =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (t : ℝ) (ht : t ∈ Icc a b)
    (residual : ∫ x in a..t,
      ‖actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x)‖ ^ 2 ≤ I)
    (kinematic : ∫ x in a..t,
      ‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ ≤ Kw) :
    ‖poloidalX p k (Uu t - stateInclusion p k (C t))‖ ≤ g *
      (Real.sqrt (‖poloidalX p k (Uu a - stateInclusion p k (C a))‖ ^ 2 +
          (Real.sqrt I + tractionRoot p k a b c C) ^ 2) + Kw +
        declaredMismatch p k a b c C lam) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ordered.le⟩
  have hb : b ∈ Icc a b := ⟨ordered.le, le_rfl⟩
  have spare : ε < 1 := by linarith [cell.half]
  have continuousC : Continuous C :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have hr := declared_residual_memLp p k hf hlam continuousC continuousDC
  set T : ℝ → StrongDual ℝ (V p k) := fun x =>
    tangential p k (surface (c x)) (formPhysicalHeight p k (C x)) with hT
  have hT : MemLp T 2 (timeMeasure a b) :=
    bilinear_memLp ((tangential p k).bilinearComp surface (ContinuousLinearMap.id ℝ _))
      (formPhysicalHeight p k) measurable bounded hC
  have hChannel : MemLp (fun x => driftChannel p k (c x) (C x) - poloidalH p k (lam x)) 2
      (timeMeasure a b) :=
    ((InnerProductSpace.toDual ℝ (H p k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (bilinear_memLp (driftVolume p k) (stateInclusion p k) measurable bounded hC)).sub
      ((poloidalH p k).comp_memLp' hlam)
  have hR : MemLp (fun x => (actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x) +
      T x).comp (poloidalV p k)) 2 (timeMeasure a b) :=
    ((ContinuousLinearMap.compL ℝ (V p k) (V p k) ℝ).flip (poloidalV p k)).comp_memLp' (hr.add hT)
  have tube := drift_declared_tube p k ordered spare cell.integrable (fun _ _ => cell.rate) Uu C dC
    lam measurable bounded cell.port hu hf hτ hlam weak transverse continuousU aeU derivative
    continuousDC a ha t ht ht.1
  have growth := cell.growth a ha t ht ht.1
  have unit : 1 ≤ g := by simpa using cell.growth a ha a ha le_rfl
  -- the residual root
  have contraction : ∀ r : StrongDual ℝ (V p k), ‖r.comp (poloidalV p k)‖ ≤ ‖r‖ := fun r => by
    refine (r.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg r) ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have sectors := V_inner_split p k v v
    simp only [real_inner_self_eq_norm_sq] at sectors
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by nlinarith [sq_nonneg ‖transverseV p k v‖])
  have pointwise : ∀ x, ‖(actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x) +
      T x).comp (poloidalV p k)‖ ^ 2 ≤
      (‖actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x)‖ + ‖T x‖) ^ 2 :=
    fun x => pow_le_pow_left₀ (norm_nonneg _) ((contraction _).trans (norm_add_le _ _)) 2
  have squares := integral_add_sq_le
    (f := fun x => ‖actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x)‖)
    (g := fun x => ‖T x‖) ha ht ht.1 hr.norm hT.norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  beta_reduce at squares
  have bound := intervalIntegral.integral_mono_on ht.1
    (intervalIntegrable_of_time hR.norm.integrable_sq ha ht)
    (intervalIntegrable_of_time ((hr.norm.add hT.norm).integrable_sq) ha ht)
    (fun x _ => pointwise x)
  simp only [Pi.add_apply] at bound
  have tractionPrefix : (∫ x in a..t, ‖T x‖ ^ 2) ≤ ∫ x in a..b, ‖T x‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => sq_nonneg _)
      (intervalIntegrable_of_time hT.norm.integrable_sq ha hb)
  have rootSum := pow_le_pow_left₀ (by positivity)
    (add_le_add (Real.sqrt_le_sqrt residual) (Real.sqrt_le_sqrt tractionPrefix)) 2
  have nonnegative : 0 ≤ ∫ x in a..t,
      ‖(actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x) + T x).comp
        (poloidalV p k)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have scaled := mul_le_mul_of_nonneg_right cell.coefficient nonnegative
  set X := ‖poloidalX p k (Uu a - stateInclusion p k (C a))‖
  have traction : tractionRoot p k a b c C = Real.sqrt (∫ x in a..b, ‖T x‖ ^ 2) := rfl
  have residualRoot : Real.sqrt (X ^ 2 + 1 / (2 * (1 - ε)) * ∫ x in a..t,
      ‖(actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x) + T x).comp
        (poloidalV p k)‖ ^ 2) ≤
      Real.sqrt (X ^ 2 + (Real.sqrt I + tractionRoot p k a b c C) ^ 2) := by
    rw [traction]
    exact Real.sqrt_le_sqrt (by linarith)
  -- the channels
  have kinematicContinuous : Continuous fun x =>
      ‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ :=
    ((physicalKinematicInsert p k).continuous.comp (((formPhysicalHeight p k).continuous.comp
      continuousDC).sub ((normalTrace p k).continuous.comp ((inclusion p k).continuous.comp
        ((formVelocity p k).continuous.comp continuousC))))).norm
  have channelIntegrable : IntervalIntegrable
      (fun x => ‖driftChannel p k (c x) (C x) - poloidalH p k (lam x)‖) volume a t :=
    intervalIntegrable_of_time (hChannel.norm.integrable one_le_two) ha ht
  have both := (kinematicContinuous.intervalIntegrable a t).add channelIntegrable
  have continuousWeight : Continuous fun x => Real.exp (-(∫ _ in a..x, κ)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    fun_prop
  have unweighted : (∫ x in a..t, Real.exp (-(∫ _ in a..x, κ)) *
        (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
          ‖driftChannel p k (c x) (C x) - poloidalH p k (lam x)‖)) ≤
      ∫ x in a..t, (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
        ‖driftChannel p k (c x) (C x) - poloidalH p k (lam x)‖) := by
    apply intervalIntegral.integral_mono_on ht.1
      (both.continuousOn_mul continuousWeight.continuousOn) both
    intro x hx
    apply mul_le_of_le_one_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [Real.exp_le_one_iff, intervalIntegral.integral_const, smul_eq_mul, neg_nonpos]
    exact mul_nonneg (sub_nonneg.mpr hx.1) cell.rate
  rw [intervalIntegral.integral_add (kinematicContinuous.intervalIntegrable _ _)
    channelIntegrable] at unweighted
  have channelPrefix : (∫ x in a..t, ‖driftChannel p k (c x) (C x) - poloidalH p k (lam x)‖) ≤
      declaredMismatch p k a b c C lam :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => norm_nonneg _)
      (intervalIntegrable_of_time (hChannel.norm.integrable one_le_two) ha hb)
  -- assembly
  have weighted : 0 ≤ ∫ x in a..t, Real.exp (-(∫ _ in a..x, κ)) *
      (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
        ‖driftChannel p k (c x) (C x) - poloidalH p k (lam x)‖) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine tube.trans (mul_le_mul growth ?_ (add_nonneg (Real.sqrt_nonneg _) weighted) (by linarith))
  linarith

/-- **One checked cell against a declared load, traction outside the root.** As
`drift_reference_bound`, with the residual against `f + massDual λ` and the declared allowance in
place of the reference allowance. -/
theorem drift_declared_bound (p : Point) (k : Frequency) {a b ε κ g Cc I Kw : ℝ}
    (ordered : a < b) {c : ℝ → DriftCoefficients} (cell : CellPort p k c a b ε κ g)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    {f τ : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (Uu : ℝ → X p k) (C dC : ℝ → W p k)
    (lam : ℝ → H p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b)) (hlam : MemLp lam 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0)
    (continuousU : ContinuousOn Uu (Icc a b))
    (aeU : Uu =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (t : ℝ) (ht : t ∈ Icc a b)
    (residual : ∫ x in a..t,
      ‖actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x)‖ ^ 2 ≤ I)
    (kinematic : ∫ x in a..t,
      ‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ ≤ Kw) :
    ‖poloidalX p k (Uu t - stateInclusion p k (C t))‖ ≤ g *
      (Real.sqrt (‖poloidalX p k (Uu a - stateInclusion p k (C a))‖ ^ 2 + I) + Kw +
        declaredAllowance p k a b c C lam) := by
  have root := drift_declared_root_bound p k ordered cell measurable bounded Uu C dC lam hu hf hτ
    hlam weak transverse continuousU aeU derivative continuousDC t ht residual kinematic
  have ha : a ∈ Icc a b := ⟨le_rfl, ordered.le⟩
  have unit : 1 ≤ g := by simpa using cell.growth a ha a ha le_rfl
  have word : 0 ≤ I := (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _).trans residual
  have lift := root_add_le (X := ‖poloidalX p k (Uu a - stateInclusion p k (C a))‖)
    (a := Real.sqrt I) (Real.sqrt_nonneg (∫ x in a..b,
      ‖tangential p k (surface (c x)) (formPhysicalHeight p k (C x))‖ ^ 2))
  rw [Real.sq_sqrt word] at lift
  refine root.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  unfold declaredAllowance tractionRoot
  linarith

/-- **No declared load.** At `λ = 0` the declared bound is `drift_reference_bound`, word for
word. -/
theorem drift_reference_bound_of_declared (p : Point) (k : Frequency) {a b ε κ g Cc I Kw : ℝ}
    (ordered : a < b) {c : ℝ → DriftCoefficients} (cell : CellPort p k c a b ε κ g)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    {f τ : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (Uu : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0)
    (continuousU : ContinuousOn Uu (Icc a b))
    (aeU : Uu =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (t : ℝ) (ht : t ∈ Icc a b)
    (residual : ∫ x in a..t, ‖actualResidual p k (f x) (C x) (dC x)‖ ^ 2 ≤ I)
    (kinematic : ∫ x in a..t,
      ‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ ≤ Kw) :
    ‖poloidalX p k (Uu t - stateInclusion p k (C t))‖ ≤ g *
      (Real.sqrt (‖poloidalX p k (Uu a - stateInclusion p k (C a))‖ ^ 2 + I) + Kw +
        referenceAllowance p k a b c C) := by
  have bound := drift_declared_bound p k ordered cell measurable bounded Uu C dC (fun _ => 0) hu hf
    hτ (memLp_const 0) weak transverse continuousU aeU derivative continuousDC t ht
    (by simpa only [massDual_zero, add_zero] using residual) kinematic
  rwa [declaredAllowance_zero] at bound

/-! ### The mismatch with surrogate coefficients -/

/-- **The mismatch with surrogate coefficients over a cell.** For surrogate coefficients `c̃`
bounded on the cell, the mismatch of a declared load is at most the reference allowance of
`c - c̃` plus the integral of the projection remainder `‖driftChannel c̃ C - λ‖`. -/
theorem declaredMismatch_le_surrogate (p : Point) (k : Frequency) {a b Cc Cs : ℝ} (order : a ≤ b)
    {c cs : ℝ → DriftCoefficients} (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (measurableS : AEStronglyMeasurable cs (timeMeasure a b))
    (boundedS : ∀ᵐ t ∂timeMeasure a b, ‖cs t‖ ≤ Cs)
    (C : ℝ → W p k) (continuousC : Continuous C) (lam : ℝ → H p k)
    (hlam : MemLp lam 2 (timeMeasure a b)) :
    declaredMismatch p k a b c C lam ≤ referenceAllowance p k a b (fun x => c x - cs x) C +
      ∫ x in a..b, ‖driftChannel p k (cs x) (C x) - lam x‖ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, order⟩
  have hb : b ∈ Icc a b := ⟨order, le_rfl⟩
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have channel {e : ℝ → DriftCoefficients} {Ce : ℝ}
      (me : AEStronglyMeasurable e (timeMeasure a b))
      (be : ∀ᵐ t ∂timeMeasure a b, ‖e t‖ ≤ Ce) :
      MemLp (fun x => driftChannel p k (e x) (C x)) 2 (timeMeasure a b) :=
    (InnerProductSpace.toDual ℝ (H p k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (bilinear_memLp (driftVolume p k) (stateInclusion p k) me be hC)
  have difference : ∀ᵐ t ∂timeMeasure a b, ‖c t - cs t‖ ≤ Cc + Cs := by
    filter_upwards [bounded, boundedS] with t h1 h2
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hDiff := channel (measurable.sub measurableS) difference
  have hRemainder := (channel measurableS boundedS).sub hlam
  have hMismatch := (channel measurable bounded).sub ((Navier.Semantics.FreeSurfaceModeCrosswind.poloidalH
    p k).comp_memLp' hlam)
  have iDiff := intervalIntegrable_of_time (hDiff.norm.integrable one_le_two) ha hb
  have iRemainder := intervalIntegrable_of_time (hRemainder.norm.integrable one_le_two) ha hb
  have iMismatch := intervalIntegrable_of_time (hMismatch.norm.integrable one_le_two) ha hb
  have pointwise := intervalIntegral.integral_mono_on order iMismatch (iDiff.add iRemainder)
    fun x _ => declared_mismatch_le p k (c x) (cs x) (C x) (lam x)
  rw [intervalIntegral.integral_add iDiff iRemainder] at pointwise
  simp only [Pi.sub_apply, Function.comp_apply] at pointwise
  unfold declaredMismatch referenceAllowance
  beta_reduce
  have := Real.sqrt_nonneg (∫ x in a..b,
    ‖tangential p k (surface (c x - cs x)) (formPhysicalHeight p k (C x))‖ ^ 2)
  linarith

/-! ### Three modes over one cell -/

/-- The traction root of the decoded reference of mode `m` over the cell. -/
def cellTraction (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) : ℝ :=
  tractionRoot (point c hc) (frequency m) start (start + (c.duration : ℝ)) cf (form c hc m start)

/-- The mismatch of a declared load on the decoded reference of mode `m` over the cell. -/
def cellMismatch (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) (lam : ℝ → H (point c hc) (frequency m)) : ℝ :=
  declaredMismatch (point c hc) (frequency m) start (start + (c.duration : ℝ)) cf
    (form c hc m start) lam

/-- The declared allowance of the decoded reference of mode `m` over the cell. -/
def declaredCellAllowance (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) (lam : ℝ → H (point c hc) (frequency m)) : ℝ :=
  cellTraction c hc m start cf + cellMismatch c hc m start cf lam

/-- With no declared load the declared cell allowance is the drift allowance. -/
theorem declaredCellAllowance_zero (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) :
    declaredCellAllowance c hc m start cf (fun _ => 0) = driftAllowance c hc m start cf :=
  declaredAllowance_zero _ _ _ _ _ _

/-- **The cell mismatch from rows.** Surrogate coefficients `c̃` bounded on the cell; the
difference `c - c̃` below the layer words `w` almost everywhere, the readers of the decoded
reference below the moments `M` and the allowance rows at the words of the difference; the
projection remainder below the word `ρ`. Then the cell mismatch is at most `a + ρ`. -/
theorem cellMismatch_le_of_rows (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {Cc Cs : ℝ} (cf cs : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (measurableS : AEStronglyMeasurable cs (timeMeasure start (start + (c.duration : ℝ))))
    (boundedS : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cs t‖ ≤ Cs)
    (lam : ℝ → H (point c hc) (frequency m))
    (hlam : MemLp lam 2 (timeMeasure start (start + (c.duration : ℝ))))
    (w : LayerWords) (M : ReaderMoments) (r : AllowanceRoots) {allowance remainder : ℝ}
    (layer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t - cs t) w)
    (below : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) w.level
      (form c hc m start) M)
    (rows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) w M r allowance)
    (projection : ∫ x in start..start + (c.duration : ℝ),
      ‖driftChannel _ _ (cs x) (form c hc m start x) - lam x‖ ≤ remainder) :
    cellMismatch c hc m start cf lam ≤ allowance + remainder := by
  have ordered : start < start + (c.duration : ℝ) :=
    lt_add_of_pos_right start (by exact_mod_cast hc.2)
  have split := declaredMismatch_le_surrogate _ _ ordered.le measurable bounded measurableS boundedS
    (form c hc m start) (form_continuous c hc m start) lam hlam
  have allowed : driftAllowance c hc m start (fun x => cf x - cs x) ≤ allowance :=
    driftAllowance_le_of_rows c hc m start (fun x => cf x - cs x) w M r layer below rows
  unfold cellMismatch
  unfold driftAllowance at allowed
  linarith

/-- **One mode over one cell against a declared load.** The actual solution solves the decoded
load plus the drift load plus a remainder that annihilates poloidal tests; the drift load is a
checked port; the residual of the decoded reference against the load plus `massDual λ` is below
`Iλ` over the cell. Traction inside the root. -/
theorem drift_declared_mode_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {ε κ g Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (cell : CellPort (point c hc) (frequency m) cf start (start+(c.duration : ℝ)) ε κ g)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start+(c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (τ : ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : MemLp τ 2 (timeMeasure start (start+(c.duration : ℝ))))
    (transverse : ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      (τ t).comp (poloidalV _ _) = 0)
    (u : ℝ → W (point c hc) (frequency m)) (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (fun t => load c hc m start t + driftLoad _ _ (cf t) (u t) + τ t) u))
    (hU : ContinuousOn U (Icc start (start+(c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start+(c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (lam : ℝ → H (point c hc) (frequency m))
    (hlam : MemLp lam 2 (timeMeasure start (start+(c.duration : ℝ)))) {charge : ℝ}
    (charged : ∫ x in start..start+(c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (lam x)) (form c hc m start x)
        (rate c hc m start x)‖ ^ 2 ≤ charge)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    ‖poloidalX _ _ (U t - state c hc m start t)‖ ≤ g *
      (Real.sqrt (‖poloidalX _ _ (U start - state c hc m start start)‖ ^ 2 +
          (Real.sqrt charge + cellTraction c hc m start cf) ^ 2) +
        Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)) + cellMismatch c hc m start cf lam) := by
  have hf := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (load_continuous c hc m start)
  have hr := declared_residual_memLp _ _ hf hlam (form_continuous c hc m start)
    (rate_continuous c hc m start)
  exact drift_declared_root_bound _ _ (lt_add_of_pos_right start (by exact_mod_cast hc.2)) cell
    measurable bounded U (form c hc m start) (rate c hc m start) lam hu hf hτ hlam weak transverse
    hU aeU (form_derivative c hc m start) (rate_continuous c hc m start) t ht
    (prefix_of_whole ht hr charged) (kinematic_prefix_charge c hc m start t ht)

/-! ### Aggregation over the modes -/

/-- **Root aggregation.** Per mode `e ≤ g (√(X ^ 2 + (√I + T) ^ 2) + K + Z)`; then the joint root
`√(∑ e ^ 2 / 2)` is at most `g` times the root of `∑ X ^ 2 / 2` and the square of
`√(∑ I / 2) + √(∑ T ^ 2) / √2`, plus `√(∑ K ^ 2) / √2` and `√(∑ Z ^ 2) / √2`. -/
theorem root_aggregation {e X I T K Z : Fin 3 → ℝ} {g : ℝ} (unit : 0 ≤ g)
    (he : ∀ m, 0 ≤ e m) (hI : ∀ m, 0 ≤ I m) (hT : ∀ m, 0 ≤ T m) (hK : ∀ m, 0 ≤ K m)
    (hZ : ∀ m, 0 ≤ Z m)
    (bound : ∀ m, e m ≤ g * (Real.sqrt (X m ^ 2 + (Real.sqrt (I m) + T m) ^ 2) + K m + Z m)) :
    Real.sqrt (∑ m, e m ^ 2 / 2) ≤ g *
      (Real.sqrt (∑ m, X m ^ 2 / 2 +
          (Real.sqrt ((∑ m, I m) / 2) + Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2) ^ 2) +
        Real.sqrt (∑ m, K m ^ 2) / Real.sqrt 2 + Real.sqrt (∑ m, Z m ^ 2) / Real.sqrt 2) := by
  have h := scaled_aggregation e (fun m => Real.sqrt (X m ^ 2 + (Real.sqrt (I m) + T m) ^ 2)) K Z
    unit he (fun _ => Real.sqrt_nonneg _) hK hZ bound
  have squares : ∑ m, Real.sqrt (X m ^ 2 + (Real.sqrt (I m) + T m) ^ 2) ^ 2 =
      ∑ m, X m ^ 2 + ∑ m, (Real.sqrt (I m) + T m) ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => Real.sq_sqrt (by positivity)
  have minkowski := sharp_aggregation (fun m => Real.sqrt (I m) + T m) (fun m => Real.sqrt (I m)) T
    (fun m => add_nonneg (Real.sqrt_nonneg _) (hT m)) (fun _ => Real.sqrt_nonneg _) hT
    (fun _ => le_rfl)
  have roots : ∑ m, Real.sqrt (I m) ^ 2 = ∑ m, I m :=
    sum_congr rfl fun m _ => Real.sq_sqrt (hI m)
  rw [roots] at minkowski
  set A := Real.sqrt (∑ m, I m)
  set B := Real.sqrt (∑ m, T m ^ 2)
  have quadrature : ∑ m, (Real.sqrt (I m) + T m) ^ 2 ≤ (A + B) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) minkowski 2
    rwa [Real.sq_sqrt (sum_nonneg fun m _ => sq_nonneg _)] at this
  have lead : Real.sqrt (∑ m, Real.sqrt (X m ^ 2 + (Real.sqrt (I m) + T m) ^ 2) ^ 2) ≤
      Real.sqrt (∑ m, X m ^ 2 + (A + B) ^ 2) := by
    rw [squares]
    exact Real.sqrt_le_sqrt (by linarith)
  have two : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have twoSq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have left : Real.sqrt (∑ m, e m ^ 2 / 2) = Real.sqrt (∑ m, e m ^ 2) / Real.sqrt 2 := by
    rw [← sum_div, Real.sqrt_div' _ zero_le_two]
  have right : Real.sqrt (∑ m, X m ^ 2 / 2 +
      (Real.sqrt ((∑ m, I m) / 2) + B / Real.sqrt 2) ^ 2) =
      Real.sqrt (∑ m, X m ^ 2 + (A + B) ^ 2) / Real.sqrt 2 := by
    have hA : Real.sqrt ((∑ m, I m) / 2) = A / Real.sqrt 2 := Real.sqrt_div' _ zero_le_two
    have inside : (∑ m, X m ^ 2) / 2 + (A / Real.sqrt 2 + B / Real.sqrt 2) ^ 2 =
        (∑ m, X m ^ 2 + (A + B) ^ 2) / 2 := by
      rw [← add_div, div_pow, twoSq]
      ring
    rw [hA, ← sum_div, inside, Real.sqrt_div' _ zero_le_two]
  rw [left, right]
  have scaled := div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add lead le_rfl) le_rfl) unit)) two.le
  refine scaled.trans (le_of_eq ?_)
  ring

/-- **Aggregation, traction outside.** Per mode `e ≤ g (√(X ^ 2 + I) + K + Y)`; then the joint
root is at most `g (√(∑ X ^ 2 / 2 + ∑ I / 2) + √(∑ K ^ 2) / √2 + √(∑ Y ^ 2) / √2)`. -/
theorem sum_aggregation {e X I K Y : Fin 3 → ℝ} {g : ℝ} (unit : 0 ≤ g)
    (he : ∀ m, 0 ≤ e m) (hI : ∀ m, 0 ≤ I m) (hK : ∀ m, 0 ≤ K m) (hY : ∀ m, 0 ≤ Y m)
    (bound : ∀ m, e m ≤ g * (Real.sqrt (X m ^ 2 + I m) + K m + Y m)) :
    Real.sqrt (∑ m, e m ^ 2 / 2) ≤ g *
      (Real.sqrt (∑ m, X m ^ 2 / 2 + (∑ m, I m) / 2) +
        Real.sqrt (∑ m, K m ^ 2) / Real.sqrt 2 + Real.sqrt (∑ m, Y m ^ 2) / Real.sqrt 2) := by
  have h := scaled_aggregation e (fun m => Real.sqrt (X m ^ 2 + I m)) K Y unit he
    (fun _ => Real.sqrt_nonneg _) hK hY bound
  have squares : ∑ m, Real.sqrt (X m ^ 2 + I m) ^ 2 = ∑ m, X m ^ 2 + ∑ m, I m := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => Real.sq_sqrt (add_nonneg (sq_nonneg _) (hI m))
  have two : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have left : Real.sqrt (∑ m, e m ^ 2 / 2) = Real.sqrt (∑ m, e m ^ 2) / Real.sqrt 2 := by
    rw [← sum_div, Real.sqrt_div' _ zero_le_two]
  have right : Real.sqrt (∑ m, X m ^ 2 / 2 + (∑ m, I m) / 2) =
      Real.sqrt (∑ m, Real.sqrt (X m ^ 2 + I m) ^ 2) / Real.sqrt 2 := by
    rw [squares, ← sum_div, ← add_div, Real.sqrt_div' _ zero_le_two]
  rw [left, right]
  have scaled := div_le_div_of_nonneg_right h two.le
  refine scaled.trans (le_of_eq ?_)
  ring

/-! ### Three modes over one cell -/

private theorem modeK_sum (c : CellData) : ∑ m, (modeK c m : ℝ) = (c.K : ℝ) := by
  simp only [modeK, CellData.K, Rat.cast_sum]

private theorem kinematic_roots (c : CellData) (hc : c.Valid) :
    Real.sqrt (∑ m, Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)) ^ 2) / Real.sqrt 2 =
      Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have squares : ∑ m, Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)) ^ 2 =
      (c.duration : ℝ) * (c.K : ℝ) := by
    rw [← modeK_sum, mul_sum]
    exact sum_congr rfl fun m _ =>
      Real.sq_sqrt (mul_nonneg duration (by exact_mod_cast modeK_nonneg c hc m))
  rw [squares, Real.sqrt_div' _ zero_le_two]

private theorem start_root (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) :
    ∑ m, ‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 / 2 =
      poloidalErrorRoot c hc start U start ^ 2 := by
  rw [poloidalErrorRoot, Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]

private theorem charge_nonneg {E : Type*} [NormedAddCommGroup E] {a b I : ℝ} (order : a ≤ b)
    {R : ℝ → E} (charged : ∫ x in a..b, ‖R x‖ ^ 2 ≤ I) : 0 ≤ I :=
  (intervalIntegral.integral_nonneg order fun _ _ => sq_nonneg _).trans charged

private theorem tractionRoot_nonneg (p : Point) (k : Frequency) (a b : ℝ)
    (c : ℝ → DriftCoefficients) (C : ℝ → W p k) : 0 ≤ tractionRoot p k a b c C :=
  Real.sqrt_nonneg _

private theorem declaredMismatch_nonneg (p : Point) (k : Frequency) {a b : ℝ} (order : a ≤ b)
    (c : ℝ → DriftCoefficients) (C : ℝ → W p k) (lam : ℝ → H p k) :
    0 ≤ declaredMismatch p k a b c C lam :=
  intervalIntegral.integral_nonneg order fun _ _ => norm_nonneg _

/-- **The three modes over one cell against declared loads, traction inside the root.** Under
one growth word, with the residual of each mode against the load plus `massDual λ_m` below
`I_m`: the joint poloidal root is at most `g` times the root of the joint entry root squared and
`(√(∑ I_m / 2) + √(∑ T_m ^ 2) / √2) ^ 2`, plus `√(D K / 2)` and `√(∑ Z_m ^ 2) / √2`. -/
theorem drift_declared_root_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (ε κ : Fin 3 → ℝ) {g Cc : ℝ} (cf : Fin 3 → ℝ → DriftCoefficients)
    (cell : ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start+(c.duration : ℝ))
      (ε m) (κ m) g)
    (measurable : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure start (start+(c.duration : ℝ))))
    (bounded : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)), ‖cf m t‖ ≤ Cc)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : ∀ m, MemLp (τ m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (transverse : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      (τ m t).comp (poloidalV _ _) = 0)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m, HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => load c hc m start t + driftLoad _ _ (cf m t) (u m t) + τ m t) (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (lam : (m : Fin 3) → ℝ → H (point c hc) (frequency m))
    (hlam : ∀ m, MemLp (lam m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (charge : Fin 3 → ℝ)
    (charged : ∀ m, ∫ x in start..start+(c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (lam m x)) (form c hc m start x)
        (rate c hc m start x)‖ ^ 2 ≤ charge m)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    poloidalErrorRoot c hc start U t ≤ g *
      (Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 +
          (Real.sqrt ((∑ m, charge m) / 2) +
            Real.sqrt (∑ m, cellTraction c hc m start (cf m) ^ 2) / Real.sqrt 2) ^ 2) +
        Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) +
        Real.sqrt (∑ m, cellMismatch c hc m start (cf m) (lam m) ^ 2) / Real.sqrt 2) := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right duration
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have unit : 1 ≤ g := by simpa using (cell 0).growth start hs start hs le_rfl
  have mode (m : Fin 3) := drift_declared_mode_bound c hc m start (cf m) (cell m) (measurable m)
    (bounded m) (τ m) (hτ m) (transverse m) (u m) (U m) (hu m) (weak m) (hU m) (aeU m) (lam m)
    (hlam m) (charged m) t ht
  have h := root_aggregation (e := fun m => ‖poloidalX _ _ (U m t - state c hc m start t)‖)
    (X := fun m => ‖poloidalX _ _ (U m start - state c hc m start start)‖) (I := charge)
    (T := fun m => cellTraction c hc m start (cf m))
    (K := fun m => Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)))
    (Z := fun m => cellMismatch c hc m start (cf m) (lam m)) (by linarith)
    (fun _ => norm_nonneg _) (fun m => charge_nonneg order (charged m))
    (fun _ => tractionRoot_nonneg _ _ _ _ _ _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => declaredMismatch_nonneg _ _ order _ _ _) mode
  rw [start_root, kinematic_roots c hc] at h
  exact h

/-- **The three modes over one cell against declared loads, traction outside.** As
`drift_cell_bound`, with the declared charges in place of `I` and the declared allowances in place
of the drift allowances. -/
theorem drift_declared_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (ε κ : Fin 3 → ℝ) {g Cc : ℝ} (cf : Fin 3 → ℝ → DriftCoefficients)
    (cell : ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start+(c.duration : ℝ))
      (ε m) (κ m) g)
    (measurable : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure start (start+(c.duration : ℝ))))
    (bounded : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)), ‖cf m t‖ ≤ Cc)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : ∀ m, MemLp (τ m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (transverse : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      (τ m t).comp (poloidalV _ _) = 0)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m, HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => load c hc m start t + driftLoad _ _ (cf m t) (u m t) + τ m t) (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (lam : (m : Fin 3) → ℝ → H (point c hc) (frequency m))
    (hlam : ∀ m, MemLp (lam m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (charge : Fin 3 → ℝ)
    (charged : ∀ m, ∫ x in start..start+(c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (lam m x)) (form c hc m start x)
        (rate c hc m start x)‖ ^ 2 ≤ charge m)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    poloidalErrorRoot c hc start U t ≤ g *
      (Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 + (∑ m, charge m) / 2) +
        Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) +
        Real.sqrt (∑ m, declaredCellAllowance c hc m start (cf m) (lam m) ^ 2) / Real.sqrt 2) := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right duration
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have unit : 1 ≤ g := by simpa using (cell 0).growth start hs start hs le_rfl
  have mode (m : Fin 3) : ‖poloidalX _ _ (U m t - state c hc m start t)‖ ≤ g *
      (Real.sqrt (‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 + charge m) +
        Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)) +
        declaredCellAllowance c hc m start (cf m) (lam m)) := by
    have root := drift_declared_mode_bound c hc m start (cf m) (cell m) (measurable m) (bounded m)
      (τ m) (hτ m) (transverse m) (u m) (U m) (hu m) (weak m) (hU m) (aeU m) (lam m) (hlam m)
      (charged m) t ht
    have lift := root_add_le (X := ‖poloidalX _ _ (U m start - state c hc m start start)‖)
      (a := Real.sqrt (charge m)) (tractionRoot_nonneg _ _ start (start + (c.duration : ℝ)) (cf m)
        (form c hc m start))
    rw [Real.sq_sqrt (charge_nonneg order (charged m))] at lift
    refine root.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    unfold declaredCellAllowance cellTraction
    linarith
  have h := sum_aggregation (e := fun m => ‖poloidalX _ _ (U m t - state c hc m start t)‖)
    (X := fun m => ‖poloidalX _ _ (U m start - state c hc m start start)‖) (I := charge)
    (K := fun m => Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)))
    (Y := fun m => declaredCellAllowance c hc m start (cf m) (lam m)) (by linarith)
    (fun _ => norm_nonneg _) (fun m => charge_nonneg order (charged m))
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => add_nonneg (tractionRoot_nonneg _ _ _ _ _ _)
      (declaredMismatch_nonneg _ _ order _ _ _)) mode
  rw [start_root, kinematic_roots c hc] at h
  exact h

private theorem quadrature_mono {v w : Fin 3 → ℝ} (nonnegative : ∀ m, 0 ≤ v m)
    (le : ∀ m, v m ≤ w m) :
    Real.sqrt (∑ m, v m ^ 2) / Real.sqrt 2 ≤ Real.sqrt (∑ m, w m ^ 2) / Real.sqrt 2 :=
  div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sum_le_sum fun m _ =>
    pow_le_pow_left₀ (nonnegative m) (le m) 2)) (Real.sqrt_nonneg 2)

/-- **The rows of a declared cell, traction inside the root.** The words a declared radius kernel
checks imply the joint poloidal bound: traction words `T_m` and mismatch words `Z_m` above the
cell's, their quadratures `Ta`, `Za`, the combined root `A ≥ √(X ^ 2 + (√(∑ I_m / 2) + Ta) ^ 2)`, the
kinematic root `B` and `g (A + B + Za) ≤ Z`. -/
theorem drift_declared_root_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (ε κ : Fin 3 → ℝ) {g Cc : ℝ} (cf : Fin 3 → ℝ → DriftCoefficients)
    (cell : ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start+(c.duration : ℝ))
      (ε m) (κ m) g)
    (measurable : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure start (start+(c.duration : ℝ))))
    (bounded : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)), ‖cf m t‖ ≤ Cc)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : ∀ m, MemLp (τ m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (transverse : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      (τ m t).comp (poloidalV _ _) = 0)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m, HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => load c hc m start t + driftLoad _ _ (cf m t) (u m t) + τ m t) (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (lam : (m : Fin 3) → ℝ → H (point c hc) (frequency m))
    (hlam : ∀ m, MemLp (lam m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (charge : Fin 3 → ℝ)
    (charged : ∀ m, ∫ x in start..start+(c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (lam m x)) (form c hc m start x)
        (rate c hc m start x)‖ ^ 2 ≤ charge m)
    (traction mismatch : Fin 3 → ℝ)
    (tractionBound : ∀ m, cellTraction c hc m start (cf m) ≤ traction m)
    (mismatchBound : ∀ m, cellMismatch c hc m start (cf m) (lam m) ≤ mismatch m)
    (X A B Ta Za Z : ℝ) (hX : poloidalErrorRoot c hc start U start ≤ X)
    (hTa : Real.sqrt (∑ m, traction m ^ 2) / Real.sqrt 2 ≤ Ta)
    (hA : Real.sqrt (X ^ 2 + (Real.sqrt ((∑ m, charge m) / 2) + Ta) ^ 2) ≤ A)
    (hB : Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) ≤ B)
    (hZa : Real.sqrt (∑ m, mismatch m ^ 2) / Real.sqrt 2 ≤ Za)
    (step : g * (A + B + Za) ≤ Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    poloidalErrorRoot c hc start U t ≤ Z := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right duration
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have unit : 1 ≤ g := by simpa using (cell 0).growth start hs start hs le_rfl
  have h := drift_declared_root_cell_bound c hc start ε κ cf cell measurable bounded τ hτ transverse
    u U hu weak hU aeU lam hlam charge charged t ht
  have tractions := (quadrature_mono (v := fun m => cellTraction c hc m start (cf m))
    (fun _ => tractionRoot_nonneg _ _ _ _ _ _) tractionBound).trans hTa
  have mismatches := (quadrature_mono (v := fun m => cellMismatch c hc m start (cf m) (lam m))
    (fun _ => declaredMismatch_nonneg _ _ order _ _ _) mismatchBound).trans hZa
  have root : 0 ≤ poloidalErrorRoot c hc start U start := Real.sqrt_nonneg _
  have inner : 0 ≤ Real.sqrt ((∑ m, charge m) / 2) +
      Real.sqrt (∑ m, cellTraction c hc m start (cf m) ^ 2) / Real.sqrt 2 :=
    add_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have entry : Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 +
      (Real.sqrt ((∑ m, charge m) / 2) +
        Real.sqrt (∑ m, cellTraction c hc m start (cf m) ^ 2) / Real.sqrt 2) ^ 2) ≤ A := by
    refine (Real.sqrt_le_sqrt ?_).trans hA
    have first := pow_le_pow_left₀ root hX 2
    have second := pow_le_pow_left₀ inner (add_le_add le_rfl tractions) 2
    linarith
  have sum : Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 +
      (Real.sqrt ((∑ m, charge m) / 2) +
        Real.sqrt (∑ m, cellTraction c hc m start (cf m) ^ 2) / Real.sqrt 2) ^ 2) +
      Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) +
      Real.sqrt (∑ m, cellMismatch c hc m start (cf m) (lam m) ^ 2) / Real.sqrt 2 ≤
        A + B + Za := by
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left sum (by linarith)).trans step)

/-- **The rows of a declared cell, traction outside.** As `drift_outward_cell_bound`, with the
declared charges in place of `I` and allowance words above the declared allowances. -/
theorem drift_declared_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (ε κ : Fin 3 → ℝ) {g Cc : ℝ} (cf : Fin 3 → ℝ → DriftCoefficients)
    (cell : ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start+(c.duration : ℝ))
      (ε m) (κ m) g)
    (measurable : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure start (start+(c.duration : ℝ))))
    (bounded : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)), ‖cf m t‖ ≤ Cc)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : ∀ m, MemLp (τ m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (transverse : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      (τ m t).comp (poloidalV _ _) = 0)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m, HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => load c hc m start t + driftLoad _ _ (cf m t) (u m t) + τ m t) (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (lam : (m : Fin 3) → ℝ → H (point c hc) (frequency m))
    (hlam : ∀ m, MemLp (lam m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (charge : Fin 3 → ℝ)
    (charged : ∀ m, ∫ x in start..start+(c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (lam m x)) (form c hc m start x)
        (rate c hc m start x)‖ ^ 2 ≤ charge m)
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m, declaredCellAllowance c hc m start (cf m) (lam m) ≤ allowance m)
    (X A B Ba Z : ℝ) (hX : poloidalErrorRoot c hc start U start ≤ X)
    (hA : Real.sqrt (X ^ 2 + (∑ m, charge m) / 2) ≤ A)
    (hB : Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) ≤ B)
    (hBa : Real.sqrt (∑ m, allowance m ^ 2) / Real.sqrt 2 ≤ Ba)
    (step : g * (A + B + Ba) ≤ Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    poloidalErrorRoot c hc start U t ≤ Z := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right duration
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have unit : 1 ≤ g := by simpa using (cell 0).growth start hs start hs le_rfl
  have h := drift_declared_cell_bound c hc start ε κ cf cell measurable bounded τ hτ transverse
    u U hu weak hU aeU lam hlam charge charged t ht
  have allowances := (quadrature_mono
    (v := fun m => declaredCellAllowance c hc m start (cf m) (lam m))
    (fun _ => add_nonneg (tractionRoot_nonneg _ _ _ _ _ _)
      (declaredMismatch_nonneg _ _ order _ _ _)) allowed).trans hBa
  have root : 0 ≤ poloidalErrorRoot c hc start U start := Real.sqrt_nonneg _
  have entry : Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 + (∑ m, charge m) / 2) ≤ A :=
    (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ root hX 2])).trans hA
  have sum : Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 + (∑ m, charge m) / 2) +
      Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) +
      Real.sqrt (∑ m, declaredCellAllowance c hc m start (cf m) (lam m) ^ 2) / Real.sqrt 2 ≤
        A + B + Ba := by
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left sum (by linarith)).trans step)

end

end Navier.FreeSurface.PiecewiseCharge.DriftDeclared

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.tractionRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.tractionRoot

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredMismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredMismatch

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredAllowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredAllowance

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredAllowance_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredAllowance_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declared_residual_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declared_residual_memLp

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.prefix_of_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.prefix_of_whole

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_root_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_reference_bound_of_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_reference_bound_of_declared

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredMismatch_le_surrogate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredMismatch_le_surrogate

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.cellTraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.cellTraction

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.cellMismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.cellMismatch

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredCellAllowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredCellAllowance

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredCellAllowance_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.declaredCellAllowance_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.cellMismatch_le_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.cellMismatch_le_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_mode_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.root_aggregation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.root_aggregation

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.sum_aggregation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.sum_aggregation

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_root_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_root_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_root_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_root_outward_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclared.drift_declared_outward_cell_bound
