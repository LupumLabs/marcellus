import Navier.FreeSurface.PiecewiseCharge.WindEnvelope
import Navier.Semantics.DriftTube
import Navier.Semantics.DriftRows

/-! Drift-layer comparison of the decoded piecewise reference at the scaled model point.

The model point has depth `k0 h`, density `ρ / k0`, viscosity `k0 μ`, gravity `k0 g`, tension
`k0 ^ 2 γ` and the integer wavevector `n` of the mode; the physical wavevector is `k0 n`. The
drift enters with speed `k0 U` and the shear `G` unchanged, so `ν` becomes `k0 ^ 2 ν` and the
moment `k0 ^ 4 M`; with `U χ`, `Ĉ_z` and `U_s` scaled by `k0` the jet and lift kernels are the
physical ones, and each rate equals its physical formula at `(k0 α, k0 q)`.

Over one cell the actual solution solves the decoded load plus the drift load plus a remainder
that annihilates poloidal tests. Each mode's drift load is a checked port (`CellPort`): P1 rows,
a supplied main bound, or crosswind at share and rate zero. The poloidal error then grows by the
growth word; the residual charge `I` enters at coefficient one, the kinematic charge `K` as
before, and the drift on the reference as an allowance: the time-`L2` norm of its tangential
traction plus the integral of its kinetic channel. The step runs in the joint poloidal root,
entered once from the joint error root and read out once as the joint height root. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftEnvelope

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.FreeSurfaceModeSharpTrace
open Navier.Semantics.FreeSurfaceModeDissipativePort
open Navier.Semantics.DriftLoad Navier.Semantics.DriftShearNative Navier.Semantics.DriftPort
open Navier.Semantics.DriftTube Navier.Semantics.DriftRows
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory
open WindEnvelope
open Navier.Semantics.DriftShearBound (stepMoment)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The scaled model point -/

section Scaled

variable (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)

/-- The kinematic viscosity of the model is `k0 ^ 2 ν`. -/
theorem kinematic_scaled : kinematic (scaledPoint p k0 hk0) = k0 ^ 2 * kinematic p := by
  have := hk0.ne'
  unfold kinematic scaledPoint
  dsimp
  field_simp

/-- The restoring weight of the model is the physical one at wavenumber `k0 q`. -/
theorem restoringWeight_scaled : restoringWeight (scaledPoint p k0 hk0) k =
    p.1.density * p.1.gravity + p.1.surfaceTension * (k0 * waveNumber k) ^ 2 := by
  have := hk0.ne'
  unfold restoringWeight scaledPoint
  dsimp
  field_simp

/-- The modal trace constant of the model is the physical one at wavenumber `k0 q`. -/
theorem sharpTraceConstant_scaled : sharpTraceConstant (scaledPoint p k0 hk0) k =
    k0 * waveNumber k * Real.tanh (k0 * waveNumber k * p.1.depth) / p.1.density := by
  have := hk0.ne'
  unfold sharpTraceConstant scaledPoint
  dsimp
  rw [show waveNumber k * (k0 * p.1.depth) = k0 * waveNumber k * p.1.depth by ring]
  field_simp

/-- The model speed `k0 u` of a physical speed `u` has the same shear at the model depth. -/
theorem speedOf_scaled {g : L2} {u : ℝ → ℝ} (profile : SpeedOf p g u) :
    SpeedOf (scaledPoint p k0 hk0) g (fun s => k0 * u s) where
  continuous := profile.continuous.const_mul k0
  derivative := by
    filter_upwards [profile.derivative] with s derivative
    have scaled := derivative.const_mul k0
    rwa [show k0 * (p.1.depth * g s) = (scaledPoint p k0 hk0).1.depth * g s by
      simp only [scaledPoint]
      ring] at scaled

/-- The moment of the model speed is `k0 ^ 4` times the physical moment. -/
theorem nativeMoment_scaled (u : ℝ → ℝ) :
    nativeMoment (scaledPoint p k0 hk0).1.depth (fun s => k0 * u s) =
      k0 ^ 4 * nativeMoment p.1.depth u := by
  unfold nativeMoment scaledPoint
  dsimp
  have inner : (∫ s in (0 : ℝ)..1, (1 - s) * (k0 * u s) ^ 2) =
      k0 ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * u s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [inner]
  ring

/-- The step moment of the model is `k0 ^ 4` times the physical one at the same shear `S`. -/
theorem stepMoment_scaled (S t : ℝ) :
    stepMoment S (kinematic (scaledPoint p k0 hk0)) t =
      k0 ^ 4 * stepMoment S (kinematic p) t := by
  rw [kinematic_scaled]
  unfold stepMoment
  ring

/-- The main rate of the model at moment `k0 ^ 4 M` is the physical formula at `(k0 α, k0 q)`. -/
theorem mainRate_scaled (e1 θ M : ℝ) :
    mainRate (scaledPoint p k0 hk0) k e1 θ (k0 ^ 4 * M) =
      ((k0 * windWave k) ^ 2 * M / (2 * e1 * kinematic p) +
        e1 * (1 + 1 / θ) * kinematic p * (k0 * waveNumber k) ^ 4 * p.1.depth ^ 2) / 2 := by
  have := hk0.ne'
  unfold mainRate
  rw [kinematic_scaled]
  simp only [scaledPoint]
  field_simp

/-- The jet rate of the model is the physical formula at `(k0 α, k0 q)`. -/
theorem jetRate_scaled (J : ℝ) :
    jetRate (scaledPoint p k0 hk0) k J =
      |k0 * windWave k| * Real.sqrt (p.1.depth *
        (k0 * waveNumber k * Real.tanh (k0 * waveNumber k * p.1.depth))) /
          (k0 * waveNumber k) * J := by
  have := hk0.ne'
  have := waveNumber_pos k
  unfold jetRate scaledPoint
  dsimp
  rw [abs_mul, abs_of_pos hk0,
    show k0 * p.1.depth * (waveNumber k * Real.tanh (waveNumber k * (k0 * p.1.depth))) =
      p.1.depth * (k0 * waveNumber k * Real.tanh (k0 * waveNumber k * p.1.depth)) by ring_nf]
  field_simp

/-- The lift rate of the model is the physical formula at `(k0 α, k0 q)`. -/
theorem liftRate_scaled (C : ℝ) :
    liftRate (scaledPoint p k0 hk0) k C =
      |k0 * windWave k| * Real.sqrt (p.1.density * p.1.depth /
        (p.1.density * p.1.gravity + p.1.surfaceTension * (k0 * waveNumber k) ^ 2)) /
          (2 * (k0 * waveNumber k)) * C := by
  have := hk0.ne'
  have := waveNumber_pos k
  unfold liftRate
  rw [restoringWeight_scaled, abs_mul, abs_of_pos hk0]
  simp only [scaledPoint]
  rw [show p.1.density / k0 * (k0 * p.1.depth) = p.1.density * p.1.depth by field_simp]
  field_simp

/-- The surface rate of the model at speed `k0 s` is the physical formula at `(k0 α, k0 q)`. -/
theorem surfaceRate_scaled (e2 s : ℝ) :
    surfaceRate (scaledPoint p k0 hk0) k e2 (k0 * s) =
      p.1.viscosity * (k0 * windWave k) ^ 2 * (k0 * waveNumber k) * s ^ 2 /
        (8 * e2 * (p.1.density * p.1.gravity + p.1.surfaceTension * (k0 * waveNumber k) ^ 2)) := by
  unfold surfaceRate
  rw [restoringWeight_scaled]
  simp only [scaledPoint]
  ring

/-- With `U χ` scaled by `k0`, the jet kernel of the model is the physical kernel
`J_x - (k0 q) ^ 2 h K (U χ)`. -/
theorem jetKernel_scaled (j : L2 × L2) :
    jetKernel (scaledPoint p k0 hk0) k (j.1, k0 • j.2) =
      j.1 - ((k0 * waveNumber k) ^ 2 * p.1.depth) • K j.2 := by
  unfold jetKernel scaledPoint
  dsimp
  rw [map_smul, smul_smul]
  congr 2
  ring

/-- With `Ĉ_z` scaled by `k0`, the lift kernel norm of the model is the physical norm at
wavenumber `k0 q`. -/
theorem liftNorm_scaled (l : (L2 × L2) × (L2 × L2)) :
    liftNorm (scaledPoint p k0 hk0) k (l.1, (k0 • l.2.1, k0 • l.2.2)) =
      Real.sqrt (‖l.1.1 - ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar l.2.2‖ ^ 2 +
        ‖l.1.2 + ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar l.2.1‖ ^ 2) := by
  have scale : waveNumber k ^ 2 * (scaledPoint p k0 hk0).1.depth * k0 =
      (k0 * waveNumber k) ^ 2 * p.1.depth := by
    simp only [scaledPoint]
    ring
  unfold liftNorm liftReal liftImag
  dsimp only
  rw [map_smul, map_smul, smul_smul, smul_smul, scale]

end Scaled

/-! ### Crosswind channels -/

section Crosswind

variable (p : Point) (k : Frequency)

/-- Crosswind: the drift has no kinetic channel on any reference. -/
theorem crosswind_channel (crosswind : k.wavevector 0 = 0) (c : DriftCoefficients) (C : W p k) :
    driftChannel p k c C = 0 := by
  have zero : windWave k = 0 := by simp [windWave, crosswind]
  have volume : driftVolume p k c (stateInclusion p k C) = 0 := by
    ext x
    change kineticVolume p k c _ x + heightVolume p k c _ x = 0
    simp only [kineticVolume_apply, heightVolume_apply, advection_apply, shearVolume_apply,
      jVolume_apply, cVolume_apply, zero, zero_mul, add_zero]
  rw [driftChannel, volume, map_zero]

/-- Crosswind: the drift has no tangential traction. -/
theorem crosswind_traction (crosswind : k.wavevector 0 = 0) (s : ℝ) (η : PhaseVector) :
    tangential p k s η = 0 := by
  have zero : windWave k = 0 := by simp [windWave, crosswind]
  ext v
  rw [tangential_apply, zero]
  simp

end Crosswind

/-! ### Minkowski in time -/

/-- Minkowski in time on a part of a cell: `∫ (f + g) ^ 2 ≤ (√∫ f ^ 2 + √∫ g ^ 2) ^ 2` for
nonnegative square integrable `f, g`. -/
theorem integral_add_sq_le {f g : ℝ → ℝ} {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (order : s ≤ t) (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (nonnegativeF : ∀ x, 0 ≤ f x) (nonnegativeG : ∀ x, 0 ≤ g x) :
    ∫ x in s..t, (f x + g x) ^ 2 ≤
      (Real.sqrt (∫ x in s..t, f x ^ 2) + Real.sqrt (∫ x in s..t, g x ^ 2)) ^ 2 := by
  have restrict : timeMeasure s t ≤ timeMeasure a b :=
    Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl
  have hf' := hf.mono_measure restrict
  have hg' := hg.mono_measure restrict
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall nonnegativeF) (Eventually.of_forall nonnegativeG)
    (by simpa only [ENNReal.ofReal_ofNat] using hf') (by simpa only [ENNReal.ofReal_ofNat] using hg')
  have interval : ∀ F : ℝ → ℝ, ∫ x, F x ∂timeMeasure s t = ∫ x in s..t, F x := fun F => by
    simp only [timeMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le order]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, interval] at holder
  have ends : s ∈ Icc s t := ⟨le_rfl, order⟩
  have ends' : t ∈ Icc s t := ⟨order, le_rfl⟩
  have f2 : IntervalIntegrable (fun x => f x ^ 2) volume s t :=
    intervalIntegrable_of_time hf'.integrable_sq ends ends'
  have g2 : IntervalIntegrable (fun x => g x ^ 2) volume s t :=
    intervalIntegrable_of_time hg'.integrable_sq ends ends'
  have fg : IntervalIntegrable (fun x => f x * g x) volume s t := by
    refine intervalIntegrable_of_time ?_ ends ends'
    refine ((hf'.integrable_sq.add hg'.integrable_sq).div_const 2).mono' (hf'.1.mul hg'.1) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonnegativeF x) (nonnegativeG x))]
    change f x * g x ≤ (f x ^ 2 + g x ^ 2) / 2
    nlinarith [sq_nonneg (f x - g x)]
  have expand : ∫ x in s..t, (f x + g x) ^ 2 =
      (∫ x in s..t, f x ^ 2) + 2 * (∫ x in s..t, f x * g x) + ∫ x in s..t, g x ^ 2 := by
    rw [show (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 by
      funext x
      ring]
    rw [intervalIntegral.integral_add (f2.add (fg.const_mul 2)) g2,
      intervalIntegral.integral_add f2 (fg.const_mul 2), intervalIntegral.integral_const_mul]
  have A := Real.sq_sqrt (intervalIntegral.integral_nonneg (μ := volume) order
    fun x _ => sq_nonneg (f x))
  have B := Real.sq_sqrt (intervalIntegral.integral_nonneg (μ := volume) order
    fun x _ => sq_nonneg (g x))
  rw [expand]
  nlinarith

private theorem root_add_le {X a b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt (X ^ 2 + (a + b) ^ 2) ≤ Real.sqrt (X ^ 2 + a ^ 2) + b := by
  have root := Real.sq_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg a))
  have lower : a ≤ Real.sqrt (X ^ 2 + a ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg X])
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith

/-! ### One mode over one cell -/

/-- The drift on a reference `C` over `[a, b]`: the time-`L2` norm of its tangential traction
plus the integral of its kinetic channel. -/
def referenceAllowance (p : Point) (k : Frequency) (a b : ℝ) (c : ℝ → DriftCoefficients)
    (C : ℝ → W p k) : ℝ :=
  Real.sqrt (∫ x in a..b, ‖tangential p k (surface (c x)) (formPhysicalHeight p k (C x))‖ ^ 2) +
    ∫ x in a..b, ‖driftChannel p k (c x) (C x)‖

/-- Crosswind: the reference allowance vanishes. -/
theorem referenceAllowance_crosswind (p : Point) (k : Frequency) (crosswind : k.wavevector 0 = 0)
    (a b : ℝ) (c : ℝ → DriftCoefficients) (C : ℝ → W p k) :
    referenceAllowance p k a b c C = 0 := by
  unfold referenceAllowance
  simp only [crosswind_traction _ _ crosswind, crosswind_channel _ _ crosswind, norm_zero]
  simp

/-- One checked cell at a general point, for a smooth reference `C` with rate `dC` against the
background `f`. The poloidal error grows by the growth word; the residual integral, bounded by
the word `I`, enters at coefficient one; the kinematic channel enters through the word `Kw`; the
drift on the reference enters as its allowance. -/
theorem drift_reference_bound (p : Point) (k : Frequency) {a b ε κ g Cc I Kw : ℝ}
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
  have ha : a ∈ Icc a b := ⟨le_rfl, ordered.le⟩
  have hb : b ∈ Icc a b := ⟨ordered.le, le_rfl⟩
  have spare : ε < 1 := by linarith [cell.half]
  have continuousC : Continuous C :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have hDC : MemLp dC 2 (timeMeasure a b) := continuous_time_memLp continuousDC
  have hr : MemLp (fun x => actualResidual p k (f x) (C x) (dC x)) 2 (timeMeasure a b) :=
    ((hf.sub ((massDualMap p k).comp_memLp'
      ((inclusion p k).comp_memLp' ((formVelocity p k).comp_memLp' hDC)))).sub
        ((innerSL ℝ).comp_memLp' ((formVelocity p k).comp_memLp' hC))).sub
      ((normalLoad p k).comp_memLp' ((restoringWeight p k • formPhysicalHeight p k).comp_memLp' hC))
  set T : ℝ → StrongDual ℝ (V p k) := fun x =>
    tangential p k (surface (c x)) (formPhysicalHeight p k (C x)) with hT
  have hT : MemLp T 2 (timeMeasure a b) :=
    bilinear_memLp ((tangential p k).bilinearComp surface (ContinuousLinearMap.id ℝ _))
      (formPhysicalHeight p k) measurable bounded hC
  have hChannel : MemLp (fun x => driftChannel p k (c x) (C x)) 2 (timeMeasure a b) :=
    (InnerProductSpace.toDual ℝ (H p k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (bilinear_memLp (driftVolume p k) (stateInclusion p k) measurable bounded hC)
  have hR : MemLp (fun x => (actualResidual p k (f x) (C x) (dC x) + T x).comp (poloidalV p k)) 2
      (timeMeasure a b) :=
    ((ContinuousLinearMap.compL ℝ (V p k) (V p k) ℝ).flip (poloidalV p k)).comp_memLp' (hr.add hT)
  have tube := drift_poloidal_tube p k ordered spare cell.integrable (fun _ _ => cell.rate) Uu C dC
    measurable bounded cell.port hu hf hτ weak transverse continuousU aeU derivative continuousDC
    a ha t ht ht.1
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
  have pointwise : ∀ x, ‖(actualResidual p k (f x) (C x) (dC x) + T x).comp (poloidalV p k)‖ ^ 2 ≤
      (‖actualResidual p k (f x) (C x) (dC x)‖ + ‖T x‖) ^ 2 :=
    fun x => pow_le_pow_left₀ (norm_nonneg _) ((contraction _).trans (norm_add_le _ _)) 2
  have squares := integral_add_sq_le (f := fun x => ‖actualResidual p k (f x) (C x) (dC x)‖)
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
  have word : 0 ≤ I :=
    (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _).trans residual
  have rootSum := pow_le_pow_left₀ (by positivity)
    (add_le_add (Real.sqrt_le_sqrt residual) (Real.sqrt_le_sqrt tractionPrefix)) 2
  have nonnegative : 0 ≤ ∫ x in a..t,
      ‖(actualResidual p k (f x) (C x) (dC x) + T x).comp (poloidalV p k)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have scaled := mul_le_mul_of_nonneg_right cell.coefficient nonnegative
  set X := ‖poloidalX p k (Uu a - stateInclusion p k (C a))‖
  have residualRoot : Real.sqrt (X ^ 2 + 1 / (2 * (1 - ε)) * ∫ x in a..t,
      ‖(actualResidual p k (f x) (C x) (dC x) + T x).comp (poloidalV p k)‖ ^ 2) ≤
      Real.sqrt (X ^ 2 + I) + Real.sqrt (∫ x in a..b, ‖T x‖ ^ 2) := by
    calc _ ≤ Real.sqrt (X ^ 2 + (Real.sqrt I + Real.sqrt (∫ x in a..b, ‖T x‖ ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (X ^ 2 + Real.sqrt I ^ 2) + Real.sqrt (∫ x in a..b, ‖T x‖ ^ 2) :=
          root_add_le (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sq_sqrt word]
  -- the channels
  have kinematicContinuous : Continuous fun x =>
      ‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ :=
    ((physicalKinematicInsert p k).continuous.comp (((formPhysicalHeight p k).continuous.comp
      continuousDC).sub ((normalTrace p k).continuous.comp ((inclusion p k).continuous.comp
        ((formVelocity p k).continuous.comp continuousC))))).norm
  have channelIntegrable : IntervalIntegrable (fun x => ‖driftChannel p k (c x) (C x)‖) volume a t :=
    intervalIntegrable_of_time (hChannel.norm.integrable one_le_two) ha ht
  have both := (kinematicContinuous.intervalIntegrable a t).add channelIntegrable
  have continuousWeight : Continuous fun x => Real.exp (-(∫ _ in a..x, κ)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    fun_prop
  have unweighted : (∫ x in a..t, Real.exp (-(∫ _ in a..x, κ)) *
        (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
          ‖driftChannel p k (c x) (C x)‖)) ≤
      ∫ x in a..t, (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
        ‖driftChannel p k (c x) (C x)‖) := by
    apply intervalIntegral.integral_mono_on ht.1
      (both.continuousOn_mul continuousWeight.continuousOn) both
    intro x hx
    apply mul_le_of_le_one_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [Real.exp_le_one_iff, intervalIntegral.integral_const, smul_eq_mul, neg_nonpos]
    exact mul_nonneg (sub_nonneg.mpr hx.1) cell.rate
  rw [intervalIntegral.integral_add (kinematicContinuous.intervalIntegrable _ _)
    channelIntegrable] at unweighted
  have channelPrefix : (∫ x in a..t, ‖driftChannel p k (c x) (C x)‖) ≤
      ∫ x in a..b, ‖driftChannel p k (c x) (C x)‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => norm_nonneg _)
      (intervalIntegrable_of_time (hChannel.norm.integrable one_le_two) ha hb)
  -- assembly
  have weighted : 0 ≤ ∫ x in a..t, Real.exp (-(∫ _ in a..x, κ)) *
      (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
        ‖driftChannel p k (c x) (C x)‖) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine tube.trans (mul_le_mul growth ?_ (add_nonneg (Real.sqrt_nonneg _) weighted) (by linarith))
  unfold referenceAllowance
  linarith

/-- The drift on the decoded reference over the cell. -/
def driftAllowance (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) : ℝ :=
  referenceAllowance (point c hc) (frequency m) start (start + (c.duration : ℝ)) cf
    (form c hc m start)

/-- Crosswind: the drift allowance vanishes. -/
theorem driftAllowance_crosswind (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) (crosswind : (frequency m).wavevector 0 = 0) :
    driftAllowance c hc m start cf = 0 :=
  referenceAllowance_crosswind _ _ crosswind _ _ _ _

/-- One mode over one cell. The actual solution solves the decoded load plus the drift load
plus a remainder that annihilates poloidal tests; the drift load is a checked port. The
poloidal error grows by the growth word, the residual charge enters at coefficient one, the
kinematic charge as in the background tube and the drift on the reference as its allowance. -/
theorem drift_mode_cell_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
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
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    ‖poloidalX _ _ (U t - state c hc m start t)‖ ≤ g *
      (Real.sqrt (‖poloidalX _ _ (U start - state c hc m start start)‖ ^ 2 + (modeI c m : ℝ)) +
        Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)) + driftAllowance c hc m start cf) :=
  drift_reference_bound _ _ (lt_add_of_pos_right start (by exact_mod_cast hc.2)) cell measurable
    bounded U (form c hc m start) (rate c hc m start) hu
    (continuous_time_memLp (load_continuous c hc m start)) hτ weak transverse hU aeU
    (form_derivative c hc m start) (rate_continuous c hc m start) t ht
    (residual_prefix_charge c hc m start t ht) (kinematic_prefix_charge c hc m start t ht)

/-! ### Three modes over one cell -/

/-- Joint poloidal error root of the three modes. -/
def poloidalErrorRoot (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m, ‖poloidalX _ _ (U m t - state c hc m start t)‖ ^ 2 / 2)

/-- Joint height root of the three modes: the square root of their height energies. -/
def heightErrorRoot (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m, restoringWeight (point c hc) (frequency m) *
    ‖physicalHeight _ _ (U m t - state c hc m start t)‖ ^ 2 / 2)

private theorem poloidalErrorRoot_norm (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    poloidalErrorRoot c hc start U t =
      Real.sqrt (∑ m, ‖poloidalX _ _ (U m t - state c hc m start t)‖ ^ 2) / Real.sqrt 2 := by
  rw [poloidalErrorRoot, ← sum_div]
  exact Real.sqrt_div' _ (by norm_num)

/-- Entry conversion, once per history: the poloidal root is at most the joint error root. -/
theorem drift_entry (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    poloidalErrorRoot c hc start U t ≤ jointErrorRoot c hc start U t := by
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro m _
  rw [errorEnergy]
  have sectors := X_inner_split (point c hc) (frequency m) (U m t - state c hc m start t)
    (U m t - state c hc m start t)
  simp only [real_inner_self_eq_norm_sq] at sectors
  nlinarith [sq_nonneg ‖transverseX (point c hc) (frequency m) (U m t - state c hc m start t)‖]

/-- Readout conversion, once per history: the height root is at most the poloidal root. -/
theorem drift_readout (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    heightErrorRoot c hc start U t ≤ poloidalErrorRoot c hc start U t := by
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro m _
  set x := poloidalX (point c hc) (frequency m) (U m t - state c hc m start t)
  have height : physicalHeight _ _ (U m t - state c hc m start t) = physicalHeight _ _ x :=
    (physicalHeight_poloidalX _ _ _).symm
  have energy : restoringWeight (point c hc) (frequency m) * ‖physicalHeight _ _ x‖ ^ 2 =
      ‖heightEnergy _ _ x‖ ^ 2 := by
    rw [← heightEnergy_physicalHeight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, heightScale_sq]
  have split := state_norm_sq (point c hc) (frequency m) x
  rw [height]
  nlinarith [sq_nonneg ‖velocity (point c hc) (frequency m) x‖]

/-- The three modes over one cell under one growth word. The allowances add in quadrature over
modes, as the residual charges do. -/
theorem drift_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ) (ε κ : Fin 3 → ℝ) {g Cc : ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients)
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
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    poloidalErrorRoot c hc start U t ≤ g *
      (Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 + (c.I : ℝ) / 2) +
        Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) +
        Real.sqrt (∑ m, driftAllowance c hc m start (cf m) ^ 2) / Real.sqrt 2) := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right duration
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have unit : 1 ≤ g := by
    have := (cell 0).growth start hs start hs le_rfl
    simpa using this
  have allowanceNonneg (m : Fin 3) : 0 ≤ driftAllowance c hc m start (cf m) := by
    unfold driftAllowance
    exact add_nonneg (Real.sqrt_nonneg _)
      (intervalIntegral.integral_nonneg order fun _ _ => norm_nonneg _)
  have mode (m : Fin 3) := drift_mode_cell_bound c hc m start (cf m) (cell m) (measurable m)
    (bounded m) (τ m) (hτ m) (transverse m) (u m) (U m) (hu m) (weak m) (hU m) (aeU m) t ht
  have h := scaled_aggregation
    (fun m => ‖poloidalX _ _ (U m t - state c hc m start t)‖)
    (fun m => Real.sqrt (‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 +
      (modeI c m : ℝ)))
    (fun m => Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ)))
    (fun m => driftAllowance c hc m start (cf m)) (by linarith)
    (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    allowanceNonneg mode
  have squaresI (m : Fin 3) :
      (Real.sqrt (‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 +
        (modeI c m : ℝ))) ^ 2 =
        ‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 + (modeI c m : ℝ) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (by exact_mod_cast modeI_nonneg c hc m))
  have squaresK (m : Fin 3) : (Real.sqrt ((c.duration : ℝ) * (modeK c m : ℝ))) ^ 2 =
      (c.duration : ℝ) * (modeK c m : ℝ) :=
    Real.sq_sqrt (mul_nonneg duration (by exact_mod_cast modeK_nonneg c hc m))
  simp_rw [squaresI, squaresK] at h
  simp only [sum_add_distrib, ← mul_sum, modeI, modeK, ← Rat.cast_sum] at h
  change Real.sqrt (∑ m, ‖poloidalX _ _ (U m t - state c hc m start t)‖ ^ 2) ≤ g *
    (Real.sqrt ((∑ m, ‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2) + (c.I : ℝ)) +
      Real.sqrt ((c.duration : ℝ) * (c.K : ℝ)) +
      Real.sqrt (∑ m, driftAllowance c hc m start (cf m) ^ 2)) at h
  have scaled := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (2 : ℝ))
  rw [poloidalErrorRoot_norm, poloidalErrorRoot_norm]
  have hn : 0 ≤ ∑ m, ‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have half := physical_half_scaling
    (Real.sqrt (∑ m, ‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2))
    (2 * (c.I : ℝ)) (c.K : ℝ) (c.duration : ℝ)
  rw [Real.sq_sqrt hn, show 2 * (c.I : ℝ) / 2 = (c.I : ℝ) by ring] at half
  unfold radiusStep at half
  rw [show 2 * (c.I : ℝ) / 4 = (c.I : ℝ) / 2 by ring] at half
  refine scaled.trans (le_of_eq ?_)
  rw [← half]
  ring

/-- The inequalities a drift radius kernel checks on exact words imply the joint poloidal bound.
Per mode the drift load is a checked port (`CellPort`, from `StepRows`, `SuppliedRows` or the
crosswind) under the shared growth word `g`. `A`, `B` are the two roots of the unforced step
with the residual charge at coefficient one, `Ba` the drift allowance, `Z` the result. -/
theorem drift_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ) (ε κ : Fin 3 → ℝ)
    {g Cc : ℝ} (cf : Fin 3 → ℝ → DriftCoefficients)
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
    (allowance : Fin 3 → ℝ) (allowed : ∀ m, driftAllowance c hc m start (cf m) ≤ allowance m)
    (X A B Ba Z : ℝ) (hX : poloidalErrorRoot c hc start U start ≤ X)
    (hA : Real.sqrt (X ^ 2 + (c.I : ℝ) / 2) ≤ A)
    (hB : Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) ≤ B)
    (hBa : Real.sqrt (∑ m, allowance m ^ 2) / Real.sqrt 2 ≤ Ba)
    (step : g * (A + B + Ba) ≤ Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    poloidalErrorRoot c hc start U t ≤ Z := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right duration
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have unit : 1 ≤ g := by
    have := (cell 0).growth start hs start hs le_rfl
    simpa using this
  have h := drift_cell_bound c hc start ε κ cf cell measurable bounded τ hτ transverse u U hu weak
    hU aeU t ht
  have allowanceNonneg (m : Fin 3) : 0 ≤ driftAllowance c hc m start (cf m) := by
    unfold driftAllowance
    exact add_nonneg (Real.sqrt_nonneg _)
      (intervalIntegral.integral_nonneg order fun _ _ => norm_nonneg _)
  have root : 0 ≤ poloidalErrorRoot c hc start U start := Real.sqrt_nonneg _
  have square := pow_le_pow_left₀ root hX 2
  have entry : Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 + (c.I : ℝ) / 2) ≤ A :=
    (Real.sqrt_le_sqrt (by linarith)).trans hA
  have quadrature : Real.sqrt (∑ m, driftAllowance c hc m start (cf m) ^ 2) / Real.sqrt 2 ≤ Ba := by
    refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sum_le_sum fun m _ =>
      pow_le_pow_left₀ (allowanceNonneg m) (allowed m) 2)) (Real.sqrt_nonneg 2)).trans hBa
  have sum : Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 + (c.I : ℝ) / 2) +
      Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) +
      Real.sqrt (∑ m, driftAllowance c hc m start (cf m) ^ 2) / Real.sqrt 2 ≤ A + B + Ba := by
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left sum (by linarith)).trans step)

/-! ### The benchmark modes -/

/-- The second benchmark mode `(0, 2)` is crosswind. -/
theorem frequency_one_crosswind : (frequency 1).wavevector 0 = 0 := by
  simp [frequency, waveX]

/-- The benchmark cells: the along-wind mode `(1, 0)` and the oblique mode `(1, 2)` carry
checked ports, the crosswind mode `(0, 2)` carries the port at share and rate zero. -/
theorem benchmark_cells (c : CellData) (hc : c.Valid) (start : ℝ) {g : ℝ} (ε κ : Fin 3 → ℝ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (along : CellPort (point c hc) (frequency 0) (cf 0) start (start+(c.duration : ℝ))
      (ε 0) (κ 0) g)
    (oblique : CellPort (point c hc) (frequency 2) (cf 2) start (start+(c.duration : ℝ))
      (ε 2) (κ 2) g) :
    ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start+(c.duration : ℝ))
      (![ε 0, 0, ε 2] m) (![κ 0, 0, κ 2] m) g := by
  have duration : 0 ≤ (c.duration : ℝ) := by exact_mod_cast hc.2.le
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, le_add_of_nonneg_right duration⟩
  have unit : 1 ≤ g := by
    have := along.growth start hs start hs le_rfl
    simpa using this
  intro m
  fin_cases m
  · exact along
  · exact crosswind_cellPort _ _ frequency_one_crosswind (D := (c.duration : ℝ)) (cf 1)
      (by ring) le_rfl (by simp) (by simpa using unit)
  · exact oblique

end
end Navier.FreeSurface.PiecewiseCharge.DriftEnvelope

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.kinematic_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.kinematic_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.restoringWeight_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.restoringWeight_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.sharpTraceConstant_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.sharpTraceConstant_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.speedOf_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.speedOf_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.nativeMoment_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.nativeMoment_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.stepMoment_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.stepMoment_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.mainRate_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.mainRate_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.jetRate_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.jetRate_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.liftRate_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.liftRate_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.surfaceRate_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.surfaceRate_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.jetKernel_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.jetKernel_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.liftNorm_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.liftNorm_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.crosswind_channel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.crosswind_channel

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.crosswind_traction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.crosswind_traction

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.integral_add_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.integral_add_sq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.referenceAllowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.referenceAllowance

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.referenceAllowance_crosswind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.referenceAllowance_crosswind

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_reference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_reference_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.driftAllowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.driftAllowance

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.driftAllowance_crosswind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.driftAllowance_crosswind

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_mode_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_mode_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.poloidalErrorRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.poloidalErrorRoot

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.heightErrorRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.heightErrorRoot

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_entry

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_readout

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.drift_outward_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.frequency_one_crosswind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.frequency_one_crosswind

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.benchmark_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftEnvelope.benchmark_cells
