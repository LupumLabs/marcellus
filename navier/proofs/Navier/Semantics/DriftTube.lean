import Navier.Semantics.DriftPort
import Navier.FreeSurface.PiecewiseCharge.ModalCandidate

/-! Height tube over the wind-drift layer.

`u` solves the mode equation with a background load `f`, the drift load and a remainder `τ`
that annihilates poloidal tests. A smooth reference `C` with rate `dC` is compared with it
through its residual `actualResidual f C dC` and its kinematic discrepancy. By linearity the
drift on the error is the drift load of the error, and the drift on the reference splits into a
kinetic channel (the representer of its volume terms) and the tangential traction on its
height. On the poloidal block the remainder drops out; whenever the drift load is a dissipative
port on every history, `dissipative_port_weak_stability` gives the energy tube of the poloidal
error (`drift_poloidal_tube`), hence of the height. The port comes from P1
(`drift_port_bound`) or from any supplied main bound (`drift_port_bound_of_main`). With no
along-wind wavenumber the drift load vanishes and the height is the background height
exactly. -/

namespace Navier.Semantics.DriftTube

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction FreeSurfaceModeCrosswind
open FreeSurfaceModeKineticTrace FreeSurfaceModalCandidateStability FreeSurfaceModalPortStability
open FreeSurfaceModeDissipativePort DriftLoad DriftPort
open Navier.FreeSurface.PiecewiseCharge.ModalCandidate (actualResidual kinematicDiscrepancy
  reconstruction_balance classical_weak_identity continuous_time_memLp massDualMap)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-- Along an `L2` history with measurable bounded coefficients a bounded bilinear map is `L2`. -/
theorem bilinear_memLp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : DriftCoefficients →L[ℝ] E →L[ℝ] F) {a b Cc : ℝ} {c : ℝ → DriftCoefficients} {w : ℝ → G}
    (R : G →L[ℝ] E) (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc) (hw : MemLp w 2 (timeMeasure a b)) :
    MemLp (fun t => B (c t) (R (w t))) 2 (timeMeasure a b) := by
  have hR := R.comp_memLp' hw
  refine hR.of_le_mul (c := ‖B‖ * Cc) (B.aestronglyMeasurable_comp₂ measurable hR.1) ?_
  filter_upwards [bounded] with t bound
  calc ‖B (c t) (R (w t))‖ ≤ ‖B‖ * ‖c t‖ * ‖R (w t)‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * Cc * ‖R (w t)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound B.opNorm_nonneg) (norm_nonneg _)

/-! ### The drift on the reference -/

section Channels

variable (p : Point) (k : Frequency)

/-- Kinetic channel of the drift on a reference: the representer of its volume terms. -/
def driftChannel (c : DriftCoefficients) (C : W p k) : H p k :=
  (InnerProductSpace.toDual ℝ (H p k)).symm (driftVolume p k c (stateInclusion p k C))

/-- The drift load of a reference is its kinetic channel plus the tangential traction on its
height. -/
theorem driftLoad_split (c : DriftCoefficients) (C : W p k) :
    driftLoad p k c C = kineticLoad p k (driftChannel p k c C) +
      tangential p k (surface c) (formPhysicalHeight p k C) := by
  ext v
  rw [driftLoad_eq, add_apply, kineticLoad_apply, driftChannel,
    InnerProductSpace.toDual_symm_apply]

/-- The kinetic channel has the norm of the volume functional. -/
theorem driftChannel_norm (c : DriftCoefficients) (C : W p k) :
    ‖driftChannel p k c C‖ = ‖driftVolume p k c (stateInclusion p k C)‖ :=
  (InnerProductSpace.toDual ℝ (H p k)).symm.norm_map _

/-- The kinetic channel lies in the poloidal sector. -/
theorem driftChannel_poloidalH (c : DriftCoefficients) (C : W p k) :
    poloidalH p k (driftChannel p k c C) = driftChannel p k c C := by
  apply ext_inner_right ℝ
  intro x
  rw [poloidalH_inner_symm, driftChannel, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, driftVolume_poloidalH]

/-- A kinetic load tested on poloidal forms is the load of the poloidal part. -/
theorem kineticLoad_poloidalV (z : H p k) :
    (kineticLoad p k z).comp (poloidalV p k) = kineticLoad p k (poloidalH p k z) := by
  ext v
  rw [ContinuousLinearMap.comp_apply, kineticLoad_apply, kineticLoad_apply, inclusion_poloidalV,
    poloidalH_inner_symm]

/-- The coupled derivative tested on poloidal forms is that of the poloidal part; the kinematic
channel is pure height and passes unchanged. -/
theorem coupledDerivative_poloidal (u : ℝ → W p k) (r : ℝ → StrongDual ℝ (V p k))
    (ζ : ℝ → PhaseVector) (t : ℝ) :
    poloidalRestrict p k (coupledDerivative p k u r ζ t) =
      coupledDerivative p k (fun s => poloidalW p k (u s)) (fun s => (r s).comp (poloidalV p k))
        ζ t := by
  have height : poloidalX p k (physicalKinematicInsert p k (ζ t)) =
      physicalKinematicInsert p k (ζ t) := by
    apply state_ext p k
    · rw [velocity_poloidalX, physicalKinematicInsert_apply, encodeState_velocity, map_zero]
    · rfl
  ext w
  simp only [poloidalRestrict_apply, ContinuousLinearMap.comp_apply, coupledDerivative,
    sub_apply, add_apply, neg_apply, momentumInsert_apply, formVelocity_poloidalW,
    coupledForm_poloidalW_right, pivot_poloidalW_right, height]

end Channels

/-! ### Error equation -/

/-- Error equation over the drift layer, for a smooth reference `C` with rate `dC`. The
background passes to the reference residual and kinematic discrepancy; the drift on the error
is the drift load of the error; the drift on the reference stays in the forcing. -/
theorem drift_error_derivative (p : Point) (k : Frequency) {a b Cc : ℝ} (ordered : a < b)
    {c : ℝ → DriftCoefficients} {f τ : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (C dC : ℝ → W p k)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC) :
    HasWeakTimeDerivative p k a b (u - C)
      (coupledDerivative p k (u - C)
        (fun t => actualResidual p k (f t) (C t) (dC t) + driftLoad p k (c t) (C t) +
          driftLoad p k (c t) ((u - C) t) + τ t)
        (fun t => kinematicDiscrepancy p k (C t) (dC t))) := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have hLoad : MemLp (fun t => f t + driftLoad p k (c t) (u t) + τ t) 2 (timeMeasure a b) :=
    (hf.add (driftLoad_memLp p k measurable bounded hu)).add hτ
  have hRate : MemLp (fun t => formPivot p k (dC t)) 2 (timeMeasure a b) :=
    continuous_time_memLp ((formPivot p k).continuous.comp continuousDC)
  have difference := FreeSurfaceModeWeakUniqueness.weak_derivative_sub p k a b hu hC
    (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hLoad hu) hRate weak
    (classical_weak_identity p k ordered C dC derivative continuousDC)
  have rhs : evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u -
      (fun t => formPivot p k (dC t)) = coupledDerivative p k (u - C)
        (fun t => actualResidual p k (f t) (C t) (dC t) + driftLoad p k (c t) (C t) +
          driftLoad p k (c t) ((u - C) t) + τ t)
        (fun t => kinematicDiscrepancy p k (C t) (dC t)) := by
    funext t
    have rate := eq_sub_of_add_eq (reconstruction_balance p k (f t) (C t) (dC t))
    simp only [Pi.sub_apply, evolutionRhs, coupledDerivative]
    rw [rate]
    simp only [map_sub, map_add]
    abel
  rw [rhs] at difference
  exact difference

/-! ### The height tube -/

/-- Poloidal error tube over the drift layer, for a drift load that is a dissipative port on
every history with share `ε < 1` and rate `κ`. The residual is the reference's against the
background plus the tangential traction of the drift on the reference, tested on poloidal forms;
the kinetic channel is the drift on the reference; the kinematic discrepancy enters as in
`dissipative_port_weak_stability`. -/
theorem drift_poloidal_tube (p : Point) (k : Frequency) {a b Cc ε : ℝ} (ordered : a < b)
    (spare : ε < 1) {κ : ℝ → ℝ} (integrableκ : Integrable κ (timeMeasure a b))
    (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    {c : ℝ → DriftCoefficients} {f τ : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} (Uu : ℝ → X p k) (C dC : ℝ → W p k)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (port : ∀ e : ℝ → W p k,
      DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e ε κ a b)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0)
    (continuousU : ContinuousOn Uu (Icc a b))
    (aeU : Uu =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖poloidalX p k (Uu t - stateInclusion p k (C t))‖ ≤
        Real.exp (∫ x in s..t, κ x) *
          (Real.sqrt (‖poloidalX p k (Uu s - stateInclusion p k (C s))‖ ^ 2 +
              (1 / (2 * (1 - ε))) * ∫ x in s..t,
                ‖(actualResidual p k (f x) (C x) (dC x) + tangential p k (surface (c x))
                  (formPhysicalHeight p k (C x))).comp (poloidalV p k)‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(∫ y in s..x, κ y)) *
              (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
                ‖driftChannel p k (c x) (C x)‖)) := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have hDC : MemLp dC 2 (timeMeasure a b) := continuous_time_memLp continuousDC
  have hζ : MemLp (fun t => kinematicDiscrepancy p k (C t) (dC t)) 2 (timeMeasure a b) :=
    continuous_time_memLp (((formPhysicalHeight p k).continuous.comp continuousDC).sub
      ((normalTrace p k).continuous.comp ((inclusion p k).continuous.comp
        ((formVelocity p k).continuous.comp continuousC))))
  have hResidual : MemLp (fun t => actualResidual p k (f t) (C t) (dC t)) 2 (timeMeasure a b) :=
    ((hf.sub ((massDualMap p k).comp_memLp'
      ((inclusion p k).comp_memLp' ((formVelocity p k).comp_memLp' hDC)))).sub
        ((innerSL ℝ).comp_memLp' ((formVelocity p k).comp_memLp' hC))).sub
      ((normalLoad p k).comp_memLp' ((restoringWeight p k • formPhysicalHeight p k).comp_memLp' hC))
  have hTraction : MemLp (fun t => tangential p k (surface (c t)) (formPhysicalHeight p k (C t))) 2
      (timeMeasure a b) :=
    bilinear_memLp ((tangential p k).bilinearComp surface (ContinuousLinearMap.id ℝ _))
      (formPhysicalHeight p k) measurable bounded hC
  have hrR : MemLp (fun t => (actualResidual p k (f t) (C t) (dC t) +
      tangential p k (surface (c t)) (formPhysicalHeight p k (C t))).comp (poloidalV p k)) 2
      (timeMeasure a b) :=
    ((ContinuousLinearMap.compL ℝ (V p k) (V p k) ℝ).flip (poloidalV p k)).comp_memLp'
      (hResidual.add hTraction)
  have hhD : MemLp (fun t => driftChannel p k (c t) (C t)) 2 (timeMeasure a b) :=
    (InnerProductSpace.toDual ℝ (H p k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (bilinear_memLp (driftVolume p k) (stateInclusion p k) measurable bounded hC)
  have hE : MemLp (u - C) 2 (timeMeasure a b) := hu.sub hC
  have he : MemLp (fun t => poloidalW p k ((u - C) t)) 2 (timeMeasure a b) :=
    (poloidalW p k).comp_memLp' hE
  have hForcing : MemLp (fun t => actualResidual p k (f t) (C t) (dC t) +
      driftLoad p k (c t) (C t) + driftLoad p k (c t) ((u - C) t) + τ t) 2 (timeMeasure a b) :=
    ((hResidual.add (bilinear_memLp (driftLoad p k) (ContinuousLinearMap.id ℝ _) measurable
      bounded hC)).add (driftLoad_memLp p k measurable bounded hE)).add hτ
  have projected := weak_derivative_poloidal p k hE
    (coupledDerivative_memL2 p k a b _ _ _ hE hForcing hζ)
    (drift_error_derivative p k ordered C dC measurable bounded hu hf hτ weak derivative
      continuousDC)
  have reduced : (fun t => poloidalRestrict p k (coupledDerivative p k (u - C)
      (fun t => actualResidual p k (f t) (C t) (dC t) + driftLoad p k (c t) (C t) +
        driftLoad p k (c t) ((u - C) t) + τ t)
      (fun t => kinematicDiscrepancy p k (C t) (dC t)) t)) =ᵐ[timeMeasure a b]
      coupledDerivative p k (fun t => poloidalW p k ((u - C) t))
        (portForcing p k
          (fun t => (actualResidual p k (f t) (C t) (dC t) +
            tangential p k (surface (c t)) (formPhysicalHeight p k (C t))).comp (poloidalV p k))
          (fun t => driftChannel p k (c t) (C t))
          (fun t => driftLoad p k (c t) (poloidalW p k ((u - C) t))))
        (fun t => kinematicDiscrepancy p k (C t) (dC t)) := by
    filter_upwards [transverse] with t zero
    have forcing : (actualResidual p k (f t) (C t) (dC t) + driftLoad p k (c t) (C t) +
        driftLoad p k (c t) ((u - C) t) + τ t).comp (poloidalV p k) =
        portForcing p k
          (fun t => (actualResidual p k (f t) (C t) (dC t) +
            tangential p k (surface (c t)) (formPhysicalHeight p k (C t))).comp (poloidalV p k))
          (fun t => driftChannel p k (c t) (C t))
          (fun t => driftLoad p k (c t) (poloidalW p k ((u - C) t))) t := by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp,
        zero, add_zero, driftLoad_poloidal_closed p k (c t) ((u - C) t),
        driftLoad_split p k (c t) (C t), ContinuousLinearMap.add_comp, kineticLoad_poloidalV,
        driftChannel_poloidalH]
      simp only [portForcing, ContinuousLinearMap.add_comp]
      abel
    rw [coupledDerivative_poloidal]
    simp only [coupledDerivative, forcing]
  obtain ⟨U, continuousTube, aeTube, tube, unique⟩ := dissipative_port_weak_stability p k ordered
    spare integrableκ rate _ _ _ _ _ he hrR hhD (driftLoad_memLp p k measurable bounded he) hζ
    (port _) (weak_derivative_congr_ae p k projected reduced)
  set Q : ℝ → X p k := fun t => poloidalX p k (Uu t - stateInclusion p k (C t)) with hQ
  have continuousQ : ContinuousOn Q (Icc a b) :=
    (poloidalX p k).continuous.comp_continuousOn
      (continuousU.sub ((stateInclusion p k).continuous.comp continuousC).continuousOn)
  have aeQ : Q =ᵐ[timeMeasure a b] fun t => stateInclusion p k (poloidalW p k ((u - C) t)) := by
    filter_upwards [aeU] with t ht
    simp only [Q, ht, Pi.sub_apply, map_sub, stateInclusion_poloidalW]
  have same := unique Q continuousQ aeQ
  intro s hs t ht order
  have finish : ‖Q t‖ = ‖U t‖ := by rw [same ht]
  have start : ‖Q s‖ = ‖U s‖ := by rw [same hs]
  change ‖Q t‖ ≤ _
  rw [finish, start]
  exact tube s hs t ht order

/-- The height error is read from the poloidal error: `‖η‖ ≤ ‖x‖ / √R`. -/
theorem poloidal_height_le (p : Point) (k : Frequency) (x : X p k) (C : W p k) :
    ‖physicalHeight p k x - formPhysicalHeight p k C‖ ≤
      (heightScale p k)⁻¹ * ‖poloidalX p k (x - stateInclusion p k C)‖ := by
  have height : physicalHeight p k x - formPhysicalHeight p k C =
      physicalHeight p k (poloidalX p k (x - stateInclusion p k C)) := by
    rw [physicalHeight_poloidalX, map_sub]
    rfl
  rw [height]
  change ‖(heightScale p k)⁻¹ • heightEnergy p k _‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (heightScale_pos p k))]
  exact mul_le_mul_of_nonneg_left (heightEnergy_norm p k _) (inv_pos.2 (heightScale_pos p k)).le

/-- Height tube over the drift layer, through the poloidal error of a smooth reference. `κ`
dominates the drift rate almost everywhere on the cell and `ε = e1 (1 + θ) + e2 < 1`. The
residual is the reference's against the background plus the tangential traction of the drift
on the reference, tested on poloidal forms; the kinetic channel is the drift on the reference;
the kinematic discrepancy enters as in `dissipative_port_weak_stability`. -/
theorem drift_height_tube (p : Point) (k : Frequency) {a b Cc e1 e2 θ : ℝ} (ordered : a < b)
    (weight : 0 < e1) (split : 0 < θ) (share : 0 < e2) (spare : e1 * (1 + θ) + e2 < 1)
    {κ : ℝ → ℝ} (integrableκ : Integrable κ (timeMeasure a b)) (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    {c : ℝ → DriftCoefficients} {speed : ℝ → ℝ → ℝ} {f τ : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} (Uu : ℝ → X p k) (C dC : ℝ → W p k)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (profile : ∀ᵐ t ∂timeMeasure a b, SpeedOf p (shear (c t)) (speed t))
    (larger : ∀ᵐ t ∂timeMeasure a b, driftRate p k e1 e2 θ (c t) (speed t) ≤ κ t)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0)
    (continuousU : ContinuousOn Uu (Icc a b))
    (aeU : Uu =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖physicalHeight p k (Uu t) - formPhysicalHeight p k (C t)‖ ≤ (heightScale p k)⁻¹ *
        (Real.exp (∫ x in s..t, κ x) *
          (Real.sqrt (‖poloidalX p k (Uu s - stateInclusion p k (C s))‖ ^ 2 +
              (1 / (2 * (1 - (e1 * (1 + θ) + e2)))) * ∫ x in s..t,
                ‖(actualResidual p k (f x) (C x) (dC x) + tangential p k (surface (c x))
                  (formPhysicalHeight p k (C x))).comp (poloidalV p k)‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(∫ y in s..x, κ y)) *
              (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
                ‖driftChannel p k (c x) (C x)‖))) := by
  intro s hs t ht order
  have tube := drift_poloidal_tube p k ordered spare integrableκ rate Uu C dC measurable bounded
    (fun _ => dissipative_rate_mono p k (drift_port_bound p k weight split share profile) larger)
    hu hf hτ weak transverse continuousU aeU derivative continuousDC s hs t ht order
  exact (poloidal_height_le p k (Uu t) (C t)).trans
    (mul_le_mul_of_nonneg_left tube (inv_pos.2 (heightScale_pos p k)).le)

/-- Height tube over the drift layer under any main bound almost everywhere on the cell: share
`ε` of the dissipation and coefficient `κm` on the poloidal kinetic energy, with `κ` dominating
the supplied rate and `ε + e2 < 1`. -/
theorem drift_height_tube_of_main (p : Point) (k : Frequency) {a b Cc ε e2 : ℝ} (ordered : a < b)
    (fraction : 0 ≤ ε) (share : 0 < e2) (spare : ε + e2 < 1)
    {κm κ : ℝ → ℝ} (rateM : ∀ t ∈ Icc a b, 0 ≤ κm t)
    (integrableκ : Integrable κ (timeMeasure a b)) (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    {c : ℝ → DriftCoefficients} {f τ : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} (Uu : ℝ → X p k) (C dC : ℝ → W p k)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (main : ∀ᵐ t ∂timeMeasure a b, MainBound p k (shear (c t)) ε (κm t))
    (larger : ∀ᵐ t ∂timeMeasure a b, suppliedRate p k e2 (κm t) (c t) ≤ κ t)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0)
    (continuousU : ContinuousOn Uu (Icc a b))
    (aeU : Uu =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖physicalHeight p k (Uu t) - formPhysicalHeight p k (C t)‖ ≤ (heightScale p k)⁻¹ *
        (Real.exp (∫ x in s..t, κ x) *
          (Real.sqrt (‖poloidalX p k (Uu s - stateInclusion p k (C s))‖ ^ 2 +
              (1 / (2 * (1 - (ε + e2)))) * ∫ x in s..t,
                ‖(actualResidual p k (f x) (C x) (dC x) + tangential p k (surface (c x))
                  (formPhysicalHeight p k (C x))).comp (poloidalV p k)‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(∫ y in s..x, κ y)) *
              (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
                ‖driftChannel p k (c x) (C x)‖))) := by
  intro s hs t ht order
  have tube := drift_poloidal_tube p k ordered spare integrableκ rate Uu C dC measurable bounded
    (fun _ => dissipative_rate_mono p k (drift_port_bound_of_main p k fraction share rateM main)
      larger)
    hu hf hτ weak transverse continuousU aeU derivative continuousDC s hs t ht order
  exact (poloidal_height_le p k (Uu t) (C t)).trans
    (mul_le_mul_of_nonneg_left tube (inv_pos.2 (heightScale_pos p k)).le)

/-- Crosswind: with no along-wind wavenumber the height over the drift layer is the height of
the background problem, exactly. -/
theorem drift_crosswind_height (p : Point) (k : Frequency) (crosswind : k.wavevector 0 = 0)
    {a b Cc : ℝ} (ordered : a < b) {c : ℝ → DriftCoefficients}
    {f τ : ℝ → StrongDual ℝ (V p k)} {u u₀ : ℝ → W p k} (U U₀ : ℝ → X p k)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (hf : MemLp f 2 (timeMeasure a b)) (hτ : MemLp τ 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hu₀ : MemLp u₀ 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + driftLoad p k (c t) (u t) + τ t) u))
    (weak₀ : HasWeakTimeDerivative p k a b u₀ (evolutionRhs p k f u₀))
    (transverse : ∀ᵐ t ∂timeMeasure a b, (τ t).comp (poloidalV p k) = 0)
    (continuousU : ContinuousOn U (Icc a b)) (continuousU₀ : ContinuousOn U₀ (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeU₀ : U₀ =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u₀ t))
    (initial : U a = U₀ a) :
    ∀ t ∈ Icc a b, physicalHeight p k (U t) = physicalHeight p k (U₀ t) := by
  have load : (fun t => f t + driftLoad p k (c t) (u t) + τ t) =
      f + fun t => driftLoad p k (c t) (u t) + τ t := by
    funext t
    simp only [Pi.add_apply, add_assoc]
  rw [load] at weak
  have hg : MemLp (fun t => driftLoad p k (c t) (u t) + τ t) 2 (timeMeasure a b) :=
    (driftLoad_memLp p k measurable bounded hu).add hτ
  have poloidal : ∀ᵐ t ∂timeMeasure a b,
      (driftLoad p k (c t) (u t) + τ t).comp (poloidalV p k) = 0 := by
    filter_upwards [transverse] with t zero
    rw [ContinuousLinearMap.add_comp, zero, driftLoad_crosswind p k crosswind]
    simp
  intro t ht
  exact (transverse_forcing_height p k ordered U U₀ hf hg hu hu₀ weak weak₀ continuousU
    continuousU₀ aeU aeU₀ poloidal initial t ht).1

end

end Navier.Semantics.DriftTube

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftTube.bilinear_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.bilinear_memLp

/-- info: 'Navier.Semantics.DriftTube.driftChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.driftChannel

/-- info: 'Navier.Semantics.DriftTube.driftLoad_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.driftLoad_split

/-- info: 'Navier.Semantics.DriftTube.driftChannel_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.driftChannel_norm

/-- info: 'Navier.Semantics.DriftTube.driftChannel_poloidalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.driftChannel_poloidalH

/-- info: 'Navier.Semantics.DriftTube.kineticLoad_poloidalV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.kineticLoad_poloidalV

/-- info: 'Navier.Semantics.DriftTube.coupledDerivative_poloidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.coupledDerivative_poloidal

/-- info: 'Navier.Semantics.DriftTube.drift_error_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.drift_error_derivative

/-- info: 'Navier.Semantics.DriftTube.drift_poloidal_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.drift_poloidal_tube

/-- info: 'Navier.Semantics.DriftTube.poloidal_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.poloidal_height_le

/-- info: 'Navier.Semantics.DriftTube.drift_height_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.drift_height_tube

/-- info: 'Navier.Semantics.DriftTube.drift_height_tube_of_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.drift_height_tube_of_main

/-- info: 'Navier.Semantics.DriftTube.drift_crosswind_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftTube.drift_crosswind_height
