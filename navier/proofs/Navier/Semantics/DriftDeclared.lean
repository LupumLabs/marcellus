import Navier.Semantics.DriftAllowanceBound

/-! Height tube over the wind-drift layer against a declared kinetic load.

A reference that already carries the drift is measured against the background `f` plus a
declared kinetic load `λ ∈ H`, the stepper's representer of the drift on the reference. A kinetic
load acts on the form domain as its mass dual (`kineticLoad_eq_massDual`), so the residual against
`f + massDual λ` is the residual against `f` plus `kineticLoad λ` (`actualResidual_declared`).
The drift on the reference splits as before into its tangential traction and its kinetic channel;
the declared load moves into the residual and the kinetic channel keeps only the mismatch
`driftChannel - λ` (`driftLoad_declared`). Tested on poloidal forms the mismatch is
`driftChannel - poloidalH λ` (`declared_poloidal`). The tube is `drift_poloidal_tube` with these
two channels (`drift_declared_tube`); at `λ = 0` it is `drift_poloidal_tube`
(`drift_poloidal_tube_of_declared`).

With surrogate coefficients `c̃` the channel is linear in the coefficients
(`driftChannel_sub_coefficients`), so the mismatch is at most the channel of `c - c̃` plus the
projection remainder `‖driftChannel c̃ C - λ‖` (`declared_mismatch_le`), and the layer words of the
difference bound the first (`declared_mismatch_le_layer`). -/

namespace Navier.Semantics.DriftDeclared

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction FreeSurfaceModeCrosswind
open FreeSurfaceModeKineticTrace FreeSurfaceModalCandidateStability FreeSurfaceModalPortStability
open FreeSurfaceModeDissipativePort DriftLoad DriftPort DriftTube DriftAllowanceBound
open Navier.FreeSurface.PiecewiseCharge.ModalCandidate (actualResidual kinematicDiscrepancy massDual
  massDualMap continuous_time_memLp)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The declared load -/

section Declared

variable (p : Point) (k : Frequency)

/-- A kinetic load acts on the form domain as its mass dual. -/
theorem kineticLoad_eq_massDual (z : H p k) : kineticLoad p k z = massDual p k z := rfl

/-- The zero kinetic load has zero mass dual. -/
theorem massDual_zero : massDual p k 0 = 0 := by
  rw [← kineticLoad_eq_massDual, map_zero]

/-- Against the load plus a declared kinetic load the residual gains that load. -/
theorem actualResidual_declared (f : StrongDual ℝ (V p k)) (z : H p k) (C dC : W p k) :
    actualResidual p k (f + massDual p k z) C dC =
      actualResidual p k f C dC + kineticLoad p k z := by
  rw [kineticLoad_eq_massDual]
  unfold actualResidual
  abel

/-- **The drift against a declared load.** The residual against `f` plus the drift on the
reference is the residual against `f + massDual λ`, the tangential traction and the kinetic load
of the mismatch `driftChannel - λ`. -/
theorem driftLoad_declared (c : DriftCoefficients) (f : StrongDual ℝ (V p k)) (z : H p k)
    (C dC : W p k) :
    actualResidual p k f C dC + driftLoad p k c C =
      actualResidual p k (f + massDual p k z) C dC +
        tangential p k (surface c) (formPhysicalHeight p k C) +
        kineticLoad p k (driftChannel p k c C - z) := by
  rw [actualResidual_declared, driftLoad_split, map_sub]
  abel

/-- On the poloidal sector the mismatch is `driftChannel - poloidalH λ`. -/
theorem declared_poloidal (c : DriftCoefficients) (C : W p k) (z : H p k) :
    poloidalH p k (driftChannel p k c C - z) = driftChannel p k c C - poloidalH p k z := by
  rw [map_sub, driftChannel_poloidalH]

/-- The poloidal projection of the kinetic space is a contraction. -/
theorem poloidalH_norm_le (z : H p k) : ‖poloidalH p k z‖ ≤ ‖z‖ := by
  have sectors := H_inner_split p k z z
  simp only [real_inner_self_eq_norm_sq] at sectors
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by nlinarith [sq_nonneg ‖transverseH p k z‖])

end Declared

/-! ### The tube -/

/-- **Poloidal error tube against a declared kinetic load.** As `drift_poloidal_tube`, with a
square integrable declared load `λ`: the residual is the reference's against `f + massDual λ`
plus the tangential traction of the drift on the reference, and the kinetic channel is the
mismatch `driftChannel - poloidalH λ`. -/
theorem drift_declared_tube (p : Point) (k : Frequency) {a b Cc ε : ℝ} (ordered : a < b)
    (spare : ε < 1) {κ : ℝ → ℝ} (integrableκ : Integrable κ (timeMeasure a b))
    (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    {c : ℝ → DriftCoefficients} {f τ : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} (Uu : ℝ → X p k) (C dC : ℝ → W p k) (lam : ℝ → H p k)
    (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (port : ∀ e : ℝ → W p k,
      DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e ε κ a b)
    (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hτ : MemLp τ 2 (timeMeasure a b)) (hlam : MemLp lam 2 (timeMeasure a b))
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
                ‖(actualResidual p k (f x + massDual p k (lam x)) (C x) (dC x) +
                  tangential p k (surface (c x)) (formPhysicalHeight p k (C x))).comp
                    (poloidalV p k)‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(∫ y in s..x, κ y)) *
              (‖physicalKinematicInsert p k (kinematicDiscrepancy p k (C x) (dC x))‖ +
                ‖driftChannel p k (c x) (C x) - poloidalH p k (lam x)‖)) := by
  have continuousC : Continuous C :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have hDC : MemLp dC 2 (timeMeasure a b) := continuous_time_memLp continuousDC
  have hζ : MemLp (fun t => kinematicDiscrepancy p k (C t) (dC t)) 2 (timeMeasure a b) :=
    continuous_time_memLp (((formPhysicalHeight p k).continuous.comp continuousDC).sub
      ((normalTrace p k).continuous.comp ((inclusion p k).continuous.comp
        ((formVelocity p k).continuous.comp continuousC))))
  have hDual : MemLp (fun t => massDual p k (lam t)) 2 (timeMeasure a b) :=
    (massDualMap p k).comp_memLp' hlam
  have hResidual : MemLp (fun t => actualResidual p k (f t) (C t) (dC t)) 2 (timeMeasure a b) :=
    ((hf.sub ((massDualMap p k).comp_memLp'
      ((inclusion p k).comp_memLp' ((formVelocity p k).comp_memLp' hDC)))).sub
        ((innerSL ℝ).comp_memLp' ((formVelocity p k).comp_memLp' hC))).sub
      ((normalLoad p k).comp_memLp' ((restoringWeight p k • formPhysicalHeight p k).comp_memLp' hC))
  have hDeclared : MemLp (fun t => actualResidual p k (f t + massDual p k (lam t)) (C t) (dC t)) 2
      (timeMeasure a b) :=
    (((hf.add hDual).sub ((massDualMap p k).comp_memLp'
      ((inclusion p k).comp_memLp' ((formVelocity p k).comp_memLp' hDC)))).sub
        ((innerSL ℝ).comp_memLp' ((formVelocity p k).comp_memLp' hC))).sub
      ((normalLoad p k).comp_memLp' ((restoringWeight p k • formPhysicalHeight p k).comp_memLp' hC))
  have hTraction : MemLp (fun t => tangential p k (surface (c t)) (formPhysicalHeight p k (C t))) 2
      (timeMeasure a b) :=
    bilinear_memLp ((tangential p k).bilinearComp surface (ContinuousLinearMap.id ℝ _))
      (formPhysicalHeight p k) measurable bounded hC
  have hrR : MemLp (fun t => (actualResidual p k (f t + massDual p k (lam t)) (C t) (dC t) +
      tangential p k (surface (c t)) (formPhysicalHeight p k (C t))).comp (poloidalV p k)) 2
      (timeMeasure a b) :=
    ((ContinuousLinearMap.compL ℝ (V p k) (V p k) ℝ).flip (poloidalV p k)).comp_memLp'
      (hDeclared.add hTraction)
  have hhD : MemLp (fun t => driftChannel p k (c t) (C t)) 2 (timeMeasure a b) :=
    (InnerProductSpace.toDual ℝ (H p k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (bilinear_memLp (driftVolume p k) (stateInclusion p k) measurable bounded hC)
  have hz : MemLp (fun t => driftChannel p k (c t) (C t) - poloidalH p k (lam t)) 2
      (timeMeasure a b) :=
    hhD.sub ((poloidalH p k).comp_memLp' hlam)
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
          (fun t => (actualResidual p k (f t + massDual p k (lam t)) (C t) (dC t) +
            tangential p k (surface (c t)) (formPhysicalHeight p k (C t))).comp (poloidalV p k))
          (fun t => driftChannel p k (c t) (C t) - poloidalH p k (lam t))
          (fun t => driftLoad p k (c t) (poloidalW p k ((u - C) t))))
        (fun t => kinematicDiscrepancy p k (C t) (dC t)) := by
    filter_upwards [transverse] with t zero
    have forcing : (actualResidual p k (f t) (C t) (dC t) + driftLoad p k (c t) (C t) +
        driftLoad p k (c t) ((u - C) t) + τ t).comp (poloidalV p k) =
        portForcing p k
          (fun t => (actualResidual p k (f t + massDual p k (lam t)) (C t) (dC t) +
            tangential p k (surface (c t)) (formPhysicalHeight p k (C t))).comp (poloidalV p k))
          (fun t => driftChannel p k (c t) (C t) - poloidalH p k (lam t))
          (fun t => driftLoad p k (c t) (poloidalW p k ((u - C) t))) t := by
      rw [driftLoad_declared p k (c t) (f t) (lam t) (C t) (dC t), ContinuousLinearMap.add_comp,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp,
        zero, add_zero, driftLoad_poloidal_closed p k (c t) ((u - C) t), kineticLoad_poloidalV,
        declared_poloidal]
      simp only [portForcing, ContinuousLinearMap.add_comp]
    rw [coupledDerivative_poloidal]
    simp only [coupledDerivative, forcing]
  obtain ⟨U, continuousTube, aeTube, tube, unique⟩ := dissipative_port_weak_stability p k ordered
    spare integrableκ rate _ _ _ _ _ he hrR hz (driftLoad_memLp p k measurable bounded he) hζ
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

/-- **No declared load.** At `λ = 0` the declared tube is `drift_poloidal_tube`. -/
theorem drift_poloidal_tube_of_declared (p : Point) (k : Frequency) {a b Cc ε : ℝ}
    (ordered : a < b) (spare : ε < 1) {κ : ℝ → ℝ} (integrableκ : Integrable κ (timeMeasure a b))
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
  intro s hs t ht order
  have tube := drift_declared_tube p k ordered spare integrableκ rate Uu C dC (fun _ => 0)
    measurable bounded port hu hf hτ (memLp_const 0) weak transverse continuousU aeU derivative
    continuousDC s hs t ht order
  simpa only [massDual_zero, add_zero, map_zero, sub_zero] using tube

/-! ### The mismatch -/

section Mismatch

variable (p : Point) (k : Frequency)

/-- The kinetic channel is linear in the coefficients. -/
theorem driftChannel_sub_coefficients (c c' : DriftCoefficients) (C : W p k) :
    driftChannel p k (c - c') C = driftChannel p k c C - driftChannel p k c' C := by
  unfold driftChannel
  rw [map_sub]
  exact map_sub _ _ _

/-- **The mismatch with surrogate coefficients.** For surrogate coefficients `c̃` and any declared
load `λ`, the mismatch is at most the channel of `c - c̃` plus the projection remainder
`‖driftChannel c̃ C - λ‖`. -/
theorem declared_mismatch_le (c c' : DriftCoefficients) (C : W p k) (z : H p k) :
    ‖driftChannel p k c C - poloidalH p k z‖ ≤
      ‖driftChannel p k (c - c') C‖ + ‖driftChannel p k c' C - z‖ := by
  have split : driftChannel p k c C - poloidalH p k z =
      driftChannel p k (c - c') C + poloidalH p k (driftChannel p k c' C - z) := by
    rw [driftChannel_sub_coefficients, declared_poloidal]
    abel
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (poloidalH_norm_le p k _))

/-- **The mismatch from layer words of the difference.** With the coefficients `c - c̃` below the
layer words `w`, the mismatch is at most `layerBound` at the readers of `C` plus the projection
remainder. -/
theorem declared_mismatch_le_layer {c c' : DriftCoefficients} {w : LayerWords}
    (layer : LayerAt p k (c - c') w) (C : W p k) (z : H p k) :
    ‖driftChannel p k c C - poloidalH p k z‖ ≤
      layerBound p k w ‖topSlope p k C‖ ‖topValue p k C‖ ‖upperCurvature p k w.level C‖
        ‖curvature p k C‖ ‖formSlopes p k C‖ ‖formPhysicalHeight p k C‖ +
      ‖driftChannel p k c' C - z‖ :=
  (declared_mismatch_le p k c c' C z).trans
    (add_le_add (driftChannel_norm_le p k layer C) le_rfl)

end Mismatch

end

end Navier.Semantics.DriftDeclared

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftDeclared.kineticLoad_eq_massDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.kineticLoad_eq_massDual

/-- info: 'Navier.Semantics.DriftDeclared.massDual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.massDual_zero

/-- info: 'Navier.Semantics.DriftDeclared.actualResidual_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.actualResidual_declared

/-- info: 'Navier.Semantics.DriftDeclared.driftLoad_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.driftLoad_declared

/-- info: 'Navier.Semantics.DriftDeclared.declared_poloidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.declared_poloidal

/-- info: 'Navier.Semantics.DriftDeclared.poloidalH_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.poloidalH_norm_le

/-- info: 'Navier.Semantics.DriftDeclared.drift_declared_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.drift_declared_tube

/-- info: 'Navier.Semantics.DriftDeclared.drift_poloidal_tube_of_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.drift_poloidal_tube_of_declared

/-- info: 'Navier.Semantics.DriftDeclared.driftChannel_sub_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.driftChannel_sub_coefficients

/-- info: 'Navier.Semantics.DriftDeclared.declared_mismatch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.declared_mismatch_le

/-- info: 'Navier.Semantics.DriftDeclared.declared_mismatch_le_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDeclared.declared_mismatch_le_layer
