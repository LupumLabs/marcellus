import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Convection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The two unknown wet stages and their linearization in one fixed energy norm. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage

open ReciprocalGraph (EnergyState Metric inverseTableau inverseTableau_source)
open NonlinearWetStage (WeightedStages weightRoot weightRoot_pos weight_pos)
open NavierReciprocalGraphDecisionSource (inverseCoefficient weight weight_words)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z
local notation "Raw" => (Fin 2 → Z)

/-- Fixed primal and dual coordinate factors. Exact dyadic factors may
be used for the witnessed norm, with a separate comparison to energy. -/
structure StageMetric (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  metric : Metric V H
  stageFactor : Fin 2 → ℝ
  stageFactor_pos : ∀ j, 0 < stageFactor j

def StageMetric.reference (metric : Metric V H) : StageMetric V H :=
  ⟨metric, weightRoot, weightRoot_pos⟩

/-- Every stage uses its own graph in all four spatial operators. The
stiffness law, prior state, duration and prescribed wind are fixed. -/
structure System (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  duration : ℝ
  source : EnergyState V H
  wind : Fin 2 → V
  stiffness : H →L[ℝ] H
  mass : H → V →L[ℝ] V
  strain : H → V →L[ℝ] V
  trace : H → V →L[ℝ] H
  convection : H → V →L[ℝ] V →L[ℝ] V

namespace System

variable (s : System V H)

/-- Raw momentum followed by the projected kinematic row. The temporal
difference has already absorbed the factor of physical duration. -/
def rawRow (z : Raw) (j : Fin 2) : V × H :=
  let a := inverseTableau (fun k => z k - s.source) j
  let v := (z j).fst
  let h := (z j).snd
  (s.mass h a.fst + s.duration •
      (s.strain h v + (s.trace h).adjoint (s.stiffness h) + s.convection h v v - s.wind j),
    a.snd - s.duration • s.trace h v)

omit [CompleteSpace V] [CompleteSpace H] in
/-- The weighted Radau update of the duration-scaled rates is exactly
the last state, also when the spatial operators change between stages. -/
theorem radau_endpoint (source : Z) (z : Raw) :
    source + (∑ j, weight j • inverseTableau (fun k => z k - source) j) = z 1 := by
  rw [Fin.sum_univ_two, weight_words.1, weight_words.2]
  simp [inverseTableau]
  module

def stageCoordinates (σ : StageMetric V H) (z : Raw) : X :=
  WithLp.toLp 2 (fun j => σ.stageFactor j • σ.metric.state (z j))

def rawStages (σ : StageMetric V H) (x : X) : Raw :=
  fun j => σ.metric.unscale ((σ.stageFactor j)⁻¹ • x j)

omit [CompleteSpace V] [CompleteSpace H] in
@[simp] theorem stageCoordinates_rawStages (σ : StageMetric V H) (x : X) :
    stageCoordinates σ (rawStages σ x) = x := by
  apply PiLp.ext
  intro j
  change σ.stageFactor j • σ.metric.state
    (σ.metric.unscale ((σ.stageFactor j)⁻¹ • x j)) = x j
  rw [Metric.state_unscale, smul_smul, mul_inv_cancel₀ (σ.stageFactor_pos j).ne', one_smul]

omit [CompleteSpace V] [CompleteSpace H] in
@[simp] theorem rawStages_stageCoordinates (σ : StageMetric V H) (z : Raw) :
    rawStages σ (stageCoordinates σ z) = z := by
  funext j
  change σ.metric.unscale ((σ.stageFactor j)⁻¹ •
    (σ.stageFactor j • σ.metric.state (z j))) = _
  rw [smul_smul, inv_mul_cancel₀ (σ.stageFactor_pos j).ne', one_smul]
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [Metric.state, Metric.unscale]

omit [CompleteSpace V] [CompleteSpace H] in
theorem stageCoordinates_norm_sq (σ : StageMetric V H) (z : Raw) :
    ‖stageCoordinates σ z‖ ^ 2 =
      ∑ j, (σ.stageFactor j) ^ 2 *
        (‖σ.metric.velocity (z j).fst‖ ^ 2 + ‖σ.metric.height (z j).snd‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [stageCoordinates, norm_smul, abs_of_pos (σ.stageFactor_pos _), mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, Metric.state]

/-- The exact reference coordinates use the incoming mass and physical
stiffness throughout the solve. Dyadic coordinates can be compared to
this one fixed energy norm. -/
theorem stageCoordinates_energy (σ : Metric V H) (z : Raw)
    (mass : σ.mass = s.mass s.source.snd) (stiffness : σ.stiffness = s.stiffness) :
    ‖stageCoordinates (.reference σ) z‖ ^ 2 = ∑ j, weight j *
      (inner ℝ (z j).fst (s.mass s.source.snd (z j).fst) +
       inner ℝ (z j).snd (s.stiffness (z j).snd)) := by
  rw [stageCoordinates_norm_sq, ← mass, ← stiffness]
  simp only [StageMetric.reference, weightRoot, Real.sq_sqrt (weight_pos _).le, Metric.mass, Metric.stiffness,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq]

def rowsToResidual (σ : StageMetric V H) : (Fin 2 → V × H) →L[ℝ] X :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Z)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      σ.stageFactor j • ((WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp
        ((σ.metric.dual.comp (ContinuousLinearMap.fst ℝ V H)).prod
          (σ.metric.height.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ V H)))).comp
          (ContinuousLinearMap.proj j))

omit [CompleteSpace H] in
theorem rowsToResidual_apply (σ : StageMetric V H) (r : Fin 2 → V × H) (j : Fin 2) :
    rowsToResidual σ r j = σ.stageFactor j • WithLp.toLp 2 (σ.metric.dual (r j).1, σ.metric.height (r j).2) := rfl

/-- Kinetic and height residuals use the dual velocity factor and the
primal height factor, respectively, with the same fixed stage scales. -/
def residual (σ : StageMetric V H) (x : X) : X := rowsToResidual σ (s.rawRow (rawStages σ x))

/-- In particular the reference factors give the reported sum of the
four Radau-weighted squared momentum and kinematic norms. -/
theorem residual_norm_sq (σ : StageMetric V H) (x : X) :
    ‖s.residual σ x‖ ^ 2 = ∑ j, (σ.stageFactor j) ^ 2 *
      σ.metric.normSquare (WithLp.toLp 2 (s.rawRow (rawStages σ x) j)) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residual, rowsToResidual_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (σ.stageFactor_pos j),
    mul_pow, ← Metric.riesz_norm_square]
  rfl

omit [CompleteSpace H] in
private theorem dual_injective (σ : StageMetric V H) : Function.Injective σ.metric.dual := by
  intro a b same
  apply ext_inner_left ℝ
  intro v
  have tested := congrArg (inner ℝ (σ.metric.velocity v)) same
  simpa [Metric.dual, ContinuousLinearMap.adjoint_inner_right] using tested

theorem residual_zero_iff (σ : StageMetric V H) (x : X) :
    s.residual σ x = 0 ↔ ∀ j, s.rawRow (rawStages σ x) j = 0 := by
  constructor
  · intro z j
    have r := congrArg (fun r : X => r j) z
    change rowsToResidual σ (s.rawRow (rawStages σ x)) j = 0 at r
    rw [rowsToResidual_apply] at r
    have each := (smul_eq_zero.mp r).resolve_left (σ.stageFactor_pos j).ne'
    apply Prod.ext
    · apply dual_injective σ
      simpa only [WithLp.toLp_fst, WithLp.zero_fst, Prod.fst_zero, map_zero] using congrArg WithLp.fst each
    · apply σ.metric.height.injective
      simpa only [WithLp.toLp_snd, WithLp.zero_snd, Prod.snd_zero, map_zero] using congrArg WithLp.snd each
  · intro every
    apply PiLp.ext
    intro j
    simp [residual, rowsToResidual_apply, every]

/-- Stage projection includes the inverse of the fixed state scale. -/
def velocityAt (σ : StageMetric V H) (j : Fin 2) : X →L[ℝ] V :=
  (σ.stageFactor j)⁻¹ • σ.metric.velocity.symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ V H).comp (PiLp.proj 2 (fun _ : Fin 2 => Z) j))

def heightAt (σ : StageMetric V H) (j : Fin 2) : X →L[ℝ] H :=
  (σ.stageFactor j)⁻¹ • σ.metric.height.symm.toContinuousLinearMap.comp
    ((WithLp.sndL 2 ℝ V H).comp (PiLp.proj 2 (fun _ : Fin 2 => Z) j))

omit [CompleteSpace V] [CompleteSpace H] in
@[simp] theorem velocityAt_apply (σ : StageMetric V H) (x : X) (j : Fin 2) :
    velocityAt σ j x = (rawStages σ x j).fst := by
  simp [velocityAt, rawStages, Metric.unscale]

omit [CompleteSpace V] [CompleteSpace H] in
@[simp] theorem heightAt_apply (σ : StageMetric V H) (x : X) (j : Fin 2) :
    heightAt σ j x = (rawStages σ x j).snd := by
  simp [heightAt, rawStages, Metric.unscale]

def velocityTime (σ : StageMetric V H) (j : Fin 2) : X →L[ℝ] V :=
  ∑ k, inverseCoefficient j k • velocityAt σ k

def heightTime (σ : StageMetric V H) (j : Fin 2) : X →L[ℝ] H :=
  ∑ k, inverseCoefficient j k • heightAt σ k

def velocityDelta (σ : StageMetric V H) (j : Fin 2) (x : X) : V :=
  velocityTime σ j x - ∑ k, inverseCoefficient j k • s.source.fst

def heightDelta (σ : StageMetric V H) (j : Fin 2) (x : X) : H :=
  heightTime σ j x - ∑ k, inverseCoefficient j k • s.source.snd

omit [CompleteSpace V] [CompleteSpace H] in
theorem velocityDelta_eq (σ : StageMetric V H) (j : Fin 2) (x : X) :
    s.velocityDelta σ j x = (inverseTableau (fun k => rawStages σ x k - s.source) j).fst := by
  simp [velocityDelta, velocityTime, inverseTableau_source, Fin.sum_univ_two, smul_sub, Finset.sum_sub_distrib]

omit [CompleteSpace V] [CompleteSpace H] in
theorem heightDelta_eq (σ : StageMetric V H) (j : Fin 2) (x : X) :
    s.heightDelta σ j x = (inverseTableau (fun k => rawStages σ x k - s.source) j).snd := by
  simp [heightDelta, heightTime, inverseTableau_source, Fin.sum_univ_two, smul_sub, Finset.sum_sub_distrib]

private def adjointMap : (V →L[ℝ] H) →L[ℝ] (H →L[ℝ] V) where
  toFun f := f.adjoint
  map_add' a b := map_add ContinuousLinearMap.adjoint a b
  map_smul' c f := by simp
  cont := ContinuousLinearMap.adjoint.continuous

/-- Shape derivatives are in the unscaled height coordinates.
The operators are the actual graph-dependent matrices and bilinear load. -/
structure ShapeAt (h : H) where
  dMass : H →L[ℝ] V →L[ℝ] V
  dStrain : H →L[ℝ] V →L[ℝ] V
  dTrace : H →L[ℝ] V →L[ℝ] H
  dConvection : H →L[ℝ] V →L[ℝ] V →L[ℝ] V
  massDeriv : HasFDerivAt s.mass dMass h
  strainDeriv : HasFDerivAt s.strain dStrain h
  traceDeriv : HasFDerivAt s.trace dTrace h
  convectionDeriv : HasFDerivAt s.convection dConvection h

def momentumJacobian (σ : StageMetric V H) (x : X) (j : Fin 2)
    (shape : s.ShapeAt (heightAt σ j x)) : X →L[ℝ] V :=
  let u := velocityAt σ j
  let h := heightAt σ j
  let a := s.velocityDelta σ j x
  let M := s.mass (h x)
  let K := s.strain (h x)
  let B := s.trace (h x)
  let G := s.convection (h x)
  let dG := (G.comp u + (shape.dConvection.comp h).flip (u x))
  M.comp (velocityTime σ j) + (shape.dMass.comp h).flip a +
    s.duration •
      ((K.comp u + (shape.dStrain.comp h).flip (u x)) +
        (B.adjoint.comp (s.stiffness.comp h) +
          (adjointMap.comp (shape.dTrace.comp h)).flip (s.stiffness (h x))) +
        ((G (u x)).comp u + dG.flip (u x)))

def kinematicJacobian (σ : StageMetric V H) (x : X) (j : Fin 2)
    (shape : s.ShapeAt (heightAt σ j x)) : X →L[ℝ] H :=
  heightTime σ j - s.duration •
    ((s.trace (heightAt σ j x)).comp (velocityAt σ j) +
      (shape.dTrace.comp (heightAt σ j)).flip (velocityAt σ j x))

def jacobian (σ : StageMetric V H) (x : X) (shape : ∀ j, s.ShapeAt (heightAt σ j x)) : X →L[ℝ] X :=
  (rowsToResidual σ).comp (ContinuousLinearMap.pi fun j =>
    (s.momentumJacobian σ x j (shape j)).prod (s.kinematicJacobian σ x j (shape j)))

/-- The Frechet derivative includes the product of the mass shape derivative
and the full inverse-tableau velocity difference at that stage. -/
theorem residual_hasFDerivAt (σ : StageMetric V H) (x : X) (shape : ∀ j, s.ShapeAt (heightAt σ j x)) :
    HasFDerivAt (s.residual σ) (s.jacobian σ x shape) x := by
  apply (rowsToResidual σ).hasFDerivAt.comp
  apply hasFDerivAt_pi.mpr
  intro j
  let u := velocityAt σ j
  let h := heightAt σ j
  have uDeriv := u.hasFDerivAt (x := x)
  have hDeriv := h.hasFDerivAt (x := x)
  have aDeriv : HasFDerivAt (s.velocityDelta σ j) (velocityTime σ j) x :=
    (velocityTime σ j).hasFDerivAt.sub_const _
  have bDeriv : HasFDerivAt (s.heightDelta σ j) (heightTime σ j) x :=
    (heightTime σ j).hasFDerivAt.sub_const _
  have M := (shape j).massDeriv.comp x hDeriv
  have K := (shape j).strainDeriv.comp x hDeriv
  have B := (shape j).traceDeriv.comp x hDeriv
  have G0 : HasFDerivAt s.convection (shape j).dConvection (h x) := (shape j).convectionDeriv
  have G := HasFDerivAt.comp (G := V →L[ℝ] V →L[ℝ] V) x G0 hDeriv
  have adj := adjointMap.hasFDerivAt.comp x B
  have stiff := s.stiffness.hasFDerivAt.comp x hDeriv
  have mom := (M.clm_apply aDeriv).add
    ((((K.clm_apply uDeriv).add (adj.clm_apply stiff)).add ((G.clm_apply uDeriv).clm_apply uDeriv)).sub_const
      (s.wind j) |>.const_smul s.duration)
  have kin := bDeriv.sub ((B.clm_apply uDeriv).const_smul s.duration)
  simpa [rawRow, u, h, Function.comp_def, adjointMap, velocityDelta_eq, heightDelta_eq,
    momentumJacobian, kinematicJacobian] using mom.prodMk kin

/-- The linear passive rows are assembled on the two *different* frozen
candidate charts. The four pullback/scaling maps remain fixed. -/
def frozenPassive (σ : StageMetric V H) (center : X) : X →L[ℝ] X :=
  (rowsToResidual σ).comp (ContinuousLinearMap.pi fun j =>
    let u := velocityAt σ j
    let h := heightAt σ j
    let K := s.strain (h center)
    let B := s.trace (h center)
    let mom := (s.mass (h center)).comp (velocityTime σ j) +
      s.duration • (K.comp u + B.adjoint.comp (s.stiffness.comp h))
    let kin := heightTime σ j - s.duration • B.comp u
    mom.prod kin)

/-- The Jacobian remainder is stage-local. The shape derivative of mass
multiplies the base inverse-tableau velocity row, including the source. -/
theorem jacobian_sub_frozen_action (σ : StageMetric V H) (center direction : X)
    (shape : ∀ j, s.ShapeAt (heightAt σ j center)) (j : Fin 2) :
    let v := velocityAt σ j center
    let h := heightAt σ j center
    let dv := velocityAt σ j direction
    let dh := heightAt σ j direction
    let d := shape j
    let f := d.dMass dh (s.velocityDelta σ j center) + s.duration •
      (d.dStrain dh v + (d.dTrace dh).adjoint (s.stiffness h) +
        s.convection h v dv + s.convection h dv v + d.dConvection dh v v)
    let g := -s.duration • d.dTrace dh v
    (s.jacobian σ center shape - s.frozenPassive σ center) direction j =
      σ.stageFactor j • WithLp.toLp 2 (σ.metric.dual f, σ.metric.height g) := by
  dsimp only
  simp only [sub_apply, PiLp.sub_apply, jacobian, frozenPassive,
    ContinuousLinearMap.comp_apply, rowsToResidual_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.prod_apply, momentumJacobian, kinematicJacobian,
    add_apply, ContinuousLinearMap.flip_apply, smul_apply,
    adjointMap]
  rw [← smul_sub]
  congr 1
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp only [WithLp.ofLp_fst, WithLp.sub_fst, WithLp.toLp_fst, ← map_sub]
    congr 1
    module
  · simp only [WithLp.ofLp_snd, WithLp.sub_snd, WithLp.toLp_snd, ← map_sub]
    congr 1
    module

end System

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage
