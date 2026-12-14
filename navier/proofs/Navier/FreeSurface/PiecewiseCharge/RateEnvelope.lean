import Navier.FreeSurface.PiecewiseCharge.RateCharge
import Navier.FreeSurface.PiecewiseCharge.EnergyHistory
import Navier.FreeSurface.PiecewiseCharge.TrajectoryEndpoints

/-! Baseline rate cell bound. The decoded reference, load, residual and
kinematic discrepancy of the rate cell are the physical time derivatives of
those of the cell, so the existing cell bound on the rate cell compares the
actual rate with the reference rate. The continuum premise, that the actual
rate solves the differentiated weak problem, is a hypothesis. -/

namespace Navier.FreeSurface.PiecewiseCharge.RateEnvelope

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem rateValid (c : CellData) (hc : c.Valid) : c.rate.Valid :=
  (CellData.rate_valid c).mpr hc

/-! Rate objects, typed on the point of the original cell. -/

def rateForm (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    W (point c hc) (frequency m) := form c.rate (rateValid c hc) m start t

def rateRate (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    W (point c hc) (frequency m) := rate c.rate (rateValid c hc) m start t

/-- The reference rate. -/
def rateState (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    X (point c hc) (frequency m) := state c.rate (rateValid c hc) m start t

/-- The rate load. -/
def rateLoad (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    StrongDual ℝ (V (point c hc) (frequency m)) := load c.rate (rateValid c hc) m start t

def rateResidual (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    StrongDual ℝ (V (point c hc) (frequency m)) :=
  ModalCandidate.residual c.rate (rateValid c hc) m start (load c.rate (rateValid c hc) m start) t

def rateDiscrepancy (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) : PhaseVector :=
  discrepancy c.rate (rateValid c hc) m start t

@[simp] theorem block_duration (c : CellData) (m : Fin 3) (p : Fin 2) :
    (c.block m p).duration=c.duration := rfl

@[simp] theorem rate_duration (c : CellData) : c.rate.duration=c.duration := rfl

/-- The rate reference form is the time derivative of the reference form. -/
theorem form_rate (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    rateForm c hc m start t=rate c hc m start t := by
  apply TrajectoryEndpoints.physical_form_ext
  · apply PiLp.ext
    intro p
    have h1 := velocity_form c.rate (rateValid c hc) m start t p
    have h2 := velocity_rate c hc m start t p
    rw [c.block_rate m p,BlockData.rate_c,BlockData.rate_d] at h1
    rw [ct_power,dt_power] at h2
    exact h1.trans h2.symm
  · apply PiLp.ext
    intro p
    have h1 := height_form c.rate (rateValid c hc) m start t p
    have h2 := height_rate c hc m start t p
    rw [c.block_rate m p,BlockData.rate_eta] at h1
    rw [scalar_rate] at h2
    exact h1.trans h2.symm

theorem form_hasDerivAt (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (form c hc m start) (rateForm c hc m start t) t := by
  rw [form_rate]
  exact form_derivative c hc m start t

/-- The reference rate is the physical time derivative of the reference. -/
theorem state_hasDerivAt (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (state c hc m start) (rateState c hc m start t) t :=
  (stateInclusion (point c hc) (frequency m)).hasFDerivAt.comp_hasDerivAt t
    (form_hasDerivAt c hc m start t)

theorem rate_hasDerivAt (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (rate c hc m start) (rateRate c hc m start t) t :=
  (form_derivative c.rate (rateValid c hc) m start t).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (form_rate c hc m start s).symm)

/-- The traction load of a cell is affine in physical time, with the rate
load as its constant slope. -/
theorem load_affine (c : CellData) (hc : c.Valid) (m : Fin 3) (start s t : ℝ) :
    load c hc m start s=load c hc m start start+(s-start) • rateLoad c hc m start t := by
  have hD : (c.duration : ℝ)≠0 := ne_of_gt (by exact_mod_cast hc.2)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,y,rfl⟩ := testVelocity_surjective c hc m v
  have hr := load_apply_test c.rate (rateValid c hc) m start t x y
  change rateLoad c hc m start t (testVelocity c hc m x y)=_ at hr
  rw [add_apply,smul_apply,smul_eq_mul,
    load_apply_test,load_apply_test,hr,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp only [c.block_rate m p,BlockData.rate,scalar_affine,rateEnds,block_duration,
    rate_duration,Rat.cast_div,Rat.cast_sub,sub_self,mul_zero,add_zero,zero_div,zero_mul]
  field_simp
  ring

/-- The rate load is the physical time derivative of the traction load. -/
theorem load_hasDerivAt (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (load c hc m start) (rateLoad c hc m start t) t := by
  have h := ((((hasDerivAt_id' t).sub_const start).smul_const
    (rateLoad c hc m start t)).const_add (load c hc m start start))
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => load_affine c hc m start s t)

/-- The rate defect: the residual functional of the rate cell is the physical
time derivative of the residual functional of the cell. -/
theorem residual_hasDerivAt (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (ModalCandidate.residual c hc m start (load c hc m start))
      (rateResidual c hc m start t) t := by
  let p := point c hc
  let k := frequency m
  have hl := load_hasDerivAt c hc m start t
  have hf := form_derivative c hc m start t
  have hr := rate_hasDerivAt c hc m start t
  have h1 := (massDualMap p k).hasFDerivAt.comp_hasDerivAt t
    ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k).hasFDerivAt.comp_hasDerivAt t
      ((formVelocity p k).hasFDerivAt.comp_hasDerivAt t hr))
  have h2 := (innerSL ℝ).hasFDerivAt.comp_hasDerivAt t
    ((formVelocity p k).hasFDerivAt.comp_hasDerivAt t hf)
  have h3 := (normalLoad p k).hasFDerivAt.comp_hasDerivAt t
    (((formPhysicalHeight p k).hasFDerivAt.comp_hasDerivAt t hf).const_smul
      (restoringWeight p k))
  have value : rateResidual c hc m start t=
      rateLoad c hc m start t-
        massDualMap p k (Navier.Semantics.FreeSurfaceModeFamily.inclusion p k
          (formVelocity p k (rateRate c hc m start t)))-
        innerSL ℝ (formVelocity p k (rate c hc m start t))-
        normalLoad p k (restoringWeight p k • formPhysicalHeight p k (rate c hc m start t)) := by
    change actualResidual p k (rateLoad c hc m start t) (rateForm c hc m start t)
      (rateRate c hc m start t)=_
    rw [form_rate,actualResidual,massDualMap_apply]
  rw [value]
  exact ((hl.sub h1).sub h2).sub h3

/-- The rate kinematic defect is the time derivative of the kinematic defect. -/
theorem discrepancy_hasDerivAt (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (discrepancy c hc m start) (rateDiscrepancy c hc m start t) t := by
  let p := point c hc
  let k := frequency m
  have h1 := (formPhysicalHeight p k).hasFDerivAt.comp_hasDerivAt t
    (rate_hasDerivAt c hc m start t)
  have h2 := (normalTrace p k).hasFDerivAt.comp_hasDerivAt t
    ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k).hasFDerivAt.comp_hasDerivAt t
      ((formVelocity p k).hasFDerivAt.comp_hasDerivAt t (form_derivative c hc m start t)))
  have value : rateDiscrepancy c hc m start t=
      formPhysicalHeight p k (rateRate c hc m start t)-
        normalTrace p k (Navier.Semantics.FreeSurfaceModeFamily.inclusion p k
          (formVelocity p k (rate c hc m start t))) := by
    change kinematicDiscrepancy p k (rateForm c hc m start t) (rateRate c hc m start t)=_
    rw [form_rate,kinematicDiscrepancy]
  rw [value]
  exact h1.sub h2

/-- Rate error root: the actual rate against the reference rate. -/
def rateErrorRoot (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m,‖U m t-rateState c hc m start t‖^2/2)

theorem rateErrorRoot_joint (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    rateErrorRoot c hc start U t=jointErrorRoot c.rate (rateValid c hc) start U t := rfl

/-- Baseline rate cell bound. Premise: for each mode the actual rate, with
energy-class weak form v and continuous trace U, solves the differentiated
weak problem, whose load is the rate load. -/
theorem rate_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (v : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hv : ∀ m,MemLp (v m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (v m)
      (evolutionRhs _ _ (rateLoad c hc m start) (v m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (v m t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    rateErrorRoot c hc start U t ≤
      radiusStep (rateErrorRoot c hc start U start) (c.rate.I : ℝ) (c.rate.K : ℝ)
        (c.duration : ℝ) :=
  cell_bound c.rate (rateValid c hc) start v U hv weak hU aeU t ht

/-- The outward-rounded form: X_rate ≤ A+B whenever the two roots of
(X^2+I_rate/4) and (D K_rate/2) are rounded up to A and B. -/
theorem rate_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (v : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hv : ∀ m,MemLp (v m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (v m)
      (evolutionRhs _ _ (rateLoad c hc m start) (v m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (v m t))
    (X A B : ℝ) (hX : rateErrorRoot c hc start U start≤X)
    (hA : Real.sqrt (X^2+(c.rate.I : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*(c.rate.K : ℝ)/2)≤B)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    rateErrorRoot c hc start U t≤A+B :=
  outward_cell_bound c.rate (rateValid c hc) start v U hv weak hU aeU X A B (A+B) (A+B)
    hX hA hB le_rfl le_rfl t ht

end
end Navier.FreeSurface.PiecewiseCharge.RateEnvelope
