import Navier.Semantics.FreeSurfaceSourceDual
import Navier.Semantics.FreeSurfaceSourceCharges
import Navier.Semantics.FreeSurfaceTimeRegularization

/-! The actual affine source trajectory in the coupled form and energy spaces. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceReconstruction

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePrimitive
  FreeSurfacePhysical FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
  FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceSourceCell
  FreeSurfaceSourceCharges FreeSurfaceSourceDual
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def scalarProfile (p : Point) (psi : Profile) : ScalarV p :=
  strainCoordinates p (WithLp.toLp 2 ![psi.secondL2, 0])

private def profileLift (p : Point) (psi : Profile) : PhaseVector →L[ℝ] V p :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ScalarV p)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).smulRight (scalarProfile p psi))

private theorem profileLift_apply (p : Point) (psi : Profile) (q : PhaseVector) (i : Fin 2) :
    profileLift p psi q i = q i • scalarProfile p psi := rfl

private theorem scalarProfile_form (p : Point) (psi : Profile) (v : ScalarV p) :
    inner ℝ (scalarProfile p psi) v =
      form p.1 psi (ofSecond ((strainCoordinates p).symm v 0)) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p).surjective v
  change inner ℝ (strainMap p (WithLp.toLp 2 ![psi.secondL2, 0])) (strainMap p d) = _
  rw [strainMap_inner, ContinuousLinearEquiv.symm_apply_apply]
  have pairing := (equivalent_pairings p.1 (ofSecond_second psi.secondL2) (ofSecond (d 0))).2
  simpa using pairing

private theorem scalarProfile_mass (p : Point) (psi : Profile) (v : ScalarV p) :
    inner ℝ (scalarInclusion p (scalarProfile p psi)) (scalarInclusion p v) =
      mass p.1 psi (ofSecond ((strainCoordinates p).symm v 0)) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p).surjective v
  rw [scalarProfile, scalarInclusion_coordinates, scalarInclusion_coordinates]
  change inner ℝ (massMap p (primitiveData (WithLp.toLp 2 ![psi.secondL2, 0])))
    (massMap p (primitiveData d)) = _
  rw [massMap_inner, ContinuousLinearEquiv.symm_apply_apply]
  simp [primitiveData_apply, K_second, K_slope, mass, ofSecond_value, ofSecond_slope]

private theorem scalarProfile_top (p : Point) (psi : Profile) :
    scalarTrace p (scalarInclusion p (scalarProfile p psi)) = psi.top := by
  rw [scalarProfile, scalarInclusion_coordinates, scalarTrace_coordinates, primitiveData_apply]
  change trace (K psi.secondL2) = psi.top
  rw [K_second, trace_primitive, primitive_slope_eq_value psi (by norm_num)]
  rfl

private theorem profileLift_form (p : Point) (psi : Profile) (q : PhaseVector) (v : V p) :
    inner ℝ (profileLift p psi q) v =
      ∑ i, q i * form p.1 psi (projectProfiles p v i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [profileLift_apply, real_inner_smul_left, scalarProfile_form]
  rfl

private theorem profileLift_mass (p : Point) (psi : Profile) (q : PhaseVector) (v : V p) :
    inner ℝ (inclusion p (profileLift p psi q)) (inclusion p v) =
      ∑ i, q i * mass p.1 psi (projectProfiles p v i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (scalarInclusion p (profileLift p psi q i)) (scalarInclusion p (v i)) = _
  rw [profileLift_apply, map_smul, real_inner_smul_left, scalarProfile_mass]
  rfl

private theorem profileLift_top (p : Point) (psi : Profile) (q : PhaseVector) :
    normalTrace p (inclusion p (profileLift p psi q)) = psi.top • q := by
  apply PiLp.ext
  intro i
  change scalarTrace p (scalarInclusion p (profileLift p psi q i)) = psi.top * q i
  rw [profileLift_apply, map_smul, map_smul, scalarProfile_top]
  exact mul_comm _ _

def chartLift (p : Point) (chart : free_surface.Chart) : PhaseVector →L[ℝ] V p :=
  profileLift p (profile (Meaning.semanticWords chart))

theorem chartLift_apply (p : Point) (chart : free_surface.Chart) (q : PhaseVector) (i : Fin 2) :
    chartLift p chart q i = q i •
      strainCoordinates p (WithLp.toLp 2 ![(profile (Meaning.semanticWords chart)).secondL2, 0]) := rfl

theorem chartLift_form (p : Point) (chart : free_surface.Chart) (q : PhaseVector) (v : V p) :
    inner ℝ (chartLift p chart q) v =
      ∑ i, q i * form p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) :=
  profileLift_form p _ q v

theorem chartLift_mass (p : Point) (chart : free_surface.Chart) (q : PhaseVector) (v : V p) :
    inner ℝ (inclusion p (chartLift p chart q)) (inclusion p v) =
      ∑ i, q i * mass p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) :=
  profileLift_mass p _ q v

theorem chartLift_normalTrace (p : Point) (chart : free_surface.Chart) (q : PhaseVector) :
    normalTrace p (inclusion p (chartLift p chart q)) =
      (beta (Meaning.semanticWords chart) : ℝ) • q := by
  rw [chartLift, profileLift_top, profile_top]

def sourceForm (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    W (actualPhysicalPoint r parameters) :=
  encodeForm (actualPhysicalPoint r parameters)
    (chartLift (actualPhysicalPoint r parameters) r.chart (q r start t)) (height r start t)

def sourceRate (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) : W (actualPhysicalPoint r parameters) :=
  encodeForm (actualPhysicalPoint r parameters)
    (chartLift (actualPhysicalPoint r parameters) r.chart (qDot r)) (heightRate r)

def sourceState (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    X (actualPhysicalPoint r parameters) :=
  stateInclusion (actualPhysicalPoint r parameters) (sourceForm r parameters start t)

theorem sourceState_encode (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    sourceState r parameters start t = encodeState (actualPhysicalPoint r parameters)
      (inclusion (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart (q r start t))) (height r start t) :=
  stateInclusion_encodeForm _ _ _

private def encodePair (p : Point) : (V p × PhaseVector) →L[ℝ] W p :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun
      | false => ContinuousLinearMap.fst ℝ (V p) PhaseVector
      | true => heightScale p • ContinuousLinearMap.snd ℝ (V p) PhaseVector))

private theorem encodePair_apply (p : Point) (x : V p × PhaseVector) :
    encodePair p x = encodeForm p x.1 x.2 := by
  apply form_ext p <;> rfl

theorem sourceForm_deriv (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    HasDerivAt (sourceForm r parameters start) (sourceRate r parameters) t := by
  have velocityDerivative := (chartLift (actualPhysicalPoint r parameters) r.chart).hasFDerivAt.comp_hasDerivAt t
    (q_deriv r start t)
  have derivative : HasDerivAt
      (fun s => encodePair (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart (q r start s), height r start s))
      (encodePair (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart (qDot r), heightRate r)) t :=
    (encodePair (actualPhysicalPoint r parameters)).hasFDerivAt.comp_hasDerivAt t
      (velocityDerivative.prodMk (height_deriv r start t))
  have same : (fun s => encodePair (actualPhysicalPoint r parameters)
      (chartLift (actualPhysicalPoint r parameters) r.chart (q r start s), height r start s)) =
      sourceForm r parameters start := by
    funext s
    exact encodePair_apply _ _
  rw [same, encodePair_apply] at derivative
  exact derivative

theorem sourceState_deriv (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    HasDerivAt (sourceState r parameters start)
      (stateInclusion (actualPhysicalPoint r parameters) (sourceRate r parameters)) t :=
  (stateInclusion (actualPhysicalPoint r parameters)).hasFDerivAt.comp_hasDerivAt t
    (sourceForm_deriv r parameters start t)

theorem sourceForm_continuous (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    Continuous (sourceForm r parameters start) :=
  continuous_iff_continuousAt.mpr fun t => (sourceForm_deriv r parameters start t).continuousAt

theorem sourceState_continuous (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    Continuous (sourceState r parameters start) :=
  (stateInclusion (actualPhysicalPoint r parameters)).continuous.comp (sourceForm_continuous r parameters start)

theorem cell_timeMeasure (start : ℝ) : timeMeasure start (start + step) = cellMeasure start := rfl

private theorem continuous_time_memLp {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (continuous : Continuous f) (a b : ℝ) : MemLp f 2 (timeMeasure a b) := by
  letI : SecondCountableTopologyEither ℝ E := ⟨Or.inl inferInstance⟩
  obtain ⟨bound, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  apply MemLp.of_bound continuous.stronglyMeasurable.aestronglyMeasurable bound
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bounded t ht

theorem sourceForm_memLp (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (sourceForm r parameters start) 2 (cellMeasure start) :=
  continuous_time_memLp _ (sourceForm_continuous r parameters start) start (start + step)

theorem sourceState_memLp (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (sourceState r parameters start) 2 (cellMeasure start) :=
  continuous_time_memLp _ (sourceState_continuous r parameters start) start (start + step)

theorem kinematicDiscrepancy_continuous (r : free_surface.CellReconstruction) (start : ℝ) :
    Continuous (kinematicDiscrepancy r start) := by
  have cq : Continuous (q r start) :=
    continuous_iff_continuousAt.mpr fun t => (q_deriv r start t).continuousAt
  exact continuous_const.sub (continuous_const.smul cq)

theorem kinematicDiscrepancy_memLp (r : free_surface.CellReconstruction) (start : ℝ) :
    MemLp (kinematicDiscrepancy r start) 2 (cellMeasure start) :=
  continuous_time_memLp _ (kinematicDiscrepancy_continuous r start) start (start + step)

theorem sourceRate_memLp (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (fun _ : ℝ => sourceRate r parameters) 2 (cellMeasure start) := memLp_const _

theorem source_kinematic_defect (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    heightRate r - normalTrace (actualPhysicalPoint r parameters)
      (velocity (actualPhysicalPoint r parameters) (sourceState r parameters start t)) =
        kinematicDiscrepancy r start t := by
  rw [sourceState_encode, encodeState_velocity, chartLift_normalTrace]
  rfl

theorem physicalKinematicInsert_density (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    ‖physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t)‖ =
      kinematicDensity r start t :=
  physicalKinematicInsert_norm _ _

def normalForceDual (p : Point) : PhaseVector →L[ℝ] StrongDual ℝ (V p) :=
  (ContinuousLinearMap.compL ℝ (V p) PhaseVector ℝ).flip
    ((normalTrace p).comp (inclusion p)) |>.comp (innerSL ℝ).toContinuousLinearMap

def announcedForceDual (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    StrongDual ℝ (V (actualPhysicalPoint r parameters)) :=
  normalForceDual (actualPhysicalPoint r parameters) (forcing r start t)

theorem announcedForceDual_apply (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (v : V (actualPhysicalPoint r parameters)) :
    announcedForceDual r parameters start t v = forcingAction r start t
      (projectProfiles (actualPhysicalPoint r parameters) v) := by
  change inner ℝ (forcing r start t)
    (normalTrace (actualPhysicalPoint r parameters) (inclusion (actualPhysicalPoint r parameters) v)) = _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [normalTrace_projectProfiles]
  simp [mul_comm]

theorem announcedForceDual_continuous (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    Continuous (announcedForceDual r parameters start) :=
  (normalForceDual (actualPhysicalPoint r parameters)).continuous.comp (affine_continuous _ _ _)

theorem announcedForceDual_memLp (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (announcedForceDual r parameters start) 2 (cellMeasure start) :=
  continuous_time_memLp _ (announcedForceDual_continuous r parameters start) start (start + step)

theorem reconstruction_balance (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters) +
      coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t) =
        momentumInsert (actualPhysicalPoint r parameters)
          (announcedForceDual r parameters start t - residualDual r parameters start t) +
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t)) := by
  let p := actualPhysicalPoint r parameters
  ext w
  rw [add_apply, add_apply, formPivot, ContinuousLinearMap.comp_apply, pivot_apply, state_inner, coupledForm_apply,
    momentumInsert_apply, sub_apply, announcedForceDual_apply, residualDual_apply,
    pivot_apply, physicalKinematicInsert_apply, state_inner]
  change inner ℝ (inclusion p (chartLift p r.chart (qDot r)))
      (inclusion p (formVelocity p w)) +
    inner ℝ (heightScale p • heightRate r) (formHeightEnergy p w) +
    (inner ℝ (chartLift p r.chart (q r start t)) (formVelocity p w) +
      inner ℝ (heightScale p • height r start t)
        (energyNormalTrace p (inclusion p (formVelocity p w))) -
      inner ℝ (energyNormalTrace p (inclusion p (chartLift p r.chart (q r start t))))
        (formHeightEnergy p w)) =
    forcingAction r start t (projectProfiles p (formVelocity p w)) -
      representedResidual r start t (projectProfiles p (formVelocity p w)) +
      (inner ℝ (0 : H p) (inclusion p (formVelocity p w)) +
        inner ℝ (heightScale p • kinematicDiscrepancy r start t) (formHeightEnergy p w))
  rw [chartLift_mass, chartLift_form]
  simp only [energyNormalTrace_apply]
  rw [chartLift_normalTrace, inner_zero_left, zero_add]
  simp only [real_inner_smul_left, inner_smul_right]
  rw [← mul_assoc, ← pow_two, heightScale_sq]
  have restoring : inner ℝ (height r start t)
      (normalTrace p (inclusion p (formVelocity p w))) =
      ∑ i, height r start t i * (projectProfiles p (formVelocity p w) i).top := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [normalTrace_projectProfiles]
    simp [mul_comm]
  rw [restoring]
  simp only [representedResidual, forcingAction, kinematicDiscrepancy, inner_sub_left,
    real_inner_smul_left]
  dsimp only [p, actualPhysicalPoint]
  ring

private theorem classical_weak_identity (p : Point) {a b : ℝ} (hab : a < b)
    (u du : ℝ → W p) (derivative : ∀ t, HasDerivAt u (du t) t) (continuousDu : Continuous du) :
    HasWeakTimeDerivative p a b u (fun t => formPivot p (du t)) := by
  intro theta smooth _ support
  have atA : theta a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : theta b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have continuousU : Continuous u :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have first : Continuous (fun t => deriv theta t • formPivot p (u t)) :=
    (smooth.continuous_deriv (by norm_num)).smul ((formPivot p).continuous.comp continuousU)
  have second : Continuous (fun t => theta t • formPivot p (du t)) :=
    smooth.continuous.smul ((formPivot p).continuous.comp continuousDu)
  have productDerivative (t : ℝ) : HasDerivAt (fun s => theta s • formPivot p (u s))
      (deriv theta t • formPivot p (u t) + theta t • formPivot p (du t)) t := by
    have d := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((formPivot p).hasFDerivAt.comp_hasDerivAt t (derivative t))
    change HasDerivAt (fun s => theta s • formPivot p (u s))
      (theta t • formPivot p (du t) + deriv theta t • formPivot p (u t)) t at d
    simpa only [add_comm] using d
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a b) => productDerivative t)
    ((first.add second).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (first.intervalIntegrable a b) (second.intervalIntegrable a b)] at ftc
  simp only [atA, atB, zero_smul, sub_self] at ftc
  apply eq_neg_iff_add_eq_zero.mpr
  change (∫ t in Icc a b, deriv theta t • formPivot p (u t)) +
    (∫ t in Icc a b, theta t • formPivot p (du t)) = 0
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le] using ftc

theorem source_weak_time_derivative (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (sourceForm r parameters start)
      (fun _ => formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters)) :=
  classical_weak_identity _ (by norm_num [step]) _ _ (sourceForm_deriv r parameters start) continuous_const

theorem source_coupled_weak_identity (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters)
          (announcedForceDual r parameters start t - residualDual r parameters start t) +
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) := by
  apply HasWeakTimeDerivative.congr _ (source_weak_time_derivative r parameters start)
    Filter.EventuallyEq.rfl
  apply ae_of_all
  intro t
  have balance := reconstruction_balance r parameters start t
  exact (eq_sub_iff_add_eq.mpr balance).trans (by abel_nf)

private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b))
    (theta : ℝ → ℝ) (continuous : Continuous theta) :
    Integrable (fun t => theta t • f t) (timeMeasure a b) := by
  obtain ⟨bound, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  apply (hf.integrable (by norm_num)).bdd_smul bound continuous.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bounded t ht

private theorem weak_sub (p : Point) {a b : ℝ}
    {u v : ℝ → W p} {g h : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u g) (weakV : HasWeakTimeDerivative p a b v h) :
    HasWeakTimeDerivative p a b (u - v) (g - h) := by
  intro theta smooth compact support
  have leftU := weighted_integrable ((formPivot p).comp_memLp' hu) (deriv theta)
    (smooth.continuous_deriv (by norm_num))
  have leftV := weighted_integrable ((formPivot p).comp_memLp' hv) (deriv theta)
    (smooth.continuous_deriv (by norm_num))
  have rightU := weighted_integrable hg theta smooth.continuous
  have rightV := weighted_integrable hh theta smooth.continuous
  change Integrable (fun t => deriv theta t • formPivot p (u t)) (timeMeasure a b) at leftU
  change Integrable (fun t => deriv theta t • formPivot p (v t)) (timeMeasure a b) at leftV
  simp only [Pi.sub_apply, map_sub, smul_sub]
  rw [integral_sub leftU leftV, integral_sub rightU rightV,
    weakU theta smooth compact support, weakV theta smooth compact support]
  abel_nf

theorem reference_subtraction (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (DeltaF : ℝ → StrongDual ℝ (V (actualPhysicalPoint r parameters)))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (difference_memLp : MemLp DeltaF 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t + DeltaF t))) :
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (reference - sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters) (residualDual r parameters start t + DeltaF t) -
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) := by
  let p := actualPhysicalPoint r parameters
  have derivative_memLp : MemLp (fun t => -coupledForm p (reference t) +
      momentumInsert p (announcedForceDual r parameters start t + DeltaF t)) 2 (cellMeasure start) :=
    ((coupledForm p).comp_memLp' reference_memLp).neg.add
      ((momentumInsert p).comp_memLp' ((announcedForceDual_memLp r parameters start).add difference_memLp))
  have difference := weak_sub p reference_memLp (sourceForm_memLp r parameters start)
    derivative_memLp (memLp_const (formPivot p (sourceRate r parameters)))
    reference_weak (source_weak_time_derivative r parameters start)
  apply HasWeakTimeDerivative.congr p difference Filter.EventuallyEq.rfl
  apply ae_of_all
  intro t
  have rate : formPivot p (sourceRate r parameters) =
      momentumInsert p (announcedForceDual r parameters start t - residualDual r parameters start t) +
        pivot p (physicalKinematicInsert p (kinematicDiscrepancy r start t)) -
        coupledForm p (sourceForm r parameters start t) :=
    eq_sub_iff_add_eq.mpr (reconstruction_balance r parameters start t)
  change -coupledForm p (reference t) +
      momentumInsert p (announcedForceDual r parameters start t + DeltaF t) -
        formPivot p (sourceRate r parameters) = _
  rw [rate]
  simp only [map_add, map_sub]
  dsimp only [p]
  ext w
  simp only [add_apply, sub_apply, neg_apply]
  ring

theorem exact_load_reference_subtraction (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t))) :
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (reference - sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters) (residualDual r parameters start t) -
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) := by
  simpa only [Pi.zero_apply, add_zero] using reference_subtraction r parameters start reference 0 reference_memLp
    MemLp.zero (by simpa only [Pi.zero_apply, add_zero] using reference_weak)

theorem same_reference_error_representative (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (U : ℝ → X (actualPhysicalPoint r parameters))
    (continuousU : ContinuousOn U (Icc start (start + step)))
    (represents : U =ᵐ[cellMeasure start]
      fun t => stateInclusion (actualPhysicalPoint r parameters) (reference t)) :
    ContinuousOn (U - sourceState r parameters start) (Icc start (start + step)) ∧
      (U - sourceState r parameters start =ᵐ[cellMeasure start]
        fun t => stateInclusion (actualPhysicalPoint r parameters)
          (reference t - sourceForm r parameters start t)) := by
  refine ⟨continuousU.sub (sourceState_continuous r parameters start).continuousOn, ?_⟩
  filter_upwards [represents] with t ht
  simp only [Pi.sub_apply, ht, map_sub, sourceState]

private theorem scalarProfile_mass_norm (p : Point) (psi : Profile) :
    ‖scalarInclusion p (scalarProfile p psi)‖ ^ 2 = mass p.1 psi psi := by
  rw [scalarProfile, scalarInclusion_coordinates, massCoordinates_norm, massMap_norm_sq]
  simp [primitiveData_apply, K_second, K_slope, mass]

private theorem profileLift_mass_norm (p : Point) (psi : Profile) (q : PhaseVector) :
    ‖inclusion p (profileLift p psi q)‖ ^ 2 = ‖q‖ ^ 2 * mass p.1 psi psi := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ‖scalarInclusion p (profileLift p psi q i)‖ ^ 2 = _
  rw [profileLift_apply, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    scalarProfile_mass_norm]

private theorem secondL2_sub (psi chi : Profile) :
    (psi.sub chi).secondL2 = psi.secondL2 - chi.secondL2 := by
  change (psi.second_memLp.sub chi.second_memLp).toLp (psi.second - chi.second) = _
  rw [MemLp.toLp_sub]
  rfl

private theorem scalarProfile_sub (p : Point) (psi chi : Profile) :
    scalarProfile p (psi.sub chi) = scalarProfile p psi - scalarProfile p chi := by
  have coordinates : (WithLp.toLp 2 ![(psi.sub chi).secondL2, 0] : Data) =
      WithLp.toLp 2 ![psi.secondL2, 0] - WithLp.toLp 2 ![chi.secondL2, 0] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [secondL2_sub]
  rw [scalarProfile, coordinates, map_sub]
  rfl

private theorem profileLift_sub (p : Point) (psi chi : Profile) (q : PhaseVector) :
    profileLift p (psi.sub chi) q = profileLift p psi q - profileLift p chi q := by
  apply PiLp.ext
  intro i
  simp only [PiLp.sub_apply, profileLift_apply, scalarProfile_sub, smul_sub]

def boundaryX (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (chart : free_surface.Chart) :
    X (actualPhysicalPoint r parameters) :=
  encodeState (actualPhysicalPoint r parameters)
    (inclusion (actualPhysicalPoint r parameters)
      (chartLift (actualPhysicalPoint r parameters) chart
        (endpointQ r.parameters r.force_start r.eta_start))) (decode r.eta_start)

theorem sourceState_cell_start (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    sourceState r parameters start start = boundaryX r parameters r.chart := by
  rw [sourceState_encode, (q_endpoints r start).1]
  simp only [height, affine_start]
  rfl

theorem sourceState_cell_end (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    sourceState r parameters start (start + step) = encodeState (actualPhysicalPoint r parameters)
      (inclusion (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart
          (endpointQ r.parameters r.force_end r.eta_end))) (decode r.eta_end) := by
  rw [sourceState_encode, (q_endpoints r start).2]
  simp only [height, affine_end]

theorem boundaryX_physicalHeight (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (chart : free_surface.Chart) :
    physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters chart) = decode r.eta_start :=
  encodeState_physicalHeight _ _ _

theorem boundaryX_jump_norm (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) :
    ‖boundaryX r parameters r.chart - boundaryX r parameters r.old_chart‖ = chartJumpNorm r := by
  let p := actualPhysicalPoint r parameters
  let q0 := endpointQ r.parameters r.force_start r.eta_start
  have difference : boundaryX r parameters r.chart - boundaryX r parameters r.old_chart =
      encodeState p (inclusion p (profileLift p (chartDifference r.old_chart r.chart) q0)) 0 := by
    apply state_ext p
    · change inclusion p (chartLift p r.chart q0) - inclusion p (chartLift p r.old_chart q0) = _
      rw [← map_sub]
      exact congrArg (inclusion p) (profileLift_sub p _ _ q0).symm
    · change heightScale p • decode r.eta_start - heightScale p • decode r.eta_start = heightScale p • 0
      simp
  have square : ‖boundaryX r parameters r.chart - boundaryX r parameters r.old_chart‖ ^ 2 =
      ‖q0‖ ^ 2 * mass p.1 (chartDifference r.old_chart r.chart) (chartDifference r.old_chart r.chart) := by
    rw [difference, encodeState_norm_sq, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, add_zero, profileLift_mass_norm]
  calc
    _ = Real.sqrt (‖boundaryX r parameters r.chart - boundaryX r parameters r.old_chart‖ ^ 2) :=
      (Real.sqrt_sq_eq_abs _).trans (abs_of_nonneg (norm_nonneg _)) |>.symm
    _ = ‖q0‖ * Real.sqrt (mass p.1 (chartDifference r.old_chart r.chart)
        (chartDifference r.old_chart r.chart)) := by
      rw [square, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ = chartJumpNorm r := (chart_jump_identity r).symm

theorem boundaryX_no_swap (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (same : r.chart = r.old_chart) :
    boundaryX r parameters r.chart = boundaryX r parameters r.old_chart := congrArg _ same

theorem same_reference_boundary_error_jump (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (reference : X (actualPhysicalPoint r parameters)) :
    (reference - boundaryX r parameters r.chart) - (reference - boundaryX r parameters r.old_chart) =
      -(boundaryX r parameters r.chart - boundaryX r parameters r.old_chart) ∧
      ‖(reference - boundaryX r parameters r.chart) - (reference - boundaryX r parameters r.old_chart)‖ =
        chartJumpNorm r := by
  have sign := same_reference_jump (actualPhysicalPoint r parameters) reference
    (boundaryX r parameters r.old_chart) (boundaryX r parameters r.chart)
  exact ⟨sign, by rw [sign, norm_neg, boundaryX_jump_norm]⟩

theorem receipt_boundaryX_jump_bound
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    ‖boundaryX receipt.reconstruction parameters receipt.reconstruction.chart -
      boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart‖ ≤
        (receipt.charge.jump.val : ℝ) / 2 ^ 64 := by
  dsimp only
  rw [boundaryX_jump_norm]
  exact receipt_chart_jump_charge owner bytes receipt invariant admitted meaning

theorem receipt_reference_error
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    let p := actualPhysicalPoint receipt.reconstruction parameters
    ∀ (reference : ℝ → W p) (DeltaF : ℝ → StrongDual ℝ (V p)),
      MemLp reference 2 (cellMeasure start) → MemLp DeltaF 2 (cellMeasure start) →
      HasWeakTimeDerivative p start (start + step) reference
        (fun t => -coupledForm p (reference t) +
          momentumInsert p (announcedForceDual receipt.reconstruction parameters start t + DeltaF t)) →
      HasWeakTimeDerivative p start (start + step)
        (reference - sourceForm receipt.reconstruction parameters start)
        (fun t => -coupledForm p (reference t - sourceForm receipt.reconstruction parameters start t) +
          momentumInsert p (residualDual receipt.reconstruction parameters start t + DeltaF t) -
          pivot p (physicalKinematicInsert p (kinematicDiscrepancy receipt.reconstruction start t))) ∧
        MemLp (reference - sourceForm receipt.reconstruction parameters start) 2 (cellMeasure start) ∧
        MemLp (residualDual receipt.reconstruction parameters start) 2 (cellMeasure start) ∧
        MemLp (kinematicDiscrepancy receipt.reconstruction start) 2 (cellMeasure start) ∧
        (∫ t, ‖residualDual receipt.reconstruction parameters start t‖ ^ 2 ∂cellMeasure start) ≤
          (receipt.charge.residual_squared.val : ℝ) / 2 ^ 80 ∧
        (∫ t, ‖physicalKinematicInsert p (kinematicDiscrepancy receipt.reconstruction start t)‖
          ∂cellMeasure start) ≤ (receipt.charge.kinematic.val : ℝ) / 2 ^ 64 := by
  dsimp only
  intro reference DeltaF reference_memLp difference_memLp reference_weak
  let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
  have residual := receipt_residualDual_bound owner bytes receipt invariant admitted meaning start
  refine ⟨reference_subtraction receipt.reconstruction parameters start reference DeltaF
    reference_memLp difference_memLp reference_weak,
    reference_memLp.sub (sourceForm_memLp receipt.reconstruction parameters start),
    residual.1, kinematicDiscrepancy_memLp _ _, residual.2, ?_⟩
  simpa only [physicalKinematicInsert_density] using
    (receipt_kinematic_charge owner bytes receipt invariant admitted meaning start).2

end
end Navier.Semantics.FreeSurfaceSourceReconstruction
