import Navier.Semantics.FreeSurfacePrimitive
import Navier.Semantics.FreeSurfaceCellCertificate
import Mathlib.Analysis.Normed.Operator.Banach

/-! Complete primary carriers for the fixed native admission profile.
The general modal continuum carriers use `PositivePoint` instead. -/

namespace Navier.Semantics.FreeSurfaceHilbert

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePhysical
open FreeSurfaceCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

abbrev AdmittedPoint := {p : Parameters // InBox p}
abbrev Point := AdmittedPoint

/-- Forget only the native box restriction; physical parameters are unchanged. -/
def toPositivePoint (p : AdmittedPoint) : PositivePoint := ⟨p.1, p.2.positive⟩

theorem toPositivePoint_parameters (p : AdmittedPoint) : (toPositivePoint p).1 = p.1 := rfl
abbrev Data := PiLp 2 (fun _ : Fin 2 => L2)

private def bundle {n : ℕ} (f : Fin n → Data →L[ℝ] L2) :
    Data →L[ℝ] PiLp 2 (fun _ : Fin n => L2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

private def coord (i : Fin 2) : Data →L[ℝ] L2 := PiLp.proj 2 (fun _ : Fin 2 => L2) i

def massMap (p : Point) : Data →L[ℝ] PiLp 2 (fun _ : Fin 3 => L2) :=
  bundle ![Real.sqrt (p.1.density * p.1.depth) • K.comp (coord 0),
    Real.sqrt (p.1.density / p.1.depth) • coord 0,
    Real.sqrt (p.1.density * p.1.depth) • coord 1]

def strainMap (p : Point) : Data →L[ℝ] PiLp 2 (fun _ : Fin 4 => L2) :=
  bundle ![Real.sqrt (4 * p.1.viscosity / p.1.depth) • K.comp (coord 0),
    Real.sqrt (p.1.viscosity / p.1.depth ^ 3) •
      (coord 0 + p.1.depth ^ 2 • K.comp (K.comp (coord 0))),
    Real.sqrt (p.1.viscosity / p.1.depth) • coord 1,
    Real.sqrt (p.1.viscosity * p.1.depth) • K.comp (coord 1)]

private theorem inner_weight (w : ℝ) (positive : 0 ≤ w) (a b : L2) :
    inner ℝ (Real.sqrt w • a) (Real.sqrt w • b) = w * inner ℝ a b := by
  rw [real_inner_smul_left, inner_smul_right]
  calc
    _ = Real.sqrt w ^ 2 * inner ℝ a b := by ring
    _ = _ := by rw [Real.sq_sqrt positive]

theorem massMap_inner (p : Point) (a b : Data) :
    inner ℝ (massMap p a) (massMap p b) =
      p.1.density * (p.1.depth * inner ℝ (K (a 0)) (K (b 0)) +
        p.1.depth⁻¹ * inner ℝ (a 0) (b 0) + p.1.depth * inner ℝ (a 1) (b 1)) := by
  have h := depth_pos p.2
  have r := density_pos p.2
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change inner ℝ (Real.sqrt (p.1.density * p.1.depth) • K (a 0))
      (Real.sqrt (p.1.density * p.1.depth) • K (b 0)) +
    inner ℝ (Real.sqrt (p.1.density / p.1.depth) • a 0)
      (Real.sqrt (p.1.density / p.1.depth) • b 0) +
    inner ℝ (Real.sqrt (p.1.density * p.1.depth) • a 1)
      (Real.sqrt (p.1.density * p.1.depth) • b 1) = _
  rw [inner_weight _ (mul_nonneg r.le h.le), inner_weight _ (div_nonneg r.le h.le),
    inner_weight _ (mul_nonneg r.le h.le)]
  simp only [div_eq_mul_inv]
  ring

theorem strainMap_inner (p : Point) (a b : Data) :
    inner ℝ (strainMap p a) (strainMap p b) =
      form p.1 (ofSecond (a 0)) (ofSecond (b 0)) +
        (p.1.viscosity / p.1.depth) * inner ℝ (a 1) (b 1) +
        (p.1.viscosity * p.1.depth) * inner ℝ (K (a 1)) (K (b 1)) := by
  have h := depth_pos p.2
  have m := viscosity_pos p.2
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  change inner ℝ (Real.sqrt (4 * p.1.viscosity / p.1.depth) • K (a 0))
      (Real.sqrt (4 * p.1.viscosity / p.1.depth) • K (b 0)) +
    inner ℝ (Real.sqrt (p.1.viscosity / p.1.depth ^ 3) • (a 0 + p.1.depth ^ 2 • K (K (a 0))))
      (Real.sqrt (p.1.viscosity / p.1.depth ^ 3) • (b 0 + p.1.depth ^ 2 • K (K (b 0)))) +
    inner ℝ (Real.sqrt (p.1.viscosity / p.1.depth) • a 1)
      (Real.sqrt (p.1.viscosity / p.1.depth) • b 1) +
    inner ℝ (Real.sqrt (p.1.viscosity * p.1.depth) • K (a 1))
      (Real.sqrt (p.1.viscosity * p.1.depth) • K (b 1)) = _
  rw [inner_weight _ (by positivity), inner_weight _ (by positivity),
    inner_weight _ (div_nonneg m.le h.le), inner_weight _ (mul_nonneg m.le h.le), ofSecond_form]

theorem massMap_norm_sq (p : Point) (d : Data) :
    ‖massMap p d‖ ^ 2 = p.1.density *
      (p.1.depth * ‖K (d 0)‖ ^ 2 + p.1.depth⁻¹ * ‖d 0‖ ^ 2 +
        p.1.depth * ‖d 1‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using massMap_inner p d d

theorem strainMap_norm_sq (p : Point) (d : Data) :
    ‖strainMap p d‖ ^ 2 = form p.1 (ofSecond (d 0)) (ofSecond (d 0)) +
      (p.1.viscosity / p.1.depth) * ‖d 1‖ ^ 2 +
      (p.1.viscosity * p.1.depth) * ‖K (d 1)‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using strainMap_inner p d d

private theorem coefficient_bounds (p : Point) :
    1 / 4 ≤ p.1.density / p.1.depth ∧ 1 / 4 ≤ p.1.density * p.1.depth ∧
      1 / 4 ≤ p.1.viscosity / p.1.depth := by
  have h := depth_pos p.2
  have loH := p.2.depth.1
  have hiH := p.2.depth.2
  have loR := p.2.density.1
  have loM := p.2.viscosity.1
  norm_num [lower, upper] at loH hiH loR loM
  refine ⟨(le_div_iff₀ h).2 (by linarith), ?_, (le_div_iff₀ h).2 (by linarith)⟩
  nlinarith

private theorem curvature_bound (p : Point) (a : L2) :
    ‖a‖ ≤ 2 * energyNorm p.1 (ofSecond a) := by
  have triangle : ‖a‖ ≤ ‖a + K (K a)‖ + ‖K (K a)‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (a + K (K a)) (K (K a))
  have second := secondStrain_bound (ofSecond a)
  have value := value_bound (ofSecond a)
  rw [ofSecond_second, ofSecond_value] at second
  rw [ofSecond_value] at value
  have nominal : ‖a‖ ≤ (1 + valueConstant) * (ofSecond a).energyNorm := by nlinarith
  have transport := (le_div_iff₀ (Real.sqrt_pos.2 cMinus_pos)).1 (nominal_transport p.2 (ofSecond a))
  have floor := sqrtCoercivityFloor_le
  have numeric : 1 + valueConstant ≤ 2 * sqrtCoercivityFloor := by
    norm_num [valueConstant, sqrtCoercivityFloor]
  have nonnegative := norm_nonneg (ofSecond a).strain
  change 0 ≤ (ofSecond a).energyNorm at nonnegative
  have mul := mul_le_mul_of_nonneg_right floor nonnegative
  have numericMul := mul_le_mul_of_nonneg_right numeric nonnegative
  nlinarith

theorem massMap_lower (p : Point) (d : Data) : ‖d‖ ≤ 2 * ‖massMap p d‖ := by
  have coefficients := coefficient_bounds p
  have size := massMap_norm_sq p d
  have data : ‖d‖ ^ 2 = ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have first := mul_le_mul_of_nonneg_right coefficients.1 (sq_nonneg ‖d 0‖)
  have second := mul_le_mul_of_nonneg_right coefficients.2.1 (sq_nonneg ‖d 1‖)
  have unused : 0 ≤ p.1.density * p.1.depth * ‖K (d 0)‖ ^ 2 := by
    have := density_pos p.2
    have := depth_pos p.2
    positivity
  simp only [div_eq_mul_inv] at first
  nlinarith [norm_nonneg d, norm_nonneg (massMap p d)]

theorem strainMap_lower (p : Point) (d : Data) : ‖d‖ ≤ 2 * ‖strainMap p d‖ := by
  have curvature := curvature_bound p (d 0)
  have energy := physical_energy_sq p.2 (ofSecond (d 0))
  have positive := Real.sqrt_nonneg (form p.1 (ofSecond (d 0)) (ofSecond (d 0)))
  have coefficients := coefficient_bounds p
  have size := strainMap_norm_sq p d
  have data : ‖d‖ ^ 2 = ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have second := mul_le_mul_of_nonneg_right coefficients.2.2 (sq_nonneg ‖d 1‖)
  have unused : 0 ≤ (p.1.viscosity * p.1.depth) * ‖K (d 1)‖ ^ 2 := by
    have := viscosity_pos p.2
    have := depth_pos p.2
    positivity
  nlinarith [norm_nonneg d, norm_nonneg (strainMap p d), norm_nonneg (d 0)]

theorem massMap_antilipschitz (p : Point) : AntilipschitzWith 2 (massMap p) :=
  (massMap p).antilipschitz_of_bound (massMap_lower p)

theorem strainMap_antilipschitz (p : Point) : AntilipschitzWith 2 (strainMap p) :=
  (strainMap p).antilipschitz_of_bound (strainMap_lower p)

def ScalarH (p : Point) := (massMap p).range
def ScalarV (p : Point) := (strainMap p).range

instance (p : Point) : NormedAddCommGroup (ScalarH p) := inferInstanceAs (NormedAddCommGroup (massMap p).range)
instance (p : Point) : InnerProductSpace ℝ (ScalarH p) := inferInstanceAs (InnerProductSpace ℝ (massMap p).range)
instance (p : Point) : CompleteSpace (ScalarH p) := (massMap_antilipschitz p).completeSpace_range_clm
instance (p : Point) : NormedAddCommGroup (ScalarV p) := inferInstanceAs (NormedAddCommGroup (strainMap p).range)
instance (p : Point) : InnerProductSpace ℝ (ScalarV p) := inferInstanceAs (InnerProductSpace ℝ (strainMap p).range)
instance (p : Point) : CompleteSpace (ScalarV p) := (strainMap_antilipschitz p).completeSpace_range_clm

def massCoordinates (p : Point) : Data ≃L[ℝ] ScalarH p :=
  (massMap p).equivRange (massMap_antilipschitz p).injective
    ((massMap_antilipschitz p).isClosed_range (massMap p).uniformContinuous)

def strainCoordinates (p : Point) : Data ≃L[ℝ] ScalarV p :=
  (strainMap p).equivRange (strainMap_antilipschitz p).injective
    ((strainMap_antilipschitz p).isClosed_range (strainMap p).uniformContinuous)

theorem massCoordinates_norm (p : Point) (d : Data) : ‖massCoordinates p d‖ = ‖massMap p d‖ := rfl
theorem strainCoordinates_norm (p : Point) (d : Data) : ‖strainCoordinates p d‖ = ‖strainMap p d‖ := rfl

abbrev H (p : Point) := PiLp 2 (fun _ : Fin 2 => ScalarH p)
abbrev V (p : Point) := PiLp 2 (fun _ : Fin 2 => ScalarV p)

theorem H_complete (p : Point) : CompleteSpace (H p) := inferInstance
theorem V_complete (p : Point) : CompleteSpace (V p) := inferInstance

private def mapPhases {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    PiLp 2 (fun _ : Fin 2 => E) →L[ℝ] PiLp 2 (fun _ : Fin 2 => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => f.comp (PiLp.proj 2 (fun _ : Fin 2 => E) i))

private theorem mapPhases_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (dense : DenseRange f) :
    DenseRange (mapPhases f) := by
  let domain := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)
  let codomain := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)
  have pointwise : DenseRange (Pi.map (fun _ : Fin 2 => f)) := DenseRange.piMap (fun _ => dense)
  have before := pointwise.comp domain.surjective.denseRange (Continuous.piMap fun _ => f.continuous)
  have after := codomain.symm.surjective.denseRange.comp before codomain.symm.continuous
  exact after

def primitiveData : Data →L[ℝ] Data := mapPhases K

theorem primitiveData_apply (d : Data) (i : Fin 2) : primitiveData d i = K (d i) := rfl

theorem primitiveData_injective : Function.Injective primitiveData := by
  intro a b same
  apply PiLp.ext
  intro i
  exact K_injective (congrArg (fun d : Data => d i) same)

theorem primitiveData_dense : DenseRange primitiveData := mapPhases_dense K K_denseRange

def scalarInclusion (p : Point) : ScalarV p →L[ℝ] ScalarH p :=
  (massCoordinates p).toContinuousLinearMap.comp
    (primitiveData.comp (strainCoordinates p).symm.toContinuousLinearMap)

theorem scalarInclusion_coordinates (p : Point) (d : Data) :
    scalarInclusion p (strainCoordinates p d) = massCoordinates p (primitiveData d) := by
  simp only [scalarInclusion, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarInclusion_injective (p : Point) : Function.Injective (scalarInclusion p) :=
  (massCoordinates p).injective.comp (primitiveData_injective.comp (strainCoordinates p).symm.injective)

theorem scalarInclusion_dense (p : Point) : DenseRange (scalarInclusion p) :=
  (massCoordinates p).surjective.denseRange.comp
    (primitiveData_dense.comp (strainCoordinates p).symm.surjective.denseRange primitiveData.continuous)
    (massCoordinates p).continuous

def inclusion (p : Point) : V p →L[ℝ] H p := mapPhases (scalarInclusion p)

theorem inclusion_apply (p : Point) (v : V p) (i : Fin 2) :
    inclusion p v i = scalarInclusion p (v i) := rfl

theorem inclusion_injective (p : Point) : Function.Injective (inclusion p) := by
  intro a b same
  apply PiLp.ext
  intro i
  exact scalarInclusion_injective p (congrArg (fun v : H p => v i) same)

theorem inclusion_dense (p : Point) : DenseRange (inclusion p) :=
  mapPhases_dense (scalarInclusion p) (scalarInclusion_dense p)

def projectCurvature (p : Point) : V p →L[ℝ] PiLp 2 (fun _ : Fin 2 => L2) :=
  mapPhases ((coord 0).comp (strainCoordinates p).symm.toContinuousLinearMap)

private theorem poincare_coefficients (p : Point) :
    p.1.density * (p.1.depth / 2 + p.1.depth⁻¹) ≤ 4 * p.1.viscosity / p.1.depth ∧
      p.1.density * p.1.depth / 2 ≤ p.1.viscosity / p.1.depth := by
  have h := depth_pos p.2
  have r := density_pos p.2
  have depthHi := p.2.depth.2
  have densityHi := p.2.density.2
  have viscosityLo := p.2.viscosity.1
  norm_num [lower, upper] at depthHi densityHi viscosityLo
  have depthSq : p.1.depth ^ 2 ≤ 6 / 5 := by nlinarith
  have densityCoarse : p.1.density ≤ 6 / 5 := by linarith
  have viscosityCoarse : 4 / 5 ≤ p.1.viscosity := by linarith
  have product := mul_le_mul densityCoarse depthSq (sq_nonneg p.1.depth) (by norm_num : (0 : ℝ) ≤ 6 / 5)
  constructor
  · apply (le_div_iff₀ h).2
    have algebra : p.1.density * (p.1.depth / 2 + p.1.depth⁻¹) * p.1.depth =
        p.1.density * (p.1.depth ^ 2 / 2 + 1) := by field_simp
    rw [algebra]
    nlinarith
  · apply (le_div_iff₀ h).2
    nlinarith

theorem scalarInclusion_norm (p : Point) (v : ScalarV p) : ‖scalarInclusion p v‖ ≤ ‖v‖ := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p).surjective v
  rw [scalarInclusion_coordinates, massCoordinates_norm, strainCoordinates_norm]
  have mass := massMap_norm_sq p (primitiveData d)
  simp only [primitiveData_apply] at mass
  have strain := strainMap_norm_sq p d
  have coefficients := poincare_coefficients p
  have first := K_norm_sq (K (d 0))
  have second := K_norm_sq (d 1)
  have h := depth_pos p.2
  have r := density_pos p.2
  have m := viscosity_pos p.2
  have firstScaled := mul_le_mul_of_nonneg_left first (mul_nonneg r.le h.le)
  have secondScaled := mul_le_mul_of_nonneg_left second (mul_nonneg r.le h.le)
  have coefficientFirst := mul_le_mul_of_nonneg_right coefficients.1 (sq_nonneg ‖K (d 0)‖)
  have coefficientSecond := mul_le_mul_of_nonneg_right coefficients.2 (sq_nonneg ‖d 1‖)
  have longitudinal : (4 * p.1.viscosity / p.1.depth) * ‖K (d 0)‖ ^ 2 ≤
      form p.1 (ofSecond (d 0)) (ofSecond (d 0)) := by
    rw [ofSecond_form, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have positive : 0 ≤ (p.1.viscosity / p.1.depth ^ 3) *
        ‖d 0 + p.1.depth ^ 2 • K (K (d 0))‖ ^ 2 := by positivity
    linarith
  have transverse : 0 ≤ (p.1.viscosity * p.1.depth) * ‖K (d 1)‖ ^ 2 := by positivity
  simp only [div_eq_mul_inv] at coefficientFirst coefficientSecond
  nlinarith [norm_nonneg (massMap p (primitiveData d)), norm_nonneg (strainMap p d)]

theorem inclusion_norm (p : Point) (v : V p) : ‖inclusion p v‖ ≤ ‖v‖ := by
  have square : ‖inclusion p v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (scalarInclusion_norm p (v i))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 square

def scalarTrace (p : Point) : ScalarH p →L[ℝ] ℝ :=
  trace.comp ((coord 0).comp (massCoordinates p).symm.toContinuousLinearMap)

theorem scalarTrace_coordinates (p : Point) (d : Data) :
    scalarTrace p (massCoordinates p d) = trace (d 0) := by
  simp only [scalarTrace, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem scalarTrace_bound (p : Point) (u : ScalarH p) :
    |scalarTrace p u| ^ 2 ≤ (p.1.depth / p.1.density) * ‖u‖ ^ 2 := by
  obtain ⟨d, rfl⟩ := (massCoordinates p).surjective u
  rw [scalarTrace_coordinates, massCoordinates_norm]
  have traceSize := (sq_le_sq₀ (abs_nonneg (trace (d 0))) (norm_nonneg (d 0))).2 (trace_bound (d 0))
  have size := massMap_norm_sq p d
  have h := depth_pos p.2
  have r := density_pos p.2
  have first : 0 ≤ p.1.density * p.1.depth * ‖K (d 0)‖ ^ 2 := by positivity
  have last : 0 ≤ p.1.density * p.1.depth * ‖d 1‖ ^ 2 := by positivity
  have bound : (p.1.density / p.1.depth) * ‖d 0‖ ^ 2 ≤ ‖massMap p d‖ ^ 2 := by
    simp only [div_eq_mul_inv]
    nlinarith
  have scaled := mul_le_mul_of_nonneg_left bound (div_nonneg h.le r.le)
  have cancel : (p.1.depth / p.1.density) * (p.1.density / p.1.depth) = 1 := by field_simp
  rw [← mul_assoc, cancel, one_mul] at scaled
  exact traceSize.trans scaled

def normalTrace (p : Point) : H p →L[ℝ] PhaseVector := mapPhases (scalarTrace p)

theorem normalTrace_bound (p : Point) (u : H p) :
    ‖normalTrace p u‖ ^ 2 ≤ (p.1.depth / p.1.density) * ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖scalarTrace p (u i)‖ ^ 2 ≤ _
  simpa only [Real.norm_eq_abs] using scalarTrace_bound p (u i)

def projectProfiles (p : Point) (v : V p) : PhaseTest :=
  fun i => ofSecond ((strainCoordinates p).symm (v i) 0)

theorem projectProfiles_curvature (p : Point) (v : V p) (i : Fin 2) :
    projectProfiles p v i = ofSecond (projectCurvature p v i) := rfl

theorem projectProfiles_contraction (p : Point) (v : V p) :
    phaseEnergyNorm p.1 (projectProfiles p v) ≤ ‖v‖ := by
  have component : ∀ i, form p.1 (projectProfiles p v i) (projectProfiles p v i) ≤ ‖v i‖ ^ 2 := by
    intro i
    obtain ⟨d, same⟩ := (strainCoordinates p).surjective (v i)
    have h := depth_pos p.2
    have m := viscosity_pos p.2
    have size := strainMap_norm_sq p d
    rw [← same, strainCoordinates_norm]
    change form p.1 (ofSecond ((strainCoordinates p).symm (v i) 0))
      (ofSecond ((strainCoordinates p).symm (v i) 0)) ≤ _
    rw [← same, ContinuousLinearEquiv.symm_apply_apply]
    have first : 0 ≤ (p.1.viscosity / p.1.depth) * ‖d 1‖ ^ 2 := by positivity
    have second : 0 ≤ (p.1.viscosity * p.1.depth) * ‖K (d 1)‖ ^ 2 := by positivity
    linarith
  have square : phaseEnergyNorm p.1 (projectProfiles p v) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [phaseEnergyNorm_sq p.2, phaseForm, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum (fun i _ => component i)
  have positive : 0 ≤ phaseEnergyNorm p.1 (projectProfiles p v) := norm_nonneg _
  exact (sq_le_sq₀ positive (norm_nonneg v)).1 square

theorem normalTrace_projectProfiles (p : Point) (v : V p) (i : Fin 2) :
    normalTrace p (inclusion p v) i = (projectProfiles p v i).top := by
  obtain ⟨d, same⟩ := (strainCoordinates p).surjective (v i)
  change scalarTrace p (scalarInclusion p (v i)) = _
  rw [← same, scalarInclusion_coordinates, scalarTrace_coordinates, primitiveData_apply]
  simp only [projectProfiles, ← same, ContinuousLinearEquiv.symm_apply_apply, ofSecond_top]

def longitudinalData : Data →L[ℝ] Data := bundle ![coord 0, 0]

theorem longitudinalData_apply (d : Data) :
    longitudinalData d = WithLp.toLp 2 ![d 0, 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

def scalarLongitudinal (p : Point) : ScalarV p →L[ℝ] ScalarV p :=
  (strainCoordinates p).toContinuousLinearMap.comp
    (longitudinalData.comp (strainCoordinates p).symm.toContinuousLinearMap)

theorem scalarLongitudinal_coordinates (p : Point) (d : Data) :
    scalarLongitudinal p (strainCoordinates p d) = strainCoordinates p (longitudinalData d) := by
  simp only [scalarLongitudinal, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarLongitudinal_orthogonal (p : Point) (v : ScalarV p) :
    inner ℝ (scalarLongitudinal p v) (v - scalarLongitudinal p v) = 0 := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p).surjective v
  rw [scalarLongitudinal_coordinates, ← map_sub]
  change inner ℝ (strainMap p (longitudinalData d)) (strainMap p (d - longitudinalData d)) = 0
  rw [strainMap_inner, ofSecond_form]
  simp [longitudinalData_apply]

def longitudinal (p : Point) : V p →L[ℝ] V p := mapPhases (scalarLongitudinal p)

theorem longitudinal_idempotent (p : Point) (v : V p) :
    longitudinal p (longitudinal p v) = longitudinal p v := by
  apply PiLp.ext
  intro i
  obtain ⟨d, same⟩ := (strainCoordinates p).surjective (v i)
  change scalarLongitudinal p (scalarLongitudinal p (v i)) = scalarLongitudinal p (v i)
  rw [← same, scalarLongitudinal_coordinates, scalarLongitudinal_coordinates]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

theorem longitudinal_orthogonal (p : Point) (v : V p) :
    inner ℝ (longitudinal p v) (v - longitudinal p v) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact scalarLongitudinal_orthogonal p (v i)

theorem longitudinal_norm_split (p : Point) (v : V p) :
    ‖v‖ ^ 2 = ‖longitudinal p v‖ ^ 2 + ‖v - longitudinal p v‖ ^ 2 := by
  have orthogonal := longitudinal_orthogonal p v
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v] at orthogonal
  have square := norm_sub_sq_real v (longitudinal p v)
  linarith

theorem longitudinal_contraction (p : Point) (v : V p) : ‖longitudinal p v‖ ≤ ‖v‖ := by
  have split := longitudinal_norm_split p v
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖v - longitudinal p v‖])

theorem longitudinal_profile_norm (p : Point) (v : V p) :
    ‖longitudinal p v‖ = phaseEnergyNorm p.1 (projectProfiles p v) := by
  have component : ∀ i, ‖scalarLongitudinal p (v i)‖ ^ 2 =
      form p.1 (projectProfiles p v i) (projectProfiles p v i) := by
    intro i
    obtain ⟨d, same⟩ := (strainCoordinates p).surjective (v i)
    rw [← same, scalarLongitudinal_coordinates, strainCoordinates_norm, strainMap_norm_sq]
    simp only [longitudinalData_apply]
    change _ = form p.1 (ofSecond ((strainCoordinates p).symm (v i) 0))
      (ofSecond ((strainCoordinates p).symm (v i) 0))
    rw [← same, ContinuousLinearEquiv.symm_apply_apply]
    simp
  have square : ‖longitudinal p v‖ ^ 2 = phaseEnergyNorm p.1 (projectProfiles p v) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, phaseEnergyNorm_sq p.2, phaseForm]
    exact Finset.sum_congr rfl (fun i _ => component i)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 square

def liftProfiles (p : Point) (phi : PhaseTest) : V p :=
  WithLp.toLp 2 (fun i => strainCoordinates p (WithLp.toLp 2 ![(phi i).secondL2, 0]))

theorem projectProfiles_liftProfiles (p : Point) (phi : PhaseTest) (i : Fin 2) :
    ProfileEquivalent (projectProfiles p (liftProfiles p phi) i) (phi i) := by
  change (ofSecond ((strainCoordinates p).symm
    (strainCoordinates p (WithLp.toLp 2 ![(phi i).secondL2, 0])) 0)).secondL2 = _
  rw [ContinuousLinearEquiv.symm_apply_apply, ofSecond_second]
  rfl

theorem liftProfiles_norm (p : Point) (phi : PhaseTest) :
    ‖liftProfiles p phi‖ = phaseEnergyNorm p.1 phi := by
  have square : ‖liftProfiles p phi‖ ^ 2 = phaseEnergyNorm p.1 phi ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, phaseEnergyNorm_sq p.2, phaseForm]
    apply Finset.sum_congr rfl
    intro i _
    change ‖strainCoordinates p (WithLp.toLp 2 ![(phi i).secondL2, 0])‖ ^ 2 = _
    rw [strainCoordinates_norm, strainMap_norm_sq]
    have same : ProfileEquivalent (ofSecond (phi i).secondL2) (phi i) := ofSecond_second _
    have pairing := (equivalent_pairings p.1 same (ofSecond (phi i).secondL2)).2
    have sameRight : form p.1 (phi i) (ofSecond (phi i).secondL2) = form p.1 (phi i) (phi i) := by
      obtain ⟨values, slopes, seconds⟩ := equivalent_L2 same
      simp only [form, depthCurvature, values, slopes, seconds]
    simpa using pairing.trans sameRight
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 square

theorem liftProfiles_top (p : Point) (phi : PhaseTest) (i : Fin 2) :
    normalTrace p (inclusion p (liftProfiles p phi)) i = (phi i).top := by
  rw [normalTrace_projectProfiles]
  exact equivalent_top (projectProfiles_liftProfiles p phi i)

theorem liftProfiles_inner (p : Point) (phi : PhaseTest) (v : V p) :
    inner ℝ (liftProfiles p phi) v =
      ∑ i, form p.1 (phi i) (projectProfiles p v i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨d, same⟩ := (strainCoordinates p).surjective (v i)
  change inner ℝ (strainCoordinates p (WithLp.toLp 2 ![(phi i).secondL2, 0])) (v i) = _
  rw [← same]
  change inner ℝ (strainMap p (WithLp.toLp 2 ![(phi i).secondL2, 0])) (strainMap p d) = _
  rw [strainMap_inner]
  simp only [projectProfiles, ← same, ContinuousLinearEquiv.symm_apply_apply]
  have pairing := (equivalent_pairings p.1 (ofSecond_second (phi i).secondL2) (ofSecond (d 0))).2
  simpa using pairing

def energyData (p : Point) (d transverse : Fin 2 → L2) : H p :=
  WithLp.toLp 2 (fun i => massCoordinates p (WithLp.toLp 2 ![d i, transverse i]))

theorem energyData_coordinates (p : Point) (d transverse : Fin 2 → L2) (i : Fin 2) :
    (massCoordinates p).symm (energyData p d transverse i) = WithLp.toLp 2 ![d i, transverse i] :=
  (massCoordinates p).symm_apply_apply _

def verticalValue (p : Point) (u : H p) (i : Fin 2) (y : ℝ) : ℝ :=
  primitive ((massCoordinates p).symm (u i) 0) y

def transverseValue (p : Point) (u : H p) (i : Fin 2) : L2 :=
  (massCoordinates p).symm (u i) 1

theorem verticalValue_bottom (p : Point) (u : H p) (i : Fin 2) : verticalValue p u i 0 = 0 :=
  primitive_zero _

theorem normalTrace_verticalValue (p : Point) (u : H p) (i : Fin 2) :
    normalTrace p u i = verticalValue p u i 1 := trace_primitive _

theorem scalarInclusion_not_surjective (p : Point) : ¬Function.Surjective (scalarInclusion p) := by
  intro onto
  obtain ⟨v, same⟩ := onto (massCoordinates p (WithLp.toLp 2 ![(0 : L2), one]))
  let d := (strainCoordinates p).symm v
  have decoded : primitiveData d = WithLp.toLp 2 ![(0 : L2), one] := by
    apply (massCoordinates p).injective
    exact same
  have constant : K (d 1) = one := congrArg (fun x : Data => x 1) decoded
  exact one_not_range_K ⟨d 1, constant⟩

theorem inclusion_not_surjective (p : Point) : ¬Function.Surjective (inclusion p) := by
  intro onto
  apply scalarInclusion_not_surjective p
  intro u
  obtain ⟨v, same⟩ := onto (WithLp.toLp 2 (fun _ : Fin 2 => u))
  exact ⟨v 0, congrArg (fun x : H p => x 0) same⟩

end
end Navier.Semantics.FreeSurfaceHilbert
