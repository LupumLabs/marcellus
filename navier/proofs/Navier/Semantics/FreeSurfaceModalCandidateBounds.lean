import Navier.Semantics.FreeSurfaceModalCandidateResidual

/-! Explicit frequency-dependent constants and rational stored-shape moments. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateBounds

open Set MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePolynomial
  FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceModalCandidateLift FreeSurfaceModalCandidateResidual FreeSurfaceSourceCell FreeSurfaceSourceDual
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

theorem K_contract (f : L2) : ‖K f‖ ≤ ‖f‖ := by
  have bound := K_norm_sq f
  nlinarith [norm_nonneg (K f), norm_nonneg f, sq_nonneg ‖f‖]

def massUpper (p : Point) (k : Frequency) : ℝ :=
  Real.sqrt (p.1.density * p.1.depth + p.1.density / (waveNumber k ^ 2 * p.1.depth))

theorem massUpper_nonneg (p : Point) (k : Frequency) : 0 ≤ massUpper p k := Real.sqrt_nonneg _

theorem massMap_upper (p : Point) (k : Frequency) (d : Data) :
    ‖massMap p k d‖ ≤ massUpper p k * ‖d‖ := by
  have h := p.2.depth
  have rho := p.2.density
  have lam := waveNumber_pos k
  have A : 0 ≤ p.1.density * p.1.depth := by positivity
  have B : 0 ≤ p.1.density / (waveNumber k ^ 2 * p.1.depth) := by positivity
  have kd := (sq_le_sq₀ (norm_nonneg (K (d 0))) (norm_nonneg (d 0))).2 (K_contract (d 0))
  have dn : ‖d‖ ^ 2 = ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (massUpper_nonneg p k) (norm_nonneg d))).mp
  rw [mul_pow, massUpper, Real.sq_sqrt (add_nonneg A B), massMap_norm_sq, dn]
  nlinarith [mul_le_mul_of_nonneg_left kd A, mul_nonneg B (sq_nonneg ‖d 1‖)]

theorem primitiveData_contract (d : Data) : ‖FreeSurfaceHilbert.primitiveData d‖ ≤ ‖d‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg d)).mp
  have first := (sq_le_sq₀ (norm_nonneg (K (d 0))) (norm_nonneg (d 0))).2 (K_contract (d 0))
  have second := (sq_le_sq₀ (norm_nonneg (K (d 1))) (norm_nonneg (d 1))).2 (K_contract (d 1))
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  change ‖K (d 0)‖ ^ 2 + ‖K (d 1)‖ ^ 2 ≤ ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2
  exact add_le_add first second

def inclusionCap (p : Point) (k : Frequency) : ℝ := massUpper p k * strainLower p k

theorem inclusionCap_nonneg (p : Point) (k : Frequency) : 0 ≤ inclusionCap p k :=
  mul_nonneg (massUpper_nonneg p k) (strainLower_pos p k).le

theorem scalarInclusion_bound (p : Point) (k : Frequency) (v : ScalarV p k) :
    ‖scalarInclusion p k v‖ ≤ inclusionCap p k * ‖v‖ := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarInclusion_coordinates, massCoordinates_norm, strainCoordinates_norm]
  exact (massMap_upper p k _).trans
    ((mul_le_mul_of_nonneg_left (primitiveData_contract d) (massUpper_nonneg p k)).trans
      ((mul_le_mul_of_nonneg_left (strainMap_lower p k d) (massUpper_nonneg p k)).trans_eq
        (by dsimp [inclusionCap]; ring)))

theorem inclusion_bound (p : Point) (k : Frequency) (v : V p k) :
    ‖inclusion p k v‖ ≤ inclusionCap p k * ‖v‖ := by
  have each (i : Fin 2) : ‖inclusion p k v i‖ ^ 2 ≤ inclusionCap p k ^ 2 * ‖v i‖ ^ 2 := by
    change ‖scalarInclusion p k (v i)‖ ^ 2 ≤ _
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inclusionCap_nonneg p k) (norm_nonneg (v i)))).2
        (scalarInclusion_bound p k (v i))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inclusionCap_nonneg p k) (norm_nonneg v))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [each 0, each 1]

theorem massDual_bound (p : Point) (k : Frequency) (u : H p k) :
    ‖massDual p k u‖ ≤ inclusionCap p k * ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (inclusionCap_nonneg p k) (norm_nonneg u))
  intro v
  rw [massDual_apply]
  exact (norm_inner_le_norm u (inclusion p k v)).trans
    ((mul_le_mul_of_nonneg_left (inclusion_bound p k v) (norm_nonneg u)).trans_eq (by ring))

def curvatureMoment (chart : free_surface.Chart) : ℚ :=
  moment ((storedPolynomial (Navier.FreeSurface.Meaning.semanticWords chart)).derivative.derivative ^ 2)

theorem curvatureMoment_norm (chart : free_surface.Chart) :
    ‖(profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2‖ ^ 2 =
      (curvatureMoment chart : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ ((profile _).second_memLp.toLp _) ((profile _).second_memLp.toLp _) = _
  rw [inner_toLp, unitIntegral_eq_interval]
  change (∫ y in (0 : ℝ)..1,
    curvature (Navier.FreeSurface.Meaning.semanticWords chart) y *
      curvature (Navier.FreeSurface.Meaning.semanticWords chart) y) =
    (moment ((storedPolynomial (Navier.FreeSurface.Meaning.semanticWords chart)).derivative.derivative ^ 2) : ℝ)
  rw [← integral_eval]
  apply intervalIntegral.integral_congr
  intro y _
  simp [curvature, realPolynomial, Polynomial.derivative_map, pow_two]

def curvatureSize (chart : free_surface.Chart) : ℝ := Real.sqrt (curvatureMoment chart : ℝ)

theorem curvatureSize_eq (chart : free_surface.Chart) :
    curvatureSize chart = ‖(profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2‖ := by
  rw [curvatureSize, ← curvatureMoment_norm, Real.sqrt_sq (norm_nonneg _)]

def strainUpper (p : Point) (k : Frequency) : ℝ :=
  Real.sqrt (4 * p.1.viscosity / p.1.depth +
    p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3) * (1 + (waveNumber k * p.1.depth) ^ 2) ^ 2)

def shapeFormCap (p : Point) (k : Frequency) (chart : free_surface.Chart) : ℝ :=
  strainUpper p k * curvatureSize chart

def shapeMassCap (p : Point) (k : Frequency) (chart : free_surface.Chart) : ℝ :=
  massUpper p k * curvatureSize chart

theorem chartScalar_form_bound (p : Point) (k : Frequency) (chart : free_surface.Chart) :
    ‖chartScalar p k chart‖ ≤ shapeFormCap p k chart := by
  let f := (profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2
  have h := p.2.depth
  have mu := p.2.viscosity
  have lam := waveNumber_pos k
  have first : 0 ≤ 4 * p.1.viscosity / p.1.depth := by positivity
  have second : 0 ≤ p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3) := by positivity
  have B : 0 ≤ (waveNumber k * p.1.depth) ^ 2 := sq_nonneg _
  have kf := K_contract f
  have kkf := (K_contract (K f)).trans kf
  have sum : ‖f + (waveNumber k * p.1.depth) ^ 2 • K (K f)‖ ≤
      (1 + (waveNumber k * p.1.depth) ^ 2) * ‖f‖ := by
    calc
      _ ≤ ‖f‖ + ‖(waveNumber k * p.1.depth) ^ 2 • K (K f)‖ := norm_add_le _ _
      _ = ‖f‖ + (waveNumber k * p.1.depth) ^ 2 * ‖K (K f)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg B]
      _ ≤ ‖f‖ + (waveNumber k * p.1.depth) ^ 2 * ‖f‖ := by gcongr
      _ = _ := by ring
  have kfSq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).2 kf
  have sumSq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg f))).2 sum
  have nonnegative : 0 ≤ shapeFormCap p k chart := by
    dsimp [shapeFormCap, strainUpper, curvatureSize]; positivity
  apply (sq_le_sq₀ (norm_nonneg _) nonnegative).mp
  rw [shapeFormCap, curvatureSize_eq, mul_pow, strainUpper,
    Real.sq_sqrt (add_nonneg first (mul_nonneg second (sq_nonneg _)))]
  change ‖strainMap p k (WithLp.toLp 2 ![f, 0])‖ ^ 2 ≤ _
  rw [strainMap_norm_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left kfSq first, mul_le_mul_of_nonneg_left sumSq second]

theorem chartScalar_mass_bound (p : Point) (k : Frequency) (chart : free_surface.Chart) :
    ‖scalarInclusion p k (chartScalar p k chart)‖ ≤ shapeMassCap p k chart := by
  rw [chartScalar, scalarInclusion_coordinates, massCoordinates_norm]
  have dnorm : ‖WithLp.toLp 2 ![(profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2,
      (0 : L2)]‖ = curvatureSize chart := by
    rw [curvatureSize_eq]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  exact (massMap_upper p k _).trans
    ((mul_le_mul_of_nonneg_left (primitiveData_contract _) (massUpper_nonneg p k)).trans_eq
      (by rw [dnorm]; rfl))

theorem chartLift_norm (p : Point) (k : Frequency) (chart : free_surface.Chart) (q : PhaseVector) :
    ‖chartLift p k chart q‖ = ‖chartScalar p k chart‖ * ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, chartLift_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem chartLift_mass_norm (p : Point) (k : Frequency) (chart : free_surface.Chart) (q : PhaseVector) :
    ‖inclusion p k (chartLift p k chart q)‖ =
      ‖scalarInclusion p k (chartScalar p k chart)‖ * ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖WithLp.toLp 2 (fun i : Fin 2 => scalarInclusion p k (q i • chartScalar p k chart))‖ ^ 2 = _
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

def traceCap (p : Point) (k : Frequency) : ℝ :=
  (Real.sqrt (2 * p.1.viscosity * waveNumber k))⁻¹

theorem normalLoad_bound (p : Point) (k : Frequency) (n : PhaseVector) :
    ‖FreeSurfaceModeTraction.normalLoad p k n‖ ≤ traceCap p k * ‖n‖ := by
  have mu := p.2.viscosity
  have lam := waveNumber_pos k
  have positive : 0 < 2 * p.1.viscosity * waveNumber k := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by dsimp [traceCap]; positivity) (norm_nonneg n))).mp
  calc
    _ ≤ ‖n‖ ^ 2 / (2 * p.1.viscosity * waveNumber k) :=
      FreeSurfaceModeTraction.normalLoad_norm_sq_le p k n
    _ = (traceCap p k * ‖n‖) ^ 2 := by
      rw [mul_pow, traceCap, inv_pow, Real.sq_sqrt positive.le]
      ring

def qCap (r : free_surface.CellReconstruction) : ℝ :=
  max ‖endpointQ r.parameters r.force_start r.eta_start‖ ‖endpointQ r.parameters r.force_end r.eta_end‖

def targetCap (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) : ℝ :=
  let K := restoringWeight (actualPositivePoint r parameters) k
  max ‖decode r.force_start - K • decode r.eta_start‖ ‖decode r.force_end - K • decode r.eta_end‖

theorem qCap_nonneg (r : free_surface.CellReconstruction) : 0 ≤ qCap r :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem targetCap_nonneg (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) :
    0 ≤ targetCap r parameters k := (norm_nonneg _).trans (le_max_left _ _)

theorem q_bound (r : free_surface.CellReconstruction) (start t : ℝ)
    (inside : t ∈ Icc start (start + step)) : ‖q r start t‖ ≤ qCap r := by
  rw [q_affine]
  exact affine_bound start _ _ (le_max_left _ _) (le_max_right _ _) inside

theorem targetQ_affine (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    targetQ r parameters k start t =
      affine start (decode r.force_start - restoringWeight (actualPositivePoint r parameters) k • decode r.eta_start)
        (decode r.force_end - restoringWeight (actualPositivePoint r parameters) k • decode r.eta_end) t := by
  dsimp [targetQ, forcing, height, affine]
  module

theorem targetQ_bound (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ)
    (inside : t ∈ Icc start (start + step)) : ‖targetQ r parameters k start t‖ ≤ targetCap r parameters k := by
  rw [targetQ_affine]
  exact affine_bound start _ _ (le_max_left _ _) (le_max_right _ _) inside

def residualCap (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) : ℝ :=
  let p := actualPositivePoint r parameters
  traceCap p k * targetCap r parameters k + shapeFormCap p k r.chart * qCap r +
    inclusionCap p k * shapeMassCap p k r.chart * ‖qDot r‖

theorem shapeFormCap_nonneg (p : Point) (k : Frequency) (chart : free_surface.Chart) :
    0 ≤ shapeFormCap p k chart := by dsimp [shapeFormCap, strainUpper, curvatureSize]; positivity

theorem shapeMassCap_nonneg (p : Point) (k : Frequency) (chart : free_surface.Chart) :
    0 ≤ shapeMassCap p k chart :=
  mul_nonneg (massUpper_nonneg p k) (by dsimp [curvatureSize]; positivity)

theorem residualCap_nonneg (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) :
    0 ≤ residualCap r parameters k := by
  have a := targetCap_nonneg r parameters k
  have b := qCap_nonneg r
  have c := shapeFormCap_nonneg (actualPositivePoint r parameters) k r.chart
  have d := shapeMassCap_nonneg (actualPositivePoint r parameters) k r.chart
  have e := inclusionCap_nonneg (actualPositivePoint r parameters) k
  dsimp [residualCap, traceCap]
  positivity

theorem residual_bound (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ)
    (inside : t ∈ Icc start (start + step)) : ‖residual r parameters k start t‖ ≤ residualCap r parameters k := by
  let p := actualPositivePoint r parameters
  have first := (normalLoad_bound p k _).trans
    (mul_le_mul_of_nonneg_left (targetQ_bound r parameters k start t inside)
      (by dsimp [traceCap]; positivity))
  have second : ‖innerSL ℝ (chartLift p k r.chart (q r start t))‖ ≤ shapeFormCap p k r.chart * qCap r := by
    rw [innerSL_apply_norm, chartLift_norm]
    exact mul_le_mul (chartScalar_form_bound p k r.chart) (q_bound r start t inside)
      (norm_nonneg _) (shapeFormCap_nonneg p k r.chart)
  have third := (massDual_bound p k (inclusion p k (chartLift p k r.chart (qDot r)))).trans
    (mul_le_mul_of_nonneg_left (show ‖inclusion p k (chartLift p k r.chart (qDot r))‖ ≤
      shapeMassCap p k r.chart * ‖qDot r‖ by
        rw [chartLift_mass_norm]
        exact mul_le_mul_of_nonneg_right (chartScalar_mass_bound p k r.chart) (norm_nonneg _))
      (inclusionCap_nonneg p k))
  exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
    ((add_le_add (add_le_add first second) third).trans_eq (by dsimp [residualCap, p]; ring)))

def kinematicCap (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) : ℝ :=
  heightScale (actualPositivePoint r parameters) k *
    (‖FreeSurfaceSourceCharges.heightRate r‖ + |(beta (Navier.FreeSurface.Meaning.semanticWords r.chart) : ℝ)| * qCap r)

theorem kinematic_bound (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ)
    (inside : t ∈ Icc start (start + step)) :
    ‖physicalKinematicInsert (actualPositivePoint r parameters) k
      (FreeSurfaceSourceCharges.kinematicDiscrepancy r start t)‖ ≤
      kinematicCap r parameters k := by
  rw [physicalKinematicInsert_norm]
  apply mul_le_mul_of_nonneg_left _ (heightScale_pos _ k).le
  exact (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (q_bound r start t inside) (abs_nonneg _)))

theorem residual_squared_integral (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    (∫ t, ‖residual r parameters k start t‖ ^ 2 ∂FreeSurfaceTimeCertificate.cellMeasure start) ≤
      step * residualCap r parameters k ^ 2 := by
  have mem := continuous_memLp _ (residual_continuous r parameters k start) start (start + step)
  have bound := integral_mono_ae mem.norm.integrable_sq (integrable_const (residualCap r parameters k ^ 2))
    (show (fun t => ‖residual r parameters k start t‖ ^ 2) ≤ᵐ[FreeSurfaceTimeCertificate.cellMeasure start]
      fun _ => residualCap r parameters k ^ 2 from by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (sq_le_sq₀ (norm_nonneg _) (residualCap_nonneg r parameters k)).2
          (residual_bound r parameters k start t ht))
  simp only [integral_const, smul_eq_mul] at bound
  change (∫ t, ‖residual r parameters k start t‖ ^ 2 ∂FreeSurfaceTimeCertificate.cellMeasure start) ≤
    (FreeSurfaceTimeCertificate.cellMeasure start).real univ * residualCap r parameters k ^ 2 at bound
  rwa [FreeSurfaceTimeCertificate.cellMeasure_real] at bound

end
end Navier.Semantics.FreeSurfaceModalCandidateBounds
