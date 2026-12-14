import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Geometry
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.SourceSamples

/-! From the solved dense height to the signed Fourier polynomial of each
Cartesian weak load on the cubic-area graph. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Continuation (heightRow inverseRootTwo)
open Projection (BasisIndex)
open GraphFlux (ExactSpectrum GaussianRadical)
open GraphFlux.ExactSpectrum (rational value value_rational)
open GraphStress (heightGradient slopeSquare)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

abbrev HeightPowers := Fin 3 → Fin 3 → Fin 2 → ℚ

def Path.rationalHeight (path : Path) : HeightPowers :=
  fun j m ph => (path.coefficient j).rational.height m ph

def Path.inverseRootTwoHeight (path : Path) : HeightPowers :=
  fun j m ph => (path.coefficient j).inverseRootTwo.height m ph

def phaseField (p : Parameters) (θ : ℝ) (a b : HeightPowers) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 (fun ph =>
    Trajectory.powerValue θ (fun j => a j m ph) +
      inverseRootTwo * Trajectory.powerValue θ (fun j => b j m ph)))

theorem Path.graph_eq_phaseField (path : Path) (θ : ℝ) :
    path.graph θ = phaseField path.trajectory.parameters θ path.rationalHeight path.inverseRootTwoHeight := by
  unfold Path.graph Wake.coefficientSurface phaseField
  congr 1
  funext m
  apply PiLp.ext
  intro ph
  simp only [Path.coefficients_limbwise, Continuation.StageState.coordinate_height,
    Path.rationalHeight, Path.inverseRootTwoHeight]

def inverseRootTwoSpectrum : ExactSpectrum :=
  AddMonoidAlgebra.single 0 (⟨⟨0, 1 / 2⟩, 0⟩ : GaussianRadical)

theorem value_inverseRootTwoSpectrum (x : Horizontal) :
    value x inverseRootTwoSpectrum = (inverseRootTwo : ℂ) := by
  have inv : inverseRootTwo = Real.sqrt 2 / 2 := by
    rw [inverseRootTwo, ← one_div,
      div_eq_div_iff (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num),
      ← pow_two, Real.sq_sqrt (by norm_num), one_mul]
  simp [inverseRootTwoSpectrum, inv, value, Complex.ext_iff, div_eq_mul_inv, mul_comm]

def splitTimeBand (a b : HeightPowers) : TimeSpectrum :=
  timeBand a + C inverseRootTwoSpectrum * timeBand b

def limbField (p : Parameters) (θ : ℝ) (a : HeightPowers) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 (fun ph => Trajectory.powerValue θ (fun j => a j m ph)))

theorem phaseField_eq_limbFields (p : Parameters) (θ : ℝ) (a b : HeightPowers) (x : Horizontal) :
    phaseField p θ a b x = limbField p θ a x + inverseRootTwo * limbField p θ b x := by
  simp only [phaseField, limbField, physicalHeight, bandHeight, height_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Path.stored_graph (c : Trajectory) (θ : ℝ) : (Path.stored c).graph θ = c.graph θ := by
  funext x
  rw [Path.graph_eq_phaseField, phaseField_eq_limbFields]
  simp only [limbField, Path.rationalHeight, Path.inverseRootTwoHeight, Path.stored_heightCoefficient,
    Path.stored_inverseRootTwoHeightCoefficient]
  simp [Path.stored, Trajectory.graph, Trajectory.powerValue, physicalHeight, bandHeight, height_apply]

theorem timeValue_splitTimeBand (p : Parameters) (a b : HeightPowers) (θ : ℝ) (x : Horizontal) :
    timeValue p θ x (splitTimeBand a b) = (phaseField p θ a b x : ℂ) := by
  simp only [splitTimeBand, map_add, map_mul, timeValue_C, value_inverseRootTwoSpectrum,
    timeValue_timeBand, phaseField_eq_limbFields, limbField, Complex.ofReal_add, Complex.ofReal_mul]

def Path.heightTime (path : Path) : TimeSpectrum :=
  splitTimeBand path.rationalHeight path.inverseRootTwoHeight

def Path.slopePowers (path : Path) (a : Fin 2) (h : HeightPowers) : HeightPowers :=
  fun j m ph => Projection.waveQ path.trajectory.parametersQ.fundamental m a * Stretching.quarterTurn (h j m) ph

def Path.slopeTime (path : Path) (a : Fin 2) : TimeSpectrum :=
  splitTimeBand (path.slopePowers a path.rationalHeight) (path.slopePowers a path.inverseRootTwoHeight)

def Path.slopeSquareTime (path : Path) : TimeSpectrum := path.slopeTime 0 ^ 2 + path.slopeTime 1 ^ 2

def Path.depthTime (path : Path) : TimeSpectrum :=
  1 + C (rational path.trajectory.parametersQ.depth⁻¹) * path.heightTime

theorem Path.timeValue_heightTime (path : Path) (θ : ℝ) (x : Horizontal) :
    timeValue path.trajectory.parameters θ x path.heightTime = (path.graph θ x : ℂ) := by
  rw [path.graph_eq_phaseField, Path.heightTime, timeValue_splitTimeBand]

theorem Path.slope_eq_phaseField (path : Path) (θ : ℝ) (x : Horizontal) (a : Fin 2) :
    heightGradient (path.graph θ) x a = phaseField path.trajectory.parameters θ
      (path.slopePowers a path.rationalHeight) (path.slopePowers a path.inverseRootTwoHeight) x := by
  rw [GraphStress.heightGradient, path.graph_eq_phaseField, phaseField, physicalHeight_horizontalPartial]
  unfold phaseField
  congr 1
  funext m
  apply PiLp.ext
  intro ph
  simp only [PiLp.smul_apply, FreeSurfaceModeTraction.phaseTurn_apply, smul_eq_mul]
  fin_cases ph <;>
    simp [Path.slopePowers, Stretching.quarterTurn, Trajectory.powerValue,
      Projection.waveQ_cast path.trajectory.parameters _ rfl,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem Path.timeValue_slopeTime (path : Path) (θ : ℝ) (x : Horizontal) (a : Fin 2) :
    timeValue path.trajectory.parameters θ x (path.slopeTime a) = (heightGradient (path.graph θ) x a : ℂ) := by
  rw [path.slope_eq_phaseField, Path.slopeTime, timeValue_splitTimeBand]

theorem Path.timeValue_slopeSquareTime (path : Path) (θ : ℝ) (x : Horizontal) :
    timeValue path.trajectory.parameters θ x path.slopeSquareTime =
      (slopeSquare (heightGradient (path.graph θ) x) : ℂ) := by
  simp [Path.slopeSquareTime, slopeSquare, path.timeValue_slopeTime]

theorem Path.timeValue_depthTime (path : Path) (θ : ℝ) (x : Horizontal) :
    timeValue path.trajectory.parameters θ x path.depthTime =
      (depthCoordinate path.trajectory.parameters (path.graph θ x) : ℂ) := by
  simp only [Path.depthTime, map_add, map_one, map_mul, timeValue_C, value_rational,
    path.timeValue_heightTime]
  norm_cast
  rw [Rat.cast_inv]
  change 1 + path.trajectory.parameters.physical.1.depth⁻¹ * path.graph θ x = _
  unfold depthCoordinate
  field_simp [path.trajectory.parameters.physical.2.depth.ne']
  ring

/-- Only the depth chart changes in the original Cartesian test polynomial. -/
def Path.basisGraphTime (path : Path) (k : BasisIndex) (a : Fin 3) : TimeSpectrum :=
  (basisDepth path.trajectory k a).eval₂ C path.depthTime

def Path.graphLoadTime (path : Path) (k : BasisIndex) : TimeSpectrum :=
  areaTime path.slopeSquareTime * ∑ a, loadTime path.trajectory a * path.basisGraphTime k a

def Path.graphDensity (path : Path) (k : BasisIndex) (θ : ℝ) (x : Horizontal) : ℝ :=
  GraphMechanical.areaPolynomial (slopeSquare (heightGradient (path.graph θ) x)) *
    ∑ a, path.trajectory.applied θ x a * Projection.indexedBasis path.trajectory.parameters k (path.graph θ x) x a

theorem Path.timeValue_basisGraphTime (path : Path) (k : BasisIndex) (a : Fin 3) (θ : ℝ) (x : Horizontal) :
    timeValue path.trajectory.parameters θ x (path.basisGraphTime k a) =
      (Projection.indexedBasis path.trajectory.parameters k (path.graph θ x) x a : ℂ) := by
  rw [Path.basisGraphTime, Polynomial.hom_eval₂, path.timeValue_depthTime]
  have constants : (timeValue path.trajectory.parameters θ x).comp C =
      value (path.trajectory.parameters.fundamental • x) := RingHom.ext (timeValue_C _ _ _)
  rw [constants]
  change GraphKinetic.depthValue path.trajectory.parameters (path.graph θ x) x (basisDepth path.trajectory k a) = _
  exact depthValue_basisDepth _ _ _ _ _

theorem Path.timeValue_graphLoadTime (path : Path) (k : BasisIndex) (θ : ℝ) (x : Horizontal) :
    timeValue path.trajectory.parameters θ x (path.graphLoadTime k) = (path.graphDensity k θ x : ℂ) := by
  simp only [Path.graphLoadTime, map_mul, map_sum,
    timeValue_areaTime _ _ _ _ _ (path.timeValue_slopeSquareTime θ x), timeValue_loadTime,
    path.timeValue_basisGraphTime, Path.graphDensity, Complex.ofReal_mul, Complex.ofReal_sum]

private theorem splitTimeBand_degree (a b : HeightPowers) (d : ℕ)
    (ha : ∀ j : Fin 3, d < j.val → ∀ m ph, a j m ph = 0)
    (hb : ∀ j : Fin 3, d < j.val → ∀ m ph, b j m ph = 0) :
    (splitTimeBand a b).natDegree ≤ d :=
  natDegree_add_le_of_degree_le (timeBand_degree a ha)
    ((natDegree_C_mul_le _ _).trans (timeBand_degree b hb))

theorem Path.heightTime_degree (path : Path) : path.heightTime.natDegree ≤ path.trajectory.temporalDegree :=
  splitTimeBand_degree _ _ _ (fun j hj m ph => (path.heightCoefficient_zero j m ph hj).1)
    (fun j hj m ph => (path.heightCoefficient_zero j m ph hj).2)

theorem Path.slopeTime_degree (path : Path) (a : Fin 2) :
    (path.slopeTime a).natDegree ≤ path.trajectory.temporalDegree := by
  apply splitTimeBand_degree
  · intro j hj m ph
    fin_cases ph <;> simp [Path.slopePowers, Stretching.quarterTurn, Path.rationalHeight,
      fun i => (path.heightCoefficient_zero j m i hj).1]
  · intro j hj m ph
    fin_cases ph <;> simp [Path.slopePowers, Stretching.quarterTurn, Path.inverseRootTwoHeight,
      fun i => (path.heightCoefficient_zero j m i hj).2]

theorem Path.depthTime_degree (path : Path) : path.depthTime.natDegree ≤ path.trajectory.temporalDegree :=
  natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans path.heightTime_degree)

theorem Path.graphLoadTime_degree (path : Path) {k : BasisIndex} (active : path.trajectory.active k) :
    (path.graphLoadTime k).natDegree ≤ 1 + (path.trajectory.depthDegree + 6) * path.trajectory.temporalDegree := by
  have square : path.slopeSquareTime.natDegree ≤ 2 * path.trajectory.temporalDegree :=
    natDegree_add_le_of_degree_le (natDegree_pow_le_of_le 2 (path.slopeTime_degree 0))
      (natDegree_pow_le_of_le 2 (path.slopeTime_degree 1))
  have area : (areaTime path.slopeSquareTime).natDegree ≤ 6 * path.trajectory.temporalDegree := by
    exact (areaTime_degree _).trans ((Nat.mul_le_mul_left 3 square).trans_eq (Nat.mul_assoc 3 2 _).symm)
  have load : (∑ a, loadTime path.trajectory a * path.basisGraphTime k a).natDegree ≤
      1 + path.trajectory.depthDegree * path.trajectory.temporalDegree := by
    apply natDegree_sum_le_of_forall_le
    intro a _
    apply natDegree_mul_le_of_le (loadTime_degree path.trajectory a)
    exact (natDegree_eval₂_C_le _ _).trans
      (Nat.mul_le_mul (basisDepth_degree path.trajectory active a) path.depthTime_degree)
  exact (natDegree_mul_le_of_le area load).trans (by rw [Nat.add_mul]; omega)

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
