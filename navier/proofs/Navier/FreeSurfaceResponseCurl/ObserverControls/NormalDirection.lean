import Navier.FreeSurfaceResponseCurl.ObserverControls.HeightAndCurl
import Navier.FreeSurfaceResponse.CatalogueObservation.AffineCameraReceipt
import Navier.FreeSurfaceResponseCurl.GraphStress.Geometry
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical

/-! Vertical and horizontal normal readouts on mirror sine graphs. -/

namespace Navier.FreeSurfaceResponseCurl.ObserverControls

open Navier.FreeSurfaceResponse Navier.FreeSurface Navier.Semantics FreeSurfaceHorizontalRealization
open ReciprocalGraph CatalogueObservation FreeSurfaceCameraAdmissionBridge
open Aeneas Aeneas.Std Result NavierFreeSurfaceCameraSource MeasureTheory
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The `[1,0]` catalogue sine phase with coefficient `a`. -/
def sineCoefficients (a : ℝ) : Heights (Fin 3) :=
  fun m phase => if m = 0 ∧ phase = 1 then a else 0

def sineGraph (p : Parameters) (a : ℝ) : Horizontal → ℝ :=
  surface p responseBand (sineCoefficients a)

theorem sineGraph_apply (p : Parameters) (a : ℝ) (x : Horizontal) :
    sineGraph p a x = (Real.sqrt 2 * a) * Real.sin (p.fundamental * x 0) := by
  rw [sineGraph, surface_eq_sum]
  simp [sineCoefficients, Fin.sum_univ_two, phaseField, phase,
    height_apply, angle, catalogue_words, Pi.smul_apply]
  ring

private theorem sineGraph_mean_zero (p : Parameters) (a : ℝ) : normalizedMean p (sineGraph p a) = 0 := by
  let h : HeightEnergy (Fin 3) := WithLp.toLp 2 (fun i => sineCoefficients a i.1 i.2)
  change normalizedMean p (MovingWetStage.Physical.graph p responseBand h) = 0
  exact MovingWetStage.Physical.graph_mean_zero p responseBand h

private theorem sineGraph_abs_le (p : Parameters) (a : ℝ) (x : Horizontal) :
    |sineGraph p a x| ≤ Real.sqrt 2 * |a| := by
  rw [sineGraph_apply, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem sineGraph_gradient_x (p : Parameters) (a : ℝ) (x : Horizontal) :
    GraphStress.heightGradient (sineGraph p a) x 0 =
      Real.sqrt 2 * a * p.fundamental * Real.cos (p.fundamental * x 0) := by
  unfold GraphStress.heightGradient horizontalPartial
  simp_rw [sineGraph_apply]
  have shift (t : ℝ) : (x + t • (Pi.single (0 : Fin 2) (1 : ℝ) : Horizontal)) 0 = x 0 + t := by simp
  simp_rw [shift]
  have linear : HasDerivAt (fun t : ℝ => p.fundamental * (x 0 + t)) p.fundamental 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul p.fundamental)
  rw [((linear.sin).const_mul (Real.sqrt 2 * a)).deriv]
  simp
  ring

private theorem sineGraph_gradient_y (p : Parameters) (a : ℝ) (x : Horizontal) :
    GraphStress.heightGradient (sineGraph p a) x 1 = 0 := by
  unfold GraphStress.heightGradient horizontalPartial
  have same : (fun t : ℝ => sineGraph p a (x + t • Pi.single (1 : Fin 2) 1)) = fun _ => sineGraph p a x := by
    funext t
    simp [sineGraph_apply]
  rw [same]
  simp

def graphUnitNormal (eta : Horizontal → ℝ) (x : Horizontal) : GraphStress.Vector :=
  GraphStress.unitNormal (GraphStress.heightGradient eta x)

private theorem sineGraph_normal_x (p : Parameters) (a : ℝ) :
    let s := Real.sqrt 2 * a * p.fundamental
    graphUnitNormal (sineGraph p a) 0 0 = -s / Real.sqrt (1 + s ^ 2) := by
  intro s
  have sx : GraphStress.heightGradient (sineGraph p a) 0 0 = s := by
    rw [sineGraph_gradient_x]
    simp [s]
  rw [graphUnitNormal, GraphStress.unitNormal_apply, GraphStress.slopeSquare, sx, sineGraph_gradient_y]
  simp [GraphStress.graphNormal, GraphStress.invSqrt, sx, div_eq_mul_inv]
  ring

private theorem sineGraph_normal_y (p : Parameters) (a : ℝ) :
    graphUnitNormal (sineGraph p a) 0 1 = 0 := by
  rw [graphUnitNormal, GraphStress.unitNormal_apply]
  simp [GraphStress.graphNormal, sineGraph_gradient_y]

/-- Mirror sine graphs stay above the bed. They give the same vertical
normal everywhere and opposite signed horizontal normals at the origin. -/
theorem opposite_wet_sine_normals (p : Parameters) (a : ℝ) (positive : 0 < a)
    (wet : Real.sqrt 2 * a < p.physical.1.depth) :
    let etaPlus := sineGraph p a
    let etaMinus := sineGraph p (-a)
    (∀ x, -p.physical.1.depth < etaPlus x ∧ -p.physical.1.depth < etaMinus x) ∧
      normalizedMean p etaPlus = 0 ∧ normalizedMean p etaMinus = 0 ∧
      (∀ obs : HeightObserver,
        obs.measure p responseBand (sineCoefficients a) = 0 ∧
        obs.measure p responseBand (sineCoefficients (-a)) = 0) ∧
      (∀ x, graphUnitNormal etaPlus x 2 = graphUnitNormal etaMinus x 2) ∧
      (GraphHeightUpdate.quarterFootprintMetres p).mean (fun x => graphUnitNormal etaPlus x 2) =
        (GraphHeightUpdate.quarterFootprintMetres p).mean (fun x => graphUnitNormal etaMinus x 2) ∧
      (∀ j : Fin 2, graphUnitNormal etaMinus 0 j.castSucc = -graphUnitNormal etaPlus 0 j.castSucc) ∧
      graphUnitNormal etaPlus 0 0 < 0 ∧ 0 < graphUnitNormal etaMinus 0 0 := by
  intro etaPlus etaMinus
  have bothWet (x : Horizontal) : -p.physical.1.depth < etaPlus x ∧ -p.physical.1.depth < etaMinus x := by
    constructor
    · exact (abs_lt.mp ((sineGraph_abs_le p a x).trans_lt (by simpa only [abs_of_pos positive] using wet))).1
    · exact (abs_lt.mp ((sineGraph_abs_le p (-a) x).trans_lt (by simpa only [abs_neg, abs_of_pos positive] using wet))).1
  have vertical (x : Horizontal) : graphUnitNormal etaPlus x 2 = graphUnitNormal etaMinus x 2 := by
    have flip : GraphStress.heightGradient etaMinus x = -GraphStress.heightGradient etaPlus x := by
      funext j
      fin_cases j
      · simp [etaPlus, etaMinus, sineGraph_gradient_x]
      · simp [etaPlus, etaMinus, sineGraph_gradient_y]
    rw [graphUnitNormal, graphUnitNormal, flip]
    simp [GraphStress.unitNormal_apply, GraphStress.slopeSquare, GraphStress.graphNormal, Matrix.cons_val_two]
  let s := Real.sqrt 2 * a * p.fundamental
  have plus : graphUnitNormal etaPlus 0 0 = -s / Real.sqrt (1 + s ^ 2) := sineGraph_normal_x p a
  have minus : graphUnitNormal etaMinus 0 0 = s / Real.sqrt (1 + s ^ 2) := by
    change graphUnitNormal (sineGraph p (-a)) 0 0 = _
    rw [sineGraph_normal_x]
    simp [s, mul_neg, neg_mul]
  have transverse :
      graphUnitNormal etaPlus 0 0 < 0 ∧ 0 < graphUnitNormal etaMinus 0 0 := by
    rw [plus, minus]
    have sPos : 0 < s := mul_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) positive) p.fundamental_pos
    exact ⟨div_neg_of_neg_of_pos (neg_neg_of_pos sPos) (by positivity), div_pos sPos (by positivity)⟩
  refine ⟨bothWet, sineGraph_mean_zero p a, sineGraph_mean_zero p (-a), ?_, vertical, ?_, ?_, transverse⟩
  · exact fun obs => ⟨sine_height_observers p responseBand obs _ (by intro i; simp [sineCoefficients]),
      sine_height_observers p responseBand obs _ (by intro i; simp [sineCoefficients])⟩
  · exact congrArg (GraphHeightUpdate.quarterFootprintMetres p).mean (funext vertical)
  · intro j
    fin_cases j
    · change graphUnitNormal etaMinus 0 0 = -graphUnitNormal etaPlus 0 0
      simp only [minus, plus, neg_div, neg_neg]
    · change graphUnitNormal (sineGraph p (-a)) 0 1 = -graphUnitNormal (sineGraph p a) 0 1
      simp [sineGraph_normal_y]

/-- Match the camera's vertical normal at an angular hit to the
physical graph normal in metres. -/
private theorem camera_normal_contact (p : Parameters) (a : ℝ) (x : Horizontal) :
    normalZ (directionSlope p.fundamental (sineCoefficients a) ![1, 0] x)
      (directionSlope p.fundamental (sineCoefficients a) ![0, 1] x) =
      graphUnitNormal (sineGraph p a) (p.fundamental⁻¹ • x) 2 := by
  have slopes (d : Horizontal) : directionSlope p.fundamental (sineCoefficients a) d x =
      Real.sqrt 2 * a * p.fundamental * Real.cos (x 0) * d 0 := by
    simp [directionSlope, bandSlope, phases, FreeSurfaceHorizontalRealization.slope, directionFactor,
      angle, catalogue_words, sineCoefficients]
    ring
  have chart : p.fundamental * (p.fundamental⁻¹ • x) 0 = x 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ p.fundamental_pos.ne', one_mul]
  have slopeX := sineGraph_gradient_x p a (p.fundamental⁻¹ • x)
  rw [chart] at slopeX
  rw [graphUnitNormal, GraphStress.unitNormal_apply, GraphStress.slopeSquare, slopeX, sineGraph_gradient_y]
  simp [slopes, normalZ, invRoot, GraphStress.invSqrt, GraphStress.graphNormal, Matrix.cons_val_two]

/-- A fully covered affine camera at a shared instant gives equal
vertical-normal averages for the mirror sine graphs. -/
theorem opposite_wet_sine_camera_mean_nz (p : Parameters) (a : ℝ) (positive : 0 < a)
    (wet : Real.sqrt 2 * a < p.physical.1.depth) (origin : ℝ) (window : CameraSource.Window)
    (branches : Slice CameraSource.Branch) (receipt : CameraSource.Receipt)
    (actual : free_surface.camera.admit window branches = ok (.Ok receipt))
    (choices : Choices branches) (selected : Selected branches choices)
    (covered : receipt.omitted_mass.val = 0) (instant : ℝ)
    (same : ∀ j, originalWeights branches j ≠ 0 → times origin branches j = instant) :
    ∃ meaning : CameraSource.Meaning branches window receipt,
      let o := observationOfMeaning origin branches window receipt meaning choices selected
      let ν := ENNReal.ofReal (o.mass⁻¹) • Measure.map o.hit o.retained
      (∫ x, normalZ (directionSlope p.fundamental (sineCoefficients a) ![1, 0] x)
        (directionSlope p.fundamental (sineCoefficients a) ![0, 1] x) ∂ν) =
      ∫ x, normalZ (directionSlope p.fundamental (sineCoefficients (-a)) ![1, 0] x)
        (directionSlope p.fundamental (sineCoefficients (-a)) ![0, 1] x) ∂ν := by
  obtain ⟨meaning, _⟩ := CameraSource.admit_public_success window branches receipt actual
  refine ⟨meaning, ?_⟩
  obtain ⟨_, _, measure⟩ := full_instant_observation_of_meaning origin window branches receipt meaning
    choices selected covered instant same
  obtain ⟨_, _, _, _, vertical, _, _, _⟩ := opposite_wet_sine_normals p a positive wet
  dsimp only at measure ⊢
  rw [← measure]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [camera_normal_contact, camera_normal_contact]
    exact vertical (p.fundamental⁻¹ • x))

end
end Navier.FreeSurfaceResponseCurl.ObserverControls
