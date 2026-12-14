import Navier.Grid3.VortexStretching

/-! The exact enstrophy-rate ledger for the centered periodic curl.
Curl components use the existing face ordinals as labels for component/cell
pairs. All rates are normalized by the number of cells. -/

namespace Navier.Grid3.VorticityPhaseLedger

open Aeneas Aeneas.Std Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable PeriodicCurlHodge VortexStretching
open MomentumTransport (shift shift_commute faceValue)
open Navier.StretchingSource
open Navier.Semantics.TransientStokes (dot energy momentumResidual backwardEuler_energy)
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

private def translate (direction : Fin 3) (ahead : Bool) (f : Cells grid → ℝ) : Cells grid → ℝ :=
  fun cell => f (shift grid admitted direction ahead cell)

private theorem stencil_translate (rate : Axis3 → ℝ≥0) (direction : Fin 3) (ahead : Bool)
    (f : Cells grid → ℝ) :
    Stencils.scalarViscosity grid admitted rate (translate grid admitted direction ahead f) =
      translate grid admitted direction ahead (Stencils.scalarViscosity grid admitted rate f) := by
  funext cell
  simp only [translate, Stencils.scalarViscosity_apply]
  apply sum_congr rfl
  intro axis _
  rw [show neighbor grid admitted (axisOf axis) true cell = shift grid admitted axis true cell from rfl,
    show neighbor grid admitted (axisOf axis) false cell = shift grid admitted axis false cell from rfl,
    shift_commute grid admitted direction ahead axis true cell,
    shift_commute grid admitted direction ahead axis false cell]
  rfl

private theorem stencil_forward (spacing rate : Axis3 → ℝ≥0) (direction : Fin 3)
    (f : Cells grid → ℝ) :
    Stencils.scalarViscosity grid admitted rate (forward grid admitted spacing direction f) =
      forward grid admitted spacing direction (Stencils.scalarViscosity grid admitted rate f) := by
  let diffusion := Stencils.scalarViscosity grid admitted rate
  let t := translate grid admitted direction true
  let s : ℝ := spacing (axisOf direction)
  change diffusion (s • (t f - f)) = s • (t (diffusion f) - diffusion f)
  rw [map_smul, map_sub, stencil_translate]

private theorem average_translates (first second : Fin 3) (f : Cells grid → ℝ) :
    edgeAverage grid admitted first second f =
      (1 / 4 : ℝ) • (f + translate grid admitted second false f +
        translate grid admitted first false f +
        translate grid admitted first false (translate grid admitted second false f)) := by
  funext cell
  simp only [edgeAverage, pairEdgeAnchors, translate, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem stencil_average (rate : Axis3 → ℝ≥0) (first second : Fin 3) (f : Cells grid → ℝ) :
    Stencils.scalarViscosity grid admitted rate (edgeAverage grid admitted first second f) =
      edgeAverage grid admitted first second (Stencils.scalarViscosity grid admitted rate f) := by
  simp only [average_translates, map_add, map_smul, stencil_translate]

private theorem stencil_curl_pair (spacing rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (first second : Fin 3) :
    forward grid admitted spacing first
        (faceValue grid admitted ((Viscosity.model grid admitted rate).rhs u) second) -
      forward grid admitted spacing second
        (faceValue grid admitted ((Viscosity.model grid admitted rate).rhs u) first) =
      Stencils.scalarViscosity grid admitted rate
        (forward grid admitted spacing first (faceValue grid admitted u second) -
          forward grid admitted spacing second (faceValue grid admitted u first)) := by
  have component (axis : Fin 3) :
      faceValue grid admitted ((Viscosity.model grid admitted rate).rhs u) axis =
        Stencils.scalarViscosity grid admitted rate (faceValue grid admitted u axis) :=
    Stencils.viscosity_component grid admitted rate u axis
  rw [map_sub, stencil_forward, stencil_forward, component, component]

private theorem stencil_curl (spacing rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    curl grid admitted spacing ((Viscosity.model grid admitted rate).rhs u) component =
      Stencils.scalarViscosity grid admitted rate (curl grid admitted spacing u component) := by
  fin_cases component
  · exact stencil_curl_pair grid admitted spacing rate u 1 2
  · exact stencil_curl_pair grid admitted spacing rate u 2 0
  · exact stencil_curl_pair grid admitted spacing rate u 0 1

private theorem centered_curl_stored_diffusion (spacing rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) (component : Fin 3) :
    centeredCurl grid admitted spacing ((Viscosity.model grid admitted rate).rhs u) component =
      Stencils.scalarViscosity grid admitted rate (centeredCurl grid admitted spacing u component) := by
  have centered (field : Faces grid → ℝ) :
      centeredCurl grid admitted spacing field component =
        match component.val with
        | 0 => edgeAverage grid admitted 1 2 (curl grid admitted spacing field component)
        | 1 => edgeAverage grid admitted 2 0 (curl grid admitted spacing field component)
        | _ => edgeAverage grid admitted 0 1 (curl grid admitted spacing field component) := by
    fin_cases component <;> funext cell <;> exact centeredCurl_eq_edgeAverage grid admitted spacing field _ cell
  rw [centered, centered, stencil_curl]
  fin_cases component <;> apply (stencil_average grid admitted rate _ _ _).symm

private theorem centered_add (spacing : Axis3 → ℝ≥0) (u v : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    centeredCurl grid admitted spacing (u + v) component cell =
      centeredCurl grid admitted spacing u component cell + centeredCurl grid admitted spacing v component cell := by
  simp only [centeredCurl_eq_edgeAverage]
  fin_cases component <;> simp only [edgeAverage, curl, forward, faceValue, Pi.add_apply] <;> ring

private theorem centered_smul (spacing : Axis3 → ℝ≥0) (scale : ℝ) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    centeredCurl grid admitted spacing (scale • u) component cell =
      scale * centeredCurl grid admitted spacing u component cell := by
  simp only [centeredCurl_eq_edgeAverage]
  fin_cases component <;> simp only [edgeAverage, curl, forward, faceValue, Pi.smul_apply, smul_eq_mul] <;> ring

def curlField (spacing : Axis3 → ℝ≥0) : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ) where
  toFun u face :=
    let label := FaceTable.decode grid admitted face
    centeredCurl grid admitted spacing u label.1 label.2
  map_add' u v := funext fun face => centered_add grid admitted spacing u v
    (FaceTable.decode grid admitted face).1 (FaceTable.decode grid admitted face).2
  map_smul' scale u := funext fun face => centered_smul grid admitted spacing scale u
    (FaceTable.decode grid admitted face).1 (FaceTable.decode grid admitted face).2

theorem curlField_component (spacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    faceValue grid admitted (curlField grid admitted spacing u) component =
      centeredCurl grid admitted spacing u component := by
  funext cell
  simp only [faceValue, curlField, LinearMap.coe_mk, AddHom.coe_mk, decode_encode]

theorem curlField_gradient_zero (spacing : Axis3 → ℝ≥0) (pressure : Cells grid → ℝ) :
    curlField grid admitted spacing ((FaceTable.model grid admitted spacing).gradient pressure) = 0 := by
  funext face
  let label := FaceTable.decode grid admitted face
  change centeredCurl grid admitted spacing (gradient grid admitted spacing pressure) label.1 label.2 = 0
  have edgeZero : curl grid admitted spacing (gradient grid admitted spacing pressure) label.1 =
      fun _ => 0 := funext (curl_gradient_zero grid admitted spacing pressure label.1)
  rw [centeredCurl_eq_edgeAverage, edgeZero]
  generalize label.1 = component
  fin_cases component <;> simp [edgeAverage]

theorem curlField_diffusion (spacing rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    curlField grid admitted spacing ((Viscosity.model grid admitted rate).rhs u) =
      (Viscosity.model grid admitted rate).rhs (curlField grid admitted spacing u) := by
  funext face
  rw [← encode_decode grid admitted face]
  let label := FaceTable.decode grid admitted face
  change faceValue grid admitted (curlField grid admitted spacing ((Viscosity.model grid admitted rate).rhs u))
      label.1 label.2 =
    faceValue grid admitted ((Viscosity.model grid admitted rate).rhs (curlField grid admitted spacing u))
      label.1 label.2
  rw [curlField_component, centered_curl_stored_diffusion, ← curlField_component grid admitted spacing u]
  exact (congrFun (Stencils.viscosity_component grid admitted rate (curlField grid admitted spacing u)
    label.1) label.2).symm

def meanPair (a b : Faces grid → ℝ) : ℝ := dot a b / (grid.cells.val : ℝ)

def meanEnstrophy (vorticity : Faces grid → ℝ) : ℝ :=
  energy vorticity / (grid.cells.val : ℝ)

theorem midpoint_polarization (a b : Faces grid → ℝ) :
    meanPair grid ((1 / 2 : ℝ) • (a + b)) (b - a) =
      meanEnstrophy grid b - meanEnstrophy grid a := by
  unfold meanPair meanEnstrophy
  rw [← sub_div]
  congr 1
  simp only [dot, energy, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem forward_euler_change (a b : Faces grid → ℝ) :
    meanEnstrophy grid b - meanEnstrophy grid a =
      meanPair grid a (b - a) + meanEnstrophy grid (b - a) := by
  unfold meanPair meanEnstrophy
  rw [← sub_div, ← add_div]
  congr 1
  simp only [dot, energy, Pi.sub_apply, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def reconstructedResidual (rate : Axis3 → ℝ≥0) (dt : ℝ)
    (predictor committed external : Faces grid → ℝ) : Faces grid → ℝ :=
  dt⁻¹ • (committed - predictor) - (Viscosity.model grid admitted rate).rhs committed - external

theorem reconstructed_residual_pressure (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (predictor committed external : Faces grid → ℝ) (pressure : Cells grid → ℝ) :
    curlField grid admitted spacing
      (momentumResidual (Viscosity.model grid admitted rate) (FaceTable.model grid admitted spacing) dt
        predictor committed external pressure) =
      curlField grid admitted spacing (reconstructedResidual grid admitted rate dt predictor committed external) := by
  have split :
      momentumResidual (Viscosity.model grid admitted rate) (FaceTable.model grid admitted spacing) dt
          predictor committed external pressure =
        reconstructedResidual grid admitted rate dt predictor committed external +
          (FaceTable.model grid admitted spacing).gradient pressure := by
    funext face
    simp only [momentumResidual, reconstructedResidual, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [split, map_add, curlField_gradient_zero, add_zero]

private theorem residual_after_curl (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (predictor committed external : Faces grid → ℝ) :
    curlField grid admitted spacing (reconstructedResidual grid admitted rate dt predictor committed external) =
      momentumResidual (Viscosity.model grid admitted rate) (FaceTable.model grid admitted spacing) dt
        (curlField grid admitted spacing predictor) (curlField grid admitted spacing committed)
        (curlField grid admitted spacing external) 0 := by
  rw [reconstructedResidual, map_sub, map_sub, map_smul, map_sub, curlField_diffusion]
  funext face
  simp only [momentumResidual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
    Navier.Semantics.CartesianProjection.Model.gradient, Pi.zero_apply, sub_self, mul_zero, add_zero]
  ring

def diffusionRate (rate : Axis3 → ℝ≥0) (vorticity : Faces grid → ℝ) : ℝ :=
  -(Viscosity.model grid admitted rate).dissipation vorticity / (grid.cells.val : ℝ)

theorem diffusion_rate_jumps (rate : Axis3 → ℝ≥0) (vorticity : Faces grid → ℝ) :
    diffusionRate grid admitted rate vorticity =
      -(∑ component : Fin 3, ∑ direction : Fin 3, ∑ cell : Cells grid,
        (rate (axisOf direction) : ℝ) *
          (faceValue grid admitted vorticity component (shift grid admitted direction true cell) -
            faceValue grid admitted vorticity component cell) ^ 2) / (grid.cells.val : ℝ) := by
  unfold diffusionRate
  rw [Viscosity.dissipation_components]
  simp_rw [Stencils.face_sum grid admitted]
  simp only [FaceTable.axis, FaceTable.head, FaceTable.tail, decode_encode, faceValue, shift]

def backwardEulerRate (dt : ℝ) (predictor committed : Faces grid → ℝ) : ℝ :=
  -(meanEnstrophy grid (committed - predictor) / dt)

theorem backward_euler_balance (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (time : dt ≠ 0)
    (predictor committed external : Faces grid → ℝ) :
    let wP := curlField grid admitted spacing predictor
    let w1 := curlField grid admitted spacing committed
    (meanEnstrophy grid w1 - meanEnstrophy grid wP) / dt =
      diffusionRate grid admitted rate w1 + backwardEulerRate grid dt wP w1 +
      meanPair grid w1 (curlField grid admitted spacing external) +
      meanPair grid w1 (curlField grid admitted spacing
        (reconstructedResidual grid admitted rate dt predictor committed external)) := by
  have balance := backwardEuler_energy (Viscosity.model grid admitted rate)
    (FaceTable.model grid admitted spacing) dt time
    (curlField grid admitted spacing predictor) (curlField grid admitted spacing committed)
    (curlField grid admitted spacing external) 0
  have noPressure (w : Faces grid → ℝ) :
      dot (0 : Cells grid → ℝ) ((FaceTable.model grid admitted spacing).divergence w) = 0 := by
    simp [dot]
  simp only [noPressure, mul_zero, add_zero, ← residual_after_curl grid admitted spacing rate dt] at balance
  have count : (grid.cells.val : ℝ) ≠ 0 := by
    exact_mod_cast (cells_positive grid admitted).ne'
  dsimp only [meanEnstrophy, diffusionRate, backwardEulerRate, meanPair]
  field_simp
  linear_combination balance

structure EnstrophyRates where
  change : ℝ
  transport : ℝ
  forwardEuler : ℝ
  diffusion : ℝ
  backwardEuler : ℝ
  force : ℝ
  residual : ℝ
  defect : ℝ

/-- Interpret all operand words as exact reals, including any supplied residual
words. The residual term is already a rate. -/
def phaseRates (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (previous predictor committed external residual : Faces grid → ℝ) : EnstrophyRates :=
  let w0 := curlField grid admitted spacing previous
  let wP := curlField grid admitted spacing predictor
  let w1 := curlField grid admitted spacing committed
  let change := meanPair grid ((1 / 2 : ℝ) • (w0 + w1)) (w1 - w0) / dt
  let transport := meanPair grid w0 (wP - w0) / dt
  let forwardEuler := meanEnstrophy grid (wP - w0) / dt
  let diffusion := diffusionRate grid admitted rate w1
  let backwardEuler := backwardEulerRate grid dt wP w1
  let force := meanPair grid w1 (curlField grid admitted spacing external)
  let residualRate := meanPair grid w1 (curlField grid admitted spacing residual)
  ⟨change, transport, forwardEuler, diffusion, backwardEuler, force, residualRate,
    change - transport - forwardEuler - diffusion - backwardEuler - force - residualRate⟩

theorem phase_change (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (previous predictor committed external residual : Faces grid → ℝ) :
    (phaseRates grid admitted spacing rate dt previous predictor committed external residual).change =
      (meanEnstrophy grid (curlField grid admitted spacing committed) -
        meanEnstrophy grid (curlField grid admitted spacing previous)) / dt := by
  simp only [phaseRates, midpoint_polarization]

/-- The residual gap is the signed closure of the exact interpretation of
stored words. In particular exact reconstruction gives zero. -/
theorem phase_defect (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (time : dt ≠ 0)
    (previous predictor committed external residual : Faces grid → ℝ) :
    (phaseRates grid admitted spacing rate dt previous predictor committed external residual).defect =
      meanPair grid (curlField grid admitted spacing committed)
        (curlField grid admitted spacing
          (reconstructedResidual grid admitted rate dt predictor committed external - residual)) := by
  let w0 := curlField grid admitted spacing previous
  let wP := curlField grid admitted spacing predictor
  have fe :
      (meanEnstrophy grid wP - meanEnstrophy grid w0) / dt =
        meanPair grid w0 (wP - w0) / dt + meanEnstrophy grid (wP - w0) / dt := by
    rw [forward_euler_change, add_div]
  have be := backward_euler_balance grid admitted spacing rate dt time predictor committed external
  simp only [phaseRates]
  rw [midpoint_polarization]
  simp only [map_sub, meanPair, Navier.Semantics.TransientStokes.dot_sub, sub_div]
  simp only [wP, w0, sub_div, meanPair, Navier.Semantics.TransientStokes.dot_sub] at fe
  simp only [sub_div, meanPair] at be
  linear_combination fe + be

theorem reconstructed_defect_zero (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (time : dt ≠ 0)
    (previous predictor committed external : Faces grid → ℝ) :
    (phaseRates grid admitted spacing rate dt previous predictor committed external
      (reconstructedResidual grid admitted rate dt predictor committed external)).defect = 0 := by
  simp [phase_defect grid admitted spacing rate dt time, meanPair, dot]

end

end Navier.Grid3.VorticityPhaseLedger
