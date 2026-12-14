import Navier.FreeSurfaceResponseCurl.GraphKinetic.Law
import Navier.FreeSurfaceResponseCurl.Projection.Basis

/-! Flat shear controls in the active Cauchy polynomial basis. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Sector)
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open Projection Stretching Transport
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section

private def phases (c : ℝ) : PhaseVector := WithLp.toLp 2 ![c, 0]

def controlOrder : Order
  | .poloidal => 2
  | .transverse => 1

/-- The first transverse shape equals the normalized depth `r`. The scale
converts the real-phase normalization and cancels the physical wave factor. -/
def transverseRate (p : Parameters) (a : Fin 3 → ℝ) : RealRate
  | .poloidal => 0
  | .transverse => fun m ph i => if ph = 0 ∧ i = 0 then
      a m / (Real.sqrt 2 * p.fundamental) else 0

def transverseVelocity (p : Parameters) (a : Fin 3 → ℝ) : SlabVelocity :=
  activeVelocity p controlOrder (transverseRate p a)

def transverseDirection (m : Fin 3) : Fin 3 → ℝ :=
  ![-(((responseBand.frequency m).wavevector 1 : ℤ) : ℝ),
    ((responseBand.frequency m).wavevector 0 : ℝ), 0]

def cosine (p : Parameters) (m : Fin 3) (x : Horizontal) : ℝ :=
  Real.cos (angle (responseBand.frequency m).wavevector (p.fundamental • x))

private def transverseProfiles (p : Parameters) (a : Fin 3 → ℝ) : DepthPolynomials :=
  fun m ph => if ph = 0 then C (a m / (Real.sqrt 2 * p.fundamental)) * X else 0

private theorem active_poloidal (p : Parameters) (a : Fin 3 → ℝ) :
    realActiveProfile controlOrder (transverseRate p a) .poloidal = 0 := by
  funext m ph
  simp [realActiveProfile, transverseRate]

private theorem active_transverse (p : Parameters) (a : Fin 3 → ℝ) :
    realActiveProfile controlOrder (transverseRate p a) .transverse = transverseProfiles p a := by
  have shape : FreeSurfaceResponseDetail.shape .transverse 0 = X := by
    rw [← shapeQ_map, show shapeQ .transverse 0 = X from first_shapes.2.2]
    simp [realPolynomial]
  funext m ph
  fin_cases ph <;>
    norm_num [realActiveProfile, transverseRate, controlOrder, transverseProfiles, Fin.sum_univ_succ, shape]

private theorem modal_transverse (p : Parameters) (a : Fin 3 → ℝ) (r : ℝ) (m i : Fin 3) :
    Stretching.modalVelocity p (responseBand.frequency m) (evaluateDepth 0 m r)
      (evaluateDepth (differentiateDepth 0) m r) (evaluateDepth (transverseProfiles p a) m r) i =
      phases (r * (a m * transverseDirection m i) / Real.sqrt 2) := by
  have root : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have k := p.fundamental_pos.ne'
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Stretching.modalVelocity, Fin.lastCases_last]
    apply PiLp.ext
    intro ph
    fin_cases ph <;> simp [evaluateDepth, phases, transverseDirection,
      show (Fin.last 2 : Fin 3) = 2 from rfl, Matrix.cons_val_two]
  · simp only [Stretching.modalVelocity, Fin.lastCases_castSucc]
    apply PiLp.ext
    intro ph
    fin_cases m <;> fin_cases j <;> fin_cases ph <;>
      norm_num [horizontalCoefficient, evaluateDepth, differentiateDepth, phases, transverseProfiles,
        transverseDirection, catalogue_words, phaseTurn_apply, perpendicular, wave, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> field_simp [root, k]

theorem transverseVelocity_eq (p : Parameters) (a : Fin 3 → ℝ) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    transverseVelocity p a z x i =
      depthCoordinate p z * ∑ m, a m * transverseDirection m i * cosine p m x := by
  have root : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [transverseVelocity, activeVelocity, active_poloidal, active_transverse,
    physicalVelocity_eq_height, modal_transverse, physicalHeight, bandHeight, height_apply, phases,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold cosine
  field_simp

private theorem depth_bed (p : Parameters) : depthCoordinate p (-p.physical.1.depth) = 0 := by
  simp [depthCoordinate]

theorem transverseVelocity_bed (p : Parameters) (a : Fin 3 → ℝ) (x : Horizontal) (i : Fin 3) :
    transverseVelocity p a (-p.physical.1.depth) x i = 0 := by
  rw [transverseVelocity_eq, depth_bed, zero_mul]

theorem transverseVelocity_flat_flux (p : Parameters) (a : Fin 3 → ℝ) (x : Horizontal) :
    GraphFlux.graphFlux (transverseVelocity p a) 0 x = 0 := by
  rw [GraphFlux.graphFlux_flat, transverseVelocity_eq]
  simp [transverseDirection, Matrix.cons_val_two]

theorem transverseVelocity_smooth (p : Parameters) (a : Fin 3 → ℝ) :
    SmoothVelocity (transverseVelocity p a) := physicalVelocity_smooth p _ _

theorem transverseVelocity_periodic (p : Parameters) (a : Fin 3 → ℝ) :
    PeriodicVelocity p (transverseVelocity p a) := physicalVelocity_periodic p _ _

theorem transverseVelocity_divergence (p : Parameters) (a : Fin 3 → ℝ) (z : ℝ) (x : Horizontal) :
    (∑ j, cartesianGradient (transverseVelocity p a) z x j j) = 0 :=
  physicalVelocity_divergence_zero p _ _ z x

def heightRateCoefficients : Fin 3 → PhaseVector :=
  fun m => phases (if m = 1 then (Real.sqrt 2)⁻¹ else 0)

def heightRate (p : Parameters) : Horizontal → ℝ :=
  physicalHeight p heightRateCoefficients

theorem heightRate_eq (p : Parameters) (x : Horizontal) : heightRate p x = cosine p 1 x := by
  have root : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp [heightRate, heightRateCoefficients, phases, physicalHeight, bandHeight, height_apply, cosine,
    root]

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls
