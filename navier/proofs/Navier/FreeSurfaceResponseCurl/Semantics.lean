import Navier.FreeSurfaceResponseVerticalEnstrophy.Semantics
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Signed Cartesian vorticity of the finite real-phase velocity field on the reference slab. -/

namespace Navier.FreeSurfaceResponseCurl

open Navier.FreeSurfaceResponse Navier.FreeSurfaceResponseVerticalEnstrophy
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction
open FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev DepthPolynomials := Fin 3 → Fin 2 → Polynomial ℝ

def evaluateDepth (f : DepthPolynomials) : Profiles :=
  fun mode r => WithLp.toLp 2 (fun phase => (f mode phase).eval r)

def differentiateDepth (f : DepthPolynomials) : DepthPolynomials :=
  fun mode phase => (f mode phase).derivative

def depthCoordinate (p : Parameters) (z : ℝ) : ℝ :=
  (z + p.physical.1.depth) / p.physical.1.depth

theorem depthCoordinate_at (p : Parameters) (r : ℝ) :
    depthCoordinate p (p.physical.1.depth * r - p.physical.1.depth) = r := by
  simp [depthCoordinate, p.physical.2.depth.ne']

/-- The real velocity components in the fixed Cartesian frame. The two depth
polynomials are vertical velocity `w` and transverse stream function `b`. -/
def physicalVelocity (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) : Fin 3 → ℝ :=
  let r := depthCoordinate p z
  let wr := evaluateDepth (differentiateDepth w)
  let bv := evaluateDepth b
  ![horizontalVelocity p wr bv r 0 x, horizontalVelocity p wr bv r 1 x,
    physicalHeight p (fun mode => evaluateDepth w mode r) x]

def horizontalPartial (v : Horizontal → ℝ) (x : Horizontal) (j : Fin 2) : ℝ :=
  deriv (fun t : ℝ => v (x + t • Pi.single j 1)) 0

/-- `∇ × v` with every partial derivative in metres. -/
def cartesianCurl (v : ℝ → Horizontal → Fin 3 → ℝ) (z : ℝ)
    (x : Horizontal) : Fin 3 → ℝ :=
  ![horizontalPartial (fun y => v z y 2) x 1 - deriv (fun t => v t x 1) z,
    deriv (fun t => v t x 0) z - horizontalPartial (fun y => v z y 2) x 0,
    horizontalPartial (fun y => v z y 1) x 0 - horizontalPartial (fun y => v z y 0) x 1]

def poloidalDifference (p : Parameters) (k : Frequency) (w wrr : PhaseVector) : PhaseVector :=
  (p.waveSquare k * p.physical.1.depth ^ 2)⁻¹ • wrr - w

/-- Modal cosine and sine coefficients for the three Cartesian components. -/
def modalCoefficient (p : Parameters) (k : Frequency) (w wrr b br : PhaseVector) :
    Fin 3 → PhaseVector :=
  let a := phaseTurn (poloidalDifference p k w wrr)
  let h := p.physical.1.depth
  ![perpendicular p k 0 • a - (wave p k 0 / h) • br,
    perpendicular p k 1 • a - (wave p k 1 / h) • br,
    p.waveSquare k • phaseTurn b]

def depthCoefficient (p : Parameters) (w b : DepthPolynomials) (r : ℝ) (mode : Fin 3) :
    Fin 3 → PhaseVector :=
  modalCoefficient p (responseBand.frequency mode) (evaluateDepth w mode r)
    (evaluateDepth (differentiateDepth (differentiateDepth w)) mode r) (evaluateDepth b mode r)
    (evaluateDepth (differentiateDepth b) mode r)

private theorem physicalHeight_sub (p : Parameters) (a b : Fin 3 → PhaseVector)
    (x : Horizontal) : physicalHeight p a x - physicalHeight p b x = physicalHeight p (a - b) x := by
  simp [physicalHeight, bandHeight, height, inner_sub_right, Finset.sum_sub_distrib]

theorem physicalHeight_horizontalPartial (p : Parameters) (a : Fin 3 → PhaseVector)
    (x : Horizontal) (axis : Fin 2) :
    horizontalPartial (physicalHeight p a) x axis =
      physicalHeight p (fun mode => wave p (responseBand.frequency mode) axis • phaseTurn (a mode)) x := by
  have derivative := bandHeight_hasDerivAt responseBand a (p.fundamental • Pi.single axis 1)
    (p.fundamental • x)
  rw [bandSlope_eq_height] at derivative
  apply HasDerivAt.deriv
  convert derivative using 1 <;> try rfl
  · funext t
    simp only [physicalHeight, smul_add, smul_smul, mul_comm]
  · apply congrArg (fun a => bandHeight responseBand a (p.fundamental • x))
    funext mode
    rw [slopeCoefficients, phaseTurn_eq_rotate]
    congr 1
    fin_cases axis <;> simp [directionFactor, angle, wave, mul_comm]

theorem physicalHeight_depth_derivative (p : Parameters) (a : ℝ → Fin 3 → PhaseVector)
    (da : Fin 3 → PhaseVector) (z : ℝ) (x : Horizontal)
    (hd : ∀ mode phase, HasDerivAt (fun t => a t mode phase) (da mode phase) z) :
    HasDerivAt (fun t => physicalHeight p (a t) x) (physicalHeight p da x) z := by
  simp only [physicalHeight, bandHeight, height_apply]
  apply HasDerivAt.fun_sum
  intro mode _
  exact (((hd mode 0).mul_const _).add ((hd mode 1).mul_const _)).const_mul _

theorem evaluated_derivative (p : Parameters) (f : DepthPolynomials)
    (z : ℝ) (mode : Fin 3) (phase : Fin 2) :
    HasDerivAt (fun t => evaluateDepth f mode (depthCoordinate p t) phase)
      (p.physical.1.depth⁻¹ * evaluateDepth (differentiateDepth f) mode (depthCoordinate p z) phase) z := by
  have chart : HasDerivAt (depthCoordinate p) (1 / p.physical.1.depth) z :=
    ((hasDerivAt_id z).add_const _).div_const _
  have derivative := ((f mode phase).hasDerivAt (depthCoordinate p z)).comp z chart
  rw [one_div, mul_comm] at derivative
  exact derivative

theorem horizontalVelocity_depth_derivative (p : Parameters) (w b : DepthPolynomials)
    (z : ℝ) (axis : Fin 2) (x : Horizontal) :
    deriv (fun t => horizontalVelocity p (evaluateDepth (differentiateDepth w))
      (evaluateDepth b) (depthCoordinate p t) axis x) z =
    physicalHeight p (fun mode => p.physical.1.depth⁻¹ • horizontalCoefficient p
      (responseBand.frequency mode) (evaluateDepth (differentiateDepth (differentiateDepth w)) mode
      (depthCoordinate p z)) (evaluateDepth (differentiateDepth b) mode (depthCoordinate p z)) axis) x := by
  apply HasDerivAt.deriv
  unfold horizontalVelocity
  apply physicalHeight_depth_derivative
  intro mode phase
  let k := responseBand.frequency mode
  let a := wave p k axis / (p.waveSquare k * p.physical.1.depth)
  let c := perpendicular p k axis
  have dw := evaluated_derivative p (differentiateDepth w) z mode
  fin_cases phase
  · have db := evaluated_derivative p b z mode 0
    convert ((dw 1).const_mul a).add (db.const_mul c) using 1 <;> try rfl
    simp [horizontalCoefficient, phaseTurn_apply, a, c, k]
    ring
  · have db := evaluated_derivative p b z mode 1
    convert ((dw 0).neg.const_mul a).add (db.const_mul c) using 1 <;> try rfl
    simp [horizontalCoefficient, phaseTurn_apply, a, c, k]
    ring

/-- All six signed amplitudes in each mode synthesize the three derivatives
of the same finite velocity field in metre coordinates. -/
theorem cartesianCurl_eq (p : Parameters) (w b : DepthPolynomials) (z : ℝ) (x : Horizontal)
    (axis : Fin 3) :
    cartesianCurl (physicalVelocity p w b) z x axis =
      physicalHeight p (fun mode => depthCoefficient p w b (depthCoordinate p z) mode axis) x := by
  fin_cases axis
  · change cartesianCurl (physicalVelocity p w b) z x 0 =
      physicalHeight p (fun mode => depthCoefficient p w b (depthCoordinate p z) mode 0) x
    simp only [cartesianCurl, physicalVelocity, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [physicalHeight_horizontalPartial, horizontalVelocity_depth_derivative, physicalHeight_sub]
    apply congrArg (fun a => physicalHeight p a x)
    funext mode
    apply PiLp.ext
    intro phase
    have hn := p.physical.2.depth.ne'
    have hq := (mul_pos (sq_pos_of_pos p.fundamental_pos)
      (FreeSurfaceModeFamily.waveSquare_pos (responseBand.frequency mode))).ne'
    change p.waveSquare (responseBand.frequency mode) ≠ 0 at hq
    fin_cases phase <;>
      simp [depthCoefficient, modalCoefficient, poloidalDifference, horizontalCoefficient,
        phaseTurn_apply, perpendicular] <;> field_simp [hn, hq] <;> ring
  · change cartesianCurl (physicalVelocity p w b) z x 1 =
      physicalHeight p (fun mode => depthCoefficient p w b (depthCoordinate p z) mode 1) x
    simp only [cartesianCurl, physicalVelocity, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [horizontalVelocity_depth_derivative, physicalHeight_horizontalPartial, physicalHeight_sub]
    apply congrArg (fun a => physicalHeight p a x)
    funext mode
    apply PiLp.ext
    intro phase
    have hn := p.physical.2.depth.ne'
    have hq := (mul_pos (sq_pos_of_pos p.fundamental_pos)
      (FreeSurfaceModeFamily.waveSquare_pos (responseBand.frequency mode))).ne'
    change p.waveSquare (responseBand.frequency mode) ≠ 0 at hq
    fin_cases phase <;>
      simp [depthCoefficient, modalCoefficient, poloidalDifference, horizontalCoefficient,
        phaseTurn_apply, perpendicular] <;> field_simp [hn, hq] <;> ring
  · change cartesianCurl (physicalVelocity p w b) z x 2 =
      physicalHeight p (fun mode => depthCoefficient p w b (depthCoordinate p z) mode 2) x
    simp only [cartesianCurl, physicalVelocity, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, horizontalVelocity]
    rw [physicalHeight_horizontalPartial, physicalHeight_horizontalPartial, physicalHeight_sub]
    apply congrArg (fun a => physicalHeight p a x)
    funext mode
    exact curlCoefficient_eq _ _ _ _

theorem cartesianCurl_turn_eq (p : Parameters) (w b : DepthPolynomials) (r : ℝ)
    (turns : Horizontal) (axis : Fin 3) :
    cartesianCurl (physicalVelocity p w b) (p.physical.1.depth * r - p.physical.1.depth)
      (p.period • turns) axis = turnHeight (fun mode => depthCoefficient p w b r mode axis) turns := by
  rw [cartesianCurl_eq, depthCoordinate_at, turnHeight_eq]

/-- This is the signed vertical field used by the existing enstrophy integral. -/
theorem verticalCurl_eq (p : Parameters) (w b : DepthPolynomials) (z : ℝ) (x : Horizontal) :
    cartesianCurl (physicalVelocity p w b) z x 2 =
      verticalCurl p (evaluateDepth (differentiateDepth w)) (evaluateDepth b) (depthCoordinate p z) x := by
  rw [cartesianCurl_eq, Navier.FreeSurfaceResponseVerticalEnstrophy.verticalCurl_eq]
  rfl

end
end Navier.FreeSurfaceResponseCurl
