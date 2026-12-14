import Navier.FreeSurfaceResponseCurl.Semantics

/-! The nine signed velocity derivatives and their vortex stretching contraction. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseVerticalEnstrophy (curlCoefficient curlCoefficient_eq horizontalVelocity)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
  FreeSurfaceModeFamily FreeSurfaceModeTraction
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Component first, differentiating direction second. All directions use metres. -/
def cartesianGradient (v : ℝ → Horizontal → Fin 3 → ℝ) (z : ℝ) (x : Horizontal)
    (component direction : Fin 3) : ℝ :=
  Fin.lastCases (deriv (fun t => v t x component) z)
    (horizontalPartial (fun y => v z y component) x) direction

/-- Antisymmetric part in Cartesian curl order, for a component-first gradient. -/
def curlEntry {R : Type*} [Sub R] (g : Fin 3 → Fin 3 → R) (axis : Fin 3) : R :=
  ![g 2 1 - g 1 2, g 0 2 - g 2 0, g 1 0 - g 0 1] axis

theorem curlEntry_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Fin 3 → Fin 3 → R) (axis : Fin 3) :
    f (curlEntry g axis) = curlEntry (fun i j => f (g i j)) axis := by
  fin_cases axis <;> simp [curlEntry, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem cartesianCurl_eq_gradient (v : ℝ → Horizontal → Fin 3 → ℝ) (z : ℝ) (x : Horizontal) :
    let g := cartesianGradient v z x
    cartesianCurl v z x = ![g 2 1 - g 1 2, g 0 2 - g 2 0, g 1 0 - g 0 1] := rfl

/-- Signed stretching of the physical vorticity, in inverse seconds cubed. -/
def stretchingDensity (v : ℝ → Horizontal → Fin 3 → ℝ) (z : ℝ) (x : Horizontal) : ℝ :=
  let omega := cartesianCurl v z x
  let g := cartesianGradient v z x
  ∑ i, ∑ j, omega i * g i j * omega j

def modalVelocity (p : Parameters) (k : Frequency) (w wr b : PhaseVector)
    (component : Fin 3) : PhaseVector :=
  Fin.lastCases w (horizontalCoefficient p k wr b) component

/-- Two horizontal directions differentiate a phase by `k_j * T`. The vertical
direction differentiates the profiles and multiplies by the inverse depth. -/
def modalGradient (p : Parameters) (k : Frequency) (w wr wrr b br : PhaseVector)
    (component direction : Fin 3) : PhaseVector :=
  Fin.lastCases (p.physical.1.depth⁻¹ • modalVelocity p k wr wrr br component)
    (fun axis => wave p k axis • phaseTurn (modalVelocity p k w wr b component)) direction

def depthGradient (p : Parameters) (w b : DepthPolynomials) (r : ℝ)
    (mode component direction : Fin 3) : PhaseVector :=
  modalGradient p (responseBand.frequency mode) (evaluateDepth w mode r)
    (evaluateDepth (differentiateDepth w) mode r)
    (evaluateDepth (differentiateDepth (differentiateDepth w)) mode r)
    (evaluateDepth b mode r) (evaluateDepth (differentiateDepth b) mode r) component direction

def quarterTurn {R : Type*} [Neg R] (v : Fin 2 → R) : Fin 2 → R := ![v 1, -v 0]

def scaledVelocityEntry {R : Type*} [CommRing R] (k poloidalScale : Fin 2 → R)
    (w wr b : Fin 2 → R) (component : Fin 3) (phase : Fin 2) : R :=
  Fin.lastCases (w phase) (fun i => poloidalScale i * quarterTurn wr phase +
    ![-k 1, k 0] i * b phase) component

/-- The gradient formula with its physical scales supplied as constants.
The same linear expression applies to scalar values and polynomial profiles. -/
def scaledGradientEntry {R : Type*} [CommRing R] (inverseDepth : R) (k poloidalScale : Fin 2 → R)
    (w wr wrr b br : Fin 2 → R) (component direction : Fin 3) (phase : Fin 2) : R :=
  Fin.lastCases (inverseDepth * scaledVelocityEntry k poloidalScale wr wrr br component phase)
    (fun j => k j * quarterTurn (scaledVelocityEntry k poloidalScale w wr b component) phase) direction

/-- Scalar gradient formula also used for exact rational receipt arithmetic. -/
def gradientEntry {R : Type*} [Field R] (h q : R) (k : Fin 2 → R)
    (w wr wrr b br : Fin 2 → R) (component direction : Fin 3) (phase : Fin 2) : R :=
  scaledGradientEntry h⁻¹ k (fun i => k i / (q * h)) w wr wrr b br component direction phase

theorem scaledVelocityEntry_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k scale w wr b : Fin 2 → R) (i : Fin 3) (phase : Fin 2) :
    f (scaledVelocityEntry k scale w wr b i phase) =
      scaledVelocityEntry (f ∘ k) (f ∘ scale) (f ∘ w) (f ∘ wr) (f ∘ b) i phase := by
  refine Fin.lastCases ?_ (fun component => ?_) i
  · simp only [scaledVelocityEntry, Fin.lastCases_last, Function.comp_apply]
  · simp only [scaledVelocityEntry, Fin.lastCases_castSucc, Function.comp_apply]
    fin_cases component <;> fin_cases phase <;> simp [quarterTurn]

theorem scaledGradientEntry_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (inverseDepth : R) (k scale w wr wrr b br : Fin 2 → R) (i j : Fin 3) (phase : Fin 2) :
    f (scaledGradientEntry inverseDepth k scale w wr wrr b br i j phase) =
      scaledGradientEntry (f inverseDepth) (f ∘ k) (f ∘ scale) (f ∘ w) (f ∘ wr) (f ∘ wrr)
        (f ∘ b) (f ∘ br) i j phase := by
  refine Fin.lastCases ?_ (fun direction => ?_) j
  · simp only [scaledGradientEntry, Fin.lastCases_last, map_mul, scaledVelocityEntry_map]
  · simp only [scaledGradientEntry, Fin.lastCases_castSucc, Function.comp_apply, map_mul]
    fin_cases phase <;> simp [quarterTurn, scaledVelocityEntry_map]

theorem gradientEntry_map {R S : Type*} [Field R] [Field S] (f : R →+* S)
    (h q : R) (k w wr wrr b br : Fin 2 → R) (i j : Fin 3) (phase : Fin 2) :
    f (gradientEntry h q k w wr wrr b br i j phase) =
      gradientEntry (f h) (f q) (f ∘ k) (f ∘ w) (f ∘ wr) (f ∘ wrr) (f ∘ b) (f ∘ br)
        i j phase := by
  simp [gradientEntry, scaledGradientEntry_map, Function.comp_def]

theorem modalVelocity_entry (p : Parameters) (k : Frequency) (w wr b : PhaseVector)
    (i : Fin 3) (phase : Fin 2) :
    modalVelocity p k w wr b i phase =
      scaledVelocityEntry (wave p k) (fun axis => wave p k axis / (p.waveSquare k * p.physical.1.depth))
        (w ·) (wr ·) (b ·) i phase := by
  refine Fin.lastCases ?_ (fun component => ?_) i
  · simp only [modalVelocity, scaledVelocityEntry, Fin.lastCases_last]
  · simp only [modalVelocity, scaledVelocityEntry, Fin.lastCases_castSucc, horizontalCoefficient,
      perpendicular, phaseTurn_apply]
    fin_cases phase <;> simp [quarterTurn]

theorem modalGradient_entry (p : Parameters) (k : Frequency) (w wr wrr b br : PhaseVector)
    (i j : Fin 3) (phase : Fin 2) :
    modalGradient p k w wr wrr b br i j phase =
      gradientEntry p.physical.1.depth (p.waveSquare k) (wave p k) (w ·) (wr ·) (wrr ·)
        (b ·) (br ·) i j phase := by
  refine Fin.lastCases ?_ (fun direction => ?_) j
  · simp only [modalGradient, gradientEntry, scaledGradientEntry, Fin.lastCases_last, PiLp.smul_apply, smul_eq_mul,
      modalVelocity_entry]
  · simp only [modalGradient, gradientEntry, scaledGradientEntry, Fin.lastCases_castSucc, phaseTurn_apply,
      PiLp.smul_apply, smul_eq_mul]
    fin_cases phase <;> simp [quarterTurn, modalVelocity_entry]

theorem modalGradient_curl_entry (p : Parameters) (k : Frequency) (w wr wrr b br : PhaseVector)
    (axis : Fin 3) (phase : Fin 2) :
    curlEntry (fun i j => modalGradient p k w wr wrr b br i j phase) axis =
      modalCoefficient p k w wrr b br axis phase := by
  have hh := p.physical.2.depth.ne'
  have hq := (mul_pos (sq_pos_of_pos p.fundamental_pos) (waveSquare_pos k)).ne'
  change p.waveSquare k ≠ 0 at hq
  rcases (show axis = 0 ∨ axis = 1 ∨ axis = 2 by omega) with rfl | rfl | rfl
  · change (wave p k 1 • phaseTurn w) phase -
      (p.physical.1.depth⁻¹ • horizontalCoefficient p k wrr br 1) phase = _
    fin_cases phase <;> simp [modalCoefficient, poloidalDifference, horizontalCoefficient,
      phaseTurn_apply, perpendicular] <;> field_simp [hh, hq] <;> ring
  · change (p.physical.1.depth⁻¹ • horizontalCoefficient p k wrr br 0) phase -
      (wave p k 0 • phaseTurn w) phase = _
    fin_cases phase <;> simp [modalCoefficient, poloidalDifference, horizontalCoefficient,
      phaseTurn_apply, perpendicular] <;> field_simp [hh, hq] <;> ring
  · change curlCoefficient p k wr b phase = (p.waveSquare k • phaseTurn b) phase
    exact congrArg (fun a : PhaseVector => a phase) (curlCoefficient_eq p k wr b)

private theorem velocity_horizontal (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) (i : Fin 2) :
    physicalVelocity p w b z x i.castSucc = horizontalVelocity p
      (evaluateDepth (differentiateDepth w)) (evaluateDepth b) (depthCoordinate p z) i x := by
  fin_cases i <;> rfl

private theorem velocity_modal (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) (i : Fin 3) :
    let r := depthCoordinate p z
    physicalVelocity p w b z x i = physicalHeight p (fun mode => modalVelocity p
      (responseBand.frequency mode) (evaluateDepth w mode r)
      (evaluateDepth (differentiateDepth w) mode r) (evaluateDepth b mode r) i) x := by
  refine Fin.lastCases ?_ (fun axis => ?_) i
  · rfl
  · simp [velocity_horizontal, modalVelocity, horizontalVelocity]

/-- Each modal gradient entry synthesizes the respective Cartesian derivative
of the same velocity field used for the signed curl. -/
theorem cartesianGradient_eq (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) (i j : Fin 3) :
    cartesianGradient (physicalVelocity p w b) z x i j =
      physicalHeight p (fun mode => depthGradient p w b (depthCoordinate p z) mode i j) x := by
  refine Fin.lastCases ?_ (fun axis => ?_) j
  · refine Fin.lastCases ?_ (fun component => ?_) i
    · simp only [cartesianGradient, Fin.lastCases_last, depthGradient, modalGradient, modalVelocity]
      change deriv (fun t => physicalHeight p (fun mode => evaluateDepth w mode (depthCoordinate p t)) x) z = _
      apply HasDerivAt.deriv
      apply physicalHeight_depth_derivative
      intro mode phase
      exact evaluated_derivative p w z mode phase
    · simp only [cartesianGradient, Fin.lastCases_last, depthGradient, modalGradient, modalVelocity,
        Fin.lastCases_castSucc, velocity_horizontal]
      exact horizontalVelocity_depth_derivative p w b z component x
  · simp only [cartesianGradient, Fin.lastCases_castSucc, depthGradient, modalGradient]
    simp_rw [velocity_modal]
    exact physicalHeight_horizontalPartial p _ x axis

end
end Navier.FreeSurfaceResponseCurl.Stretching
