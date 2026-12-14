import Navier.FreeSurfaceResponseCurl.GraphFlux.Kinematics
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The kinematic flux is minus the horizontal divergence of the velocity
integrated over the actual water column. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceCellCertificate
  FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open MeasureTheory Stretching Transport
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The horizontal discharge through a unit-width vertical column, in m²/s. -/
def columnFlux (p : Parameters) (v : SlabVelocity) (eta : Horizontal → ℝ)
    (x : Horizontal) (j : Fin 2) : ℝ :=
  ∫ z in -p.physical.1.depth..eta x, v z x j.castSucc

def columnDivergence (p : Parameters) (v : SlabVelocity) (eta : Horizontal → ℝ)
    (x : Horizontal) : ℝ :=
  ∑ j : Fin 2, horizontalPartial (fun y => columnFlux p v eta y j) x j

private abbrev ModePhase := Fin 3 × Fin 2

private def depthPhase (p : Parameters) (w b : DepthPolynomials) (i : Fin 3)
    (s : ModePhase) (z : ℝ) : ℝ :=
  let r := depthCoordinate p z
  Stretching.modalVelocity p (responseBand.frequency s.1) (evaluateDepth w s.1 r)
    (evaluateDepth (differentiateDepth w) s.1 r) (evaluateDepth b s.1 r) i s.2

private def phaseValue (p : Parameters) (s : ModePhase) (x : Horizontal) : ℝ :=
  let theta := angle (responseBand.frequency s.1).wavevector (p.fundamental • x)
  Real.sqrt 2 * if s.2 = 0 then Real.cos theta else Real.sin theta

private theorem velocity_eq_separated (p : Parameters) (w b : DepthPolynomials)
    (z : ℝ) (x : Horizontal) (i : Fin 3) :
    physicalVelocity p w b z x i =
      ∑ s : ModePhase, depthPhase p w b i s z * phaseValue p s x := by
  rw [physicalVelocity_eq_height, Fintype.sum_prod_type]
  simp only [physicalHeight, bandHeight, height_apply]
  apply Finset.sum_congr rfl
  intro m _
  simp [Fin.sum_univ_two, depthPhase, phaseValue]
  ring

private theorem phaseValue_smooth (p : Parameters) (s : ModePhase) :
    ContDiff ℝ ∞ (phaseValue p s) := by
  have theta : ContDiff ℝ ∞ (fun x : Horizontal =>
      angle (responseBand.frequency s.1).wavevector (p.fundamental • x)) := by
    simp only [angle, Pi.smul_apply, smul_eq_mul]
    fun_prop
  change ContDiff ℝ ∞ (fun x : Horizontal => phaseValue p s x)
  simp only [phaseValue]
  split <;> fun_prop

private theorem depthPhase_smooth (p : Parameters) (w b : DepthPolynomials) (i : Fin 3)
    (s : ModePhase) : ContDiff ℝ ∞ (depthPhase p w b i s) := by
  rcases s with ⟨m, ph⟩
  have chart : ContDiff ℝ ∞ (depthCoordinate p) := by
    unfold depthCoordinate
    fun_prop
  have jet (f : DepthPolynomials) (l : Fin 2) :
      ContDiff ℝ ∞ (fun z => evaluateDepth f m (depthCoordinate p z) l) :=
    ((f m l).contDiff_aeval (𝕜 := ℝ) ∞).comp chart
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact jet w ph
  · let k := responseBand.frequency m
    let a := wave p k j / (p.waveSquare k * p.physical.1.depth)
    let c := perpendicular p k j
    change ContDiff ℝ ∞ (fun z => depthPhase p w b j.castSucc (m, ph) z)
    fin_cases ph
    · simpa [depthPhase, Stretching.modalVelocity, horizontalCoefficient, phaseTurn_apply, a, c, k] using!
        ((contDiff_const (c := a)).mul (jet (differentiateDepth w) 1)).add
          ((contDiff_const (c := c)).mul (jet b 0))
    · simpa [depthPhase, Stretching.modalVelocity, horizontalCoefficient, phaseTurn_apply, a, c, k] using!
        ((contDiff_const (c := a)).mul (jet (differentiateDepth w) 0).neg).add
          ((contDiff_const (c := c)).mul (jet b 1))

private def depthPrimitive (p : Parameters) (w b : DepthPolynomials) (i : Fin 3)
    (s : ModePhase) (z : ℝ) : ℝ :=
  ∫ t in -p.physical.1.depth..z, depthPhase p w b i s t

private theorem depthPrimitive_hasDerivAt (p : Parameters) (w b : DepthPolynomials)
    (i : Fin 3) (s : ModePhase) (z : ℝ) :
    HasDerivAt (depthPrimitive p w b i s) (depthPhase p w b i s z) z := by
  have hc := (depthPhase_smooth p w b i s).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem depthPrimitive_smooth (p : Parameters) (w b : DepthPolynomials)
    (i : Fin 3) (s : ModePhase) : ContDiff ℝ ∞ (depthPrimitive p w b i s) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun z => (depthPrimitive_hasDerivAt p w b i s z).differentiableAt, ?_⟩
  rw [show deriv (depthPrimitive p w b i s) = depthPhase p w b i s from
    funext fun z => (depthPrimitive_hasDerivAt p w b i s z).deriv]
  exact depthPhase_smooth p w b i s

private theorem integral_separated (p : Parameters) (w b : DepthPolynomials)
    (i : Fin 3) (z : ℝ) (c : ModePhase → ℝ) :
    (∫ y in -p.physical.1.depth..z, ∑ s, depthPhase p w b i s y * c s) =
      ∑ s, depthPrimitive p w b i s z * c s := by
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const, depthPrimitive]
  · intro s _
    exact ((depthPhase_smooth p w b i s).continuous.mul_const (c s)).intervalIntegrable _ _

private theorem columnFlux_eq_separated (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (x : Horizontal) (j : Fin 2) :
    columnFlux p (physicalVelocity p w b) eta x j =
      ∑ s, depthPrimitive p w b j.castSucc s (eta x) * phaseValue p s x := by
  simp only [columnFlux, velocity_eq_separated, integral_separated]

private theorem horizontalGradient_eq_separated (p : Parameters) (w b : DepthPolynomials)
    (z : ℝ) (x : Horizontal) (i : Fin 3) (j : Fin 2) :
    cartesianGradient (physicalVelocity p w b) z x i j.castSucc =
      ∑ s, depthPhase p w b i s z * horizontalPartial (phaseValue p s) x j := by
  simp only [cartesianGradient, Fin.lastCases_castSucc, horizontalPartial, velocity_eq_separated]
  exact (HasDerivAt.fun_sum fun s _ =>
    (horizontalPartial_hasDerivAt ((phaseValue_smooth p s).differentiable (by simp)) x j).const_mul
      (depthPhase p w b i s z)).deriv

theorem columnFlux_smooth (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (smooth : ContDiff ℝ ∞ eta) (j : Fin 2) :
    ContDiff ℝ ∞ (fun x => columnFlux p (physicalVelocity p w b) eta x j) := by
  simp only [columnFlux_eq_separated]
  exact ContDiff.sum fun s _ =>
    ((depthPrimitive_smooth p w b j.castSucc s).comp smooth).mul (phaseValue_smooth p s)

theorem columnFlux_periodic (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (periodic : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (x : Horizontal) (i j : Fin 2) :
    columnFlux p (physicalVelocity p w b) eta (x + p.period • Pi.single j 1) i =
      columnFlux p (physicalVelocity p w b) eta x i := by
  simp only [columnFlux, periodic, physicalVelocity_periodic]

/-- Differentiate the moving-limit integral itself. Both the derivative of
the integrand and the boundary contribution are taken in physical units. -/
theorem columnFlux_hasDerivAt (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (smooth : Differentiable ℝ eta) (x : Horizontal) (j : Fin 2) :
    let v := physicalVelocity p w b
    HasDerivAt (fun t : ℝ => columnFlux p v eta (x + t • Pi.single j 1) j)
      ((∫ z in -p.physical.1.depth..eta x, cartesianGradient v z x j.castSucc j.castSucc) +
        v (eta x) x j.castSucc * horizontalPartial eta x j) 0 := by
  dsimp only
  have term (s : ModePhase) : HasDerivAt
      (fun t : ℝ => depthPrimitive p w b j.castSucc s (eta (x + t • Pi.single j 1)) *
        phaseValue p s (x + t • Pi.single j 1))
      (depthPhase p w b j.castSucc s (eta x) * horizontalPartial eta x j * phaseValue p s x +
        depthPrimitive p w b j.castSucc s (eta x) * horizontalPartial (phaseValue p s) x j) 0 := by
    have primitive := (depthPrimitive_hasDerivAt p w b j.castSucc s (eta x)).comp_of_eq 0
      (horizontalPartial_hasDerivAt smooth x j) (by simp)
    simpa [Function.comp_def] using!
      primitive.mul (horizontalPartial_hasDerivAt ((phaseValue_smooth p s).differentiable (by simp)) x j)
  have value :
      ((∫ z in -p.physical.1.depth..eta x,
        cartesianGradient (physicalVelocity p w b) z x j.castSucc j.castSucc) +
        physicalVelocity p w b (eta x) x j.castSucc * horizontalPartial eta x j) =
      ∑ s : ModePhase,
        (depthPhase p w b j.castSucc s (eta x) * horizontalPartial eta x j * phaseValue p s x +
          depthPrimitive p w b j.castSucc s (eta x) * horizontalPartial (phaseValue p s) x j) := by
    simp only [horizontalGradient_eq_separated, integral_separated, velocity_eq_separated,
      Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [columnFlux_eq_separated, value]
  exact HasDerivAt.fun_sum fun s _ => term s

private theorem velocityGradient_vertical_continuous (p : Parameters) (w b : DepthPolynomials)
    (x : Horizontal) (i j : Fin 3) :
    Continuous (fun z => cartesianGradient (physicalVelocity p w b) z x i j) := by
  simp_rw [gradient_eq_derivative _ _ _ _ _
    ((physicalVelocity_smooth p w b i).differentiable (by simp))]
  unfold derivative
  exact (coordinateDerivative_smooth (physicalVelocity_smooth p w b i) j).continuous.comp
    (by unfold position; fun_prop)

theorem physicalVelocity_bed_vertical_zero (p : Parameters) (w b : DepthPolynomials)
    (bed : ∀ m ph, (w m ph).eval 0 = 0) (x : Horizontal) :
    physicalVelocity p w b (-p.physical.1.depth) x 2 = 0 := by
  have value : (fun m => evaluateDepth w m (depthCoordinate p (-p.physical.1.depth))) = 0 := by
    funext m
    apply PiLp.ext
    intro ph
    simpa [evaluateDepth, depthCoordinate] using bed m ph
  change physicalHeight p (fun m => evaluateDepth w m (depthCoordinate p (-p.physical.1.depth))) x = 0
  rw [value]
  simp [physicalHeight, bandHeight, height]

/-- For a fixed solenoidal ambient velocity and an impermeable bed, the
graph speed is exactly the divergence of the column discharge with a minus sign. -/
theorem graphFlux_eq_neg_columnDivergence (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (smooth : Differentiable ℝ eta)
    (bed : ∀ m ph, (w m ph).eval 0 = 0) (x : Horizontal) :
    graphFlux (physicalVelocity p w b) eta x =
      -columnDivergence p (physicalVelocity p w b) eta x := by
  let v := physicalVelocity p w b
  have div (z : ℝ) :
      (∑ j : Fin 2, cartesianGradient v z x j.castSucc j.castSucc) =
        -cartesianGradient v z x 2 2 := by
    have zero := physicalVelocity_divergence_zero p w b z x
    change (∑ j : Fin 3, cartesianGradient v z x j j) = 0 at zero
    rw [Fin.sum_univ_three] at zero
    simpa [Fin.sum_univ_two] using eq_neg_of_add_eq_zero_left zero
  have verticalIntegral :
      (∫ z in -p.physical.1.depth..eta x, cartesianGradient v z x 2 2) = v (eta x) x 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => velocity_vertical_hasDerivAt p w b z x 2)
      ((velocityGradient_vertical_continuous p w b x 2 2).intervalIntegrable _ _),
      physicalVelocity_bed_vertical_zero p w b bed, sub_zero]
  have partialFlux (j : Fin 2) :
      horizontalPartial (fun y => columnFlux p v eta y j) x j =
        (∫ z in -p.physical.1.depth..eta x, cartesianGradient v z x j.castSucc j.castSucc) +
          v (eta x) x j.castSucc * horizontalPartial eta x j :=
    (columnFlux_hasDerivAt p w b eta smooth x j).deriv
  change graphFlux v eta x = -columnDivergence p v eta x
  simp only [graphFlux, columnDivergence, partialFlux, Finset.sum_add_distrib]
  rw [← intervalIntegral.integral_finsetSum]
  · simp_rw [div, intervalIntegral.integral_neg, verticalIntegral]
    ring
  · intro j _
    exact (velocityGradient_vertical_continuous p w b x j.castSucc j.castSucc).intervalIntegrable _ _

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
