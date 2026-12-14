import Navier.FreeSurfaceResponseCurl.Stretching.Kinematics
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Cartesian derivatives and smoothness of the finite slab velocity. -/

namespace Navier.FreeSurfaceResponseCurl.Transport

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open Stretching
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev SlabScalar := ℝ → Horizontal → ℝ
abbrev SlabVelocity := ℝ → Horizontal → Fin 3 → ℝ
abbrev SlabPoint := (ℝ × ℝ) × ℝ

def position (z : ℝ) (x : Horizontal) : SlabPoint := ((x 0, x 1), z)

def packed (f : SlabScalar) (q : SlabPoint) : ℝ := f q.2 ![q.1.1, q.1.2]

def axisVector : Fin 3 → SlabPoint := ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]

def coordinateDerivative (f : SlabPoint → ℝ) (j : Fin 3) (q : SlabPoint) : ℝ :=
  fderiv ℝ f q (axisVector j)

def derivative (f : SlabScalar) (j : Fin 3) (z : ℝ) (x : Horizontal) : ℝ :=
  coordinateDerivative (packed f) j (position z x)

theorem coordinateDerivative_smooth {f : SlabPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) : ContDiff ℝ ∞ (coordinateDerivative f j) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem coordinateDerivative_hasDerivAt {f : SlabPoint → ℝ} (hf : Differentiable ℝ f)
    (j : Fin 3) (q : SlabPoint) :
    HasDerivAt (fun t : ℝ => f (q + t • axisVector j)) (coordinateDerivative f j q) 0 := by
  have line : HasDerivAt (fun t : ℝ => q + t • axisVector j) (axisVector j) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (axisVector j)).const_add q)
  have atPoint : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • axisVector j) := by
    simpa only [zero_smul, add_zero] using (hf q).hasFDerivAt
  exact atPoint.comp_hasDerivAt 0 line

private theorem rebuild (x : Horizontal) : (![x 0, x 1] : Horizontal) = x := by
  funext i
  fin_cases i <;> rfl

theorem packed_position (f : SlabScalar) (z : ℝ) (x : Horizontal) :
    packed f (position z x) = f z x := by
  simp only [packed, position, rebuild]

theorem packed_derivative (f : SlabScalar) (j : Fin 3) :
    packed (fun z x => derivative f j z x) = coordinateDerivative (packed f) j := by
  funext q
  rcases q with ⟨⟨x, y⟩, z⟩
  rfl

theorem gradient_eq_derivative (v : SlabVelocity) (i j : Fin 3) (z : ℝ) (x : Horizontal)
    (smooth : Differentiable ℝ (packed fun z x => v z x i)) :
    cartesianGradient v z x i j = derivative (fun z x => v z x i) j z x := by
  let f : SlabScalar := fun z x => v z x i
  have line := coordinateDerivative_hasDerivAt smooth j (position z x)
  change cartesianGradient v z x i j = _
  rw [derivative, ← line.deriv]
  fin_cases j
  · change deriv (fun t : ℝ => v z (x + t • Pi.single (0 : Fin 2) 1) i) 0 = _
    congr 1
    funext t
    change f z (x + t • Pi.single (0 : Fin 2) 1) = f (z + t * 0) ![x 0 + t * 1, x 1 + t * 0]
    rw [mul_zero, add_zero]
    congr 1
    funext k
    fin_cases k <;> simp
  · change deriv (fun t : ℝ => v z (x + t • Pi.single (1 : Fin 2) 1) i) 0 = _
    congr 1
    funext t
    change f z (x + t • Pi.single (1 : Fin 2) 1) = f (z + t * 0) ![x 0 + t * 0, x 1 + t * 1]
    rw [mul_zero, add_zero]
    congr 1
    funext k
    fin_cases k <;> simp
  · change deriv (fun t : ℝ => v t x i) z = _
    have shifted := ((smooth (position z x)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z (x 0, x 1)).prodMk (hasDerivAt_id' z)))
    change HasDerivAt (fun t => f t ![x 0, x 1])
      (coordinateDerivative (packed f) 2 (position z x)) z at shifted
    rw [rebuild] at shifted
    exact shifted.deriv.trans line.deriv.symm

/-- Each Cartesian component uses the same real-phase velocity synthesis. -/
theorem physicalVelocity_eq_height (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) (i : Fin 3) :
    let r := depthCoordinate p z
    physicalVelocity p w b z x i = physicalHeight p (fun mode => Stretching.modalVelocity p
      (responseBand.frequency mode) (evaluateDepth w mode r)
      (evaluateDepth (differentiateDepth w) mode r) (evaluateDepth b mode r) i) x := by
  fin_cases i <;> rfl

private theorem modalVelocity_smooth (p : Parameters) (w b : DepthPolynomials)
    (mode i : Fin 3) (phase : Fin 2) :
    ContDiff ℝ ∞ (fun z => Stretching.modalVelocity p (responseBand.frequency mode)
      (evaluateDepth w mode (depthCoordinate p z))
      (evaluateDepth (differentiateDepth w) mode (depthCoordinate p z))
      (evaluateDepth b mode (depthCoordinate p z)) i phase) := by
  have chart : ContDiff ℝ ∞ (depthCoordinate p) := by
    unfold depthCoordinate
    fun_prop
  have jet (f : DepthPolynomials) (s : Fin 2) :
      ContDiff ℝ ∞ (fun z => (f mode s).eval (depthCoordinate p z)) := by
    exact ((f mode s).contDiff_aeval (𝕜 := ℝ) ∞).comp chart
  let k := responseBand.frequency mode
  let c (j : Fin 2) := wave p k j / (p.waveSquare k * p.physical.1.depth)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact jet w phase
  · rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
    · simpa [Stretching.modalVelocity, horizontalCoefficient, evaluateDepth, phaseTurn_apply, c, k] using
        ((contDiff_const (c := c j)).mul (jet (differentiateDepth w) 1)).add
          ((contDiff_const (c := perpendicular p k j)).mul (jet b 0))
    · simpa [Stretching.modalVelocity, horizontalCoefficient, evaluateDepth, phaseTurn_apply, c, k] using
        ((contDiff_const (c := c j)).mul (jet (differentiateDepth w) 0).neg).add
          ((contDiff_const (c := perpendicular p k j)).mul (jet b 1))

theorem physicalVelocity_smooth (p : Parameters) (w b : DepthPolynomials) (i : Fin 3) :
    ContDiff ℝ ∞ (packed fun z x => physicalVelocity p w b z x i) := by
  unfold packed
  simp only [physicalVelocity_eq_height, physicalHeight, bandHeight, height_apply]
  apply ContDiff.sum
  intro mode _
  have phase : ContDiff ℝ ∞ (fun q : SlabPoint => angle (responseBand.frequency mode).wavevector
      (p.fundamental • (![q.1.1, q.1.2] : Horizontal))) := by
    simp only [angle, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  exact contDiff_const.mul ((((modalVelocity_smooth p w b mode i 0).comp contDiff_snd).mul phase.cos).add
    (((modalVelocity_smooth p w b mode i 1).comp contDiff_snd).mul phase.sin))

theorem physicalHeight_periodic (p : Parameters) (a : Fin 3 → PhaseVector)
    (x : Horizontal) (j : Fin 2) :
    physicalHeight p a (x + p.period • Pi.single j 1) = physicalHeight p a x := by
  have periodScale : p.fundamental * p.period = period := by
    simpa only [period, mul_one] using p.turn_coordinate 1
  simp only [physicalHeight, smul_add, smul_smul, periodScale, bandHeight, height_periodic]

theorem physicalVelocity_periodic (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) (i : Fin 3) (j : Fin 2) :
    physicalVelocity p w b z (x + p.period • Pi.single j 1) i = physicalVelocity p w b z x i := by
  simp only [physicalVelocity_eq_height, physicalHeight_periodic]

theorem physicalCurl_periodic (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) (i : Fin 3) (j : Fin 2) :
    cartesianCurl (physicalVelocity p w b) z (x + p.period • Pi.single j 1) i =
      cartesianCurl (physicalVelocity p w b) z x i := by
  simp only [cartesianCurl_eq, physicalHeight_periodic]

/-- The finite slab field is divergence-free pointwise in physical coordinates. -/
theorem physicalVelocity_divergence_zero (p : Parameters) (w b : DepthPolynomials)
    (z : ℝ) (x : Horizontal) : ∑ j, cartesianGradient (physicalVelocity p w b) z x j j = 0 := by
  let r := depthCoordinate p z
  have modal (m : Fin 3) (phase : Fin 2) :
      (∑ j, depthGradient p w b r m j j phase) = 0 := by
    have h := congrArg (fun a : PhaseVector => a phase) (incompressible_coefficients p
      (responseBand.frequency m) (evaluateDepth (differentiateDepth w) m r) (evaluateDepth b m r))
    rw [Fin.sum_univ_three]
    change ((wave p (responseBand.frequency m) 0 • phaseTurn (horizontalCoefficient p
      (responseBand.frequency m) (evaluateDepth (differentiateDepth w) m r) (evaluateDepth b m r) 0)) phase
      + (wave p (responseBand.frequency m) 1 • phaseTurn (horizontalCoefficient p
      (responseBand.frequency m) (evaluateDepth (differentiateDepth w) m r) (evaluateDepth b m r) 1)) phase
      + (p.physical.1.depth⁻¹ • evaluateDepth (differentiateDepth w) m r) phase) = 0
    simpa only [Fin.sum_univ_two, PiLp.add_apply, PiLp.zero_apply] using h
  simp only [cartesianGradient_eq, physicalHeight, bandHeight, height_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply Finset.sum_eq_zero
  intro mode _
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have modeZero := modal mode
  dsimp only [r] at modeZero
  simp only [modeZero, zero_mul, add_zero]

end
end Navier.FreeSurfaceResponseCurl.Transport
