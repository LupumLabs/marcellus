import Navier.FreeSurfaceResponseCurl.GraphKinetic.Geometry

/-! Variational surface geometry of the graph and its common area polynomial. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization GraphStress
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def graphArea (q : ℝ) : ℝ := Real.sqrt (1 + q)

def areaPolynomial (q : ℝ) : ℝ := 1 + q / 2 - q ^ 2 / 8 + q ^ 3 / 16

def slopePolynomial (q : ℝ) : ℝ := 1 - q / 2 + 3 * q ^ 2 / 8

def hessianPolynomial (q : ℝ) : ℝ := 1 - 3 * q / 2

def hessianContraction (s : Fin 2 → ℝ) (H : HeightHessian) : ℝ :=
  s ⬝ᵥ H.mulVec s

def curvaturePolynomial (s : Fin 2 → ℝ) (H : HeightHessian) : ℝ :=
  slopePolynomial (slopeSquare s) * laplacian H -
    hessianPolynomial (slopeSquare s) * hessianContraction s H

inductive SurfaceModel
  | exact
  | polynomial

def SurfaceModel.area : SurfaceModel → ℝ → ℝ
  | .exact => graphArea
  | .polynomial => areaPolynomial

def SurfaceModel.slopeFactor : SurfaceModel → ℝ → ℝ
  | .exact => GraphStress.invSqrt
  | .polynomial => slopePolynomial

def SurfaceModel.curvature : SurfaceModel → (Fin 2 → ℝ) → HeightHessian → ℝ
  | .exact => GraphStress.curvature
  | .polynomial => curvaturePolynomial

theorem graphArea_pos {q : ℝ} (hq : 0 ≤ q) : 0 < graphArea q :=
  Real.sqrt_pos.2 (by linarith)

theorem graphArea_sq {q : ℝ} (hq : 0 ≤ q) : graphArea q ^ 2 = 1 + q :=
  Real.sq_sqrt (by linarith)

theorem invSqrt_eq_inv_graphArea (q : ℝ) : GraphStress.invSqrt q = (graphArea q)⁻¹ := rfl

theorem invDSqrt_eq_inv_graphArea_cube {q : ℝ} (hq : 0 ≤ q) :
    GraphStress.invDSqrt q = (graphArea q ^ 3)⁻¹ := by
  change ((1 + q) * graphArea q)⁻¹ = _
  rw [ ← graphArea_sq hq]
  ring_nf

theorem curvature_eq_area_factors (s : Fin 2 → ℝ) (H : HeightHessian) :
    GraphStress.curvature s H =
      laplacian H / graphArea (slopeSquare s) -
        hessianContraction s H / graphArea (slopeSquare s) ^ 3 := by
  rw [GraphStress.curvature, invDSqrt_eq_inv_graphArea_cube (slopeSquare_nonneg s)]
  unfold curvatureNumerator hessianContraction
  rw [← graphArea_sq (slopeSquare_nonneg s)]
  field_simp [(graphArea_pos (slopeSquare_nonneg s)).ne']

theorem areaPolynomial_hasDerivAt (q : ℝ) :
    HasDerivAt areaPolynomial (slopePolynomial q / 2) q := by
  have head := ((hasDerivAt_id' q).div_const (2 : ℝ)).const_add (1 : ℝ)
  have tail := (((hasDerivAt_id' q).fun_pow 3).div_const (16 : ℝ))
  have d := (head.sub (((hasDerivAt_id' q).fun_pow 2).div_const (8 : ℝ))).add tail
  convert d using 1 <;> try rfl
  simp [slopePolynomial]
  ring

theorem slopePolynomial_hasDerivAt (q : ℝ) :
    HasDerivAt slopePolynomial (-(hessianPolynomial q) / 2) q := by
  have head := (hasDerivAt_const q (1 : ℝ)).sub ((hasDerivAt_id' q).div_const (2 : ℝ))
  have d := head.add ((((hasDerivAt_id' q).fun_pow 2).const_mul (3 : ℝ)).div_const (8 : ℝ))
  convert d using 1 <;> try rfl
  simp [hessianPolynomial]
  ring

theorem SurfaceModel.area_hasDerivAt (model : SurfaceModel) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt model.area (model.slopeFactor q / 2) q := by
  cases model
  · change HasDerivAt graphArea ((graphArea q)⁻¹ / 2) q
    have d := ((hasDerivAt_id' q).const_add (1 : ℝ)).sqrt (by dsimp; linarith)
    convert d using 1 <;> try rfl
    simp [graphArea, div_eq_mul_inv, mul_inv_rev, mul_comm]
  · exact areaPolynomial_hasDerivAt q

theorem slopeSquare_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : X → Fin 2 → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (fun x => s x j)) :
    ContDiff ℝ ∞ (fun x => slopeSquare (s x)) :=
  ((hs 0).pow 2).add ((hs 1).pow 2)

theorem SurfaceModel.area_smooth (model : SurfaceModel) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {q : X → ℝ} (hq : ContDiff ℝ ∞ q) (nonneg : ∀ x, 0 ≤ q x) :
    ContDiff ℝ ∞ (fun x => model.area (q x)) := by
  cases model
  · exact (contDiff_const.add hq).sqrt (fun x => by linarith [nonneg x])
  · change ContDiff ℝ ∞ (fun x => areaPolynomial (q x))
    unfold areaPolynomial
    fun_prop

theorem SurfaceModel.slopeFactor_smooth (model : SurfaceModel) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {q : X → ℝ} (hq : ContDiff ℝ ∞ q) (nonneg : ∀ x, 0 ≤ q x) :
    ContDiff ℝ ∞ (fun x => model.slopeFactor (q x)) := by
  cases model
  · change ContDiff ℝ ∞ (fun x => (graphArea (q x))⁻¹)
    exact (SurfaceModel.area_smooth .exact hq nonneg).inv (fun x => (graphArea_pos (nonneg x)).ne')
  · change ContDiff ℝ ∞ (fun x => slopePolynomial (q x))
    unfold slopePolynomial
    fun_prop

private theorem curvaturePolynomial_eq_divergence (eta : Horizontal → ℝ)
    (smooth : ContDiff ℝ ∞ eta) (x : Horizontal) :
    curvaturePolynomial (heightGradient eta x) (heightHessian eta x) =
      ∑ j : Fin 2, horizontalPartial
        (fun y => heightGradient eta y j * slopePolynomial (slopeSquare (heightGradient eta y))) x j := by
  let s := heightGradient eta x
  let H := heightHessian eta x
  let q := slopeSquare s
  have components (j : Fin 2) :
      horizontalPartial (fun y => heightGradient eta y j *
        slopePolynomial (slopeSquare (heightGradient eta y))) x j =
        H j j * slopePolynomial q -
          s j * (hessianPolynomial q * (s 0 * H j 0 + s 1 * H j 1)) := by
    let line (t : ℝ) := x + t • Pi.single j 1
    have atZero : line 0 = x := by simp [line]
    have ds (i : Fin 2) : HasDerivAt (fun t => heightGradient eta (line t) i) (H j i) 0 :=
      GraphFlux.horizontalPartial_hasDerivAt
        ((GraphKinetic.horizontalPartial_smooth smooth i).differentiable (by simp)) x j
    have dq : HasDerivAt (fun t => slopeSquare (heightGradient eta (line t)))
        (2 * (s 0 * H j 0 + s 1 * H j 1)) 0 := by
      have d := ((ds 0).fun_pow 2).fun_add ((ds 1).fun_pow 2)
      convert d using 1 <;> try rfl
      simp only [atZero, Nat.cast_ofNat, Nat.reduceSub, pow_one, s]
      ring
    have dT : HasDerivAt (fun t => slopePolynomial (slopeSquare (heightGradient eta (line t))))
        (-(hessianPolynomial q * (s 0 * H j 0 + s 1 * H j 1))) 0 := by
      have d := (slopePolynomial_hasDerivAt q).comp_of_eq 0 dq (by simp [atZero, q, s])
      convert d using 1 <;> try rfl
      ring
    change deriv (fun t => heightGradient eta (line t) j *
      slopePolynomial (slopeSquare (heightGradient eta (line t)))) 0 = _
    rw [((ds j).fun_mul dT).deriv, atZero]
    change H j j * slopePolynomial q + s j * -(hessianPolynomial q * (s 0 * H j 0 + s 1 * H j 1)) = _
    ring
  rw [Fin.sum_univ_two, components 0, components 1]
  change curvaturePolynomial s H = _
  simp only [curvaturePolynomial, q, laplacian, hessianContraction, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

theorem SurfaceModel.curvature_eq_divergence (model : SurfaceModel) (eta : Horizontal → ℝ)
    (smooth : ContDiff ℝ ∞ eta) (x : Horizontal) :
    model.curvature (heightGradient eta x) (heightHessian eta x) =
      ∑ j : Fin 2, horizontalPartial
        (fun y => heightGradient eta y j * model.slopeFactor (slopeSquare (heightGradient eta y))) x j := by
  cases model
  · exact GraphStress.curvature_eq_divergence eta
      (fun i => (GraphKinetic.horizontalPartial_smooth smooth i).differentiable (by simp)) x
  · exact curvaturePolynomial_eq_divergence eta smooth x

theorem SurfaceModel.curvature_smooth (model : SurfaceModel) {eta : Horizontal → ℝ}
    (smooth : ContDiff ℝ ∞ eta) :
    ContDiff ℝ ∞ (fun x => model.curvature (heightGradient eta x) (heightHessian eta x)) := by
  simp_rw [model.curvature_eq_divergence eta smooth]
  have ds (j : Fin 2) : ContDiff ℝ ∞ (fun x => heightGradient eta x j) :=
    GraphKinetic.horizontalPartial_smooth smooth j
  have factor := model.slopeFactor_smooth (slopeSquare_smooth ds) (fun x => slopeSquare_nonneg (heightGradient eta x))
  exact ContDiff.sum fun j _ => GraphKinetic.horizontalPartial_smooth ((ds j).mul factor) j

abbrev HorizontalPeriodic (p : Parameters) (f : Horizontal → ℝ) : Prop :=
  ∀ x j, f (x + p.period • Pi.single j 1) = f x

theorem horizontalPartial_periodic (p : Parameters) {f : Horizontal → ℝ}
    (hf : HorizontalPeriodic p f) (i : Fin 2) :
    HorizontalPeriodic p (fun x => horizontalPartial f x i) := by
  intro x j
  unfold horizontalPartial
  apply congrArg (fun g : ℝ → ℝ => deriv g 0)
  funext t
  rw [add_right_comm, hf]

private theorem normalizedMean_horizontalPartial_zero (p : Parameters) {f : Horizontal → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 2) (periodic : HorizontalPeriodic p f) :
    normalizedMean p (fun x => horizontalPartial f x j) = 0 := by
  have lift : ContDiff ℝ ∞ (Transport.packed fun _ x => f x) := by
    unfold Transport.packed
    apply hf.comp
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have eq (z : ℝ) (x : Horizontal) :
      Transport.derivative (fun _ y => f y) j.castSucc z x = horizontalPartial f x j :=
    (GraphKinetic.derivative_horizontal_hasDerivAt (lift.differentiable (by simp)) z x j).unique
      (GraphFlux.horizontalPartial_hasDerivAt (hf.differentiable (by simp)) x j)
  have mean := Transport.columnMean_horizontal_derivative_zero p lift j (fun _ x => periodic x j)
  simp_rw [eq] at mean
  simpa [Transport.columnMean, intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc,
    p.physical.2.depth.ne'] using mean

private theorem horizontalPartial_mul {f g : Horizontal → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Horizontal) (j : Fin 2) :
    horizontalPartial (fun y => f y * g y) x j =
      horizontalPartial f x j * g x + f x * horizontalPartial g x j := by
  have h := (GraphFlux.horizontalPartial_hasDerivAt (hf.differentiable (by simp)) x j).fun_mul
    (GraphFlux.horizontalPartial_hasDerivAt (hg.differentiable (by simp)) x j)
  simpa [horizontalPartial] using h.deriv

/-- Periodic integration by parts on the physical horizontal cell. -/
theorem normalizedMean_mul_divergence (p : Parameters) (f : Fin 2 → Horizontal → ℝ)
    (e : Horizontal → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (he : ContDiff ℝ ∞ e)
    (pf : ∀ j, HorizontalPeriodic p (f j)) (pe : HorizontalPeriodic p e) :
    normalizedMean p (fun x => ∑ j, f j x * horizontalPartial e x j) =
      -normalizedMean p (fun x => (∑ j, horizontalPartial (f j) x j) * e x) := by
  let d (j : Fin 2) (x : Horizontal) := horizontalPartial (fun y => f j y * e y) x j
  have zero (j : Fin 2) : normalizedMean p (d j) = 0 :=
    normalizedMean_horizontalPartial_zero p ((hf j).mul he) j (fun x a => by dsimp only; rw [pf j, pe])
  have dc (j : Fin 2) : Continuous (d j) := (GraphKinetic.horizontalPartial_smooth ((hf j).mul he) j).continuous
  have sum_zero : normalizedMean p (fun x => ∑ j, d j x) = 0 := by
    simp only [Fin.sum_univ_two]
    rw [GraphKinetic.normalizedMean_add p (dc 0) (dc 1), zero, zero, add_zero]
  have split : (fun x => ∑ j, d j x) =
      fun x => (∑ j, horizontalPartial (f j) x j) * e x + ∑ j, f j x * horizontalPartial e x j := by
    funext x
    simp only [d, horizontalPartial_mul (hf _) he, Finset.sum_add_distrib, Finset.sum_mul]
  have first : Continuous (fun x => (∑ j, horizontalPartial (f j) x j) * e x) :=
    (continuous_finsetSum _ fun j _ => (GraphKinetic.horizontalPartial_smooth (hf j) j).continuous).mul he.continuous
  have second : Continuous (fun x => ∑ j, f j x * horizontalPartial e x j) :=
    continuous_finsetSum _ fun j _ => (hf j).continuous.mul (GraphKinetic.horizontalPartial_smooth he j).continuous
  rw [split, GraphKinetic.normalizedMean_add p first second] at sum_zero
  linarith

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
