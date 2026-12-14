import Navier.FreeSurfaceResponseCurl.GraphKinetic.Law
import Navier.FreeSurfaceResponseCurl.WetVolume.Forms

/-! Shape derivatives of the wet Cartesian forms on an affine graph path. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Transport GraphKinetic Stretching
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def affineGraph (old displacement : Horizontal → ℝ) (t : ℝ) (x : Horizontal) : ℝ :=
  old x + t * displacement x

/-- The physical change is a top value times displacement, with the
underlying Cartesian integrand held fixed. The period mean is exact. -/
theorem columnMean_affine_hasDerivAt (p : Parameters)
    {old displacement : Horizontal → ℝ} {f : SlabScalar}
    (old_cont : Continuous old) (displacement_cont : Continuous displacement)
    (integrand_cont : Continuous (packed f)) (t : ℝ) :
    HasDerivAt (fun s => columnMean p (affineGraph old displacement s) f)
      (normalizedMean p (fun x => f (affineGraph old displacement t x) x * displacement x)) t := by
  let top := affineGraph old displacement
  have ct : Continuous top.uncurry :=
    (old_cont.comp continuous_snd).add (continuous_fst.mul (displacement_cont.comp continuous_snd))
  have cp : Continuous (fun q : (ℝ × Horizontal) × ℝ => f q.2 q.1.2) := by
    have h : Continuous (fun q : (ℝ × Horizontal) × ℝ => position q.2 q.1.2) := by
      unfold position
      fun_prop
    simpa only [Function.comp_def, packed_position] using integrand_cont.comp h
  have cv : Continuous (fun q : ℝ × Horizontal => f (top q.1 q.2) q.2) :=
    cp.comp (continuous_id.prodMk ct)
  have derivative (s : ℝ) (x : Horizontal) :
      HasDerivAt (fun r => columnIntegral p (top r) f x) (f (top s x) x * displacement x) s := by
    have tops : HasDerivAt (fun r => top r x) (displacement x) s := by
      simpa only [top, affineGraph, one_mul] using
        (((hasDerivAt_id' s).mul_const (displacement x)).const_add (old x))
    have cont : Continuous (fun r => top r x) := ct.comp (continuous_id.prodMk continuous_const)
    simpa only [columnIntegral, intervalIntegral.integral_zero, zero_add] using
      movingInterval_hasDerivAt (a := -p.physical.1.depth) (top := fun r => top r x)
        (f := fun _ z => f z x) (ft := fun _ _ => 0)
        ((depth_continuous integrand_cont x).comp continuous_snd)
        continuous_const (fun r z => hasDerivAt_const r (f z x)) cont tops
  have cg : Continuous (Function.uncurry (fun s x => columnIntegral p (top s) f x)) := by
    change Continuous (fun q : ℝ × Horizontal =>
      ∫ z in -p.physical.1.depth..(top.uncurry q), f z q.2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × Horizontal) z => f z q.2) cp ct
  have cd : Continuous (Function.uncurry (fun s x => f (top s x) x * displacement x)) :=
    cv.mul (displacement_cont.comp continuous_snd)
  exact normalizedMean_hasDerivAt p t cg cd derivative

theorem massPair_affine_hasDerivAt (p : Parameters) {old displacement : Horizontal → ℝ}
    {u v : SlabVelocity} (old_cont : Continuous old) (displacement_cont : Continuous displacement)
    (su : SmoothVelocity u) (sv : SmoothVelocity v) (t : ℝ) :
    HasDerivAt (fun s => WetVolume.massPair p (affineGraph old displacement s) u v)
      (normalizedMean p (fun x => (p.physical.1.density * ∑ i : Fin 3,
        u (affineGraph old displacement t x) x i * v (affineGraph old displacement t x) x i) *
          displacement x)) t := by
  apply columnMean_affine_hasDerivAt p old_cont displacement_cont _ t
  exact (continuous_finsetSum _ fun i _ => (su i).continuous.mul (sv i).continuous).const_mul _

theorem viscousPair_affine_hasDerivAt (p : Parameters) {old displacement : Horizontal → ℝ}
    {u v : SlabVelocity} (old_cont : Continuous old) (displacement_cont : Continuous displacement)
    (su : SmoothVelocity u) (sv : SmoothVelocity v) (t : ℝ) :
    HasDerivAt (fun s => WetVolume.viscousPair p (affineGraph old displacement s) u v)
      (normalizedMean p (fun x =>
        let z := affineGraph old displacement t x
        (p.physical.1.viscosity / 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ReciprocalGraph.strain u z x i j * ReciprocalGraph.strain v z x i j) * displacement x)) t := by
  apply columnMean_affine_hasDerivAt p old_cont displacement_cont _ t
  apply Continuous.const_mul
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((gradient_smooth su i j).continuous.add (gradient_smooth su j i).continuous).mul
    ((gradient_smooth sv i j).continuous.add (gradient_smooth sv j i).continuous)

def convectionDensity (p : Parameters) (test u v : SlabVelocity) : SlabScalar :=
  fun z x => p.physical.1.density * ∑ i : Fin 3, test z x i *
    (∑ j : Fin 3, u z x j * cartesianGradient v z x i j)

theorem convectionPair_affine_hasDerivAt (p : Parameters) {old displacement : Horizontal → ℝ}
    {test u v : SlabVelocity} (old_cont : Continuous old) (displacement_cont : Continuous displacement)
    (st : SmoothVelocity test) (su : SmoothVelocity u) (sv : SmoothVelocity v) (t : ℝ) :
    HasDerivAt (fun s => columnMean p (affineGraph old displacement s) (convectionDensity p test u v))
      (normalizedMean p (fun x =>
        convectionDensity p test u v (affineGraph old displacement t x) x * displacement x)) t := by
  apply columnMean_affine_hasDerivAt p old_cont displacement_cont _ t
  apply Continuous.const_mul
  exact continuous_finsetSum _ fun i _ => (st i).continuous.mul
    (continuous_finsetSum _ fun j _ => (su j).continuous.mul (gradient_smooth sv i j).continuous)

/-- Pair the periodic negative divergence of the column-integrated horizontal
velocity with a fixed height test, after integrating by parts. -/
def projectedTracePair (p : Parameters) (eta : Horizontal → ℝ)
    (u : SlabVelocity) (test : Horizontal → ℝ) : ℝ :=
  columnMean p eta (fun z x => ∑ j : Fin 2, horizontalPartial test x j * u z x j.castSucc)

/-- Only the test is differentiated horizontally. The graph displacement
enters as multiplication by its value. -/
theorem projectedTracePair_affine_hasDerivAt (p : Parameters)
    {old displacement test : Horizontal → ℝ} {u : SlabVelocity}
    (old_cont : Continuous old) (displacement_cont : Continuous displacement)
    (smooth_u : SmoothVelocity u) (smooth_test : ContDiff ℝ ∞ test) (t : ℝ) :
    HasDerivAt (fun s => projectedTracePair p (affineGraph old displacement s) u test)
      (normalizedMean p (fun x => (∑ j : Fin 2, horizontalPartial test x j *
        u (affineGraph old displacement t x) x j.castSucc) * displacement x)) t := by
  apply columnMean_affine_hasDerivAt p old_cont displacement_cont _ t
  have horizontal : Continuous (fun q : SlabPoint => (![q.1.1, q.1.2] : Horizontal)) := by fun_prop
  exact continuous_finsetSum _ fun j _ =>
    ((horizontalPartial_smooth smooth_test j).continuous.comp horizontal).mul
      (smooth_u j.castSucc).continuous

theorem projectedTracePair_eq_graphFlux (p : Parameters)
    {eta test : Horizontal → ℝ} {u : SlabVelocity}
    (smooth_eta : ContDiff ℝ ∞ eta) (smooth_test : ContDiff ℝ ∞ test)
    (smooth_u : SmoothVelocity u) (periodic_u : PeriodicVelocity p u)
    (periodic_eta : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (periodic_test : ∀ x j, test (x + p.period • Pi.single j 1) = test x)
    (divergence : ∀ z x, ∑ j, cartesianGradient u z x j j = 0)
    (bed : ∀ x, u (-p.physical.1.depth) x 2 = 0) :
    projectedTracePair p eta u test =
      normalizedMean p (fun x => test x * GraphFlux.graphFlux u eta x) := by
  let f : SlabScalar := fun _ x => test x
  have xy : ContDiff ℝ ∞ (fun q : SlabPoint => (![q.1.1, q.1.2] : Horizontal)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have smooth_f : ContDiff ℝ ∞ (packed f) :=
    smooth_test.comp xy
  have horizontal (z : ℝ) (x : Horizontal) (j : Fin 2) :
      derivative f j.castSucc z x = horizontalPartial test x j :=
    (derivative_horizontal_hasDerivAt (smooth_f.differentiable (by simp)) z x j).unique
      (GraphFlux.horizontalPartial_hasDerivAt (smooth_test.differentiable (by simp)) x j)
  have vertical (z : ℝ) (x : Horizontal) : derivative f 2 z x = 0 :=
    (derivative_vertical_hasDerivAt (smooth_f.differentiable (by simp)) z x).unique
      (hasDerivAt_const z (test x))
  rw [← columnMean_velocity_dot_gradient_eq_top p (v := u) (f := f)
    smooth_u smooth_f smooth_eta periodic_u (fun _ x j => periodic_test x j)
    periodic_eta divergence bed]
  unfold projectedTracePair
  congr 1
  funext z x
  have first : derivative f 0 z x = horizontalPartial test x 0 := horizontal z x 0
  have second : derivative f 1 z x = horizontalPartial test x 1 := horizontal z x 1
  have cast_zero : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have cast_one : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, first, second, vertical, mul_zero, add_zero,
    cast_zero, cast_one]
  ring

/-- The derivative of the actual tested Cartesian graph-normal flux is
computed with the horizontal test gradient and the top displacement. -/
theorem graphFluxPair_affine_hasDerivAt (p : Parameters)
    {old displacement test : Horizontal → ℝ} {u : SlabVelocity}
    (smooth_old : ContDiff ℝ ∞ old) (smooth_displacement : ContDiff ℝ ∞ displacement)
    (smooth_test : ContDiff ℝ ∞ test) (smooth_u : SmoothVelocity u)
    (periodic_u : PeriodicVelocity p u)
    (periodic_old : ∀ x j, old (x + p.period • Pi.single j 1) = old x)
    (periodic_displacement : ∀ x j, displacement (x + p.period • Pi.single j 1) = displacement x)
    (periodic_test : ∀ x j, test (x + p.period • Pi.single j 1) = test x)
    (divergence : ∀ z x, ∑ j, cartesianGradient u z x j j = 0)
    (bed : ∀ x, u (-p.physical.1.depth) x 2 = 0) (t : ℝ) :
    HasDerivAt (fun s => normalizedMean p (fun x =>
      test x * GraphFlux.graphFlux u (affineGraph old displacement s) x))
      (normalizedMean p (fun x => (∑ j : Fin 2, horizontalPartial test x j *
        u (affineGraph old displacement t x) x j.castSucc) * displacement x)) t := by
  apply (projectedTracePair_affine_hasDerivAt p smooth_old.continuous smooth_displacement.continuous
    smooth_u smooth_test t).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun s => ?_
  have smooth : ContDiff ℝ ∞ (affineGraph old displacement s) :=
    smooth_old.add (contDiff_const.mul smooth_displacement)
  have periodic (x : Horizontal) (j : Fin 2) :
      affineGraph old displacement s (x + p.period • Pi.single j 1) =
        affineGraph old displacement s x := by
    simp only [affineGraph, periodic_old x j, periodic_displacement x j]
  exact (projectedTracePair_eq_graphFlux p smooth smooth_test smooth_u periodic_u
    periodic periodic_test divergence bed).symm

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage
