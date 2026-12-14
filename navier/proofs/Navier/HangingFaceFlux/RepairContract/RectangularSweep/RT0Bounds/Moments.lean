import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
import Navier.HangingFaceFlux.RepairContract.OldOptimum.Ring

/-! Five scalar tensor tests for the local RT₀ residual, in physical square coordinates. -/

open MeasureTheory Set
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
open FrozenTrace (Square dot)
open OldOptimum (Faces Side)
open Reflection (square Stream)
noncomputable section

def fixed (i : Cell) : Side → Prop
  | .west => i ≠ 3 | .east => i = 2 ∨ i = 3 ∨ i = 4
  | .south => True | .north => i = 0 ∨ i = 3 ∨ i = 4

def point (K : Square) (s : Side) (t : ℝ) : ℂ := match s with
  | .west => ⟨K.left,K.bottom+K.side*t⟩ | .east => ⟨K.right,K.bottom+K.side*t⟩
  | .south => ⟨K.left+K.side*t,K.bottom⟩ | .north => ⟨K.left+K.side*t,K.top⟩

def ZeroEdges (i : Cell) (w : Stream) : Prop :=
  ∀ s, fixed i s → ∀ t ∈ Icc (0:ℝ) 1, w.val (point (square i) s t) = 0

def stationary (i : Cell) (r : Faces) : Prop :=
  i = 1 → 2*r.east+r.west = 2*r.north+r.south

inductive Shape | left | right | bubble

namespace Shape
def v : Shape → ℝ → ℝ | .left,x => 1-x | .right,x => x | .bubble,x => x*(1-x)
def d : Shape → ℝ → ℝ | .left,_ => -1 | .right,_ => 1 | .bubble,x => 1-2*x
def mean : Shape → ℝ | .left => 1/2 | .right => 1/2 | .bubble => 1/6

theorem deriv (p : Shape) (x : ℝ) : HasDerivAt p.v (p.d x) x := by
  cases p with
  | left => exact (hasDerivAt_id x).const_sub 1
  | right => exact hasDerivAt_id x
  | bubble =>
    apply ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).congr_deriv
    change 1*(1-x)+x*(-1) = 1-2*x
    ring

theorem smooth_v (p : Shape) : ContDiff ℝ 1 p.v := by cases p <;> unfold v <;> fun_prop
theorem smooth_d (p : Shape) : ContDiff ℝ 1 p.d := by cases p <;> unfold d <;> fun_prop

theorem integral_v (p : Shape) : (∫ t in (0:ℝ)..1, p.v t) = p.mean := by
  cases p <;> dsimp [v,mean]
  · rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id]
  · norm_num [integral_id]
  · simp_rw [show ∀ t : ℝ, t*(1-t)=t-t^2 by intro t; ring]
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun t => t^2)
      (continuous_id.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _)]
    norm_num [integral_id,integral_pow]

/-- One-dimensional integration by parts with an affine coordinate-normal field. -/
theorem weighted (p : Shape) (a b : ℝ) :
    (∫ t in (0:ℝ)..1, p.d t*(a+(b-a)*t)) = b*p.v 1-a*p.v 0-(b-a)*p.mean := by
  let A (t : ℝ) := a+(b-a)*t
  have da (t : ℝ) : HasDerivAt A (b-a) t := by
    simpa [A] using ((hasDerivAt_id t).const_mul (b-a)).const_add a
  have hd (t : ℝ) := (p.deriv t).mul (da t)
  have c1 : Continuous (fun t => p.d t*A t) := p.smooth_d.continuous.mul (by unfold A; fun_prop)
  have c2 : Continuous (fun t => p.v t*(b-a)) := p.smooth_v.continuous.mul continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
    ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f := fun t => p.d t*A t) (g := fun t => p.v t*(b-a))
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),intervalIntegral.integral_mul_const,
    p.integral_v] at h
  dsimp [A] at h
  linarith

end Shape

abbrev Test := Option Side
def sx : Test → Shape | some .west => .left | some .east => .right | _ => .bubble
def sy : Test → Shape | some .south => .left | some .north => .right | _ => .bubble

def X (K : Square) (z : ℂ) : ℝ := (z.re-K.left)/K.side
def Y (K : Square) (z : ℂ) : ℝ := (z.im-K.bottom)/K.side

/-- Side times the physical gradient of the scalar tensor test. -/
def gradTest (K : Square) (j : Test) (z : ℂ) : ℂ :=
  ⟨(sx j).d (X K z)*(sy j).v (Y K z),(sx j).v (X K z)*(sy j).d (Y K z)⟩

def moment (K : Square) (j : Test) (a : Faces) : ℝ :=
  let p := sx j
  let q := sy j
  K.side^2*((a.east*p.v 1-a.west*p.v 0)*q.mean +
    p.mean*(a.north*q.v 1-a.south*q.v 0)-a.net*p.mean*q.mean)

theorem gradTest_cont (K : Square) (j : Test) : Continuous (gradTest K j) := by
  change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
  have hx : Continuous (X K) := by unfold X; fun_prop
  have hy : Continuous (Y K) := by unfold Y; fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((((sx j).smooth_d.continuous.comp hx).mul ((sy j).smooth_v.continuous.comp hy)).prodMk
    (((sx j).smooth_v.continuous.comp hx).mul ((sy j).smooth_d.continuous.comp hy)))

private theorem normalized (f : ℝ → ℝ) (l h : ℝ) (hh : 0 < h) :
    (∫ x in l..l+h, f ((x-l)/h)) = h*∫ t in (0:ℝ)..1, f t := by
  have e (t : ℝ) : h*t/h = t := by field_simp
  have eq := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun x => f ((x-l)/h)) h l
  simpa [e,add_comm h l] using eq.symm

theorem integral_moment (K : Square) (j : Test) (a : Faces) :
    (∫ z in K.cell, dot (gradTest K j z) (a.onSquare K z)) = moment K j a := by
  let p := sx j
  let q := sy j
  let fx (x : ℝ) := (x-K.left)/K.side
  let fy (y : ℝ) := (y-K.bottom)/K.side
  let A (x : ℝ) := a.west+(a.east-a.west)*x
  let B (y : ℝ) := a.south+(a.north-a.south)*y
  have ex (z : ℂ) : dot (gradTest K j z) (a.onSquare K z) =
      (p.d (fx z.re)*A (fx z.re))*q.v (fy z.im) + p.v (fx z.re)*(q.d (fy z.im)*B (fy z.im)) := by
    dsimp [gradTest,dot,Faces.onSquare,Faces.parent,PhysicalRT0.ParentRT0.eval,X,Y,p,q,fx,fy,A,B]
    ring
  have hx : Continuous (fun z : ℂ => fx z.re) := by unfold fx; fun_prop
  have hy : Continuous (fun z : ℂ => fy z.im) := by unfold fy; fun_prop
  have ca : Continuous A := by unfold A; fun_prop
  have cb : Continuous B := by unfold B; fun_prop
  simp_rw [ex]
  rw [integral_add (f := fun z : ℂ => (p.d (fx z.re)*A (fx z.re))*q.v (fy z.im))
    (g := fun z : ℂ => p.v (fx z.re)*(q.d (fy z.im)*B (fy z.im)))
    (K.integrable_cell (((p.smooth_d.continuous.comp hx).mul (ca.comp hx)).mul
      (q.smooth_v.continuous.comp hy)).continuousOn)
    (K.integrable_cell ((p.smooth_v.continuous.comp hx).mul
      ((q.smooth_d.continuous.comp hy).mul (cb.comp hy))).continuousOn),
    K.integral_separated (fun x => p.d (fx x)*A (fx x)) (fun y => q.v (fy y)),
    K.integral_separated (fun x => p.v (fx x)) (fun y => q.d (fy y)*B (fy y))]
  dsimp only [fx,fy,Square.right,Square.top]
  rw [normalized (fun x => p.d x*A x) _ _ K.side_pos,normalized q.v _ _ K.side_pos,
    normalized p.v _ _ K.side_pos,normalized (fun y => q.d y*B y) _ _ K.side_pos]
  rw [q.integral_v,p.integral_v]
  dsimp only [A,B]
  rw [p.weighted,q.weighted]
  dsimp [moment,p,q,Faces.net]
  ring

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
