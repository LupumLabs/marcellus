import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistDual
import Max.Hypotheses.PolyMax.Challenge.Folds.Generic

/-! # Joint submersion on transverse critical rays

The parameters are all physical sites and strengths together with
two independent slopes. The square unknown is the positive bias time,
the spatial observation and the normalized kernel vector. In the joint
test the slopes are free, so variation of the physical field under
the source twist is harmless after eliminating its multiplier.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistSystem

open Electrostatics Challenge Challenge.Folds RaySurface RayAngle RayTwistFrame
open Resolution.BranchCuspImplicit Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {z : Path.P n} {a : Plane} {x v : Space} {t : ℝ}

abbrev Params (n : ℕ) := Path.P n × Plane

def system (u : Params n × State) : State :=
  let b := u.1.1
  let x := u.2.2.1
  let v := u.2.2.2
  (‖v‖^2-1,field b.1 b.2 x - u.2.1 • dir u.1.2,jacobian b.1 b.2 x v)

theorem smooth (off : ∀ i, x ≠ z.1 i) (a : Plane) (t : ℝ) (v : Space) :
    ContDiffAt ℝ 1 system ((z,a),t,x,v) := by
  have r := smooth_test (f := fun u : Params n × State => u.1.1)
    (g := fun u => u.2.2.1) (h := fun u => u.2.2.2) (e := ((z,a),t,x,v))
    contDiffAt_fst.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd off
  have d : ContDiff ℝ 1 dir := by
    rw [show dir = fun b => lift b + !₂[1,0,0] by
      funext b
      ext i
      fin_cases i <;> simp [dir,lift]]
    exact lift.contDiff.add contDiff_const
  exact r.fst.prodMk ((r.snd.fst.sub
    (contDiffAt_snd.fst.smul (d.contDiffAt.comp _ contDiffAt_fst.snd))).prodMk r.snd.snd)

theorem zero (h : Frame z a t x v) : system ((z,a),t,x,v) = 0 := by
  have eq := h.kill
  rw [J,fderiv_field h.off] at eq
  simp [system,h.unit,h.hit,eq]

theorem rank (h : Frame z a t x v) :
    Function.Surjective (fderiv ℝ system ((z,a),t,x,v)) := by
  apply onto
  intro φ kill
  obtain ⟨c,A,B,form⟩ := coordinates φ
  have d := (smooth h.off a t v).differentiableAt one_ne_zero
  have nz : field z.1 z.2 x 0 ≠ 0 := by simpa [h.hit,dir] using h.pos.ne'
  have g : DifferentiableAt ℝ angle (field z.1 z.2 x) := by
    have co (j) : DifferentiableAt ℝ (fun w : Space => w j) (field z.1 z.2 x) :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt
    have ok (j) : DifferentiableAt ℝ (fun w : Space => w j / w 0) (field z.1 z.2 x) := by
      simpa only [div_eq_mul_inv] using! (co j).mul ((co 0).inv nz)
    exact (ok 1).prodMk (ok 2)
  have flat := pullback d kill (g := fun w : Space => ((z,angle w),w 0,x,v))
    (a := field z.1 z.2 x)
    (((differentiableAt_const z).prodMk g).prodMk
      ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiableAt.prodMk
        (differentiableAt_const (x,v))))
    (by simp [h.hit,dir,angle,h.pos.ne'])
  have kv := h.kill
  rw [J,fderiv_field h.off] at kv
  have gone : A = 0 := RayTwistDual.target h (by
    simpa only [system,form,h.unit,one_pow,sub_self,mul_zero,zero_add,kv,
      inner_zero_left,add_zero] using flat)
  have dv := pullback d kill (g := fun u : Space => ((z,a),t,x,u)) (a := v)
    (by fun_prop) rfl
  have vf : Flat (fun u => c*(‖u‖^2-1)+⟪J z.1 z.2 x u,B⟫) v := by
    simpa only [system,form,gone,inner_zero_right,add_zero,J,fderiv_field h.off] using dv
  obtain ⟨norm,kb⟩ := RayTwistDual.kernel h vf
  have dp := pullback d kill (g := fun u : Path.P n => ((u,a),t,x,v)) (a := z)
    (by fun_prop) rfl
  have no : B = 0 := RayTwistDual.sites h kb (by
    simpa only [system,form,gone,inner_zero_right,norm,zero_mul,zero_add] using dp)
  rintro ⟨s,y,w⟩
  simp [form,gone,norm,no]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistSystem
