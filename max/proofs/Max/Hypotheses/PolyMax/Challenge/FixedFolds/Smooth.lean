import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Single
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Response

/-! # Smooth stationary-site equations -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def one : Profile := fun z p =>
  tidal z.2.2.1 (z.1-p) + quad z.2.1 z.2.2.2 (z.1-p)

def two : Profile := fun z p =>
  tidal z.2.1 (z.1-p) - tidal z.2.2.2 (z.2.2.1-p)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E} {Y V B : E → Space}

private theorem tidal_smooth (y : ContDiffAt ℝ 1 Y u) (v : ContDiffAt ℝ 1 V u)
    (hy : Y u ≠ 0) : ContDiffAt ℝ 1 (fun s => tidal (V s) (Y s)) u := by
  simp_rw [tidal_eq]
  have rn := y.norm ℝ hy
  have h := norm_ne_zero_iff.mpr hy
  exact ((contDiffAt_const.div (rn.pow 3) (pow_ne_zero 3 h)).smul v).sub
    (((contDiffAt_const.mul (y.inner ℝ v)).div (rn.pow 5) (pow_ne_zero 5 h)).smul y)

private theorem quad_smooth (y : ContDiffAt ℝ 1 Y u) (v : ContDiffAt ℝ 1 V u)
    (b : ContDiffAt ℝ 1 B u) (hy : Y u ≠ 0) :
    ContDiffAt ℝ 1 (fun s => quad (V s) (B s) (Y s)) u := by
  have rn := y.norm ℝ hy
  have h := norm_ne_zero_iff.mpr hy
  have yb := y.inner ℝ b
  have yv := y.inner ℝ v
  have mix := (b.inner ℝ v).sub
    (((contDiffAt_const (c := (5:ℝ))).mul yb |>.mul yv).div (rn.pow 2) (pow_ne_zero 2 h))
  have val := ((contDiffAt_const (c := (-3:ℝ))).div (rn.pow 5) (pow_ne_zero 5 h)).smul
    (((yb.smul v).add (yv.smul b)).add (mix.smul y))
  exact val.congr_of_eventuallyEq
    ((y.continuousAt.eventually_ne hy).mono fun _ nz => quad_eq nz _ _)

end Smooth

variable {x p y v a b : Space}

theorem one_smooth (hx : x ≠ p) (v a b : Space) :
    ContDiffAt ℝ 1 (Function.uncurry one) ((x,v,a,b),p) := by
  have y : ContDiffAt ℝ 1 (fun u : Block × Space => u.1.1-u.2) ((x,v,a,b),p) :=
    contDiffAt_fst.fst.sub contDiffAt_snd
  exact (tidal_smooth y contDiffAt_fst.snd.snd.fst (sub_ne_zero.mpr hx)).add
    (quad_smooth y contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd.snd (sub_ne_zero.mpr hx))

theorem two_smooth (hx : x ≠ p) (hy : y ≠ p) (v b : Space) :
    ContDiffAt ℝ 1 (Function.uncurry two) ((x,v,y,b),p) := by
  let u : Block × Space := ((x,v,y,b),p)
  exact (tidal_smooth (u := u) (contDiffAt_fst.fst.sub contDiffAt_snd) contDiffAt_fst.snd.fst
    (sub_ne_zero.mpr hx)).sub (tidal_smooth (contDiffAt_fst.snd.snd.fst.sub contDiffAt_snd)
      contDiffAt_fst.snd.snd.snd (sub_ne_zero.mpr hy))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
