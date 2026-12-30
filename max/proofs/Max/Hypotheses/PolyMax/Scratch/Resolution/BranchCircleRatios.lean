import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSystem

/-! # Two distance ratios and one real height

The squared ratios for labels two and three against label one
are transverse at the reference observation. This construction
uses only the three untouched sites. It applies uniformly while
those sites and the observation move.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRatios

open Electrostatics BranchCircleData BranchCircleSystem BranchCircleSolve
open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Params := (Fin 4 → Space) × Space

def diff (a : Params) (z : Space) (i : Fin 4) :=
  ‖z-a.1 i‖^2 * ‖a.2-a.1 1‖^2 - ‖z-a.1 1‖^2 * ‖a.2-a.1 i‖^2

def ratios (a : Params) (z : Space) :=
  diff a z 2 • u + diff a z 3 • axis + ⟪e,z⟫ • e

theorem smooth : ContDiffAt ℝ 1 (Function.uncurry ratios) ((p,0),0) := by
  have coef (i) : ContDiffAt ℝ 1 (fun w : Params × Space => diff w.1 w.2 i) ((p,0),0) := by
    have src (i) : ContDiffAt ℝ 1 (fun w : Params × Space => w.1.1 i) ((p,0),0) :=
      (contDiff_apply ℝ Space i).contDiffAt.comp _ contDiffAt_fst.fst
    have a (i) := (contDiffAt_snd.sub (src i)).norm_sq ℝ
    have b (i) := (contDiffAt_fst.snd.sub (src i)).norm_sq ℝ
    exact ((a i).mul (b 1)).sub ((a 1).mul (b i))
  exact (((coef 2).smul contDiffAt_const).add ((coef 3).smul contDiffAt_const)).add
    ((contDiffAt_const.inner ℝ contDiffAt_snd).smul contDiffAt_const)

def rate (i : Fin 4) (z : Space) :=
  2 * ⟪-p i,z⟫ * (r 1)^2 - 2 * ⟪-p 1,z⟫ * (r i)^2

theorem derivative (i : Fin 4) (z : Space) :
    HasDerivAt (fun t : ℝ => diff (p,0) (0+t • z) i) (rate i z) 0 := by
  have s (j) : HasDerivAt (fun t : ℝ => ‖(0+t • z)-p j‖^2) (2*⟪-p j,z⟫) 0 := by
    simpa only [zero_smul,one_smul,zero_add,zero_sub] using!
      ((((hasDerivAt_id' (0:ℝ)).smul_const z).const_add 0).sub_const (p j)).norm_sq
  simpa only [diff,← dist_eq_norm,distance,rate] using!
    ((s i).mul_const ((r 1)^2)).fun_sub ((s 1).mul_const ((r i)^2))

theorem slopes (z : Space) : rate 2 z = 6/1225*(z 0-z 1) ∧
    rate 3 z = 6/1225*(z 0+z 1) := by
  norm_num [rate,p,r,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two,
    Matrix.cons_val_three]
  constructor <;> ring

theorem coords (a b c : ℝ) : a • u + b • axis + c • e = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro h
  have all (i : Fin 3) := congrArg (fun v : Space => v i) h
  have x := all 0
  have y := all 1
  have z := all 2
  norm_num [u,axis,e,PiLp.single_apply,show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide] at x y z
  exact ⟨x,y,z⟩

theorem kernel : Trivial ratios (p,0) 0 := by
  intro z zero
  have d : HasDerivAt (fun t : ℝ => ⟪e,0+t • z⟫) (z 2) 0 := by
    simpa [e,EuclideanSpace.inner_single_left] using!
      (hasDerivAt_const (0:ℝ) e).inner ℝ (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add 0)
  have g := (((derivative 2 z).smul_const u).fun_add
    ((derivative 3 z).smul_const axis)).fun_add (d.smul_const e)
  obtain ⟨x,y,h⟩ := coords _ _ _ (g.unique zero)
  rw [(slopes z).1] at x
  rw [(slopes z).2] at y
  ext i
  fin_cases i <;> simp <;> linarith!

theorem start : ratios (p,0) 0 = 0 := by
  simp [ratios,diff,mul_comm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRatios
