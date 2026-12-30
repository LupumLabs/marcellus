import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinKernel

/-! # Physical realization of the diagonal background

A fixed four-label choice of coordinates puts every new direction
in the positive square of the bearing chart. The weak positive
eigenvalue of the old three-site field is h³ times the strong one.
Its second zero stays away from the inserted charge.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinOld

open Electrostatics Cascade BranchPairsRayTwinData BranchPairsRayTwinDerivative
open BranchPairsRayTwinModel BranchPairsRayTwinRadii

set_option autoImplicit false
noncomputable section


def A (h : ℝ) := 3/(1+2*h^3)

def p (h : ℝ) := site (A h)

def q (h : ℝ) := BranchPairsRayTwinData.load (A h)

def c (h : ℝ) := gain (A h) / 2

abbrev center := atY 1

variable {h : ℝ}

theorem tune (hp : 0 < h) : ratio (A h) = h^3 := by
  unfold ratio A
  field_simp
  ring

theorem range (hp : 0 < h) (hs : h < 1/2) : Range (A h) := by
  have hi := pow_lt_pow_left₀ hs hp.le (by decide : (3:ℕ) ≠ 0)
  unfold A
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [hi]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [pow_pos hp 3]

theorem cp (hp : 0 < h) (hs : h < 1/2) : 0 < c h :=
  half_pos (large (range hp hs))

theorem initial (hp : 0 < h) (hs : h < 1/2) : Equilibrium (p h) (q h) center :=
  primary (range hp hs)

theorem background (hp : 0 < h) (hs : h < 1/2) :
    ∃ y : Space, y ≠ center ∧
      (∀ z, Equilibrium (p h) (q h) z ↔ z = center ∨ z = y) ∧
      (∀ z, Equilibrium (p h) (q h) z → Nondegenerate (p h) (q h) z) := by
  have r := range hp hs
  obtain ⟨y,hy,_,cover⟩ := BranchPairsRayTwinBalance.all r
  refine ⟨atY y,fun eq => ?_,fun z => (cover z).trans or_comm,fun _ => regular r⟩
  have e : y = 1 := congrArg (fun z : Space => z 0) eq
  linarith only [hy.2,e]

theorem linear (hp : 0 < h) (hs : h < 1/2) (v : Space) :
    Limit.linear (p h) (q h) center v = c h • D h v := by
  rw [Limit.linear,p,q,tuned (range hp hs),tune hp]
  ext i
  fin_cases i <;> simp [D,c,diagonal,axial] <;> ring

abbrev model (h : ℝ) :=
  Scale.model (Limit.linear (p h) (q h) center) (shift h) (c h)

theorem response_eq (hp : 0 < h) (hs : h < 1/2) (z : Space) :
    model h z = c h • response h (z-shift h) := by
  unfold model Scale.model
  rw [linear hp hs,Scale.force_apply,dist_eq_norm]
  have e : D h z = D h (z-shift h) + bias h := by
    rw [← translate hp,add_sub_cancel]
  rw [e,response,smul_add (c h) _ (_ • _),smul_smul,inv_pow,div_eq_mul_inv]

theorem root_iff (hp : 0 < h) (hs : h < 1/2) (z : Space) :
    z ≠ shift h ∧ model h z = 0 ↔ Root h (z-shift h) := by
  rw [response_eq hp hs,Root,smul_eq_zero,or_iff_right (cp hp hs).ne',sub_ne_zero]

theorem nonsingular (g : Radii h) (z : Space) (hz : z ≠ shift h) (hit : model h z = 0) :
    Function.Bijective (Limit.slope (Limit.linear (p h) (q h) center) (shift h) (c h) z) := by
  let B := Limit.slope (Limit.linear (p h) (q h) center) (shift h) (c h) z
  have mono : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro w hw
    have h0 := cp g.positive g.small
    apply BranchPairsRayTwinKernel.clear g ((root_iff g.positive g.small _).mp ⟨hz,hit⟩)
    unfold B at hw
    rw [Limit.slope,_root_.add_apply,linear g.positive g.small,
      Scale.force_deriv _ hz,dist_eq_norm] at hw
    apply sub_eq_zero.mp
    apply smul_right_injective Space h0.ne'
    dsimp only
    rw [smul_zero]
    rw [smul_sub,smul_add,smul_smul,smul_smul,inv_pow,inv_pow]
    simp only [div_eq_mul_inv] at hw
    convert hw using 1
    module
  exact ⟨mono,(LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp mono⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinOld
