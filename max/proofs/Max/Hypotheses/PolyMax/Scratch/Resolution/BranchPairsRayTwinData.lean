import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinHeight

/-! # A three-site background with a tunable weak direction

The first coordinate is the symmetry axis. Sites 0 and 1 carry
unit charges, while site 2 has the strength giving axial balance at 1.
All three sites are distinct and all charges are strictly positive.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinData

open Electrostatics

set_option autoImplicit false
noncomputable section


def atY (y : ℝ) : Space := !₂[y,0,0]

def site (A : ℝ) : Fin 3 → Space := ![!₂[0,1,0],!₂[0,-1,0],atY A]

def load (A : ℝ) : Fin 3 → ℝ := ![1,1,(A-1)^2/Real.sqrt 2]

structure Range (A : ℝ) : Prop where
  lo : 2 < A
  hi : A < 3

variable {A : ℝ} {v : Space}

theorem inj (A : ℝ) : Function.Injective (site A) := by
  intro i j e
  have eq := congrArg (fun w : Space => w 1) e
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [site,atY] at eq

theorem pos (h : Range A) (i) : 0 < load A i := by
  have : 0 < A-1 := by linarith [h.lo]
  fin_cases i <;> simp [load]
  positivity

theorem equate (h : Equilibrium (site A) (load A) v) (j : Fin 3) :
    (1/dist v (site A 0)^3) * (v j-site A 0 j) +
    (1/dist v (site A 1)^3) * (v j-site A 1 j) +
    (load A 2/dist v (site A 2)^3) * (v j-site A 2 j) = 0 := by
  have eq := congrArg (fun w : Space => w j) h.2
  simpa only [field,weight,Fin.sum_univ_three,load,Matrix.cons_val_zero,
    Matrix.cons_val_one,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,PiLp.zero_apply,
    smul_eq_mul] using eq

theorem sq (v w : Space) :
    dist v w ^ 2 = (v 0-w 0)^2 + (v 1-w 1)^2 + (v 2-w 2)^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]

structure Location (v : Space) (A : ℝ) : Prop where
  yp : 0 < v 0
  ya : v 0 < A
  plane : v 2 = 0

theorem locate (h : Range A) (root : Equilibrium (site A) (load A) v) : Location v A := by
  have nz (i) := dist_pos.mpr (root.1 i)
  have u := div_pos zero_lt_one (pow_pos (nz 0) 3)
  have w := div_pos zero_lt_one (pow_pos (nz 1) 3)
  have t := div_pos (pos h 2) (pow_pos (nz 2) 3)
  have mid := equate root 0
  have zero := equate root 2
  change 1/dist v (site A 0)^3*(v 0-0) + 1/dist v (site A 1)^3*(v 0-0) +
    load A 2/dist v (site A 2)^3*(v 0-A) = 0 at mid
  change 1/dist v (site A 0)^3*(v 2-0) + 1/dist v (site A 1)^3*(v 2-0) +
    load A 2/dist v (site A 2)^3*(v 2-0) = 0 at zero
  have ap : 0 < A := by linarith [h.lo]
  have z := add_pos (add_pos u w) t
  constructor
  · apply pos_of_mul_pos_left _ z.le
    linarith only [mid,mul_pos t ap]
  · by_contra! bad
    have yp := ap.trans_le bad
    linarith only [mid,mul_pos u yp,mul_pos w yp,mul_nonneg t.le (sub_nonneg.mpr bad)]
  · apply mul_left_cancel₀ z.ne'
    linarith only [zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinData
