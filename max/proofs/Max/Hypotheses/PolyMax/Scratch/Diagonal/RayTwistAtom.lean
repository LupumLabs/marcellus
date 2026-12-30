import Max.Hypotheses.PolyMax.Challenge.Folds.Motion
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # A simultaneous radial and axial variation of all source jets

Translate the displacement X by t‖X‖²v and rescale the charge by
the fifth power of the new-to-old radius ratio. Each axial Jacobian
entry becomes a quadratic polynomial in t. The linear coefficient is
minus four times the original field component along v. The algebraic
identity uses no division by the axial projection.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistAtom

open Challenge Challenge.Folds Electrostatics Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {v X : Space} {s : ℝ}

def move (X v : Space) (s : ℝ) := X + s • (‖X‖^2 • v)

def scale (X v : Space) (s : ℝ) := ‖move X v s‖^5 / ‖X‖^5

theorem base (X v : Space) : move X v 0 = X := by simp [move]

theorem start (off : X ≠ 0) (v : Space) : scale X v 0 = 1 := by
  rw [scale,base,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr off))]

theorem smooth (off : X ≠ 0) (v : Space) : DifferentiableAt ℝ (scale X v) 0 := by
  have d : DifferentiableAt ℝ (move X v) 0 := by unfold move; fun_prop
  exact ((d.norm ℝ ((base X v).trans_ne off)).pow 5).div_const _

theorem cancel (X : Space) (unit : ‖v‖ = 1) :
    ‖X‖^5 * ⟪action X v,v⟫ = ‖X‖^2 - 3*⟪X,v⟫^2 := by
  by_cases zero : X = 0
  · simp [zero]
  have nz := norm_ne_zero_iff.mpr zero
  rw [action,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,unit,dipole]
  field_simp

theorem expand (off : X ≠ 0) (unit : ‖v‖ = 1) (s : ℝ) :
    scale X v s * ⟪action (move X v s) v,v⟫ =
      ⟪action X v,v⟫ + s * (-4*dipole X v) + s^2 * (-2 / ‖X‖) := by
  have nz := norm_ne_zero_iff.mpr off
  apply mul_left_cancel₀ (pow_ne_zero 5 nz)
  rw [scale,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ nz),cancel _ unit,
    mul_add,mul_add,cancel X unit]
  simp only [move,norm_add_sq_real,norm_smul,real_inner_smul_right,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,unit,Real.norm_eq_abs,mul_pow,
    sq_abs,dipole]
  field_simp
  ring

theorem derivative (off : X ≠ 0) (unit : ‖v‖ = 1) :
    HasDerivAt (fun s => scale X v s * ⟪action (move X v s) v,v⟫)
      (-4*dipole X v) 0 := by
  have h : HasDerivAt (fun s : ℝ => s^2) 0 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).pow 2
  simp only [expand off unit]
  simpa using! HasDerivAt.add (((hasDerivAt_id' (0:ℝ)).mul_const (-4*dipole X v)).const_add
    ⟪action X v,v⟫) (h.mul_const (-2 / ‖X‖))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistAtom
