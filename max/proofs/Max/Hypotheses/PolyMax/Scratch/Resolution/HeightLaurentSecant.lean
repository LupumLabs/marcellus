import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentPoint
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentIsolation

/-! # One Coulomb source in Laurent coordinates

An anchored secant is used twice, once in the original coordinates
and once after division of the displacement by the axial parameter.
The radial derivative at the anchor equals minus twice the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSecant

open HeightLaurentCost HeightMomentKernel HeightMomentSecant BranchFlatMoment
open NormedSpace Finset

set_option autoImplicit false
noncomputable section

variable {x : Space} {R t : ℝ}

def field (x : Space) (j : Fin 3) := (1 / ‖x‖^3) * x j

def sec (x w : Space) (R : ℝ) (j k : Fin 3) :=
  (1 / ‖x‖^3) * entry (normalize x) w (R / ‖x‖) j k

def base (x : Space) (j k : Fin 3) :=
  (1 / ‖x‖^3) * ((if j = k then 1 else 0) - 3*(normalize x) j*(normalize x) k)

theorem diagonal (x : Space) (R : ℝ) (j k : Fin 3) : sec x 0 R j k = base x j k := by
  rw [sec,anchor,base]

theorem radial (off : x ≠ 0) (j : Fin 3) :
    ∑ k, base x j k * x k = -2*field x j := by
  have eq : ∑ k, x k * x k = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sq]
  simp only [base,field,NormedSpace.normalize,PiLp.smul_apply,smul_eq_mul,← mul_sum,sub_mul,
    sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,mul_assoc,eq]
  have nz := norm_ne_zero_iff.mpr off
  field_simp
  ring

theorem rescale (pos : 0 < t) (x : Space) (j : Fin 3) :
    field (t • x) j = (t^2)⁻¹ * field x j := by
  rw [field,field,norm_smul,Real.norm_eq_abs,abs_of_pos pos,PiLp.smul_apply,smul_eq_mul,
    mul_pow,one_div,mul_inv,one_div,← mul_assoc, mul_right_comm]
  by_cases e : x = 0
  · simp [e]
  have := norm_ne_zero_iff.mpr e
  field_simp

theorem scale_base (pos : 0 < t) (x : Space) (j k : Fin 3) :
    base (t • x) j k = (t^3)⁻¹ * base x j k := by
  have eq : normalize (t • x) = normalize x := by
    rw [NormedSpace.normalize,NormedSpace.normalize,norm_smul,Real.norm_eq_abs,abs_of_pos pos,
      smul_smul,mul_inv,
      mul_right_comm,inv_mul_cancel₀ pos.ne',one_mul]
  rw [base,eq,norm_smul,Real.norm_eq_abs,abs_of_pos pos,mul_pow,one_div,mul_inv,base,one_div]
  ring

theorem increment (off : x ≠ 0) (w : Space) (R : ℝ) (j : Fin 3) :
    ∑ k, sec x w R j k * ((x+R • w) k - x k) = field (x+R • w) j - field x j := by
  have h := HeightMomentSecant.single off 1 R w j
  simp only [dist_zero_right,sub_zero] at h
  simp only [sec,field,PiLp.add_apply,add_sub_cancel_left,PiLp.smul_apply,smul_eq_mul]
  refine Eq.trans ?_ h
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by ring

variable {ι : Type} [Fintype ι] {v w : ι → Space} {z : ι → ℝ}

theorem bounded (box : UnitBox w) (local' : ∀ j, Multiplier v z (fun i => w i j) 1)
    (b : ι) (pos : 0 < R) (tiny : 64*R ≤ ‖x‖) (j k : Fin 3) :
    Multiplier v z (fun i => sec x (delta w b i) (2*R) j k) (56 / ‖x‖^3) := by
  have xp : 0 < ‖x‖ := by linarith
  have unit := norm_normalize (norm_pos_iff.mp xp)
  have le : 32*(2*R/‖x‖) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ xp]
    linarith
  refine pull local' (((cost box (centered box b) unit (by positivity) le j k).scale
    (1 / ‖x‖^3)).mono ?_)
  rw [abs_of_pos (by positivity : 0 < 1 / ‖x‖^3)]
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSecant
