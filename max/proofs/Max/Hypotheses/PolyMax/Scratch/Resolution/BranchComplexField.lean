import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexAtom

/-! # The real trace of the complex Taylor error

Every site uses its actual signed inverse-cube weight at the center.
On real displacements the complex remainder equals the field increment
minus the actual derivative applied to the displacement.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexField

open Electrostatics BranchComplexVector BranchComplexShift BranchComplexPower
open BranchComplexAtom
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x v : Space}

theorem translated (pos : 0 < ‖v‖) (h : Space) :
    1 + shift (embed v) ‖v‖ (embed h) = (((‖v+h‖/‖v‖)^2:ℝ):ℂ) := by
  rw [shift,quad,physical,physical,real_inner_self_eq_norm_sq,div_pow,norm_add_sq_real]
  push_cast
  have nz : (‖v‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  field_simp
  ring

theorem radial_real (pos : 0 < ‖v‖) (h : Space) :
    radial (shift (embed v) ‖v‖ (embed h)) = (((‖v‖/‖v+h‖)^3:ℝ):ℂ) := by
  rw [radial,power,translated pos,← Complex.ofReal_cpow (by positivity),
    Real.rpow_neg (by positivity),show (3/2:ℝ) = 1/2*(↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity),
    ← inv_pow,inv_div]

theorem rest_real (pos : 0 < ‖v‖) (h : Space) :
    rest (embed v) ‖v‖ (embed h) =
      (((‖v‖/‖v+h‖)^3 - 1 + 3*⟪v,h⟫/‖v‖^2 : ℝ) : ℂ) := by
  rw [rest,error,radial_real pos,shift,quad,physical,physical]
  push_cast
  ring

theorem atom_real (pos : 0 < ‖v‖) (h : Space) (q : ℝ) :
    ((q/‖v‖^3:ℝ):ℂ) • atom (embed v) ‖v‖ (embed h) =
      embed ((q/‖v+h‖^3) • (v+h) - (q/‖v‖^3) • v -
        ((q/‖v‖^3) • h - (3*q/‖v‖^5 * ⟪v,h⟫) • v)) := by
  rw [atom,along,rest_real pos,radial_real pos,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← scalar,← scalar,← map_add,← scalar]
  apply congrArg embed
  have c : q/‖v‖^3 * (‖v‖/‖v+h‖)^3 = q/‖v+h‖^3 := by
    rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ pos.ne')]
  have b : q/‖v‖^3 * (3*⟪v,h⟫/‖v‖^2) = 3*q/‖v‖^5 * ⟪v,h⟫ := by
    field_simp
  rw [smul_add,smul_smul,smul_smul,mul_add,mul_sub,c,b]
  module

def remainder (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (z : V) :=
  ∑ i, (weight p q x i : ℂ) • atom (embed (x-p i)) (dist x (p i)) z

theorem zero (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    remainder p q x 0 = 0 := by simp [remainder,BranchComplexAtom.zero]

theorem physical (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (h : Space) :
    remainder p q x (embed h) =
      embed (field p q (x+h) - field p q x - fderiv ℝ (field p q) x h) := by
  rw [remainder,field,field,fderiv_field off,jacobian_apply,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have move : x+h-p i = x-p i+h := by abel
  simp only [weight,dist_eq_norm,move]
  exact atom_real (norm_pos_iff.mpr (sub_ne_zero.mpr (off i))) h (q i)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexField
