import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTransfer

/-! # One partner map for all proportional distance pairs

At the second site of a ratio equation the first derivative and
value are independent of the squared ratio. Their quotient recovers
the other site. Scaling the whole equation does not change the map.
For a positive ratio it works in both directions. For a zero ratio
only the recovery from the second site is asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMate

open HeightApolloniusForm HeightApolloniusTransfer

set_option autoImplicit false
noncomputable section

def mate (A : Form) (x : Space) :=
  x - (2*value A x / ‖normal A x‖^2) • normal A x

variable {A B : Form} {s : ℝ} {p q : Space}

theorem normal_scale (s : ℝ) (A : Form) (x : Space) :
    normal (s • A) x = s • normal A x := by
  simp only [normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]
  ring_nf

theorem invariant (h : Same A B) (x : Space) : mate A x = mate B x := by
  obtain ⟨s,ne,rfl⟩ := h
  rw [mate,mate,normal_scale,scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,smul_smul]
  congr 2
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,← inv_pow]
  field_simp

theorem second (p q : Space) (s : ℝ) : normal (ratio p q s) q = (2:ℝ) • (q-p) := by
  simp only [normal,ratio]
  module

theorem first (p q : Space) (s : ℝ) : normal (ratio p q s) p = (2*s) • (q-p) := by
  simp only [normal,ratio]
  module

theorem from_second (pq : p ≠ q) (s : ℝ) : mate (ratio p q s) q = p := by
  have n := norm_ne_zero_iff.mpr (sub_ne_zero.mpr pq.symm)
  rw [mate,second,ratio_value,dist_self,dist_eq_norm,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,smul_smul]
  have h : 2*(‖q-p‖^2-s*0^2)/(2^2*‖q-p‖^2)*2 = (1:ℝ) := by field_simp; ring
  rw [h]
  module

theorem from_first (pq : p ≠ q) (ne : s ≠ 0) : mate (ratio p q s) p = q := by
  have n := norm_ne_zero_iff.mpr (sub_ne_zero.mpr pq.symm)
  rw [mate,first,ratio_value,dist_self,dist_comm,dist_eq_norm,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,smul_smul]
  have h : 2*(0^2-s*‖q-p‖^2)/((2*s)^2*‖q-p‖^2)*(2*s) = (-1:ℝ) := by field_simp; ring
  rw [h]
  module

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMate
