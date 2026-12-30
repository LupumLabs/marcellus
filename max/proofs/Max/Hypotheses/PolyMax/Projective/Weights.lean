import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Logarithmic derivatives of the projective weights -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

def rate (d r : ℝ) (z v : ℂ) : ℝ := -r * ((d * v) / form d z).re

theorem rate_complex (d r : ℝ) (z v : ℂ) :
    (rate d r z v : ℂ) =
      -(r:ℂ)/2 * ((d*v)/form d z + (d*conj v)/form d (conj z)) := by
  have eq := Complex.add_conj (d*v / form d z)
  rw [map_div₀,map_mul,Complex.conj_ofReal,conj_form] at eq
  rw [eq,rate]
  push_cast
  ring

theorem form_deriv (d : ℝ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => form d (z + t • v)) (d * v) 0 := by
  simpa [form] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z).const_mul
    (d:ℂ) |>.const_add 1

private theorem inner_div (z w : ℂ) (nz : z ≠ 0) :
    inner ℝ z w = (w/z).re * ‖z‖^2 := by
  change (w * conj z).re = _
  rw [← Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.div_re,
    Complex.conj_re,Complex.conj_im]
  field_simp [(Complex.normSq_pos.mpr nz).ne']
  ring

theorem factor_deriv (d r : ℝ) (z v : ℂ) (nz : form d z ≠ 0) :
    HasDerivAt (fun t : ℝ => factor d r (z + t • v))
      (factor d r z * rate d r z v) 0 := by
  have pos := pow_pos (norm_pos_iff.mpr nz) 2
  have der := (form_deriv d z v).norm_sq.rpow_const (p := -r/2) (Or.inl (by simpa using pos.ne'))
  simp only [zero_smul,add_zero,inner_div _ _ nz,Real.rpow_sub_one pos.ne'] at der
  unfold factor rate
  convert der using 1
  field_simp [pos.ne']

theorem weights_deriv {n b : ℕ} {d : Fin n → ℝ} (c : Fin n → ℝ)
    (r : Fin b → ℝ) {y : Fin b → ℂ} (hn : NoPole d y) (v : Fin b → ℂ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => weights d c r (y + t • v) j)
      (weights d c r y j * ∑ i, rate (d j) (r i) (y i) (v i)) 0 := by
  have der := HasDerivAt.fun_finsetProd (u := univ)
    (fun i _ => factor_deriv (d j) (r i) (y i) (v i) (hn i j))
  simp only [zero_smul,add_zero,smul_eq_mul] at der
  simp only [weights,Pi.add_apply,Pi.smul_apply]
  convert! der.const_mul (c j) using 1
  rw [mul_assoc,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [← prod_erase_mul _ _ hi,mul_assoc]

end
end Max.Hypotheses.PolyMax.Projective
