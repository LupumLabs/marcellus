import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEuler

/-! # A uniform first variation estimate for a translated Coulomb source

Compare displacements z,w with 0 < ‖w‖ ≤ ‖z‖. On a vector of length
at most ‖w‖, the change in the spatial derivative costs at most
24 |q| ‖z−w‖ / ‖w‖³. Only the endpoints need to avoid the pole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleKernel

open Conditioned.WeakSite
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {z w u v t : Space} {r s d : ℝ}

def dir (z : Space) := ‖z‖⁻¹ • z

def tilt (u v : Space) := v - (3 * ⟪u,v⟫) • u

theorem decompose (q : ℝ) (z v : Space) :
    derivative q z v = (q / ‖z‖^3) • tilt (dir z) v := by
  rw [derivative_apply,tilt,dir,real_inner_smul_left,smul_sub,smul_smul,smul_smul]
  congr 2
  ring

theorem unit (p : 0 < ‖z‖) : ‖dir z‖ = 1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']

theorem radial (p : 0 < ‖z‖) : ‖z‖ • dir z = z :=
  smul_inv_smul₀ p.ne' _

theorem move (p : 0 < ‖w‖) (le : ‖w‖ ≤ ‖z‖) :
    ‖w‖ * ‖dir z - dir w‖ ≤ 2 * ‖z-w‖ := by
  have h := p.trans_le le
  rw [← show ‖(‖w‖)‖ = ‖w‖ from Real.norm_of_nonneg p.le,← norm_smul,
    smul_sub,radial p]
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  have eq : (‖w‖) • dir z - z = (‖w‖-‖z‖) • dir z := by rw [sub_smul,radial h]
  rw [eq,norm_smul,Real.norm_eq_abs,unit h,mul_one,abs_sub_comm,two_mul]
  exact add_le_add (abs_norm_sub_norm_le ..) le_rfl

theorem cap (h : ‖u‖ = 1) (v : Space) : ‖tilt u v‖ ≤ 4 * ‖v‖ := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),h]
  have b := abs_real_inner_le_norm u v
  rw [h] at b
  linarith

theorem change (a : ‖u‖ = 1) (b : ‖t‖ = 1) (v : Space) :
    ‖tilt u v - tilt t v‖ ≤ 6 * (‖u-t‖ * ‖v‖) := by
  have eq : tilt u v - tilt t v =
      (-3 * ⟪u-t,v⟫) • u + (-3 * ⟪t,v⟫) • (u-t) := by
    rw [tilt,tilt,inner_sub_left]
    module
  rw [eq]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 3),a]
  have b' := abs_real_inner_le_norm t v
  rw [b] at b'
  linarith only [mul_le_mul_of_nonneg_right b' (norm_nonneg (u-t)),
    abs_real_inner_le_norm (u-t) v]

theorem inverse (q : ℝ) (p : 0 < r) (le : r ≤ s) (h : s-r ≤ d) :
    |q/s^3-q/r^3| * r ≤ 3 * (|q| * d/r^3) := by
  have sp := p.trans_le le
  have dp : 0 ≤ d := (sub_nonneg.mpr le).trans h
  have cubes : s^3-r^3 ≤ 3*s^2*d := by
    have low : s^2+s*r+r^2 ≤ 3*s^2 := by
      linarith only [pow_le_pow_left₀ p.le le 2,mul_le_mul_of_nonneg_left le sp.le]
    rw [show s^3-r^3 = (s^2+s*r+r^2)*(s-r) by ring]
    exact mul_le_mul low h (sub_nonneg.mpr le) (by positivity)
  rw [div_sub_div _ _ (by positivity : s^3 ≠ 0) (by positivity : r^3 ≠ 0),
    mul_comm (s^3) q,← mul_sub,abs_div,abs_mul,abs_of_pos (by positivity : 0 < s^3*r^3),
    abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ p.le le _)),neg_sub]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left cubes (abs_nonneg q)) (by positivity)) p.le).trans
  apply (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq
  field_simp

theorem difference (q : ℝ) (p : 0 < ‖w‖) (le : ‖w‖ ≤ ‖z‖) (small : ‖v‖ ≤ ‖w‖) :
    ‖derivative q z v - derivative q w v‖ ≤ 24 * (|q| * ‖z-w‖/‖w‖^3) := by
  have h := p.trans_le le
  rw [decompose,decompose]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((q/‖w‖^3) • tilt (dir z) v) _).trans
  rw [← sub_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_div q,abs_of_pos (by positivity : 0 < ‖w‖^3)]
  have a := (cap (unit h) v).trans (mul_le_mul_of_nonneg_left small (by norm_num))
  have b := (change (unit h) (unit p) v).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left small (norm_nonneg _)).trans
      ((mul_comm ..).le.trans (move p le))) (by norm_num))
  have c := inverse q p le ((le_abs_self _).trans (abs_norm_sub_norm_le z w))
  rw [← div_mul_eq_mul_div] at c ⊢
  linarith only [mul_le_mul_of_nonneg_left a (abs_nonneg (q/‖z‖^3-q/‖w‖^3)),c,
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ |q|/‖w‖^3)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleKernel
