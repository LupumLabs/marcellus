import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleArea

/-! # Exact opposite pair test

For two equal opposite charges the signed difference has norm at least
the geometric mean of their inverse-cube weights times separation.
Hence on the inner cluster its absolute first-moment price costs at
most sixteen times the norm of its own field. No direction is excluded.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipolePair

open Conditioned.WeakSite RayEuler
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {z w x c p : Space}

theorem identity (q : ℝ) (a : 0 < ‖z‖) (b : 0 < ‖w‖) :
    ‖z‖^4 * ‖w‖^4 * ‖source q z - source q w‖^2 =
      q^2 * (‖z‖ * ‖w‖ * ‖z-w‖^2 + (‖z‖-‖w‖)^2 *
        (‖z‖^2 + ‖z‖ * ‖w‖ + ‖w‖^2)) := by
  rw [norm_sub_sq_real,norm_source _ (norm_pos_iff.mp a),norm_source _ (norm_pos_iff.mp b),
    source,source,real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real,
    div_pow,div_pow,sq_abs]
  field_simp
  ring

theorem product (q : ℝ) (a : 0 < ‖z‖) (b : 0 < ‖w‖) :
    q^2 * ‖z-w‖^2 ≤ ‖z‖^3 * ‖w‖^3 * ‖source q z - source q w‖^2 := by
  apply le_of_mul_le_mul_left _ (mul_pos a b)
  have h := identity q a b
  calc
    _ = q^2 * (‖z‖ * ‖w‖ * ‖z-w‖^2) := by ring
    _ ≤ ‖z‖^4 * ‖w‖^4 * ‖source q z - source q w‖^2 := by
      rw [h]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = _ := by ring

theorem lower (q : ℝ) (rp : 0 < dist x c) (off : x ≠ p)
    (near : dist c p ≤ 4 * dist x c) :
    |q| * dist c p / dist x c ^ 3 ≤ 16 * ‖force q x p - force q x c‖ := by
  have s := dist_pos.mpr off
  have bound : dist x p ≤ 5 * dist x c := by linarith only [dist_triangle x c p,near]
  have h := product q (z := x-p) (w := x-c) (by rwa [← dist_eq_norm])
    (by rwa [← dist_eq_norm])
  rw [show x-p-(x-c) = c-p by abel,← dist_eq_norm c p,← dist_eq_norm x c,← dist_eq_norm x p] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  apply h.trans
  have le : dist x p ^ 3 ≤ 256 * dist x c ^ 3 := by
    linarith only [pow_le_pow_left₀ s.le bound 3,pow_pos rp 3]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le
    (pow_nonneg rp.le _)) (sq_nonneg _)).trans_eq (by unfold force; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipolePair
