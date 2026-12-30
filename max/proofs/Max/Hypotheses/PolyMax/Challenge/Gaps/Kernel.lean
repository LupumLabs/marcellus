import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Max.Hypotheses.PolyMax.Challenge.Record.Pair

/-! # One source compared at two radii

The inverse-cube mass in the error estimate is taken at the observed
root, even if the segment to the comparison point passes close to zero.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gaps

open Electrostatics Conditioned.WeakSite Record

set_option autoImplicit false
noncomputable section

private theorem cube {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (close : d ≤ 2*s) :
    |s^3-d^3| ≤ 7*s^2*|s-d| := by
  rw [show s^3-d^3 = (s^2+s*d+d^2)*(s-d) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ s^2+s*d+d^2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left close hs.le,pow_le_pow_left₀ hd.le close 2]

theorem source_diff (q : ℝ) {z w : Space} (hz : z ≠ 0) (hw : w ≠ 0)
    (near : ‖z-w‖ ≤ ‖w‖) :
    ‖source q z - source q w‖ ≤ 8 * (|q| / ‖z‖^3) * ‖z-w‖ := by
  have dz := norm_pos_iff.mpr hz
  have dw := norm_pos_iff.mpr hw
  have hi := cube dw dz (by linarith [norm_le_norm_sub_add z w])
  have cut : |‖w‖^3-‖z‖^3| ≤ 7*‖w‖^2*‖z-w‖ := by
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have h : ‖((‖w‖^3-‖z‖^3)/‖w‖^3) • w‖ ≤ 7*‖z-w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos dw _)]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right cut
      (pow_pos dw 3).le) dw.le).trans_eq ?_
    field_simp
  have estimate : ‖z - (‖z‖^3/‖w‖^3) • w‖ ≤ 8 * ‖z-w‖ := by
    have eq : z - (‖z‖^3/‖w‖^3) • w =
        z-w + ((‖w‖^3-‖z‖^3)/‖w‖^3) • w := by
      rw [sub_div,div_self (pow_pos dw 3).ne',sub_smul,one_smul]
      abel
    rw [eq]
    exact (norm_add_le _ _).trans (by linarith)
  have eq : source q z - source q w = (q/‖z‖^3) • (z - (‖z‖^3/‖w‖^3) • w) := by
    rw [source,source,smul_sub,smul_smul,show q/‖z‖^3 * (‖z‖^3/‖w‖^3) = q/‖w‖^3 by field_simp]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos dz _)]
  exact (mul_le_mul_of_nonneg_left estimate (by positivity : 0 ≤ |q| / ‖z‖^3)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Challenge.Gaps
