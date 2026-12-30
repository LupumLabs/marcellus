import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexPower
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexShift

/-! # Holomorphic one-site Taylor error

Before multiplication by the signed inverse-cube weight the error
splits into the displacement and the original source direction. Its
Lipschitz constant on a ball of relative radius r is at most 4096r.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexAtom

open BranchComplexVector BranchComplexShift BranchComplexPower

set_option autoImplicit false
noncomputable section

def along (u : V) (d : ℝ) (z : V) := (radial (shift u d z) - 1) • z
def rest (u : V) (d : ℝ) (z : V) := error (shift u d z) - 3/2 * quad d z
def atom (u : V) (d : ℝ) (z : V) := along u d z + rest u d z • u

variable {r d : ℝ} {z w u : V}

theorem zero (u : V) (d : ℝ) : atom u d 0 = 0 := by
  simp [atom,along,rest,BranchComplexShift.zero,error,radial,at_zero,quad,dot]

theorem along_lip (dp : 0 < d) (small : r ≤ 1/32) (dist : ‖u‖ ≤ d)
    (hz : ‖z‖ ≤ r*d) (hw : ‖w‖ ≤ r*d) :
    ‖along u d z - along u d w‖ ≤ 168*r*‖z-w‖ := by
  have near := BranchComplexShift.size dp small dist hz
  have other := BranchComplexShift.size dp small dist hw
  have rp : 0 ≤ r := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) dp
  have gain : ‖radial (shift u d z)-1‖ ≤ 12*(7*r) :=
    (radial_size (by linarith only [near,small])).trans
      (mul_le_mul_of_nonneg_left near (by norm_num))
  have slow := radial_lip (show ‖shift u d z‖ ≤ 1/2 by linarith only [near,small])
    (show ‖shift u d w‖ ≤ 1/2 by linarith only [other,small])
  have eq : along u d z - along u d w =
      (radial (shift u d z)-1) • (z-w) +
      (radial (shift u d z)-radial (shift u d w)) • w := by
    unfold along
    module
  rw [eq]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul]
  apply (add_le_add (mul_le_mul_of_nonneg_right gain (norm_nonneg _))
    (mul_le_mul slow hw (norm_nonneg _) (by positivity))).trans
  linarith only [mul_le_mul_of_nonneg_left (shift_lip dp small dist hz hw) rp]

theorem rest_lip (dp : 0 < d) (small : r ≤ 1/32) (dist : ‖u‖ ≤ d)
    (hz : ‖z‖ ≤ r*d) (hw : ‖w‖ ≤ r*d) :
    ‖rest u d z - rest u d w‖ * d ≤ 2949*r*‖z-w‖ := by
  have rp : 0 ≤ r := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) dp
  have le := error_lip (by linarith : 7*r ≤ 1/2)
    (BranchComplexShift.size dp small dist hz) (BranchComplexShift.size dp small dist hw)
  rw [rest,rest,sub_sub_sub_comm,← mul_sub]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le ..) dp.le).trans
  rw [add_mul,norm_mul,show ‖(3/2:ℂ)‖ = (3/2:ℝ) by norm_num]
  linarith only [mul_le_mul_of_nonneg_left (shift_lip dp small dist hz hw) rp,
    mul_le_mul_of_nonneg_right le dp.le,quad_lip dp hz hw]

theorem lip (dp : 0 < d) (small : r ≤ 1/32) (dist : ‖u‖ ≤ d)
    (hz : ‖z‖ ≤ r*d) (hw : ‖w‖ ≤ r*d) :
    ‖atom u d z - atom u d w‖ ≤ 4096*r*‖z-w‖ := by
  have rp : 0 ≤ r := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) dp
  rw [atom,atom,add_sub_add_comm,← sub_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul]
  have rest := (mul_le_mul_of_nonneg_left dist (norm_nonneg _)).trans
    (rest_lip dp small dist hz hw)
  linarith only [along_lip dp small dist hz hw,rest,mul_nonneg rp (norm_nonneg (z-w))]

theorem smooth (dp : 0 < d) (small : r ≤ 1/32) (dist : ‖u‖ ≤ d)
    (hz : ‖z‖ ≤ r*d) : DifferentiableAt ℂ (atom u d) z := by
  have near := BranchComplexShift.size dp small dist hz
  have good : ‖shift u d z‖ ≤ 1/2 := by linarith
  have h := BranchComplexShift.smooth u d z
  have a : DifferentiableAt ℂ (fun y => radial (shift u d y)) z :=
    (derivative _ good).differentiableAt.comp z h
  have b : DifferentiableAt ℂ (fun y => error (shift u d y)) z :=
    (linear good).differentiableAt.comp z h
  unfold atom along rest quad dot
  fun_prop

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexAtom
