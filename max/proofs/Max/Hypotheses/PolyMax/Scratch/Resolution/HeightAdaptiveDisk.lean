import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVector
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTensor

/-! # Extracting a component contraction without loss exponential in the order

Rotate across the two real axes of a unit null direction. Multiplying
the diagonal of a real k-linear map by ζ^k gives a holomorphic disk.
Its centre is exactly 2^−k times the iterated null contraction.
This identity holds without symmetry and for arbitrary output rows.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDisk

open Complex Angular HeightAdaptiveFourier HeightAdaptiveExtract BranchJetTensor

set_option autoImplicit false
noncomputable section

variable (z : NullDirection) (A : Space →L[ℝ] ℂ)

def disk : (k : ℕ) → Tensor k → ℂ → ℂ
  | 0,T,_ => A (T (fun _ => 0))
  | k+1,T,w => bias 1 0 w * disk k (T.curryLeft z.u) w +
      bias 0 1 w * disk k (T.curryLeft z.v) w

theorem smooth (k : ℕ) (T : Tensor k) : Differentiable ℂ (disk z A k T) := by
  induction k with
  | zero =>
    rw [show disk z A 0 T = _ from funext (fun w => disk.eq_1 z A w T)]
    fun_prop
  | succ k ih =>
    rw [show disk z A (k+1) T = _ from funext (fun w => disk.eq_2 z A w k T)]
    unfold bias
    fun_prop

theorem centre (k : ℕ) (T : Tensor k) :
    disk z A k T 0 = z.contract A k T / 2^k := by
  induction k with
  | zero =>
    rw [disk,pow_zero,div_one,NullDirection.contract]
    rfl
  | succ k ih =>
    rw [disk,bias_zero,bias_zero,ih,ih,pow_succ,NullDirection.contract]
    change _ = (z.contract A k (T.curryLeft z.u) +
      I * z.contract A k (T.curryLeft z.v)) / _
    push_cast
    ring

theorem boundary {w : ℂ} (one : ‖w‖ = 1) (k : ℕ) (T : Tensor k) :
    disk z A k T w = w^k * A (T (fun _ => turn z w)) := by
  induction k with
  | zero =>
    rw [disk,pow_zero,one_mul]
    congr 2
    exact funext fun i => Fin.elim0 i
  | succ k ih =>
    have e : T (fun _ => turn z w) =
        T.curryLeft (turn z w) (fun _ => turn z w) := by
      rw [ContinuousMultilinearMap.curryLeft_apply]
      congr 1
      funext i
      cases i using Fin.cases <;> simp
    have eq : T.curryLeft (turn z w) =
        w.re • T.curryLeft z.u + w.im • T.curryLeft z.v := by
      rw [turn,map_add,map_smul,map_smul]
    rw [disk,bias_circle 1 0 one,bias_circle 0 1 one,ih,ih,e,eq]
    simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,
      map_add,map_smul,Complex.real_smul,mul_one,mul_zero,zero_add,add_zero,pow_succ]
    ring

theorem extract {z : NullDirection} (hz : ‖z.u‖ = 1) {M : ℝ} {k : ℕ} (T : Tensor k)
    (bound : ∀ e, ‖e‖ = 1 → ‖A (T (fun _ => e))‖ ≤ M) :
    ‖z.contract A k T‖ ≤ 2^k * M := by
  have le : ‖mean (disk z A k T)‖ ≤ M := by
    refine norm_mean_le fun w hw => ?_
    rw [boundary z A hw,norm_mul,norm_pow,hw,one_pow,one_mul]
    exact bound _ (turn_unit hz hw)
  rw [mean_eq (fun a _ => smooth z A k T a),centre,norm_div,norm_pow,norm_ofNat,
    div_le_iff₀ (by positivity),mul_comm] at le
  exact le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDisk
