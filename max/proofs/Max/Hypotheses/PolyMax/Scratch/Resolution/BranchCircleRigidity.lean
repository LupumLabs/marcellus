import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCompare

/-! # Fixed-centre perturbations either preserve the circle or isolate the root

Every compatible physical chart for the common-ratio layout has the
same alternative. For zero normal eigenvalue the true inverse path is
the circular arc. For every nonzero value the signed residual has the
sign of that value times the height throughout the interval, and the
closed physical ball contains just one equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRigidity

open Electrostatics BranchChart BranchChartLine SplitScale BranchCircleFrame
open BranchCircleField BranchCircleCompare

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y e u : Space} {t : ℝ} (h : Frame p x e u) (C : Param p q x e L M)

include h in
theorem path_eq (zero : value p q x = 0) (near : |t| ≤ radius p x M) :
    path C t = point x e u t := by
  have sm := small h near
  have eq := (equilibrium h C.root (show |t| ≤ 1/8 by linarith)).mpr (.inl zero)
  have src : point x e u t ∈ C.P.source := by
    rw [C.source,Metric.mem_ball,dist_comm]
    unfold radius at near
    linarith [near_point h sm,reach_pos C.root.1 M]
  have ht : C.P (point x e u t) = t • e := by
    rw [C.coe,BranchChartMap.coord,BranchCircleFrame.height h,eq.2,map_zero,add_zero]
  rw [path,← ht,C.P.left_inv src]

include h in
theorem bounds (near : |t| ≤ radius p x M) :
    |value p q x*t| ≤ 2*|residual C t| ∧ |residual C t| ≤ 12*|value p q x*t| := by
  have sm := small h near
  have top := positive (show |t| ≤ 1/8 by linarith)
  have pos : 0 < BranchCircleFrame.scale t := by linarith
  have smallD : (1:ℝ)/8 ≤ BranchCircleFrame.scale t ^ 3 :=
    (by norm_num : (1:ℝ)/8 ≤ (1/2)^3).trans (pow_le_pow_left₀ (by norm_num) top.1 3)
  have bigD : BranchCircleFrame.scale t ^ 3 ≤ 1 := pow_le_one₀ pos.le top.2
  have a : |value p q x| ≤ |gain p q x t| := by
    rw [gain,abs_div,abs_of_pos (pow_pos pos _),le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (abs_nonneg _) bigD
  have b : |gain p q x t| ≤ 8*|value p q x| := by
    rw [gain,abs_div,abs_of_pos (pow_pos pos _),div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left smallD (abs_nonneg (value p q x))]
  have pay := (BranchCircleCompare.error C h near).trans
    (mul_le_mul_of_nonneg_left (narrow sm).2.2 (abs_nonneg _))
  have low := abs_sub_abs_le_abs_sub (gain p q x t*t) (residual C t)
  rw [abs_mul,abs_sub_comm] at low
  have hi := abs_sub_abs_le_abs_sub (residual C t) (gain p q x t*t)
  rw [abs_mul] at hi
  rw [abs_mul]
  constructor <;> linarith only [pay,low,hi,mul_le_mul_of_nonneg_right a (abs_nonneg t),
    mul_le_mul_of_nonneg_right b (abs_nonneg t)]

include h in
theorem sign (near : |t| ≤ radius p x M) (nz : value p q x*t ≠ 0) :
    0 < residual C t * (value p q x*t) := by
  have sm := small h near
  have pos : 0 < BranchCircleFrame.scale t :=
    lt_of_lt_of_le (by norm_num) (positive (show |t| ≤ 1/8 by linarith)).1
  have ng : gain p q x t*t ≠ 0 := by
    rw [gain,div_mul_eq_mul_div]
    exact div_ne_zero nz (pow_pos pos _).ne'
  have pay := (BranchCircleCompare.error C h near).trans
    (mul_le_mul_of_nonneg_left (narrow sm).2.2 (abs_nonneg _))
  rw [← mul_div_assoc,← abs_mul] at pay
  have yes : 0 < residual C t * (gain p q x t*t) := by
    rcases lt_or_gt_of_ne ng with l|l
    · rw [abs_of_neg l] at pay
      exact mul_pos_of_neg_of_neg (by linarith [(abs_le.mp pay).2]) l
    rw [abs_of_pos l] at pay
    exact mul_pos (by linarith [(abs_le.mp pay).1]) l
  rw [gain,div_mul_eq_mul_div,← mul_div_assoc] at yes
  exact (div_pos_iff_of_pos_right (pow_pos pos _)).mp yes

include h in
theorem zero_iff (near : |t| ≤ radius p x M) :
    residual C t = 0 ↔ value p q x = 0 ∨ t = 0 := by
  rw [← mul_eq_zero]
  have b := bounds h C near
  constructor
  · intro eq
    rw [eq,abs_zero] at b
    exact abs_eq_zero.mp (le_antisymm (by linarith [b.1]) (abs_nonneg _))
  intro eq
  rw [eq,abs_zero] at b
  exact abs_eq_zero.mp (le_antisymm (by linarith [b.2]) (abs_nonneg _))

include h C in
theorem unique (live : value p q x ≠ 0) (near : dist x y ≤ radius p x M)
    (root : Equilibrium p q y) : y = x := by
  have back := BranchJetDisk.recover C root near
  have eq : residual C (BranchChart.height x e y) = 0 := by
    rw [BranchChartLine.residual,back,root.2,inner_zero_right]
  have zero := ((zero_iff h C ((norm_height x y C.axis.1).trans near)).mp eq).resolve_left live
  rw [zero,center] at back
  exact back.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRigidity
