import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartLine

/-! # Counting equilibria by any controlled derivative of the reduced field

A bound on the order k derivative along the lifted line protects the
whole component at precision W + k(M+22) + s bits, with a second
threshold of L+M+25 bits. Here L measures transverse inverse loss, M
specifies the chart radius, W measures derivative loss, and s pays the
finite difference constant. For k = 3 the first threshold simplifies
to W + 3M + 82 and implies the second.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartCount

open Conditioned hiding radius
open Electrostatics Component SplitScale BranchPhysical BranchChart
open BranchChartMap BranchChartLine Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M W j k s : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y e : Space} {h : ℕ → ℝ → ℝ}

theorem quarter (p : Fin n → Space) (x : Space) (M : ℕ) :
    radius p x M / 4 = gap p x / (2:ℝ)^(M+22) := by
  rw [radius,reach,pow_add]
  field_simp
  ring

variable (c : Param p q x e L M)

include c in
private theorem residual_bound (hy : dist x y ≤ radius p x M)
    (small : y ∈ smallField p q (tau j)) :
    ‖field p q y‖ ≤ 6 * (tau j * scale p q x) := by
  have rp := reach_pos c.root.1 M
  unfold radius at hy
  have ratio := scale_ratio c.live c.root.1 (show dist x y ≤ 2 * reach p x M by linarith)
    (centre c.root.1 M)
  exact small.2.le.trans ((mul_le_mul_of_nonneg_left ratio (positive j).le).trans_eq
    (by ring))

private theorem tiny (fine : L+M+25 ≤ 2^j) (hy : dist x y = radius p x M)
    (small : y ∈ smallField p q (tau j)) : ‖c.B (field p q y)‖ ≤ radius p x M / 4 := by
  apply le_of_mul_le_mul_left _ (slope_pos c.live c.root.1)
  apply (c.inv.bound _).trans
  have cmp : tau j ≤ ((2:ℝ)^(L+(M+22)+3))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (mul_le_mul_of_nonneg_left (residual_bound c hy.le small)
    (by positivity : (0:ℝ) ≤ 2^L)).trans ?_
  have sc := scale_positive c.live c.root.1
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right cmp sc.le) (by norm_num : (0:ℝ) ≤ 6))
    (by positivity : (0:ℝ) ≤ 2^L)) ?_
  rw [quarter,scale_eq,← gap,pow_add _ _ 3,pow_add _ L]
  have gp := gap_pos c.root.1
  have sp := slope_pos c.live c.root.1
  field_simp
  nlinarith only [mul_pos gp sp]

/-- Build every interface obligation for the scalar reduction from the physical chart. -/
theorem reduced (fine : L+M+25 ≤ 2^j) :
    Reduced p q x e j (radius p x M) (12 * (tau j * scale p q x)) (residual c) := by
  have rp := reach_pos c.root.1 M
  refine ⟨c.axis.1,by unfold radius; positivity,?_,?_,?_,?_⟩
  · intro y hy small
    linarith only [compare c hy,residual_bound c hy small]
  · intro y hy small
    have low := lower c.live c.root.1 c.inv c.le
      (show dist x x ≤ reach p x M by simpa using rp.le)
      (show dist x y ≤ reach p x M by unfold radius at hy; linarith)
    rw [BranchChartMap.zero c.root,sub_zero,hy,coord] at low
    have tri := norm_add_le (height x e y • e) (c.B (field p q y))
    rw [norm_smul,c.axis.1,mul_one,Real.norm_eq_abs] at tri
    linarith only [low,tri,tiny c fine hy small]
  · intro y hy root
    have h := compare c hy
    rw [root.2,norm_zero,mul_zero] at h
    exact abs_nonpos_iff.mp h
  · intro y hy z hz eq
    have low := lower c.live c.root.1 c.inv c.le
      (show dist x y ≤ reach p x M from hy.1.trans (by unfold radius; linarith))
      (show dist x z ≤ reach p x M from hz.1.trans (by unfold radius; linarith))
    rw [coord,coord,eq,hy.2.2,hz.2.2,sub_self,norm_zero,mul_zero] at low
    exact dist_eq_zero.mp (le_antisymm low dist_nonneg)

/-- Physical normalization at arbitrary order, avoiding a special convention for order zero. -/
def threshold (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (W k : ℕ) :=
  scale p q x / ((2:ℝ)^W * gap p x ^ k)

include c in
private theorem price (cost : BranchChartDiff.cost k * 12 < (2:ℝ)^s)
    (fine : W+k*(M+22)+s ≤ 2^j) :
    BranchChartDiff.cost k * (12 * (tau j * scale p q x)) <
      threshold p q x W k * (radius p x M / 4)^k := by
  have sc := scale_positive c.live c.root.1
  have gp := gap_pos c.root.1
  rw [← mul_assoc]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right cost (mul_pos (positive j) sc))
  have cmp : tau j ≤ ((2:ℝ)^(W+k*(M+22)+s))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) fine)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cmp sc.le)
    (by positivity : (0:ℝ) ≤ 2^s)).trans_eq ?_
  rw [threshold,quarter,pow_add _ _ s,pow_add _ W,mul_comm k (M+22),pow_mul,div_pow]
  field_simp

/-- Any scalar derivative order gives a certified physical count. -/
theorem count (base : h 0 = residual c)
    (der : BranchChartDiff.Chain h (segment p x M) k)
    (gain : ∀ t ∈ segment p x M, threshold p q x W k ≤ |h k t|)
    (cost : BranchChartDiff.cost k * 12 < (2:ℝ)^s)
    (fine : W+k*(M+22)+s ≤ 2^j) (edge : L+M+25 ≤ 2^j) :
    (cluster p q x j).encard ≤ k := by
  have sc := scale_positive c.live c.root.1
  have gp := gap_pos c.root.1
  have red := reduced c edge
  rw [← base] at red
  exact BranchChart.count red (core_small c.live (root_core c.live c.root)) der
    (by unfold threshold; positivity) gain (price c cost fine)

/-- The third derivative case including its explicit precision cost. -/
theorem three (base : h 0 = residual c)
    (der : BranchChartDiff.Chain h (segment p x M) 3)
    (gain : ∀ t ∈ segment p x M, threshold p q x W 3 ≤ |h 3 t|)
    (fine : W+3*M+82 ≤ 2^j) : (cluster p q x j).encard ≤ 3 := by
  have le := c.le
  exact count c base der gain (s := 16) (by norm_num [BranchChartDiff.cost])
    (by omega) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartCount
