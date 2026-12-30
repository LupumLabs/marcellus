import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFold
import Max.Hypotheses.PolyMax.Scratch.Resolution.Split

/-! # A fold traps its entire root component

Only the two transverse directions need a derivative lower bound. A
putative exit at the comparison radius is nearly axial, by its small
field residual. Along that cone the positive quadratic remainder is
larger than both the axial linear term and the allowed residual.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchTrap

open Electrostatics Conditioned Component SplitScale BranchCone BranchFold Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L d M j : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y e : Space} {κ : ℝ}

theorem weaken (w : Weak p q x e M) (le : L ≤ M) : Weak p q x e L := by
  refine ⟨w.1,lt_of_le_of_lt ?_ w.2⟩
  gcongr
  norm_num

theorem direction (h : ¬ Gain p q x (M+2)) : ∃ e, Weak p q x e M := by
  unfold Gain at h
  push Not at h
  obtain ⟨v,hv⟩ := h
  have nz : v ≠ 0 := by
    intro eq
    simp [eq] at hv
  have nv := norm_pos_iff.mpr nz
  refine ⟨NormedSpace.normalize v,NormedSpace.norm_normalize nz,?_⟩
  rw [NormedSpace.normalize,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nv),
    inv_mul_eq_div,← mul_div_assoc,div_lt_iff₀ nv]
  rw [pow_add] at hv
  linarith only [hv]

variable [NeZero n]

private theorem budget (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (le : L ≤ M) (fine : 2*M+24 ≤ 2^j) :
    (2:ℝ)^M * (tau j * scale p q x) ≤ slope p q x * reach p x L / 64 := by
  have h : tau j ≤ ((2:ℝ)^(2*M+24))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) fine)
  have mono : reach p x M ≤ reach p x L := by
    unfold reach
    exact div_le_div_of_nonneg_left (gap_pos off).le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (by norm_num))
  have pos := Component.scale_positive active off
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h pos.le)
    (by positivity : (0:ℝ) ≤ 2^M)).trans ?_
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left mono (slope_pos active off).le) (by norm_num))
  rw [scale_eq,reach,pow_add,mul_comm 2 M,pow_mul]
  unfold gap
  apply le_of_eq
  field_simp
  ring

theorem edge_field (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (le : L ≤ M) (fine : 2*M+24 ≤ 2^j) (edge : dist x y = reach p x L)
    (small : y ∈ smallField p q (tau j)) :
    (2:ℝ)^M * ‖field p q y‖ ≤ slope p q x * dist x y / 8 := by
  have rt := reach_pos off L
  have hsc := scale_ratio active off (show dist x y ≤ 2 * reach p x L by linarith)
    (centre off L)
  have cmp := small.2.trans_le (mul_le_mul_of_nonneg_left hsc (positive j).le)
  have lt := mul_lt_mul_of_pos_left cmp (by positivity : (0:ℝ) < 2^M)
  rw [edge]
  linarith only [budget active off le fine,lt,mul_pos (slope_pos active off) rt]

private theorem scalar {g s r a b : ℝ} (hg : 0 < g) (hr : 0 < r) (a0 : 0 ≤ a)
    (low : s ≤ g * (κ*r)) (f : g*a ≤ s*r/8) (w : 4*g*b < s)
    (h : κ * r^2 ≤ a + b*r) : False := by
  have b1 := mul_le_mul_of_nonneg_right low hr.le
  have b2 := mul_lt_mul_of_pos_right w hr
  have b3 := mul_le_mul_of_nonneg_left h hg.le
  linarith only [b1,b2,b3,f,mul_nonneg hg.le a0]

theorem boundary (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (a : Transverse p q x e L) (w : Weak p q x e M) (hd : 0 < d) (le : L+d ≤ M)
    (fold : Fold p q x e L d κ) (low : slope p q x ≤ (2:ℝ)^M * (κ * reach p x (L+d)))
    (fine : 2*M+24 ≤ 2^j) (edge : dist x y = reach p x (L+d)) :
    y ∉ smallField p q (tau j) := by
  intro small
  have rp := reach_pos root.1 (L+d)
  have ne := dist_pos.mp (edge.trans_gt rp)
  have f := edge_field active root.1 le fine edge small
  have bd := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) le) (norm_nonneg _)).trans f
  have here : dist x x ≤ reach p x (L+d) := by rw [dist_self]; exact rp.le
  have dir := chord active root.1 a (weaken w le) hd here edge.le ne
    (by rwa [root.2,sub_zero])
  have r := fold x y e here edge.le (axis w.1 d) dir
  rw [w.1,mul_one,← dist_eq_norm y x,dist_comm y x,edge,root.2,sub_zero,
    inner_sub_right,← symmetric_fderiv_field root.1 q] at r
  have first := abs_real_inner_le_norm e (field p q y)
  rw [w.1,one_mul] at first
  have last := abs_real_inner_le_norm (fderiv ℝ (field p q) x e) (y-x)
  rw [← dist_eq_norm y x,dist_comm y x,edge] at last
  rw [edge] at f
  exact scalar (by positivity) rp (norm_nonneg _) low f w.2 (by
    linarith only [r,(abs_le.mp first).2,(abs_le.mp last).1])

theorem trapped (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (a : Transverse p q x e L) (w : Weak p q x e M) (hd : 0 < d) (le : L+d ≤ M)
    (fold : Fold p q x e L d κ) (low : slope p q x ≤ (2:ℝ)^M * (κ * reach p x (L+d)))
    (fine : 2*M+24 ≤ 2^j) (hy : y ∈ connectedComponentIn (smallField p q (tau j)) x) :
    dist x y < reach p x (L+d) := by
  by_contra! far
  have cont : Continuous (fun z => dist x z) := continuous_const.dist continuous_id
  have hx := mem_connectedComponentIn (core_small (j := j) active (root_core active root))
  obtain ⟨z,hz,hit⟩ := isPreconnected_connectedComponentIn.intermediate_value hx hy
    cont.continuousOn (show reach p x (L+d) ∈ Icc (dist x x) (dist x y) from
      ⟨by rw [dist_self]; exact (reach_pos root.1 _).le,far⟩)
  exact boundary active root a w hd le fold low fine hit (connectedComponentIn_subset _ _ hz)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchTrap
