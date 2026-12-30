import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCount

/-! # Confinement by the first nonzero homogeneous model

All actual roots in the controlled component are within a multiple of
the relative derivative times the local gap. In particular a vanishing
derivative here forces a singleton component of roots. The conclusion
concerns equilibria only, since the small-field neighborhood is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatConfinement

open Electrostatics Conditioned SplitScale BranchSpectrum BranchPhysical
open BranchFlatMoment BranchFlatIdeal BranchFlatNormal BranchFlatBoundary Set

set_option autoImplicit false
noncomputable section

variable {n m W d j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y : Space}

private theorem price {g s r a : ℝ} (gp : 0 < g) (sp : 0 < s) (rp : 0 < r)
    (le : r ≤ g/(2:ℝ)^(d+18))
    (low : 1 ≤ (2:ℝ)^d * (g/(s*r^2) * (r*a + 65536*r^3/g^2*s))) :
    s*r ≤ (2:ℝ)^(d+1) * g * a := by
  rw [pow_add,le_div_iff₀ (by positivity)] at le
  rw [pow_succ]
  field_simp at low
  have small := mul_le_mul_of_nonneg_right le (mul_pos sp rp).le
  apply le_of_mul_le_mul_left _ gp
  linarith only [low,small,mul_pos (mul_pos gp sp) rp]

private theorem angle {r : ℝ} {w : Space} (live : ∃ i, q i ≠ 0)
    (root : Equilibrium p q x) (rp : 0 < r) (small : 32*r ≤ gap p x)
    (unit : ‖w‖ = 1) (zero : field p q (x + r • w) = 0) (k : Fin 3) :
    |leading p q x w k| ≤ gap p x/(slope p q x*r^2) *
      (r*‖fderiv ℝ (field p q) x‖ + 65536*r^3/gap p x ^ 2 * slope p q x) := by
  let v : Unit → Space := fun _ => w
  have box : UnitBox v := fun _ i => BranchFlatKernel.coordinate unit.le i
  have rem := (BranchFlatField.expansion box root.1 rp small q k).point box ()
  change |field p q (x + r • w) k - field p q x k -
    r * fderiv ℝ (field p q) x w k - r^2 * BranchFlatField.term p q x w k| ≤ _ at rem
  rw [zero,root.2,sub_self,zero_sub] at rem
  let D := fderiv ℝ (field p q) x
  have op : |-(r*D w k)| ≤ r*‖D‖ := by
    rw [abs_neg,abs_mul,abs_of_pos rp,← Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ rp.le
    exact (PiLp.norm_apply_le _ _).trans ((D.le_opNorm w).trans_eq (by rw [unit,mul_one]))
  have cap := abs_sub_abs_le_abs_sub (r^2 * BranchFlatField.term p q x w k) (-(r*D w k))
  rw [abs_sub_comm] at cap
  have gp := gap_pos root.1
  have sp := slope_pos live root.1
  rw [leading,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (div_pos gp sp)]
  calc
    _ = gap p x/(slope p q x*r^2) * |r^2 * BranchFlatField.term p q x w k| := by
      rw [abs_mul,abs_of_pos (pow_pos rp _)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sub_le_iff_le_add'.mp cap).trans (add_le_add op rem)) (by positivity)

/-- Quantitative local alternative. Either another zero is very close or it lies outside. -/
theorem local_bound (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (control : Control (leading p q x) m W) (zero : field p q y = 0)
    (near : dist x y ≤ reach p x (W+m)) :
    slope p q x * dist x y ≤ (2:ℝ)^(W+m+1) * gap p x * ‖fderiv ℝ (field p q) x‖ := by
  have gp := gap_pos root.1
  by_cases same : x = y
  · rw [← same,dist_self,mul_zero]
    positivity
  have rp := dist_pos.mpr same
  have small := (mul_le_mul_of_nonneg_left near (by norm_num : (0:ℝ) ≤ 32)).trans
    (narrow root.1 _)
  let w := (dist x y)⁻¹ • (y-x)
  have unit : ‖w‖ = 1 := by
    rw [show w = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
      ← dist_eq_norm,dist_comm y x,inv_mul_cancel₀ rp.ne']
  have exactly : x + dist x y • w = y := by
    unfold w
    rw [smul_inv_smul₀ rp.ne',add_sub_cancel]
  have low := sphere control unit (angle live root rp small unit
    ((congrArg (field p q) exactly).trans zero))
  rw [BranchFlatNormal.radius] at near
  exact price gp (slope_pos live root.1) rp near low

theorem component (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level (W+m))) (control : Control (leading p q x) m W)
    (fine : 2*level (W+m)+24 ≤ 2^j) (other : y ∈ cluster p q x j) :
    slope p q x * dist x y ≤ (2:ℝ)^(W+m+1) * gap p x * ‖fderiv ℝ (field p q) x‖ :=
  local_bound live root control other.2.2 (trapped live root flat control fine other.1).le

theorem singleton (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (zero : fderiv ℝ (field p q) x = 0) (control : Control (leading p q x) m W)
    (fine : 2*level (W+m)+24 ≤ 2^j) : cluster p q x j = {x} := by
  have sp := slope_pos live root.1
  have flat : Flat p q x (level (W+m)) := by
    rw [Flat,zero,norm_zero,mul_zero]
    positivity
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨mem_connectedComponentIn (Component.core_small live (Component.root_core live root)),root⟩)
  intro y hy
  have cmp := component live root flat control fine hy
  rw [zero,norm_zero,mul_zero] at cmp
  exact (dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right cmp sp) dist_nonneg)).symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatConfinement
