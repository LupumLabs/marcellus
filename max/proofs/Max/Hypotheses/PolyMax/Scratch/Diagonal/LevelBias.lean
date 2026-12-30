import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelPeak
import Max.Hypotheses.PolyMax.Index.Signed

/-! # Cleared field at a prescribed nonzero target

The cleared map is twice continuously differentiable everywhere. Each
original charge supplies a simple zero of its own sign. Off the sites the
physical inverse images have the same orientation as the cleared zeros.
At infinity this map lies in the open half-space pointing toward −c.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBias

open Electrostatics Level Index Filter Topology Finset
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}

def H (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) : Space :=
  cleared p q x - factor p univ x • c

theorem smooth (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :
    ContDiff ℝ 2 (H p q c) :=
  (contDiff_cleared p q).sub ((contDiff_factor p _).smul contDiff_const)

theorem offsite (q : Fin n → ℝ) (c : Space) (off : ∀ i, x ≠ p i) :
    H p q c x = factor p univ x • (field p q x - c) := by
  rw [H,cleared_eq q off,smul_sub]

theorem zeros : H p q c x = 0 ↔ x ∈ Set.range p ∨ (∀ i, x ≠ p i) ∧ field p q x = c := by
  by_cases h : x ∈ Set.range p
  · obtain ⟨i,rfl⟩ := h
    have zero : factor p univ (p i) = 0 := prod_eq_zero (mem_univ i) (by simp)
    rw [H,cleared_site,zero,zero_smul,sub_zero]
    exact iff_of_true rfl (.inl (Set.mem_range_self i))
  have off (i) : x ≠ p i := fun eq => h ⟨i,eq.symm⟩
  rw [offsite q c off,smul_eq_zero,or_iff_right (factor_pos off).ne',sub_eq_zero,
    or_iff_right h,and_iff_right off]

theorem site (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (c : Space) (i : Fin n) :
    Function.Bijective (fderiv ℝ (H p q c) (p i)) ∧
      orientation (fderiv ℝ (H p q c) (p i)).det = orientation (q i) := by
  have eq : factor p univ = fun y => dist y (p i)^3 * factor p (univ.erase i) y :=
    funext fun _ => (univ.mul_prod_erase _ (mem_univ i)).symm
  have df : HasFDerivAt (factor p univ) (0 : Space →L[ℝ] ℝ) (p i) := by
    rw [eq]
    simpa using (hasFDerivAt_dist_cube (p i)).fun_mul
      (((contDiff_factor p (univ.erase i)).differentiable (by norm_num)) (p i)).hasFDerivAt
  have dc := ((contDiff_cleared p q).differentiable (by norm_num) (p i)).hasFDerivAt
  have der : fderiv ℝ (H p q c) (p i) = fderiv ℝ (cleared p q) (p i) := by
    unfold H
    simpa using (dc.fun_sub (df.smul_const c)).fderiv
  rw [der]
  exact site_index hp hq i

theorem physical (r : Regular p q c x) : Function.Bijective (fderiv ℝ (H p q c) x) ∧
    orientation (fderiv ℝ (H p q c) x).det = orientation (fderiv ℝ (field p q) x).det := by
  have near : H p q c =ᶠ[𝓝 x] fun y => factor p univ y • (field p q y - c) := by
    have off : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => eventually_ne_nhds (r.off i)
    exact off.mono fun _ h => offsite q c h
  have det : fderiv ℝ (H p q c) x = factor p univ x • fderiv ℝ (field p q) x := by
    rw [near.fderiv_eq,fderiv_fun_smul
      ((contDiff_factor p univ).differentiable (by norm_num) x)
      ((hasStrictFDerivAt_field (q := q) r.off).hasFDerivAt.sub_const c).differentiableAt,
      fderiv_sub_const,r.value,sub_self]
    simp
  have pos := factor_pos r.off
  rw [det,← det_ne_iff_bijective,orientation_scale,det_scale]
  exact ⟨mul_ne_zero (pow_ne_zero _ pos.ne') ((det_ne_iff_bijective _).mpr r.bij),
    by simp [orientation,pos,pos.not_gt]⟩

theorem decay (p : Fin n → Space) (q : Fin n → ℝ) :
    Tendsto (field p q) (cocompact Space) (𝓝 0) := by
  have h (i) : Tendsto (fun x => weight p q x i • (x - p i)) (cocompact Space) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have d := tendsto_dist_right_cocompact_atTop (p i)
    apply ((d.atTop_mul_atTop₀ d).const_div_atTop ‖q i‖).congr'
    filter_upwards [d.eventually (eventually_gt_atTop 0)] with x hx
    rw [norm_smul,← dist_eq_norm,weight,norm_div,norm_pow,Real.norm_of_nonneg dist_nonneg]
    field_simp
  unfold field
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ => h i)

theorem exterior (p : Fin n → Space) (q : Fin n → ℝ) (hc : c ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → 0 < ⟪H p q c x,-c⟫ := by
  have off : ∀ᶠ x in cocompact Space, ∀ i, x ≠ p i :=
    mem_cocompact.mpr ⟨Set.range p,(Set.finite_range p).isCompact,fun y h i eq => h ⟨i,eq.symm⟩⟩
  have limit := ((decay p q).sub_const c).inner (𝕜 := ℝ) (tendsto_const_nhds (x := -c))
  have pos : 0 < ⟪(0:Space) - c,-c⟫ := by
    rw [zero_sub,real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hc))
  obtain ⟨K,compact,near⟩ := mem_cocompact.mp (off.and (limit.eventually (lt_mem_nhds pos)))
  obtain ⟨A,bound⟩ := compact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (α := Space))
  refine ⟨|A| + 1,by positivity,?_⟩
  intro x hx
  have out : x ∈ Kᶜ := fun h => by linarith [show ‖x‖ ≤ A from bound x h,le_abs_self A]
  rw [offsite q c (near out).1,real_inner_smul_left]
  exact mul_pos (factor_pos (near out).1) (near out).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBias
