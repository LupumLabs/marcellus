import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMixed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Persistence of a mixed derivative along a cone of perturbations

If the input derivative of the kth height derivative is visible in
direction d, the latter derivative changes by at least half that
rate along every nearby direction. Both endpoints may move, and
the estimate holds at every height in a fixed interval.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleWindow

open BranchCircleMixed Filter Topology Set Metric
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℝ}
  {a b d u : E} {r t s α : ℝ} {k : ℕ}

structure Window (f : E × ℝ → ℝ) (k : ℕ) (a d : E) (α r : ℝ) : Prop where
  pos : 0 < r
  rate : 0 < α
  smooth : ∀ y ∈ ball a r, ∀ t ∈ Ioo (-r) r, ContDiffAt ℝ ω f (y,t)
  visible : ∀ y ∈ ball a r, ∀ t ∈ Ioo (-r) r, ∀ u ∈ ball d r,
    α ≤ |fderiv ℝ (vertical f k) (y,t) (u,0)|

theorem persist (h : ContDiffAt ℝ ω f (a,0)) (pos : 0 < α)
    (high : α < |iteratedDeriv k (fun t => fderiv ℝ f (a,t) (d,0)) 0|) :
    ∃ r, Window f k a d α r := by
  rw [← identity h] at high
  have c : ContinuousAt (fun w : (E × ℝ) × E =>
      |fderiv ℝ (vertical f k) w.1 (w.2,0)|) ((a,0),d) :=
    ((((regular h k).fderiv_right (m := ω) (by simp)).continuousAt.comp
      (f := (Prod.fst : (E × ℝ) × E → E × ℝ))
      continuousAt_fst).clm_apply (continuousAt_snd.prodMk continuousAt_const)).abs
  have both : ∀ᶠ w : (E × ℝ) × E in 𝓝 ((a,0),d),
      ContDiffAt ℝ ω f w.1 ∧ α < |fderiv ℝ (vertical f k) w.1 (w.2,0)| :=
    (continuousAt_fst.eventually (h.eventually (by simp))).and (c.eventually (lt_mem_nhds high))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp both
  have yes (y) (hy : y ∈ ball a r) (t : ℝ) (ht : t ∈ Ioo (-r) r)
      (u) (hu : u ∈ ball d r) : ((y,t),u) ∈ ball ((a,(0:ℝ)),d) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs]
    exact max_lt (max_lt hy (abs_lt.mpr ht)) hu
  exact ⟨r,rp,pos,fun y hy t ht => (sub (yes y hy t ht _ (mem_ball_self rp))).1,
    fun y hy t ht u hu => (sub (yes y hy t ht u hu)).2.le⟩

theorem lower (W : Window f k a d α r) (near : b ∈ ball a r)
    (shift : b+s • u ∈ ball a r) (dir : u ∈ ball d r) (ht : t ∈ Ioo (-r) r) :
    |s| * α ≤ |vertical f k (b+s • u,t)-vertical f k (b,t)| := by
  let l := fun v : ℝ => b+v • (s • u)
  let g := fun v => vertical f k (l v,t)
  let g' := fun v => s * fderiv ℝ (vertical f k) (l v,t) (u,0)
  have ins (v) (hv : v ∈ Icc (0:ℝ) 1) : l v ∈ ball a r := by
    apply (convex_ball a r).segment_subset near shift
    rw [segment_eq_image']
    exact ⟨v,hv,by simp [l]⟩
  have der (v) (hv : v ∈ Icc (0:ℝ) 1) : HasDerivAt g (g' v) v := by
    have line : HasDerivAt (fun v => (l v,t)) (s • (u,(0:ℝ))) v := by
      simpa [l] using! (HasDerivAt.prodMk (((hasDerivAt_id' v).smul_const (s • u)).const_add b)
        (hasDerivAt_const v t))
    have dy := (regular (W.smooth _ (ins v hv) t ht) k).differentiableAt (by simp)
    simpa only [g',map_smul,smul_eq_mul] using! dy.hasFDerivAt.comp_hasDerivAt v line
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun v hv => (der v hv).continuousAt.continuousWithinAt)
    (fun v hv => der v (Ioo_subset_Icc_self hv))
  simp only [g,g',l,one_smul,zero_smul,add_zero,sub_zero,div_one] at eq
  rw [← eq,abs_mul]
  exact mul_le_mul_of_nonneg_left (W.visible _ (ins v (Ioo_subset_Icc_self hv)) t ht u dir)
    (abs_nonneg s)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleWindow
