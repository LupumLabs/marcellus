import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPole

/-! # All sufficiently large multiples of a fixed target

There is exactly one inverse image near each site, with opposite orientation,
and no other inverse images. The sites need only be distinct and active.
Neither a condition on the signed mass nor a genericity assumption is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayHigh

open Electrostatics Level LevelPeak LevelBalance Filter Topology Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

theorem near (p : Fin n → Space) (q : Fin n → ℝ) (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, field p q x = (t^2)⁻¹ • c → ∃ i, dist x (p i) < r := by
  have ct : ContinuousAt (fun t : ℝ => t^2 * ((∑ i, ‖q i‖) / r^2)) 0 :=
    (continuousAt_id.pow _).mul continuousAt_const
  have small := ct.eventually (gt_mem_nhds (show (0:ℝ)^2 * ((∑ i, ‖q i‖) / r^2) < ‖c‖
    by simp [hc]))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ok ht x eq
  have pos : 0 < t := ht
  by_contra! bad
  have ub := LevelCapture.field_bound q hr bad
  rw [eq_inv_smul_iff₀ (pow_ne_zero _ pos.ne')] at eq
  have value := congrArg norm eq
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at value
  exact (show t^2 * ((∑ i, ‖q i‖) / r^2) < ‖c‖ from ok).not_ge
    (value.symm.le.trans (mul_le_mul_of_nonneg_left ub (sq_nonneg _)))

/-- The same labeling by sites works for all sufficiently small t > 0. -/
theorem branches (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (hc : c ≠ 0) :
    ∃ g : ℝ → Fin n → Space, g 0 = p ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Exact p q ((t^2)⁻¹ • c) (g t) ∧
        ∀ i, volume p q (g t) i * q i < 0 := by
  choose g base ct reg localEq using fun i => RayPole.branch hp (hq i) hc
  have inj := eventually_injective_family ct (by simpa only [base] using hp)
  choose r pos uniq using fun i => Metric.eventually_nhds_iff.mp (localEq i)
  have sizes : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, u < r i :=
    eventually_all.mpr fun i => gt_mem_nhds (pos i)
  obtain ⟨u,small,pu⟩ := ((sizes.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hu : 0 < u := pu
  refine ⟨fun t i => g i t,funext base,continuousAt_pi.mpr ct,?_⟩
  filter_upwards [inj.filter_mono nhdsWithin_le_nhds,eventually_all.mpr reg,near p q hc hu,
    (gt_mem_nhds hu).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t it ok hit lt pt
  refine ⟨⟨⟨it,fun i => (ok i).1⟩,?_⟩,fun i => (ok i).2⟩
  intro x _ value
  obtain ⟨i,hi⟩ := hit x value
  have tp : 0 < t := pt
  refine ⟨i,uniq i (y := (t,x)) ?_ tp value⟩
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos tp,max_lt_iff]
  exact ⟨(show t < u from lt).trans (small i),hi.trans (small i)⟩

/-- The orientation and exhaustive count persist to the end of the ray. -/
def High (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) :=
  ∃ z : Fin n → Space, Exact p q v z ∧ ∀ i, volume p q z i * q i < 0

theorem eventual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (hc : c ≠ 0) :
    ∀ᶠ u : ℝ in atTop, High p q (u • c) := by
  obtain ⟨g,_,_,high⟩ := branches hp hq hc
  have h : Tendsto (fun u : ℝ => (Real.sqrt u)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  filter_upwards [h.eventually high,eventually_gt_atTop 0] with u good pos
  simp only [inv_pow,inv_inv,Real.sq_sqrt pos.le] at good
  exact ⟨_,good⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayHigh
