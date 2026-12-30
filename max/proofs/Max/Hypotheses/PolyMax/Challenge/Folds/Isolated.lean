import Max.Hypotheses.PolyMax.Challenge.Folds.SpaceTime
import Max.Hypotheses.PolyMax.Parametric.Chart

/-! # Isolation of singular events in space-time -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path Set Metric

variable {n : ℕ} {data : P n} {path : ℝ → P n} {t : ℝ} {x v : Space}

theorem not_regular (root : Equilibrium data.1 data.2 x)
    (bad : ¬ Nondegenerate data.1 data.2 x) : ∃ v, Critical data x v := by
  have hn : ¬ Function.Injective (jacobian data.1 data.2 x) := by
    intro inj
    refine bad ⟨root,?_⟩
    rw [fderiv_field root.1]
    exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  obtain ⟨u,hu,ne⟩ : ∃ u, jacobian data.1 data.2 x u = 0 ∧ u ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
  refine ⟨‖u‖⁻¹ • u,root,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne),one_pow]
  · rw [map_smul,show jacobian data.1 data.2 x u = 0 from hu,smul_zero]

theorem away_near (sm : ContDiff ℝ 1 path) (away : ∀ i, x ≠ (path t).1 i) :
    ∀ᶠ z : ℝ × Space in 𝓝 (t,x), ∀ i, z.2 ≠ (path z.1).1 i := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun z : ℝ × Space => (path z.1).1 i) :=
    (continuous_apply i).comp (sm.continuous.comp continuous_fst).fst
  exact (continuousAt_snd.ne_iff_eventually_ne hc.continuousAt).mp (away i)

theorem Fold.isolated (fold : Fold path t x v) (sm : ContDiff ℝ 1 path)
    (crit : Critical (path t) x v) :
    ∀ᶠ z in 𝓝 (t,x,v), system path z = 0 → z = (t,x,v) := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (system path) (t,x,v))
    (LinearMap.ker_eq_bot.mpr fold.1) (LinearMap.range_eq_top.mpr fold.2)
  have strict : HasStrictFDerivAt (system path) (L : State →L[ℝ] State) (t,x,v) :=
    (smooth_system sm (s := (t,x,v)) crit.root.1).hasStrictFDerivAt one_ne_zero
  have zero : system path (t,x,v) = 0 := crit.zero
  filter_upwards [strict.eventually_left_inverse] with z hz h
  exact hz.symm.trans (by rw [h,← zero,strict.localInverse_apply_image])

private theorem near_kernel (simple : Simple path t) (sm : ContDiff ℝ 1 path)
    (root : Equilibrium (path t).1 (path t).2 x) (hv : ‖v‖^2 = 1) :
    ∀ᶠ z : (ℝ × Space) × Space in 𝓝 ((t,x),v),
      Critical (path z.1.1) z.1.2 z.2 → z.1 = (t,x) := by
  have map : Continuous (fun z : (ℝ × Space) × Space => (z.1.1,z.1.2,z.2)) := by fun_prop
  by_cases ker : jacobian (path t).1 (path t).2 x v = 0
  · have crit : Critical (path t) x v := ⟨root,hv,ker⟩
    have iso := (simple.fold _ _ crit).isolated sm crit
    filter_upwards [(map.tendsto ((t,x),v)).eventually iso] with z hz h
    exact congrArg (fun u : State => (u.1,u.2.1)) (hz h.zero)
  have ne : system path (t,x,v) ≠ 0 := fun h => ker (congrArg (fun u : State => u.2.2) h)
  have no := (smooth_system sm (s := (t,x,v)) root.1).continuousAt.eventually_ne ne
  filter_upwards [(map.tendsto ((t,x),v)).eventually no] with z hz h
  exact (hz h.zero).elim

/-- The compact sphere removes the kernel vector from the local isolation
statement. Every nearby distinct space-time root is regular. -/
theorem Simple.isolated (simple : Simple path t) (sm : ContDiff ℝ 1 path)
    (root : Equilibrium (path t).1 (path t).2 x) :
    ∀ᶠ z : ℝ × Space in 𝓝 (t,x), Equilibrium (path z.1).1 (path z.1).2 z.2 →
      ¬ Nondegenerate (path z.1).1 (path z.1).2 z.2 → z = (t,x) := by
  have all : ∀ᶠ z : ℝ × Space in 𝓝 (t,x), ∀ v ∈ sphere (0 : Space) 1,
      Critical (path z.1) z.2 v → z = (t,x) := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually ?_
    intro v hv
    rw [mem_sphere,dist_zero_right] at hv
    exact near_kernel simple sm root (by rw [hv,one_pow])
  filter_upwards [all] with z hz eq bad
  obtain ⟨w,hw⟩ := not_regular (data := path z.1) eq bad
  apply hz w _ hw
  rw [mem_sphere,dist_zero_right]
  exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (by rw [hw.unit,one_pow])

end
end Max.Hypotheses.PolyMax.Challenge.Folds
