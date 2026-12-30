import Max.Hypotheses.PolyMax.Splitting.Section
import Max.Hypotheses.PolyMax.Splitting.Winding

/-! # Persistence on angular disks

The spatial scale can have either sign. On each small cross section
the projected displacement has an interior zero and no boundary zero.
-/

namespace Max.Hypotheses.PolyMax

open Metric Filter Topology Asymptotics

set_option autoImplicit false
noncomputable section

variable {f H g : Space → Space} {k : ℕ} {x b : Space} {A : Space ≃L[ℝ] Space}

/-- Along a moving direction, the field can first be changed by a map
that is linear to first order in the field value. -/
theorem Principal.rescaled {α : Type*} {l : Filter α} {t : α → ℝ} {u : α → Space}
    {v : Space} (h : Principal f x H k)
    (err : (fun y => g y - A (f y)) =o[𝓝 x] f)
    (ht : Tendsto t l (𝓝[≠] 0)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => (t i ^ k)⁻¹ • g (x + t i • u i)) l (𝓝 (A (H v))) := by
  have h0 : Tendsto (fun i => t i • u i) l (𝓝 0) := by
    simpa using (ht.mono_right nhdsWithin_le_nhds).smul hu
  have hx : Tendsto (fun i => x + t i • u i) l (𝓝 x) := by
    simpa using h0.const_add x
  have grow : (fun i => ‖t i • u i‖ ^ k) =O[l] fun i => t i ^ k := by
    have e := (isBigO_refl (fun i => t i ^ k) l).norm_left.mul
      ((hu.norm.pow k).isBigO_one ℝ)
    simpa only [norm_smul, mul_pow, norm_pow, mul_one] using e
  have diff : (fun i => f (x + t i • u i) - t i ^ k • H (u i)) =o[l] fun i => t i ^ k := by
    simpa only [Function.comp_def, h.hom] using (h.error.comp_tendsto h0).trans_isBigO grow
  have lim := ((h.analytic v).continuousAt.tendsto.comp hu)
  have main : (fun i => t i ^ k • H (u i)) =O[l] fun i => t i ^ k := by
    simpa using (isBigO_refl (fun i => t i ^ k) l).smul (lim.isBigO_one ℝ)
  have big : (fun i => f (x + t i • u i)) =O[l] fun i => t i ^ k := by
    simpa only [sub_add_cancel] using diff.isBigO.add main
  have tend : Tendsto (fun i => (t i ^ k)⁻¹ • f (x + t i • u i)) l (𝓝 (H v)) := by
    have sum := diff.tendsto_inv_smul_nhds_zero.add lim
    rw [zero_add] at sum
    apply sum.congr'
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    rw [smul_sub, inv_smul_smul₀ (pow_ne_zero _ (show t i ≠ 0 from hi))]
    exact sub_add_cancel ..
  have small := ((err.comp_tendsto hx).trans_isBigO big).tendsto_inv_smul_nhds_zero
  have final := small.add (A.continuous.continuousAt.tendsto.comp tend)
  rw [zero_add] at final
  simpa only [Function.comp_def, smul_sub, map_smul, sub_add_cancel] using final

namespace PowerSection

variable (s : PowerSection H b)

def point (x : Space) (t : ℝ) (z : ℂ) := x + t • s.chart (1,z)

theorem point_continuous (x : Space) :
    Continuous (Function.uncurry (s.point x)) := by
  unfold Function.uncurry point
  fun_prop

@[simp] theorem point_zero (x : Space) (z : ℂ) : s.point x 0 z = x := by simp [point]

private def test (x : Space) (k : ℕ) (A : Space ≃L[ℝ] Space)
    (g : Space → Space) (t : ℝ) (z : ℂ) :=
  s.proj (A.symm ((t ^ k)⁻¹ • g (s.point x t z)))

private theorem test_circle (h : Principal f x H k) (err : (fun y => g y - A (f y)) =o[𝓝 x] f)
    {r : ℝ} (near : ∀ z ∈ sphere (0 : ℂ) r, ‖s.proj (H (s.chart (1,z))) - z ^ s.order‖ < r ^ s.order) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z ∈ sphere (0 : ℂ) r,
      ‖s.test x k A g t z - z ^ s.order‖ < r ^ s.order := by
  let good := fun t z => ‖s.test x k A g t z - z ^ s.order‖ < r ^ s.order
  suffices ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ sphere (0 : ℂ) r, t ≠ 0 → good t z by
    filter_upwards [this.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    exact fun z hz => ht z hz hn
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro z hz
  apply (eventually_nhdsWithin_iff (s := {w : ℝ × ℂ | w.1 ≠ 0})
    (p := fun w => good w.1 w.2)).mp
  let l := 𝓝[{w : ℝ × ℂ | w.1 ≠ 0}] (0,z)
  have ht : Tendsto Prod.fst l (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  have hu : Tendsto (fun w : ℝ × ℂ => s.chart (1,w.2)) l (𝓝 (s.chart (1,z))) :=
    (s.chart.continuous.comp (continuous_const.prodMk continuous_snd)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have proj := s.proj.continuous.continuousAt.tendsto.comp
    (A.symm.continuous.continuousAt.tendsto.comp (h.rescaled err ht hu))
  rw [A.symm_apply_apply] at proj
  have zlim : Tendsto Prod.snd l (𝓝 z) := continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
  exact ((proj.sub (zlim.pow s.order)).norm).eventually (gt_mem_nhds (near z hz))

private theorem test_zero {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    s.test x k A g t z = 0 ↔ ∃ a : ℝ, g (s.point x t z) = a • A b := by
  rw [test, map_smul, map_smul, smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero _ ht)), s.ker]
  exact exists_congr fun a => by rw [A.symm_apply_eq, map_smul]

theorem disk (h : Principal f x H k) (err : (fun y => g y - A (f y)) =o[𝓝 x] f)
    (smooth : ∀ᶠ y in 𝓝 x, ContinuousAt g y) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (∃ z ∈ ball (0 : ℂ) R, ∃ a : ℝ, g (s.point x t z) = a • A b) ∧
      ∀ z ∈ sphere (0 : ℂ) R, ∀ a : ℝ, g (s.point x t z) ≠ a • A b := by
  obtain ⟨d, hd, sub⟩ := Metric.mem_nhds_iff.mp (s.error.bound (by norm_num : (0 : ℝ) < 1/2))
  have near (r : ℝ) (hr : 0 < r) (hlt : r < d) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) :
      ‖s.proj (H (s.chart (1,z))) - z ^ s.order‖ < r ^ s.order := by
    have hh := sub (sphere_subset_ball hlt hz)
    change ‖_‖ ≤ _ * ‖‖z‖ ^ s.order‖ at hh
    rw [mem_sphere_zero_iff_norm.mp hz, Real.norm_of_nonneg (by positivity)] at hh
    exact hh.trans_lt (mul_lt_of_lt_one_left (by positivity) (by norm_num))
  let R := d/2
  have hR : 0 < R := half_pos hd
  have hlt : R < d := half_lt_self hd
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) R, ContinuousAt g (s.point x t z) := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z _ => ?_
    exact ((s.point_continuous x).tendsto (0,z)).eventually
      (by simpa [Function.uncurry] using smooth)
  refine ⟨R,hR,?_⟩
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    s.test_circle h err (near R hR hlt),
    s.test_circle h err (near (R/2) (half_pos hR) ((half_lt_self hR).trans hlt))]
    with t ht nt outer inner
  constructor
  · have cont : ContinuousOn (s.test x k A g t) (ball (0 : ℂ) R) := by
      intro z hz
      have hg := ht z (ball_subset_closedBall hz)
      have hy : ContinuousAt (s.point x t) z := by unfold point; fun_prop
      exact (s.proj.continuous.continuousAt.comp (A.symm.continuous.continuousAt.comp
        (continuousAt_const.smul (hg.comp hy)))).continuousWithinAt
    obtain ⟨z,hz,zero⟩ := exists_zero_near_power s.pos (half_pos hR) (half_lt_self hR) cont inner
    exact ⟨z,hz,(s.test_zero nt z).mp zero⟩
  · intro z hz a eq
    have bound := outer z hz
    rw [(s.test_zero nt z).mpr ⟨a,eq⟩, zero_sub, norm_neg, norm_pow,
      mem_sphere_zero_iff_norm.mp hz] at bound
    exact lt_irrefl _ bound

end PowerSection
end
end Max.Hypotheses.PolyMax
