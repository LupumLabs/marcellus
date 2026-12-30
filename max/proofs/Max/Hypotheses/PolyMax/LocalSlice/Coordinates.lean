import Max.Hypotheses.PolyMax.LocalSlice.Observation

/-! # A normalized chart for every nearby parallel plane

At a fixed scale `r`, translate the chart origin to one of the sample points.
Continuity of a left inverse to the planar parametrization bounds the two
normalized coordinates. The ball can be chosen before the sample or the
parallel plane is specified.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {v w : Space}

private theorem inverse (ind : LinearIndependent ℝ ![v, w]) :
    ∃ g : Space →ₗ[ℝ] ℝ × ℝ, ∀ y ∈ Submodule.span ℝ {v, w},
      (g y).1 • v + (g y).2 • w = y := by
  let F : ℝ × ℝ →ₗ[ℝ] Space :=
    { toFun := fun z => z.1 • v + z.2 • w
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add, smul_smul] }
  have h : F.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun p hp =>
    Prod.ext (LinearIndependent.pair_iff.mp ind p.1 p.2 hp).1
      (LinearIndependent.pair_iff.mp ind p.1 p.2 hp).2
  obtain ⟨g, hg⟩ := F.exists_leftInverse_of_injective h
  refine ⟨g, ?_⟩
  intro y hy
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  have eq : g (a • v + b • w) = (a, b) := DFunLike.congr_fun hg (a, b)
  rw [eq]

/-- Choose a common small ball whose intersection with any parallel plane is
covered by a normalized square. The coordinates can be kept strictly inside. -/
theorem coordinates (ind : LinearIndependent ℝ ![v, w]) (x : Space) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ y₀ ∈ Metric.ball x δ, ∃ u : Space, ‖u‖ ≤ 1 ∧
      ∀ y ∈ Metric.ball x δ, y - y₀ ∈ Submodule.span ℝ {v, w} →
        ∃ z : ℝ × ℝ, ‖z‖ < 1 ∧ x + r • planePoint v w u r z = y := by
  obtain ⟨g, hg⟩ := inverse ind
  have small : ∀ᶠ y in 𝓝 (0 : Space), ‖g y‖ < r :=
    g.continuous_of_finiteDimensional.continuousAt.norm.eventually
      (gt_mem_nhds (by simpa using hr))
  obtain ⟨ε, he, inside⟩ := Metric.mem_nhds_iff.mp small
  let δ := min (r * r) (ε / 2)
  refine ⟨δ, lt_min (mul_pos hr hr) (by positivity), ?_⟩
  intro y₀ hy₀
  have base : dist y₀ x < δ := hy₀
  refine ⟨(r * r)⁻¹ • (y₀ - x), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (mul_pos hr hr).le,
      inv_mul_le_iff₀ (mul_pos hr hr), mul_one, ← dist_eq_norm]
    exact base.le.trans (min_le_left _ _)
  intro y hy mem
  have near : y - y₀ ∈ Metric.ball (0 : Space) ε := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    refine (dist_triangle y x y₀).trans_lt ?_
    rw [dist_comm x]
    exact (add_lt_add (Metric.mem_ball.mp hy) base).trans_le (by
      have : δ ≤ ε / 2 := min_le_right _ _
      linarith)
  refine ⟨r⁻¹ • g (y - y₀), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
    exact inside near
  · rw [planePoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      smul_add, smul_add, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ hr.ne', mul_inv_cancel_left₀ hr.ne', hg _ mem,
      smul_smul, smul_inv_smul₀ (mul_pos hr hr).ne']
    abel

end
end Max.Hypotheses.PolyMax.LocalSlice
