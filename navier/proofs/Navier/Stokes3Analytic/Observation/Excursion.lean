import Navier.Stokes3Analytic.Continuation

/-! Uniform error bounds on the closed substeps used in a time-integrated observation. -/

namespace Navier.Stokes3Analytic.Observation

open Set Filter Topology Continuation

/-- The comparison curve is nondecreasing in time. The checked bound at the end of a substep
therefore bounds the error throughout the substep, together with the original barrier. -/
theorem error_le_outgoing_on_substep {nu : ℚ} (c : SubstepContractC nu) {t₀ : ℝ} {R : ℝ → ℝ}
    (continuous : ContinuousOn R (Icc t₀ (t₀ + c.h))) (initial : R t₀ ≤ c.r₀)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + c.h), ∀ q, polynomialC nu c.C c.D c.V c.ε (R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q) :
    ∀ x ∈ Icc t₀ (t₀ + c.h), R x ≤ min (c.b : ℝ) c.r₁ := by
  have viscous : (0 : ℝ) < nu := by exact_mod_cast c.viscous
  have factor : (0 : ℝ) < c.C := by exact_mod_cast c.C_pos
  have damping : (0 : ℝ) ≤ c.D := by exact_mod_cast c.damping_nonneg
  have velocity : (0 : ℝ) ≤ c.V := by exact_mod_cast c.velocity_nonneg
  have forcing : (0 : ℝ) ≤ c.ε := by exact_mod_cast c.residual_nonneg
  have radius : (0 : ℝ) ≤ c.r₀ := by exact_mod_cast c.radius_nonneg
  obtain ⟨barrier, handoff⟩ := substep_realC c
  have compare := barrier_comparisonC viscous factor damping velocity forcing radius continuous
    initial slope_bound barrier
  have mono := gronwallBound_mono radius forcing (rateC_nonneg (V := (c.V : ℝ))
    (b := (c.b : ℝ)) viscous factor damping)
  intro x inside
  obtain ⟨bound, barrier'⟩ := compare x inside
  have elapsed : x - t₀ ≤ (c.h : ℝ) := by linarith [inside.2]
  exact le_min barrier' (bound.trans ((mono elapsed).trans handoff))

/-- Each real chain substep is bounded by its barrier and its checked outgoing radius. -/
theorem error_le_outgoing_on_chain {nu : ℝ} {m : ℕ} (c : ChainC nu m) {R : ℝ → ℝ}
    (viscous : 0 < nu) (continuous : ContinuousOn R (Icc (c.time 0) (c.time m)))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), ∀ q,
      polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) :
    ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time (i + 1)), R x ≤ min (c.step i).b (c.step (i + 1)).r := by
  have radii := (c.continuation viscous continuous slope_bound initial).1
  intro i hi x inside
  obtain ⟨_, velocity, damping, forcing, radius⟩ := c.admitted i hi
  have factor := c.factor_pos i hi
  have end_eq : c.time (i + 1) = c.time i + (c.step i).h := c.consecutive i hi
  rw [end_eq] at inside
  obtain ⟨bound, barrier⟩ := barrier_comparisonC viscous factor damping velocity forcing radius
    (continuous.mono (c.substep_subset hi)) (radii i hi.le) (slope_bound i hi) (c.barrier i hi) x inside
  have elapsed : x - c.time i ≤ (c.step i).h := sub_le_iff_le_add.mpr (by simpa only [add_comm] using inside.2)
  exact le_min barrier (bound.trans ((gronwallBound_mono radius forcing
    (rateC_nonneg viscous factor damping) elapsed).trans (c.handoff i hi)))

end Navier.Stokes3Analytic.Observation

/-- info: 'Navier.Stokes3Analytic.Observation.error_le_outgoing_on_substep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.error_le_outgoing_on_substep

/-- info: 'Navier.Stokes3Analytic.Observation.error_le_outgoing_on_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.error_le_outgoing_on_chain
