import Navier.Semantics.VolterraDynamics
import Navier.Semantics.FourierPositivity

/-! Positivity of finite-grid source fields and their limiting nonnegative probes. -/

namespace Navier.Semantics.CoupledAmount

open Set MeasureTheory HybridModel FieldSampling

noncomputable section

theorem Model.sourceField_nonnegative {cells : ℕ} {Grain : Type*} [Fintype Grain]
    (m : Model cells Grain) (source : Grain) {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t)
    (continuous : ContinuousOn rate (Icc 0 t))
    (nonnegative : ∀ u ∈ Icc 0 t, 0 ≤ rate u) (j : Fin cells) :
    0 ≤ m.sourceField source rate t j := by
  let readout : Field cells →L[ℝ] ℝ := ContinuousLinearMap.proj j
  change 0 ≤ readout (m.sourceField source rate t)
  rw [Model.sourceField, ← readout.intervalIntegral_comp_comm
    (m.sourceField_integrable source (by simpa [uIcc_of_le time] using continuous))]
  apply intervalIntegral.integral_nonneg time
  intro u hu
  exact mul_nonneg (nonnegative u hu)
    (evolve_nonnegative m.transport (sub_nonneg.mpr hu.2) _ (fun k => m.weight_nonneg k source) j)

end
end Navier.Semantics.CoupledAmount

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory CoupledAmount HybridModel FieldSampling DissolutionKinetics VolterraComparison
open scoped NNReal Topology

noncomputable section

theorem trajectory_field_nonnegative {cells : ℕ} (m : Model cells Unit) {T : ℝ}
    (x : ℝ → State cells Unit)
    (continuous : ContinuousOn (fun t => m.rate (x t) ()) (Icc 0 T))
    (equation : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (m.rhs (x t)) (Icc 0 T) t)
    (initial : ∀ j, 0 ≤ x 0 (.inl j))
    (rate_nonnegative : ∀ u ∈ Icc 0 T, 0 ≤ m.rate (x u) ())
    {t : ℝ} (time : t ∈ Icc 0 T) (j : Fin cells) : 0 ≤ x t (.inl j) := by
  rw [trajectory_eq_state m x continuous equation time]
  exact add_nonneg (evolve_nonnegative m.transport time.1 _ initial j)
    (m.sourceField_nonnegative () time.1 (continuous.mono (Icc_subset_Icc le_rfl time.2))
      (fun u hu => rate_nonnegative u ⟨hu.1, hu.2.trans time.2⟩) j)

/-- The reference stock floor and uniform stock refinement admit every sufficiently fine grid. -/
theorem eventually_trajectory_field_nonnegative
    (m : ∀ n : ℕ, Model (n + 1) Unit) (T : ℝ≥0) (p : Law) (r : StockRange)
    (reference : History T) (admitted : Admissible p r reference)
    (x : ∀ n : ℕ, ℝ → State (n + 1) Unit)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (equation : ∀ n t, t ∈ Icc 0 (T : ℝ) →
      HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t)
    (initial : ∀ n j, 0 ≤ x n 0 (.inl j))
    (stocks : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
      |x n t (.inr ()) - reference.stock t| < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ), ∀ j, 0 ≤ x n t (.inl j) := by
  filter_upwards [stocks ((r.floor : ℝ) / 2) (half_pos r.floor.property)] with n close
  have rates : ∀ u ∈ Icc 0 (T : ℝ), 0 ≤ (m n).rate (x n u) () := by
    intro u hu
    rw [p.coupled_rate (m n) () (saturation n) (conductance n)]
    apply p.rate_nonnegative
    have lower := (admitted.stock u hu).1
    have difference := (abs_lt.mp (close u hu)).1
    linarith [r.floor.property]
  exact fun t ht j => trajectory_field_nonnegative (m n) (x n)
    (rate_continuous (m n) p (saturation n) (conductance n)
      (HasDerivWithinAt.continuousOn (equation n))) (equation n) (initial n) rates ht j

end
end Navier.Semantics.VolterraDiffusion

namespace Navier.Semantics.FourierBackground.Profile

open Filter Set MeasureTheory HybridModel
open scoped Topology

noncomputable section

theorem integral_nonnegative_of_sample_limit (probe field : Profile)
    (length : {L : ℝ // 0 < L}) (nonnegative : ∀ z, 0 ≤ probe.density length z)
    (x : ∀ n : ℕ, HybridModel.Field (n + 1))
    (positive : ∀ᶠ n : ℕ in atTop, ∀ j, 0 ≤ x n j)
    (convergence : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      |FieldSampling.sample probe.nodes (x n) -
        ∫ z in 0..(length : ℝ), probe.density length z * field.density length z| < ε) :
    0 ≤ ∫ z in 0..(length : ℝ), probe.density length z * field.density length z := by
  by_contra negative
  have below : (∫ z in 0..(length : ℝ), probe.density length z * field.density length z) < 0 :=
    lt_of_not_ge negative
  obtain ⟨n, hn, close⟩ := (positive.and (convergence _ (neg_pos.mpr below))).exists
  have sample : 0 ≤ FieldSampling.sample probe.nodes (x n) := by
    apply Finset.sum_nonneg
    intro j _
    rw [probe.nodes_apply length]
    exact mul_nonneg (nonnegative _) (hn j)
  have bound := (abs_lt.mp close).2
  linarith

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.CoupledAmount.Model.sourceField_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.sourceField_nonnegative

/-- info: 'Navier.Semantics.VolterraDiffusion.trajectory_field_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.trajectory_field_nonnegative

/-- info: 'Navier.Semantics.VolterraDiffusion.eventually_trajectory_field_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.eventually_trajectory_field_nonnegative

/-- info: 'Navier.Semantics.FourierBackground.Profile.integral_nonnegative_of_sample_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.integral_nonnegative_of_sample_limit
