import Navier.Semantics.FreeSurfaceWeightedEvolution

/-! Weighted state, dissipation, tails and physical load comparison in the s=2 lane. -/

namespace Navier.Semantics.FreeSurfaceWeightedEnergy

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeTractionContinuous
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def dissipation {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) (r : ℝ) : ℝ :=
  weight i ^ 2 * ‖formVelocity p (frequency i) (raw solution i r)‖ ^ 2

theorem scaled_dissipation {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) (r : ℝ) :
    FreeSurfaceGlobalEnergy.dissipation solution.scaled i r = dissipation solution i r := by
  have identity := congrArg (fun z : W p (frequency i) => ‖formVelocity p (frequency i) z‖ ^ 2)
    (scale_raw solution i r)
  simpa only [FreeSurfaceGlobalEnergy.dissipation, dissipation, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (weight_pos i), mul_pow] using identity.symm

theorem budget_series {p : Point} {a b : ℝ} (f : Input p a b) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => budgetDensity f i r)) ∧
      Integrable (fun r => ∑' i, budgetDensity f i r) (timeMeasure a b) ∧
      (∫ r, ∑' i, budgetDensity f i r ∂timeMeasure a b) =
        ∑' i, ∫ r, budgetDensity f i r ∂timeMeasure a b := by
  simpa only [FreeSurfaceGlobalTraction.integratedBudget, scaled_budgetDensity] using
    FreeSurfaceGlobalTraction.budget_series (scaledInput f)

theorem dissipation_series {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => dissipation solution i r)) ∧
      Integrable (fun r => ∑' i, dissipation solution i r) (timeMeasure a b) ∧
      (∫ r, ∑' i, dissipation solution i r ∂timeMeasure a b) =
        ∑' i, ∫ r, dissipation solution i r ∂timeMeasure a b := by
  simpa only [scaled_dissipation] using FreeSurfaceGlobalEnergy.dissipation_series ordered solution.scaled

theorem raw_form_energy_series {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => weight i ^ 2 * ‖raw solution i r‖ ^ 2)) ∧
      Integrable (fun r => ∑' i, weight i ^ 2 * ‖raw solution i r‖ ^ 2) (timeMeasure a b) ∧
      (∫ r, ∑' i, weight i ^ 2 * ‖raw solution i r‖ ^ 2 ∂timeMeasure a b) =
        ∑' i, ∫ r, weight i ^ 2 * ‖raw solution i r‖ ^ 2 ∂timeMeasure a b := by
  have coordinate (i : Index) (r : ℝ) : ‖solution.scaled.raw i r‖ ^ 2 =
      weight i ^ 2 * ‖raw solution i r‖ ^ 2 := by
    have identity := congrArg (fun z : W p (frequency i) => ‖z‖ ^ 2) (scale_raw solution i r)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos i), mul_pow] using identity.symm
  simpa only [coordinate] using FreeSurfaceGlobalEnergy.raw_form_energy_series ordered solution.scaled

theorem weighted_energy_bound {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖trace solution t‖ ^ 2 + (∫ r in s..t, ∑' i, dissipation solution i r) ≤
        ‖trace solution s‖ ^ 2 + ∫ r in s..t, ∑' i, budgetDensity f i r := by
  simpa only [trace, norm_mk, scaled_dissipation, scaled_budgetDensity] using
    FreeSurfaceGlobalEnergy.global_energy_bound ordered solution.scaled

theorem weighted_initial_energy_bound {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ t ∈ Icc a b, ‖trace solution t‖ ^ 2 + (∫ r in a..t, ∑' i, dissipation solution i r) ≤
      ‖initial‖ ^ 2 + ∫ r in a..t, ∑' i, budgetDensity f i r := by
  simpa only [trace, norm_mk, scaled_norm, scaled_dissipation, scaled_budgetDensity] using
    FreeSurfaceGlobalEnergy.global_initial_energy_bound ordered solution.scaled

def stateBudget {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) (i : Index) : ℝ :=
  weight i ^ 2 * ‖physicalCoordinate p initial i‖ ^ 2 + ∫ r, budgetDensity f i r ∂timeMeasure a b

theorem stateBudget_eq_scaled {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) (i : Index) :
    stateBudget f initial i = FreeSurfaceGlobalEvolution.stateBudget (scaledInput f) initial.scaled i := by
  simp only [stateBudget, FreeSurfaceGlobalEvolution.stateBudget,
    FreeSurfaceGlobalTraction.integratedBudget, scaled_budgetDensity, weighted_coordinate_norm_sq]

theorem uniform_weighted_squared_tail {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) (s : Finset Index) :
    ∀ r ∈ Icc a b, ‖trace solution r - truncate s (trace solution r)‖ ^ 2 ≤
      (∑' i, stateBudget f initial i) - ∑ i ∈ s, stateBudget f initial i := by
  simpa only [trace, norm_sub_scaled, truncate, stateBudget_eq_scaled] using
    FreeSurfaceGlobalEvolution.uniform_squared_tail ordered solution.scaled s

theorem uniform_weighted_truncation {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    TendstoUniformlyOn (fun s r => truncate s (trace solution r)) (trace solution) atTop (Icc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  have close := Metric.tendstoUniformlyOn_iff.mp
    (FreeSurfaceGlobalEvolution.uniform_truncation_convergence ordered solution.scaled) ε positive
  filter_upwards [close] with s hs
  intro r hr
  simpa only [trace, truncate, dist_mk] using hs r hr

def differenceBudget {p : Point} {a b : ℝ} (f g : Input p a b) (i : Index) (r : ℝ) : ℝ :=
  weight i ^ 2 * tractionBudgetDensity p (frequency i)
    (f.normal i - g.normal i) (f.longitudinal i - g.longitudinal i) (f.transverse i - g.transverse i) r

theorem scaled_difference_budget {p : Point} {a b : ℝ} (f g : Input p a b) (i : Index) (r : ℝ) :
    FreeSurfaceGlobalTraction.budgetDensity
      (FreeSurfaceGlobalTraction.difference (scaledInput f) (scaledInput g)) i r = differenceBudget f g i r := by
  change tractionBudgetDensity p (frequency i)
    (fun r => weight i • f.normal i r - weight i • g.normal i r)
    (fun r => weight i • f.longitudinal i r - weight i • g.longitudinal i r)
    (fun r => weight i • f.transverse i r - weight i • g.transverse i r) r = _
  simp_rw [← smul_sub]
  exact budget_smul p (frequency i) (weight i) _ _ _ r

theorem difference_budget_series {p : Point} {a b : ℝ} (f g : Input p a b) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => differenceBudget f g i r)) ∧
      Integrable (fun r => ∑' i, differenceBudget f g i r) (timeMeasure a b) ∧
      (∫ r, ∑' i, differenceBudget f g i r ∂timeMeasure a b) =
        ∑' i, ∫ r, differenceBudget f g i r ∂timeMeasure a b := by
  simpa only [FreeSurfaceGlobalTraction.integratedBudget, scaled_difference_budget] using
    FreeSurfaceGlobalTraction.budget_series (FreeSurfaceGlobalTraction.difference (scaledInput f) (scaledInput g))

theorem weighted_load_comparison {p : Point} {a b : ℝ} (ordered : a < b)
    {f g : Input p a b} {initial other : State p} (u : Solution f initial) (v : Solution g other) :
    ∀ t ∈ Icc a b, ‖trace u t - trace v t‖ ^ 2 +
      (∫ r in a..t, ∑' i, weight i ^ 2 *
        ‖formVelocity p (frequency i) (raw u i r - raw v i r)‖ ^ 2) ≤
      ‖initial - other‖ ^ 2 + ∫ r in a..t, ∑' i, differenceBudget f g i r := by
  have coordinate (i : Index) (r : ℝ) :
      ‖formVelocity p (frequency i) (u.scaled.raw i r - v.scaled.raw i r)‖ ^ 2 =
        weight i ^ 2 * ‖formVelocity p (frequency i) (raw u i r - raw v i r)‖ ^ 2 := by
    have identity : weight i • (raw u i r - raw v i r) = u.scaled.raw i r - v.scaled.raw i r := by
      rw [smul_sub, scale_raw, scale_raw]
    have norms := congrArg (fun z : W p (frequency i) => ‖formVelocity p (frequency i) z‖ ^ 2) identity
    simpa only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos i), mul_pow] using norms.symm
  simpa only [trace, norm_sub_scaled, coordinate, scaled_difference_budget] using
    FreeSurfaceGlobalEnergy.global_load_comparison ordered u.scaled v.scaled

end
end Navier.Semantics.FreeSurfaceWeightedEnergy
