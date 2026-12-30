import Max.Hypotheses.PolyMax.Splitting.Principal
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Leading diagonal coefficients of real analytic maps

The multilinear coefficients of an expansion need not be symmetric.
Choose the order using their diagonal restrictions. To differentiate a
single diagonal coefficient, isolate that term as a finite power series.
-/

namespace Max.Hypotheses.PolyMax.Leading

open Filter Topology Asymptotics

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : FormalMultilinearSeries ℝ Space E} {f : Space → E} {x : Space} {k : ℕ}

/-- Homogeneous term in the series at the center. -/
def term (p : FormalMultilinearSeries ℝ Space E) (k : ℕ) (y : Space) : E :=
  p k fun _ => y

theorem term_smul (p : FormalMultilinearSeries ℝ Space E) (k : ℕ) (t : ℝ) (y : Space) :
    term p k (t • y) = t ^ k • term p k y := by
  simpa [term] using (p k).map_smul_univ (fun _ => t) (fun _ => y)

theorem error (hf : HasFPowerSeriesAt f p x) (zero : ∀ j < k, term p j = 0) :
    (fun y => f (x + y) - term p k y) =o[𝓝 0] (fun y : Space => ‖y‖ ^ k) := by
  have eq (y : Space) : p.partialSum (k + 1) y = term p k y := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
    change (∑ j ∈ Finset.range k, term p j y) + term p k y = _
    rw [Finset.sum_eq_zero (fun j hj => congrFun (zero j (Finset.mem_range.mp hj)) y), zero_add]
  simpa only [eq] using (hf.isBigO_sub_partialSum_pow (k + 1)).trans_isLittleO
    (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self k))

theorem radial (hf : HasFPowerSeriesAt f p x) (zero : ∀ j < k, term p j = 0) (y : Space) :
    Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f (x + t • y)) (𝓝[>] 0) (𝓝 (term p k y)) := by
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ))
      (𝓝 0)).smul (tendsto_const_nhds (x := y)))
  have bound : (fun t : ℝ => ‖t • y‖ ^ k) =O[𝓝[>] 0] (fun t => t ^ k) := by
    simpa only [norm_smul, mul_pow, ← norm_pow, mul_comm] using
      (isBigO_norm_left.mpr (isBigO_refl (fun t : ℝ => t ^ k) (𝓝[>] 0))).const_mul_left (‖y‖ ^ k)
  have h := ((error hf zero).comp_tendsto ht).trans_isBigO bound
  have hlim := h.tendsto_inv_smul_nhds_zero.add (tendsto_const_nhds (x := term p k y))
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp [term_smul, smul_sub, inv_smul_smul₀ (pow_ne_zero k ht.ne')]

private def single (p : FormalMultilinearSeries ℝ Space E) (k : ℕ) :
    FormalMultilinearSeries ℝ Space E :=
  fun j => if j = k then p j else 0

private theorem expansion (p : FormalMultilinearSeries ℝ Space E) (k : ℕ) :
    HasFiniteFPowerSeriesOnBall (term p k) (single p k) 0 (k + 1) ⊤ := by
  apply HasFiniteFPowerSeriesOnBall.mk' _ ENNReal.zero_lt_top
  · intro y _
    rw [Finset.sum_eq_single_of_mem k (Finset.self_mem_range_succ _), zero_add]
    · simp [single, term]
    · intro i _ hi
      simp [single, hi]
  · intro j hj
    simp [single, show j ≠ k by omega]

theorem term_analytic (p : FormalMultilinearSeries ℝ Space E) (k : ℕ) (y : Space) :
    AnalyticAt ℝ (term p k) y :=
  ((expansion p k).cpolynomialAt_of_mem (by simp)).analyticAt

theorem term_deriv (p : FormalMultilinearSeries ℝ Space E) (k : ℕ) :
    fderiv ℝ (term p (k + 1)) = term p.derivSeries k := by
  funext y
  have h := (expansion p (k + 1)).fderiv.eq_partialSum y (by simp) (k + 1) le_rfl
  rw [zero_add, FormalMultilinearSeries.partialSum,
    Finset.sum_eq_single_of_mem k (Finset.self_mem_range_succ _)] at h
  · rw [h]
    simp only [term, FormalMultilinearSeries.derivSeries,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      FormalMultilinearSeries.changeOriginSeries, FormalMultilinearSeries.changeOriginSeriesTerm,
      single, if_pos (Nat.add_comm 1 k)]
  · intro j _ hj
    rw [FormalMultilinearSeries.derivSeries_eq_zero _ (by simp [single, hj])]
    rfl

end
end Max.Hypotheses.PolyMax.Leading
