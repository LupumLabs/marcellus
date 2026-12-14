import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checking channel heat certificates

The error budget and the enclosed candidate heat have independent evidence.
Acceptance uses the stored interval and normalizes relative error by true heat.
-/

namespace Mhd.ChannelHeatCertificate

open MeasureTheory Set
open scoped InnerProductSpace

theorem heat_transfer {heat candidate lower upper radius : ℝ}
    (heat_nonneg : 0 ≤ heat) (range : candidate ∈ Icc lower upper)
    (error : |Real.sqrt heat - Real.sqrt candidate| ≤ radius) :
    heat ∈ Icc ((max 0 (Real.sqrt lower - radius)) ^ 2) ((Real.sqrt upper + radius) ^ 2) := by
  obtain ⟨below, above⟩ := abs_le.mp error
  have left : max 0 (Real.sqrt lower - radius) ≤ Real.sqrt heat :=
    max_le (Real.sqrt_nonneg _) (by linarith [Real.sqrt_le_sqrt range.1])
  have right : Real.sqrt heat ≤ Real.sqrt upper + radius := by
    linarith [Real.sqrt_le_sqrt range.2]
  exact ⟨by simpa only [Real.sq_sqrt heat_nonneg] using
    pow_le_pow_left₀ (le_max_left _ _) left 2,
    by simpa only [Real.sq_sqrt heat_nonneg] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) right 2⟩

/-- The two margins characterize acceptance for every heat in the interval. -/
theorem tolerance_iff_endpoints {lower upper estimate absolute relative : ℝ}
    (nonneg : 0 ≤ lower) (chosen : estimate ∈ Icc lower upper)
    (abs_nonneg : 0 ≤ absolute) (rel_nonneg : 0 ≤ relative) :
    (∀ heat ∈ Icc lower upper, |estimate - heat| ≤ absolute + relative * heat) ↔
      estimate - lower ≤ absolute + relative * lower ∧
      upper - estimate ≤ absolute + relative * upper := by
  have ordered : lower ≤ upper := chosen.1.trans chosen.2
  constructor
  · intro valid
    have left := valid lower ⟨le_rfl, ordered⟩
    have right := (abs_le.mp (valid upper ⟨ordered, le_rfl⟩)).1
    exact ⟨(le_abs_self _).trans left, by linarith⟩
  · rintro ⟨left, right⟩ heat ⟨lo, hi⟩
    apply abs_le.mpr
    constructor
    · by_cases rate : relative ≤ 1
      · nlinarith only [right, mul_nonneg (sub_nonneg.mpr rate) (sub_nonneg.mpr hi)]
      · have hheat := nonneg.trans lo
        have hestimate := nonneg.trans chosen.1
        nlinarith only [abs_nonneg, hestimate,
          mul_nonneg (sub_nonneg.mpr (le_of_not_ge rate)) hheat]
    · nlinarith only [left, lo, mul_nonneg rel_nonneg (sub_nonneg.mpr lo)]

theorem midpoint_tolerance_iff {lower upper absolute relative : ℝ}
    (nonneg : 0 ≤ lower) (ordered : lower ≤ upper)
    (abs_nonneg : 0 ≤ absolute) (rel_nonneg : 0 ≤ relative) :
    (∀ heat ∈ Icc lower upper, |(lower + upper) / 2 - heat| ≤ absolute + relative * heat) ↔
      (upper - lower) / 2 ≤ absolute + relative * lower := by
  rw [tolerance_iff_endpoints nonneg (show (lower + upper) / 2 ∈ Icc lower upper from
    ⟨by linarith, by linarith⟩) abs_nonneg rel_nonneg]
  constructor
  · rintro ⟨left, _⟩
    linarith
  · intro left
    exact ⟨by linarith, by nlinarith only [left, mul_nonneg rel_nonneg (sub_nonneg.mpr ordered)]⟩

/-- Feasibility when the representative can be chosen from the interval. -/
theorem exists_tolerant_estimate_iff {lower upper absolute relative : ℝ}
    (nonneg : 0 ≤ lower) (ordered : lower ≤ upper)
    (abs_nonneg : 0 ≤ absolute) (rel_nonneg : 0 ≤ relative) :
    (∃ estimate ∈ Icc lower upper,
      ∀ heat ∈ Icc lower upper, |estimate - heat| ≤ absolute + relative * heat) ↔
      upper - lower ≤ 2 * absolute + relative * (lower + upper) := by
  constructor
  · rintro ⟨estimate, chosen, valid⟩
    obtain ⟨left, right⟩ := (tolerance_iff_endpoints nonneg chosen abs_nonneg rel_nonneg).mp valid
    linarith
  · intro feasible
    let estimate := max lower (upper - (absolute + relative * upper))
    have lowerMargin : 0 ≤ absolute + relative * lower :=
      add_nonneg abs_nonneg (mul_nonneg rel_nonneg nonneg)
    have upperMargin : 0 ≤ absolute + relative * upper :=
      add_nonneg abs_nonneg (mul_nonneg rel_nonneg (nonneg.trans ordered))
    have chosen : estimate ∈ Icc lower upper := ⟨le_max_left _ _, max_le ordered (by linarith)⟩
    refine ⟨estimate, chosen, (tolerance_iff_endpoints nonneg chosen abs_nonneg rel_nonneg).mpr ?_⟩
    have left : estimate ≤ lower + (absolute + relative * lower) :=
      max_le (by linarith) (by linarith)
    have right : upper - (absolute + relative * upper) ≤ estimate := le_max_right _ _
    exact ⟨by linarith, by linarith⟩

theorem no_pure_relative_estimate_at_zero {upper relative : ℝ} (positive : 0 < upper)
    (rel_nonneg : 0 ≤ relative) (rel_small : relative < 1) :
    ¬ ∃ estimate ∈ Icc 0 upper, ∀ heat ∈ Icc (0 : ℝ) upper,
      |estimate - heat| ≤ relative * heat := by
  intro accepted
  have feasible := (exists_tolerant_estimate_iff (absolute := 0) le_rfl positive.le le_rfl
    rel_nonneg).mp (by simpa only [zero_add] using accepted)
  nlinarith only [feasible, mul_pos (sub_pos.mpr rel_small) positive]

/-- A valid true-relative representative can exist when the midpoint fails. -/
theorem off_center_estimate_example :
    (∀ heat ∈ Icc (1 : ℝ) 3, |3 / 2 - heat| ≤ (1 / 2) * heat) ∧
    ¬ (∀ heat ∈ Icc (1 : ℝ) 3, |2 - heat| ≤ (1 / 2) * heat) := by
  constructor
  · have chosen : (3 / 2 : ℝ) ∈ Icc (1 : ℝ) 3 := by norm_num [mem_Icc]
    have check := tolerance_iff_endpoints (absolute := 0) (relative := 1 / 2)
      (by norm_num) chosen (by norm_num) (by norm_num)
    simpa only [zero_add] using check.mpr (by norm_num)
  · intro accepts
    have h := accepts 1 ⟨le_rfl, by norm_num⟩
    norm_num at h

/-- Reverse triangle estimate from the three coefficients of an integrated power form. -/
theorem sqrt_sub_sq_le_of_quadratic_nonneg {heat candidate mixed : ℝ}
    (hheat : 0 ≤ heat) (hcandidate : 0 ≤ candidate)
    (positive : ∀ a : ℝ, 0 ≤ heat * (a * a) + mixed * a + candidate) :
    (Real.sqrt heat - Real.sqrt candidate) ^ 2 ≤ heat + mixed + candidate := by
  have discr := discrim_le_zero positive
  unfold discrim at discr
  have mixedSq : mixed ^ 2 ≤ (2 * Real.sqrt heat * Real.sqrt candidate) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hheat, Real.sq_sqrt hcandidate]
    nlinarith only [discr]
  have hroot : 0 ≤ 2 * Real.sqrt heat * Real.sqrt candidate :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have mixedAbs : |mixed| ≤ 2 * Real.sqrt heat * Real.sqrt candidate := by
    simpa only [Real.sqrt_sq hroot] using Real.abs_le_sqrt mixedSq
  nlinarith only [(neg_le_abs mixed).trans mixedAbs, Real.sq_sqrt hheat, Real.sq_sqrt hcandidate]

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A backward-Euler residual bounds both state and dissipative endpoint error. -/
theorem resolvent_residual_bounds (error action : E) (step : ℝ)
    (positive : 0 ≤ step * ⟪error, action⟫_ℝ) :
    ‖error‖ ≤ ‖error + step • action‖ ∧
      step * ⟪error, action⟫_ℝ ≤ ‖error + step • action‖ ^ 2 / 4 := by
  have addSq := norm_add_sq_real error (step • action)
  have subSq := norm_sub_sq_real error (step • action)
  rw [real_inner_smul_right] at addSq subSq
  have hstate : ‖error‖ ^ 2 ≤ ‖error + step • action‖ ^ 2 := by
    nlinarith only [positive, addSq, sq_nonneg ‖step • action‖]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hstate,
    by nlinarith only [addSq, subSq, sq_nonneg ‖error - step • action‖]⟩

private theorem channel_error_le (truth candidate : ℝ → F) {a b : ℝ}
    (time : a ≤ b) (truth_cont : ContinuousOn truth (uIcc a b))
    (candidate_cont : ContinuousOn candidate (uIcc a b)) :
    (Real.sqrt (∫ t in a..b, ‖truth t‖ ^ 2) - Real.sqrt (∫ t in a..b, ‖candidate t‖ ^ 2)) ^ 2 ≤
      ∫ t in a..b, ‖truth t - candidate t‖ ^ 2 := by
  have ti := (truth_cont.norm.pow 2).intervalIntegrable (μ := volume)
  have ci := (candidate_cont.norm.pow 2).intervalIntegrable (μ := volume)
  have vi := (truth_cont.inner (𝕜 := ℝ) candidate_cont).intervalIntegrable (μ := volume)
  have integralSq (k : ℝ) :
      (∫ t in a..b, ‖k • truth t - candidate t‖ ^ 2) =
        (∫ t in a..b, ‖truth t‖ ^ 2) * (k * k) +
          (-2 * (∫ t in a..b, ⟪truth t, candidate t⟫_ℝ)) * k +
            (∫ t in a..b, ‖candidate t‖ ^ 2) := by
    calc
      _ = ∫ t in a..b,
          ((k * k) * ‖truth t‖ ^ 2 + (-2 * k) * ⟪truth t, candidate t⟫_ℝ) +
            ‖candidate t‖ ^ 2 := by
        congr 1
        funext t
        rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((ti.const_mul _).add (vi.const_mul _)) ci,
          intervalIntegral.integral_add (ti.const_mul _) (vi.const_mul _)]
        simp only [intervalIntegral.integral_const_mul]
        ring
  have one := integralSq 1
  simp only [one_smul, mul_one] at one
  rw [one]
  refine sqrt_sub_sq_le_of_quadratic_nonneg
    (mixed := -2 * ∫ t in a..b, ⟪truth t, candidate t⟫_ℝ)
    (intervalIntegral.integral_nonneg (μ := volume) time fun t _ ↦ sq_nonneg ‖truth t‖)
    (intervalIntegral.integral_nonneg (μ := volume) time fun t _ ↦ sq_nonneg ‖candidate t‖)
    (fun k ↦ ?_)
  have gram := intervalIntegral.integral_nonneg (μ := volume) time
    (fun t _ ↦ sq_nonneg ‖k • truth t - candidate t‖)
  rwa [integralSq] at gram

/-- Each channel has its own integrated heat. Their errors spend one common budget. -/
theorem integrated_partition_error_le {ι : Type*} [Fintype ι]
    (output : ι → E →L[ℝ] F) (truth candidate : ℝ → E) {a b : ℝ}
    (time : a ≤ b) (truth_cont : ContinuousOn truth (uIcc a b))
    (candidate_cont : ContinuousOn candidate (uIcc a b))
    (dissipation : ℝ → ℝ) (integrable : IntervalIntegrable dissipation volume a b)
    (partition : ∀ t ∈ Icc a b,
      (∑ j, ‖output j (truth t - candidate t)‖ ^ 2) ≤ dissipation t) :
    (∑ j, (Real.sqrt (∫ t in a..b, ‖output j (truth t)‖ ^ 2) -
      Real.sqrt (∫ t in a..b, ‖output j (candidate t)‖ ^ 2)) ^ 2) ≤ ∫ t in a..b, dissipation t := by
  have channelContinuous (j : ι) :
      ContinuousOn (fun t ↦ ‖output j (truth t - candidate t)‖ ^ 2) (uIcc a b) :=
    ((output j).continuous.comp_continuousOn (truth_cont.sub candidate_cont)).norm.pow 2
  calc
    _ ≤ ∑ j, ∫ t in a..b, ‖output j (truth t - candidate t)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Function.comp_apply, map_sub] using channel_error_le
        ((output j) ∘ truth) ((output j) ∘ candidate) time
        ((output j).continuous.comp_continuousOn truth_cont)
        ((output j).continuous.comp_continuousOn candidate_cont)
    _ ≤ _ := by
      rw [← intervalIntegral.integral_finsetSum
        (fun j _ ↦ (channelContinuous j).intervalIntegrable (μ := volume))]
      exact intervalIntegral.integral_mono_on time
        ((continuousOn_finsetSum Finset.univ (fun j _ ↦ channelContinuous j)).intervalIntegrable ..)
        integrable partition

end InnerProduct

/-- Separate marginal error checks can accept a pair that overspends the shared budget. -/
theorem independent_marginals_example :
    (Real.sqrt 1 - Real.sqrt 0) ^ 2 ≤ 1 ∧
    ¬ (Real.sqrt 1 - Real.sqrt 0) ^ 2 + (Real.sqrt 1 - Real.sqrt 0) ^ 2 ≤ 1 := by
  norm_num

/-- info: 'Mhd.ChannelHeatCertificate.heat_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heat_transfer
/-- info: 'Mhd.ChannelHeatCertificate.tolerance_iff_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tolerance_iff_endpoints
/-- info: 'Mhd.ChannelHeatCertificate.exists_tolerant_estimate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tolerant_estimate_iff
/-- info: 'Mhd.ChannelHeatCertificate.resolvent_residual_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolvent_residual_bounds
/-- info: 'Mhd.ChannelHeatCertificate.integrated_partition_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integrated_partition_error_le

end Mhd.ChannelHeatCertificate
