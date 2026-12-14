import Navier.TwoScaleCrossings.Phase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp

/-! First-scale agreement and second-scale phase for the exact launch. -/

namespace Navier.TwoScaleCrossings

open Asymptotics Filter Set
open Navier.FirstGateTransferSource (AffineFlow)
open scoped Topology

noncomputable section

private theorem tendsto_exp_slope :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa only [zero_add, Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using
    (Real.hasDerivAt_exp 0).tendsto_slope_zero

/-- The launch has the same first normalized component for every fixed phase. -/
theorem launch_first_direction {ι : Type*} {l : Filter ι} {q₁ q₂ hold : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hq₁ : Tendsto q₁ l (𝓝 0))
    (positive : ∀ᶠ i in l, 0 < q₁ i)
    (hscale : Tendsto (fun i ↦ q₂ i / q₁ i) l (𝓝 0))
    (hhold : Tendsto hold l (𝓝 c)) (r : ℝ) :
    Tendsto (fun i ↦ launch (q₁ i) (q₂ i) (hold i) r / q₁ i) l (𝓝 (-c)) := by
  let x : ι → ℝ := fun i ↦ -(q₁ i * hold i)
  have hx : Tendsto x l (𝓝 0) := by
    simpa only [x, zero_mul, neg_zero] using (hq₁.mul hhold).neg
  have positiveHold : ∀ᶠ i in l, 0 < hold i := hhold.eventually (eventually_gt_nhds hc)
  have hwithin : Tendsto x l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx, ?_⟩
    filter_upwards [positive, positiveHold] with i hi hh
    simpa only [x, Set.mem_compl_iff, Set.mem_singleton_iff] using
      (neg_ne_zero.mpr (mul_ne_zero hi.ne' hh.ne'))
  have hslope := tendsto_exp_slope.comp hwithin
  have he : Tendsto (fun i ↦ Real.exp (x i)) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hx
  have hCorrection := (tendsto_const_nhds (x := r) |>.mul hscale).mul he
  have limit : Tendsto (fun i ↦
      (-hold i) * ((Real.exp (x i) - 1) / x i) -
        (r * (q₂ i / q₁ i)) * Real.exp (x i)) l (𝓝 (-c)) := by
    simpa only [Function.comp_def, mul_one, mul_zero, zero_mul, sub_zero] using
      (hhold.neg.mul hslope).sub hCorrection
  apply limit.congr'
  filter_upwards [positive, positiveHold] with i hi hh
  dsimp only [x, launch]
  field_simp [hi.ne', hh.ne']
  ring

/-- Distinct launch phases persist when the launch gap is scaled by the second rate. -/
theorem launch_gap_at_second_scale {ι : Type*} {l : Filter ι} {q₁ q₂ hold : ι → ℝ}
    {c : ℝ} (hq₁ : Tendsto q₁ l (𝓝 0)) (hq₂ : ∀ᶠ i in l, q₂ i ≠ 0)
    (hhold : Tendsto hold l (𝓝 c)) (r s : ℝ) :
    Tendsto (fun i ↦ (launch (q₁ i) (q₂ i) (hold i) s -
      launch (q₁ i) (q₂ i) (hold i) r) / q₂ i) l (𝓝 (r - s)) := by
  have hx : Tendsto (fun i ↦ -(q₁ i * hold i)) l (𝓝 0) := by
    simpa only [zero_mul, neg_zero] using (hq₁.mul hhold).neg
  have he : Tendsto (fun i ↦ Real.exp (-(q₁ i * hold i))) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hx
  have limit : Tendsto (fun i ↦ (r - s) * Real.exp (-(q₁ i * hold i))) l (𝓝 (r - s)) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := r - s)).mul he
  apply limit.congr'
  filter_upwards [hq₂] with i hi
  unfold launch
  field_simp [hi]
  ring

theorem scaled_first_exit {q₁ q₂ : ℝ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hold r : ℝ) :
    (lowerNormal q₁).evolve (launch q₁ q₂ hold r) hold / q₂ = -r := by
  rw [first_exit_residual hq₁]
  exact mul_div_cancel_right₀ _ hq₂

theorem normalized_first_direction {ι : Type*} {l : Filter ι} {q₁ q₂ hold : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hq₁ : Tendsto q₁ l (𝓝 0))
    (positive : ∀ᶠ i in l, 0 < q₁ i)
    (hscale : Tendsto (fun i ↦ q₂ i / q₁ i) l (𝓝 0))
    (hhold : Tendsto hold l (𝓝 c)) (r : ℝ) :
    Tendsto (fun i ↦ (launch (q₁ i) (q₂ i) (hold i) r / q₁ i,
      q₁ i / q₁ i, q₂ i / q₁ i)) l (𝓝 (-c, 1, 0)) := by
  have unit : Tendsto (fun i ↦ q₁ i / q₁ i) l (𝓝 1) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [positive] with i hi
    exact (div_self hi.ne').symm
  exact (launch_first_direction hc hq₁ positive hscale hhold r).prodMk_nhds
    (unit.prodMk_nhds hscale)

theorem common_first_direction_distinct_phase {ι : Type*} {l : Filter ι}
    {q₁ q₂ hold : ι → ℝ} {c : ℝ} (hc : 0 < c) (hq₁ : Tendsto q₁ l (𝓝 0))
    (positive : ∀ᶠ i in l, 0 < q₁ i) (hq₂ : ∀ᶠ i in l, q₂ i ≠ 0)
    (hscale : Tendsto (fun i ↦ q₂ i / q₁ i) l (𝓝 0))
    (hhold : Tendsto hold l (𝓝 c)) :
    Tendsto (fun i ↦ (launch (q₁ i) (q₂ i) (hold i) (1 / 4) / q₁ i,
      q₁ i / q₁ i, q₂ i / q₁ i)) l (𝓝 (-c, 1, 0)) ∧
      Tendsto (fun i ↦ (launch (q₁ i) (q₂ i) (hold i) (3 / 4) / q₁ i,
        q₁ i / q₁ i, q₂ i / q₁ i)) l (𝓝 (-c, 1, 0)) ∧
      Tendsto (fun i ↦ (launch (q₁ i) (q₂ i) (hold i) (3 / 4) -
        launch (q₁ i) (q₂ i) (hold i) (1 / 4)) / q₂ i) l (𝓝 (-(1 / 2 : ℝ))) := by
  refine ⟨normalized_first_direction hc hq₁ positive hscale hhold (1 / 4),
    normalized_first_direction hc hq₁ positive hscale hhold (3 / 4), ?_⟩
  simpa only [show (1 / 4 : ℝ) - 3 / 4 = -(1 / 2 : ℝ) by norm_num] using
    launch_gap_at_second_scale hq₁ hq₂ hhold (1 / 4) (3 / 4)

/-- Linear launch with the actual first-panel clock. -/
def linearLaunch (q₁ q₂ hold r : ℝ) : ℝ := -(q₁ * hold) - r * q₂

private def quadraticRemainder (x : ℝ) : ℝ := Real.exp x - (1 + x + x ^ 2 / 2)

private theorem quadratic_remainder_isLittleO :
    quadraticRemainder =o[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
  have expansion : (fun x : ℝ ↦ Real.exp x -
      ∑ n ∈ Finset.range (2 + 1), x ^ n / (n.factorial : ℝ)) =
      quadraticRemainder := by
    funext x
    norm_num [Finset.sum_range_succ, Nat.factorial, quadraticRemainder]
  simpa only [expansion] using Real.exp_sub_sum_range_succ_isLittleO_pow 2

private theorem linear_exit_formula {q₁ : ℝ} (hq₁ : q₁ ≠ 0) (q₂ hold r : ℝ) :
    (lowerNormal q₁).evolve (linearLaunch q₁ q₂ hold r) hold =
      (-r * q₂ - (q₁ * hold) ^ 2 / 2 - quadraticRemainder (-(q₁ * hold))) *
        Real.exp (q₁ * hold) := by
  rw [lower_evolve hq₁]
  have cancel : Real.exp (-(q₁ * hold)) * Real.exp (q₁ * hold) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (1 + linearLaunch q₁ q₂ hold r) * Real.exp (q₁ * hold) - 1 =
        (1 + linearLaunch q₁ q₂ hold r - Real.exp (-(q₁ * hold))) *
          Real.exp (q₁ * hold) := by rw [sub_mul, cancel]
    _ = (-r * q₂ - (q₁ * hold) ^ 2 / 2 - quadraticRemainder (-(q₁ * hold))) *
          Real.exp (q₁ * hold) := by
      unfold linearLaunch quadraticRemainder
      ring

/-- The clock-corrected linear launch loses c²/2 at the second scale. -/
theorem linear_first_exit_scaled_limit {ι : Type*} {l : Filter ι} {q₁ q₂ hold : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hq₁ : Tendsto q₁ l (𝓝 0))
    (positive₁ : ∀ᶠ i in l, 0 < q₁ i) (positive₂ : ∀ᶠ i in l, 0 < q₂ i)
    (hquadratic : Tendsto (fun i ↦ q₂ i / q₁ i ^ 2) l (𝓝 1))
    (hhold : Tendsto hold l (𝓝 c)) (r : ℝ) :
    Tendsto (fun i ↦
      (lowerNormal (q₁ i)).evolve (linearLaunch (q₁ i) (q₂ i) (hold i) r) (hold i) / q₂ i)
      l (𝓝 (-r - c ^ 2 / 2)) := by
  let x : ι → ℝ := fun i ↦ q₁ i * hold i
  let scale : ι → ℝ := fun i ↦ hold i ^ 2 / (q₂ i / q₁ i ^ 2)
  have hx : Tendsto x l (𝓝 0) := by
    simpa only [x, zero_mul] using hq₁.mul hhold
  have hscale : Tendsto scale l (𝓝 (c ^ 2)) := by
    change Tendsto ((fun i ↦ hold i ^ 2) / (fun i ↦ q₂ i / q₁ i ^ 2)) l (𝓝 (c ^ 2))
    simpa only [div_one] using (hhold.pow 2).div hquadratic one_ne_zero
  have he : Tendsto (fun i ↦ Real.exp (x i)) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hx
  have positiveHold : ∀ᶠ i in l, 0 < hold i := hhold.eventually (eventually_gt_nhds hc)
  have hxNeg : Tendsto (fun i ↦ -(x i)) l (𝓝 0) := by simpa only [neg_zero] using hx.neg
  have hrem := quadratic_remainder_isLittleO.tendsto_div_nhds_zero.comp hxNeg
  have hprod : Tendsto (fun i ↦
      (quadraticRemainder (-(x i)) / (-(x i)) ^ 2) * scale i) l (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using hrem.mul hscale
  have hscaledRem : Tendsto (fun i ↦ quadraticRemainder (-(x i)) / q₂ i) l (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [positive₁, positive₂, positiveHold] with i h₁ h₂ hh
    dsimp only [x, scale]
    generalize quadraticRemainder (-(q₁ i * hold i)) = remainder
    field_simp [h₁.ne', h₂.ne', hh.ne']
  have hOffset : Tendsto (fun i ↦ -r - scale i / 2 - quadraticRemainder (-(x i)) / q₂ i)
      l (𝓝 (-r - c ^ 2 / 2)) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := -r)).sub (hscale.div_const 2)).sub hscaledRem
  have bound : Tendsto (fun i ↦
      (-r - scale i / 2 - quadraticRemainder (-(x i)) / q₂ i) * Real.exp (x i))
      l (𝓝 (-r - c ^ 2 / 2)) := by
    simpa only [mul_one] using hOffset.mul he
  apply bound.congr'
  filter_upwards [positive₁, positive₂] with i h₁ h₂
  rw [linear_exit_formula h₁.ne']
  dsimp only [x, scale]
  generalize quadraticRemainder (-(q₁ i * hold i)) = remainder
  field_simp [h₁.ne', h₂.ne']

end

end Navier.TwoScaleCrossings
