import Max.Whitney.WhitneyReturnEasyBounds
import Max.Whitney.WhitneyStrictRational
import Max.Whitney.WhitneyTwoRunSharp

/-! # The exact terminal gain over every finite square-fan return -/

namespace Max.WhitneyTerminalGain

open WhitneyReturnRuns
open WhitneyReturnFanTransfer (Coord state transfer transfer_self)
open WhitneyReturnFanCover (centerMetric centerRead centerMetric_psd physicalReturn replay_on_fields
  runWord run_on_fields)
open WhitneyFiniteReturnControls (etaSq etaSq_value)
open WhitneyFiniteReturnCover (endpointSlack endpointSlack_psd_iff)
open WhitneySharpReturn (sharpGain sharpGain_exceeds_synchronized)
open WhitneyFanGeometry (read)
open RemeshingProjectionCycle (loss loss_nonnegative wordMap word_loss)
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem covered_runs {p : Peripheral} (r : Runs p) :
    (endpointSlack centerMetric centerRead ((sharpGain * etaSq : ℚ) : ℝ)
      LinearMap.id (r.linearReturn transfer)).IsPosSemidef := by
  by_cases hzero : r.switches = 0
  · exact WhitneyReturnEasyBounds.zero_switch_psd r hzero
  by_cases hone : r.switches = 1
  · exact WhitneyTwoRunSharp.one_switch_psd r hone
  by_cases hlong : 10 ≤ r.switches
  · exact WhitneyReturnEasyBounds.ten_switch_psd r hlong
  apply (endpointSlack_psd_iff centerMetric_psd.isSymm _).mpr
  intro x
  simp only [RemeshingSignedReturn.defect_apply, RemeshingSignedReturn.lossForm_apply,
    LinearMap.id_apply]
  have h := WhitneyStrictRational.gain_bound r (by omega) (by omega) x
  have gain_lt : (23 / 20 - 1 / 2048 : ℝ) < (sharpGain : ℝ) :=
    (show (23 / 20 - 1 / 2048 : ℝ) < ((12033 / 10285 : ℚ) : ℝ) by norm_num).trans
      (by exact_mod_cast sharpGain_exceeds_synchronized.2)
  have numeric : ((23 / 20 - 1 / 2048) * (187 / 4788) : ℝ) ≤ (↑(sharpGain * etaSq) : ℝ) := by
    rw [Rat.cast_mul, etaSq_value]
    push_cast
    exact mul_le_mul_of_nonneg_right gain_lt.le (by norm_num)
  have loss_ge : 0 ≤ centerMetric x x -
      centerMetric (r.linearReturn transfer x) (r.linearReturn transfer x) := by
    have nonneg := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative (runWord r) (state .center x))
    rw [word_loss, run_on_fields] at nonneg
    simpa only [centerMetric, LinearMap.BilinForm.comp_apply, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq] using nonneg
  exact h.trans (mul_le_mul_of_nonneg_right numeric loss_ge)

/-- The normalized coefficient bounds every raw finite visit list, including
empty returns and repeated consecutive labels. -/
def Admits (k : ℝ) : Prop :=
  ∀ (interior : List Visit) (x : Coord .center),
    let W := physicalReturn interior
    let y := state .center x
    ⟪read, wordMap W y - y⟫_ℝ ^ 2 ≤ k * (etaSq : ℝ) * (2 * loss W y)

theorem sharpGain_isLeast : IsLeast {k : ℝ | Admits k} (sharpGain : ℝ) := by
  constructor
  · intro interior x
    obtain ⟨W, replay, certified⟩ := replay_psd_of_runs transfer transfer_self
      (fun _ r => covered_runs r) interior
    have h := ((endpointSlack_psd_iff centerMetric_psd.isSymm W).mp certified) x
    have endpoint : state .center (W x) = wordMap (physicalReturn interior) (state .center x) := by
      rw [replay_on_fields, congrFun replay x]
    simp only [RemeshingSignedReturn.defect_apply, RemeshingSignedReturn.lossForm_apply,
      LinearMap.id_apply, centerRead, centerMetric, LinearMap.comp_apply,
      LinearMap.BilinForm.comp_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
      Rat.cast_mul, endpoint] at h
    dsimp only
    rwa [word_loss, inner_sub_right]
  · intro k h
    apply WhitneyTwoRunSharp.sharpGain_isLeast.2
    intro p b n₁ n₃ x
    let r := WhitneyTwoRunSharp.runs p b n₁ n₃
    have physical := h (.outer p :: r.visits) x
    change ⟪read, wordMap (runWord r) (state .center x) - state .center x⟫_ℝ ^ 2 ≤
      k * (etaSq : ℝ) * (2 * loss (runWord r) (state .center x)) at physical
    rw [word_loss, run_on_fields, inner_sub_right] at physical
    simpa only [centerRead, centerMetric, LinearMap.comp_apply, LinearMap.BilinForm.comp_apply,
      innerₗ_apply_apply, real_inner_self_eq_norm_sq] using physical

private theorem typed_strict {p : Peripheral} (r : Runs p) (x : Coord .center)
    (hpos : 0 < centerMetric x x - centerMetric (r.linearReturn transfer x)
      (r.linearReturn transfer x)) :
    let y := r.linearReturn transfer x
    (centerRead y - centerRead x) ^ 2 <
      ((sharpGain * etaSq : ℚ) : ℝ) * (centerMetric x x - centerMetric y y) := by
  dsimp only
  have eta_pos : (0 : ℝ) < etaSq := by rw [etaSq_value]; norm_num
  have sharp_gt : (12033 / 10285 : ℝ) < sharpGain := by
    have cast : (((12033 / 10285 : ℚ) : ℝ)) < (sharpGain : ℝ) := by
      exact_mod_cast sharpGain_exceeds_synchronized.2
    norm_num at cast ⊢
    exact cast
  have smaller {k : ℝ} (hk : k < sharpGain) :
      k * (etaSq : ℝ) * (centerMetric x x -
        centerMetric (r.linearReturn transfer x) (r.linearReturn transfer x)) <
      ((sharpGain * etaSq : ℚ) : ℝ) * (centerMetric x x -
        centerMetric (r.linearReturn transfer x) (r.linearReturn transfer x)) := by
    rw [Rat.cast_mul]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk eta_pos) hpos
  by_cases hzero : r.switches = 0
  · exact (WhitneyReturnEasyBounds.zero_switch_gain r hzero x).trans_lt
      (by simpa only [one_mul] using smaller ((by norm_num : (1 : ℝ) < 12033 / 10285).trans sharp_gt))
  by_cases hone : r.switches = 1
  · obtain ⟨b, n₁, n₃, rfl⟩ := (WhitneyTwoRunSharp.one_switch_iff r).mp hone
    exact WhitneyTwoRunSharp.run_strict p b n₁ n₃ x (by
      intro hx
      subst x
      simp at hpos)
  by_cases hlong : 10 ≤ r.switches
  · exact (WhitneyReturnEasyBounds.ten_switch_gain r hlong x).trans_lt (smaller sharp_gt)
  have gain_lt : (23 / 20 - 1 / 2048 : ℝ) < sharpGain :=
    (by norm_num : (23 / 20 - 1 / 2048 : ℝ) < 12033 / 10285).trans sharp_gt
  have mid := WhitneyStrictRational.gain_bound r (by omega) (by omega) x
  rw [← show (etaSq : ℝ) = 187 / 4788 by rw [etaSq_value]; norm_num] at mid
  exact mid.trans_lt (smaller gain_lt)

/-- The sharp bound is strict at every finite return with positive loss. -/
theorem strict_of_positive_loss (interior : List Visit) (x : Coord .center)
    (positive : 0 < loss (physicalReturn interior) (state .center x)) :
    ⟪read, wordMap (physicalReturn interior) (state .center x) - state .center x⟫_ℝ ^ 2 <
      ((sharpGain * etaSq : ℚ) : ℝ) * (2 * loss (physicalReturn interior) (state .center x)) := by
  have hself (v : Visit) (y : Coord v) : transfer.toTransfer v v y = y := by
    change transfer v v y = y
    rw [transfer_self]
    rfl
  rcases (replay_iff_runs transfer.toTransfer hself _).mp ⟨interior, rfl⟩ with
    ident | ⟨p, r, replay_eq⟩
  · have hp := mul_pos (by norm_num : (0 : ℝ) < 2) positive
    rw [word_loss, replay_on_fields, ident, id_eq, sub_self] at hp
    exact (lt_irrefl _ hp).elim
  · have endpoint :
        wordMap (physicalReturn interior) (state .center x) =
          state .center (r.linearReturn transfer x) := by
      rw [replay_on_fields, congrFun replay_eq x, r.linearReturn_apply]
      rfl
    rw [word_loss, endpoint, inner_sub_right]
    have hpos : 0 < centerMetric x x -
        centerMetric (r.linearReturn transfer x) (r.linearReturn transfer x) := by
      have hp := mul_pos (by norm_num : (0 : ℝ) < 2) positive
      rw [word_loss, endpoint] at hp
      simpa only [centerMetric, LinearMap.BilinForm.comp_apply, innerₗ_apply_apply,
        real_inner_self_eq_norm_sq] using hp
    simpa only [centerRead, centerMetric, LinearMap.comp_apply, LinearMap.BilinForm.comp_apply,
      innerₗ_apply_apply, real_inner_self_eq_norm_sq] using typed_strict r x hpos

end

end Max.WhitneyTerminalGain

/-- info: 'Max.WhitneyTerminalGain.sharpGain_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTerminalGain.sharpGain_isLeast

/-- info: 'Max.WhitneyTerminalGain.strict_of_positive_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTerminalGain.strict_of_positive_loss
