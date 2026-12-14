import Navier.Endpoint.FirstReach
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-! Exact four-cell fixtures for first reach. -/

namespace Navier.Endpoint.FirstReachRegressions

set_option autoImplicit false

open Aeneas Aeneas.Std Navier.SourceProofs
open FirstReach Set

noncomputable section

private def unitRate : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem unitRate_decode : decode unitRate.val = 1 := by
  norm_num [decode, unitRate, Word.magnitude, Word.exponent, Word.fraction]

abbrev symmetricRing : Ring := ⟨4, by decide, by decide, unitRate, unitRate⟩

def slowMode : State symmetricRing := ![1, 0, -1, 0]
private def fastMode : State symmetricRing := ![1, -1, 1, -1]

private theorem vector_third (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
private theorem vector_last (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

private theorem generator_action (field : State symmetricRing) :
    symmetricRing.generator field =
      ![field 3 + field 1 - 2 * field 0, field 0 + field 2 - 2 * field 1,
        field 1 + field 3 - 2 * field 2, field 2 + field 0 - 2 * field 3] := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, symmetricRing, unitRate_decode,
      finRotate_symm_apply] <;> rfl

private theorem generator_slowMode : symmetricRing.generator slowMode = (-2 : ℝ) • slowMode := by
  rw [generator_action]
  ext i
  fin_cases i <;>
    norm_num [slowMode, Pi.smul_apply, smul_eq_mul, vector_third, vector_last]

private theorem generator_fastMode : symmetricRing.generator fastMode = (-4 : ℝ) • fastMode := by
  rw [generator_action]
  ext i
  fin_cases i <;>
    norm_num [fastMode, Pi.smul_apply, smul_eq_mul, vector_third, vector_last]

private theorem exponential_on_mode {ring : Ring} (operator : State ring →L[ℝ] State ring)
    (mode : State ring) (rate : ℝ) (eigen : operator mode = rate • mode) :
    NormedSpace.exp operator mode = Real.exp rate • mode := by
  have powers (k : ℕ) : (operator ^ k) mode = rate ^ k • mode := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, eigen, smul_smul, pow_succ]
  let evaluate := ContinuousLinearMap.apply ℝ (State ring) mode
  have scalar := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) rate).smul_const mode
  rw [NormedSpace.exp_eq_tsum ℝ]
  change evaluate (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • operator ^ k) = _
  rw [evaluate.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator)]
  simpa only [evaluate, ContinuousLinearMap.apply_apply, smul_apply,
    powers, smul_smul, smul_eq_mul, Real.exp_eq_exp_ℝ] using scalar.tsum_eq

private theorem endpoint_mode (time : ℝ) (mode : State symmetricRing) (rate : ℝ)
    (eigen : symmetricRing.generator mode = rate • mode) :
    symmetricRing.endpoint time mode = Real.exp (time * rate) • mode := by
  apply exponential_on_mode
  rw [smul_apply, eigen, smul_smul]

theorem slowMode_endpoint (time : ℝ) :
    symmetricRing.endpoint time slowMode = Real.exp (-2 * time) • slowMode := by
  rw [endpoint_mode time _ _ generator_slowMode, mul_comm time (-2)]

private def modalSource (slow fast : ℝ) : State symmetricRing :=
  (fun _ => 3) + slow • slowMode - fast • fastMode

def guard : State symmetricRing → ℝ → ℝ := cellGuard symmetricRing 0 (13 / 4)

private theorem modal_guard (slow fast time : ℝ) :
    guard (modalSource slow fast) time =
      -1 / 4 + slow * Real.exp (-2 * time) - fast * (Real.exp (-2 * time)) ^ 2 := by
  have endpoint : symmetricRing.endpoint time (modalSource slow fast) =
      (fun _ => 3) + slow • (Real.exp (time * -2) • slowMode) -
        fast • (Real.exp (time * -4) • fastMode) := by
    simp only [modalSource, Ring.endpoint, map_sub, map_add, map_smul]
    change symmetricRing.endpoint time (fun _ => 3) +
      slow • symmetricRing.endpoint time slowMode - fast • symmetricRing.endpoint time fastMode = _
    rw [symmetricRing.endpoint_constant, endpoint_mode time _ _ generator_slowMode,
      endpoint_mode time _ _ generator_fastMode]
  have square : Real.exp (time * -4) = (Real.exp (-2 * time)) ^ 2 := by
    rw [show time * -4 = -2 * time + -2 * time by ring, Real.exp_add, pow_two]
  rw [guard, cellGuard, endpoint, square, show time * -2 = -2 * time by ring]
  simp only [slowMode, fastMode, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, mul_one]
  ring

inductive Member where
  | a
  | b

def source : Member → State symmetricRing
  | .a => modalSource (11 / 16) (15 / 32)
  | .b => modalSource (65 / 64) 1

def retained : Set (State symmetricRing) := range source

theorem source_values :
    source .a = ![103 / 32, 111 / 32, 59 / 32, 111 / 32] ∧
      source .b = ![193 / 64, 256 / 64, 63 / 64, 256 / 64] := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [source, modalSource, slowMode, fastMode, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, vector_last, Matrix.vecHead, Matrix.vecTail]

theorem positive_equal_total (member : Member) :
    (∀ i, 0 < source member i) ∧ (∑ i, source member i) = 12 := by
  cases member with
  | a =>
      rw [source_values.1]
      exact ⟨by intro i; fin_cases i <;> norm_num [vector_last], by norm_num [Fin.sum_univ_succ]⟩
  | b =>
      rw [source_values.2]
      exact ⟨by intro i; fin_cases i <;> norm_num [vector_last], by norm_num [Fin.sum_univ_succ]⟩

def qA (z : ℝ) : ℝ := -1 / 4 + 11 * z / 16 - 15 * z ^ 2 / 32
def qB (z : ℝ) : ℝ := -1 / 4 + 65 * z / 64 - z ^ 2

theorem guard_a (time : ℝ) : guard (source .a) time = qA (Real.exp (-2 * time)) := by
  rw [source, modal_guard, qA]
  ring

theorem guard_b (time : ℝ) : guard (source .b) time = qB (Real.exp (-2 * time)) := by
  rw [source, modal_guard, qB]
  ring

private theorem qA_le_gap {z : ℝ} (left : z ≤ 21 / 34) : qA z ≤ -155 / 36992 := by
  have product : 0 ≤ (21 / 34 - z) * (11 / 16 - (15 / 32) * (z + 21 / 34)) :=
    mul_nonneg (sub_nonneg.mpr left) (by linarith)
  dsimp [qA]
  nlinarith only [product]

private theorem qB_le_gap {z : ℝ} (right : 21 / 34 ≤ z) : qB z ≤ -155 / 36992 := by
  have product : 0 ≤ (z - 21 / 34) * (z + 21 / 34 - 65 / 64) :=
    mul_nonneg (sub_nonneg.mpr right) (by linarith)
  dsimp [qB]
  nlinarith only [product]

theorem pointwise_gap (time : ℝ) :
    min (guard (source .a) time) (guard (source .b) time) ≤ -155 / 36992 := by
  rw [guard_a, guard_b]
  rcases le_total (Real.exp (-2 * time)) (21 / 34) with left | right
  · exact (min_le_left ..).trans (qA_le_gap left)
  · exact (min_le_right ..).trans (qB_le_gap right)

/-- No real time works for both states, so no eligibility rule can supply a common cut. -/
theorem no_common_cut (eligible : ℝ → Prop) :
    ¬∃ time, CommonCut eligible guard retained time := by
  rintro ⟨time, cut⟩
  have gap := pointwise_gap time
  have left := cut.nonnegative (source .a) (mem_range_self _)
  have right := cut.nonnegative (source .b) (mem_range_self _)
  have nonnegative := le_min left right
  linarith only [gap, nonnegative]

private def timeFor (z : ℝ) : ℝ := -Real.log z / 2

private theorem exp_at_timeFor {z : ℝ} (positive : 0 < z) :
    Real.exp (-2 * timeFor z) = z := by
  rw [show -2 * timeFor z = Real.log z by unfold timeFor; ring, Real.exp_log positive]

private theorem timeFor_mem_half {z : ℝ} (half : 1 / 2 ≤ z) (one : z ≤ 1) :
    timeFor z ∈ Icc 0 (1 / 2) := by
  have positive : 0 < z := by linarith
  have expOne : (2 : ℝ) < Real.exp 1 := by
    have bound := Real.add_one_lt_exp (x := 1) (by norm_num)
    norm_num at bound
    exact bound
  have expNegOne : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) expOne
  have logLow := (Real.lt_log_iff_exp_lt positive).mpr (expNegOne.trans_le half)
  have logHigh := Real.log_nonpos positive.le one
  exact ⟨by unfold timeFor; linarith, by unfold timeFor; linarith⟩

theorem individual_early_positive : ∀ field ∈ retained,
    ∃ time ∈ Icc 0 (1 / 2), 1 / 480 ≤ guard field time := by
  rintro field ⟨member, rfl⟩
  cases member with
  | a =>
      refine ⟨timeFor (11 / 15), timeFor_mem_half (by norm_num) (by norm_num), ?_⟩
      rw [guard_a, exp_at_timeFor (by norm_num)]
      norm_num [qA]
  | b =>
      refine ⟨timeFor (65 / 128), timeFor_mem_half (by norm_num) (by norm_num), ?_⟩
      rw [guard_b, exp_at_timeFor (by norm_num)]
      norm_num [qB]

theorem individual_peak_bounds (time : ℝ) :
    guard (source .a) time ≤ 1 / 480 ∧ guard (source .b) time ≤ 129 / 16384 := by
  rw [guard_a, guard_b, qA, qB]
  constructor
  · nlinarith only [sq_nonneg (Real.exp (-2 * time) - 11 / 15)]
  · nlinarith only [sq_nonneg (Real.exp (-2 * time) - 65 / 128)]

theorem pointwise_gap_attained :
    ∃ time ∈ Icc 0 (1 / 2), min (guard (source .a) time) (guard (source .b) time) = -155 / 36992 := by
  refine ⟨timeFor (21 / 34), timeFor_mem_half (by norm_num) (by norm_num), ?_⟩
  rw [guard_a, guard_b, exp_at_timeFor (by norm_num)]
  norm_num [qA, qB]

private theorem early_negative (member : Member) {time : ℝ} (early : time ≤ 1 / 16) :
    guard (source member) time < 0 := by
  have expLow : 7 / 8 < Real.exp (-2 * time) := by
    calc
      7 / 8 = -(1 / 8 : ℝ) + 1 := by norm_num
      _ < Real.exp (-(1 / 8 : ℝ)) := Real.add_one_lt_exp (by norm_num)
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  cases member with
  | a =>
      rw [guard_a, qA]
      have factors : 0 < (Real.exp (-2 * time) - 2 / 3) * (Real.exp (-2 * time) - 4 / 5) :=
        mul_pos (by linarith) (by linarith)
      nlinarith only [factors]
  | b =>
      rw [guard_b]
      exact (qB_le_gap (by linarith)).trans_lt (by norm_num)

private theorem family_prefix : StrictlyBelowOn guard retained 0 (1 / 16) := by
  have cover : ContiguousCover 0 (1 / 16) [(0, 1 / 32), (1 / 32, 1 / 16)] :=
    .cons (by norm_num) (.cons (by norm_num) (.point _))
  refine cover.strictlyBelowOn (by rintro _ ⟨member, rfl⟩; exact early_negative member (by norm_num)) ?_
  intro piece inList
  rcases (show piece = (0, 1 / 32) ∨ piece = (1 / 32, 1 / 16) by simpa using inList)
    with rfl | rfl
  · rintro _ ⟨member, rfl⟩ time within
    exact early_negative member (within.2.trans (by norm_num))
  · rintro _ ⟨member, rfl⟩ time within
    exact early_negative member within.2

/-- Both initial states attain a first reach in the bracket despite the strictly negative
pointwise lower envelope. -/
theorem individual_first_reaches : ∀ field ∈ retained,
    ∃ time ∈ Ioc (1 / 16) (1 / 2), IsFirstReach (guard field) 0 time ∧ guard field time = 0 := by
  intro field member
  obtain ⟨hit, available, reached⟩ := individual_early_positive field member
  have afterLower : 1 / 16 < hit := by
    by_contra! early
    exact (family_prefix field member hit ⟨available.1, early⟩).not_ge
      ((show (0 : ℝ) ≤ 1 / 480 by norm_num).trans reached)
  obtain ⟨time, inWindow, first, zero⟩ := firstReach_of_prefix (by norm_num) afterLower
    (cellGuard_continuous symmetricRing 0 (13 / 4) field).continuousOn
    (family_prefix field member) ((by norm_num : (0 : ℝ) ≤ 1 / 480).trans reached)
  exact ⟨time, ⟨inWindow.1, inWindow.2.trans available.2⟩, first, zero⟩

theorem prefix_gap_rejected : ¬ContiguousCover 0 3 [(0, 1), (2, 3)] := by
  intro cover
  obtain ⟨piece, inList, inside⟩ := cover.covers (t := 3 / 2) (by constructor <;> norm_num)
  rcases (show piece = (0, 1) ∨ piece = (2, 3) by simpa using inList) with rfl | rfl <;>
    norm_num at inside

def touchSource : State symmetricRing := modalSource 1 1

def touchTime : ℝ := timeFor (1 / 2)

theorem touchSource_values : touchSource = ![3, 4, 1, 4] := by
  ext cell
  fin_cases cell <;>
    norm_num [touchSource, modalSource, slowMode, fastMode, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vector_third, vector_last, Matrix.vecHead, Matrix.vecTail]

theorem touch_guard (time : ℝ) :
    guard touchSource time = -(Real.exp (-2 * time) - 1 / 2) ^ 2 := by
  rw [touchSource, modal_guard]
  ring

private theorem exp_at_touchTime : Real.exp (-2 * touchTime) = 1 / 2 :=
  exp_at_timeFor (by norm_num)

theorem touch_isolated (time : ℝ) : 0 ≤ guard touchSource time ↔ time = touchTime := by
  rw [touch_guard]
  constructor
  · intro nonnegative
    have atHalf : Real.exp (-2 * time) = 1 / 2 := by
      by_contra unequal
      have square := sq_pos_of_ne_zero (sub_ne_zero.mpr unequal)
      linarith only [nonnegative, square]
    rw [← exp_at_touchTime, Real.exp_eq_exp] at atHalf
    linarith only [atHalf]
  · rintro rfl
    rw [exp_at_touchTime]
    norm_num

theorem touch_first_reach : touchTime ∈ Icc 0 (1 / 2) ∧
    IsFirstReach (guard touchSource) 0 touchTime ∧ deriv (guard touchSource) touchTime = 0 := by
  have inWindow : touchTime ∈ Icc 0 (1 / 2) := timeFor_mem_half le_rfl (by norm_num)
  have first : IsFirstReach (guard touchSource) 0 touchTime :=
    ⟨inWindow.1, (touch_isolated _).mpr rfl,
      fun t earlier => lt_of_not_ge fun hit => earlier.2.ne ((touch_isolated t).mp hit)⟩
  have exponential : HasDerivAt (fun t : ℝ => Real.exp (-2 * t))
      (Real.exp (-2 * touchTime) * (-2)) touchTime := by
    simpa only [mul_one] using ((hasDerivAt_id' touchTime).const_mul (-2 : ℝ)).exp
  have tangent : HasDerivAt (fun t => -(Real.exp (-2 * t) - 1 / 2) ^ 2) 0 touchTime := by
    have atTouch := ((exponential.sub_const (1 / 2)).fun_pow 2).fun_neg
    have coefficient : -((2 : ℕ) * ((1 / 2 : ℝ) - 1 / 2) ^ ((2 : ℕ) - 1) * (1 / 2 * -2)) =
        (0 : ℝ) := by norm_num
    simpa only [exp_at_touchTime, coefficient] using atTouch
  have derivative : deriv (guard touchSource) touchTime = 0 := by
    rw [funext touch_guard]
    exact tangent.deriv
  exact ⟨inWindow, first, derivative⟩

theorem touch_has_no_rising_first_reach :
    ¬∃ time, IsFirstReach (guard touchSource) 0 time ∧ 0 < deriv (guard touchSource) time := by
  rintro ⟨time, first, rises⟩
  rw [first.unique touch_first_reach.2.1, touch_first_reach.2.2] at rises
  exact (lt_irrefl _ rises)

end
end Navier.Endpoint.FirstReachRegressions

/-- info: 'Navier.Endpoint.FirstReachRegressions.individual_first_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReachRegressions.individual_first_reaches

/-- info: 'Navier.Endpoint.FirstReachRegressions.no_common_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReachRegressions.no_common_cut

/-- info: 'Navier.Endpoint.FirstReachRegressions.touch_has_no_rising_first_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReachRegressions.touch_has_no_rising_first_reach

/-- info: 'Navier.Endpoint.FirstReachRegressions.slowMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReachRegressions.slowMode

/-- info: 'Navier.Endpoint.FirstReachRegressions.slowMode_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReachRegressions.slowMode_endpoint

/-- info: 'Navier.Endpoint.FirstReachRegressions.touchSource_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReachRegressions.touchSource_values
