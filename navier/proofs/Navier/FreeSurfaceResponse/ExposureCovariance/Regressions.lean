import Navier.FreeSurfaceResponse.ExposureCovariance.Complete
import Navier.FreeSurfaceResponse.ExposureCovariance.Ranges
import Navier.Semantics.FreeSurfaceExposureCovarianceRegressions

/-! Kernel-level witnesses as model evaluations. Each arithmetic shortcut of the model returns a
wrong verdict on an exact witness where the model does not; the S7 box accepts at the
tolerance; extreme admitted words evaluate; the refusal classes are drawn; the refusal is
incomplete exactly off the complete classes, at `v_hi > 0` and `t_hi > 0`; and the kernel's
named test instances evaluate as the kernel asserts. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance.Regressions

open Navier.FreeSurfaceResponse.ExposureCovariance
open Navier.Semantics.FreeSurfaceExposureCovariance (Admissible Weights)
open Navier.Semantics.FreeSurfaceExposureCovarianceRegressions (U2 U2_mean)

set_option autoImplicit false

noncomputable section

/-! ### Shortcut variants -/

/-- `moment_stage` with the two re-rounding shifts as parameters. -/
def moment_stage_with (down up : ℤ → ℕ → ℤ) (witness : MomentEvidence) :
    Except ExposureRefusal Stage :=
  let q := witness.fractional_bits
  let scale : ℤ := (1 : ℤ) <<< q
  let b := widen witness.omitted_mean
  let means := product (widen witness.retained_mean) b
  let spread := square b
  let cross := widen witness.cross
  let second := widen witness.omitted_square
  let m := (cross.1 * scale - means.2, cross.2 * scale - means.1)
  let t_high := second.2 * scale - spread.1
  if t_high < 0 then .error (.Inconsistent .OmittedVariance)
  else if t_high = 0 then
    let pinned := product (widen witness.retained_mean) (nearest_zero b, nearest_zero b)
    if pinned.2 < cross.1 * scale ∨ pinned.1 > cross.2 * scale then
      .error (.Inconsistent .CauchySchwarz)
    else .ok ⟨(0, 0), (0, 0)⟩
  else
    let constant : Bool := witness.retained_variance_upper == some 0
    if (constant && !constant_retained_admits witness scale) = true then
      .error (.Inconsistent .CauchySchwarz)
    else
      let m := if constant = true then (0, 0) else (down m.1 q, up m.2 q)
      let t_low := larger (second.1 * scale - spread.2) 0
      .ok ⟨m, (down t_low q, up t_high q)⟩

theorem moment_stage_eq_with : moment_stage = moment_stage_with floor_shift ceil_shift := rfl

/-- Round to nearest. -/
def nearest_shift (x : ℤ) (q : ℕ) : ℤ := (x + ((1 : ℤ) <<< q >>> 1)) >>> q

/-- Rust `/`, which truncates toward zero, in place of the floor shift. -/
def truncated_shift (x : ℤ) (q : ℕ) : ℤ := Int.tdiv x ((1 : ℤ) <<< q)

/-! ### Nearest rounding -/

def nearestWitness : MomentEvidence := ⟨4, (0, 0), (3, 3), (0, 0), (1, 1), none⟩

theorem nearest_model : interval (.Moments nearestWitness) = .ok (0, 1) := rfl

theorem nearest_variant :
    (do let stage ← moment_stage_with nearest_shift nearest_shift nearestWitness
        pure (independent stage) : Except ExposureRefusal (ℤ × ℤ)) = .ok (0, 0) := rfl

/-- Weights `(7/16, 9/16)` on `s = (0, 1/3)`: `E s = 3/16`, `E[s^2] = 1/16`, `t = 7/256`. -/
def nearestSpace : Weights (Fin 2) where
  p := ![7 / 16, 9 / 16]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

theorem nearest_rounding_is_not_outward :
    verdict 0 1 0 = .Unresolved ∧ verdict 0 0 0 = .Accept ∧
      nearestWitness.Encloses 0 (nearestSpace.mean ![0, 1 / 3])
        0 (nearestSpace.mean fun i => ![0, 1 / 3] i ^ 2) 0 ∧
      exposureChange 0 (nearestSpace.mean ![0, 1 / 3]) 0
        (nearestSpace.mean fun i => ![0, 1 / 3] i ^ 2) = 7 / 256 := by
  have hs : nearestSpace.mean ![0, 1 / 3] = 3 / 16 := by
    norm_num [Weights.mean, nearestSpace, Fin.sum_univ_two]
  have hss : nearestSpace.mean (fun i => ![(0 : ℝ), 1 / 3] i ^ 2) = 1 / 16 := by
    norm_num [Weights.mean, nearestSpace, Fin.sum_univ_two]
  rw [hs, hss]
  refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, fun _ h => by simp [nearestWitness] at h⟩, ?_⟩ <;>
    norm_num [InWords, nearestWitness, exposureChange]

/-! ### Truncating division -/

def truncationWitness : MomentEvidence := ⟨4, (1, 1), (1, 1), (-1, -1), (0, 1), some 16⟩

theorem truncation_model : interval (.Moments truncationWitness) = .ok (-4, -1) := rfl

theorem truncation_variant :
    (do let stage ← moment_stage_with truncated_shift ceil_shift truncationWitness
        joint stage 16 : Except ExposureRefusal (ℤ × ℤ)) = .ok (-2, -1) := rfl

def truncRetained : Fin 2 → ℝ := ![-15 / 16, 17 / 16]

def truncOmitted : Fin 2 → ℝ := ![33 / 256, -1 / 256]

theorem truncation_is_not_floor :
    verdict (-4) (-1) 2 = .Unresolved ∧ verdict (-2) (-1) 2 = .Accept ∧
      truncationWitness.Encloses (U2.mean truncRetained) (U2.mean truncOmitted)
        (U2.mean fun i => truncRetained i * truncOmitted i) (U2.mean fun i => truncOmitted i ^ 2)
        (U2.cov truncRetained truncRetained) ∧
      exposureChange (U2.mean truncRetained) (U2.mean truncOmitted)
        (U2.mean fun i => truncRetained i * truncOmitted i)
        (U2.mean fun i => truncOmitted i ^ 2) = -8415 / 65536 ∧
      (2 : ℝ) / 2 ^ 4 < 8415 / 65536 := by
  refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, fun u h => ?_⟩, ?_, by norm_num⟩
  · norm_num [InWords, truncationWitness, U2_mean, truncRetained]
  · norm_num [InWords, truncationWitness, U2_mean, truncOmitted]
  · norm_num [InWords, truncationWitness, U2_mean, truncRetained, truncOmitted]
  · norm_num [InWords, truncationWitness, U2_mean, truncOmitted]
  · simp only [truncationWitness, Option.some.injEq] at h
    subst h
    norm_num [Weights.cov, U2_mean, truncRetained, truncationWitness]
  · norm_num [exposureChange, U2_mean, truncRetained, truncOmitted]

/-! ### Unsigned square comparison -/

/-- The ball acceptance test with the sign check `t_hi ≤ eps` dropped. -/
def ball_accept_unsigned (v t_high tolerance : ℤ) : Prop := 4 * v * t_high ≤ (tolerance - t_high) ^ 2

def unsignedBall : BallEvidence := ⟨2, 1, 16⟩

theorem unsigned_model : interval (.Ball unsignedBall) = .ok (-1, 24) := rfl

/-- `v = 1/4`, `t = 4`, `m = 1` is `s = 4 r` with `r = (-1/2, 1/2)`; `ΔV = 6 > 1`. -/
theorem unsigned_square_is_unsound :
    ball_accept_unsigned 1 16 4 ∧ verdict (-1) 24 4 = .Unresolved ∧
      Admissible (1 / 4) 4 1 ∧ unsignedBall.Encloses (1 / 4) 4 ∧
      (4 : ℝ) / 2 ^ 2 < |2 * 1 + 4| := by
  refine ⟨by norm_num [ball_accept_unsigned], rfl, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num [unsignedBall], by norm_num [unsignedBall]⟩, by norm_num⟩

/-! ### A lower variance bound in the cut -/

def varianceWitness (upper : ℤ) : MomentEvidence := ⟨2, (0, 0), (0, 0), (-4, 4), (4, 4), some upper⟩

theorem variance_upper_model : interval (.Moments (varianceWitness 4)) = .ok (-4, 12) := rfl

theorem variance_lower_variant : interval (.Moments (varianceWitness 1)) = .ok (0, 8) := rfl

def unitField : Fin 2 → ℝ := ![-1, 1]

/-- `r = s = (-1, 1)` has `v = 1`: enclosed with `v_hi = 4/4`, not with the lower `1/4`. -/
theorem lower_variance_cut_is_unsound :
    verdict (-4) 12 8 = .Unresolved ∧ verdict 0 8 8 = .Accept ∧
      (varianceWitness 4).Encloses (U2.mean unitField) (U2.mean unitField)
        (U2.mean fun i => unitField i * unitField i) (U2.mean fun i => unitField i ^ 2)
        (U2.cov unitField unitField) ∧
      (1 : ℝ) / 2 ^ 2 < U2.cov unitField unitField ∧
      exposureChange (U2.mean unitField) (U2.mean unitField)
        (U2.mean fun i => unitField i * unitField i) (U2.mean fun i => unitField i ^ 2) = 3 ∧
      (8 : ℝ) / 2 ^ 2 < 3 := by
  refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, fun u h => ?_⟩, ?_, ?_, by norm_num⟩
  · norm_num [InWords, varianceWitness, U2_mean, unitField]
  · norm_num [InWords, varianceWitness, U2_mean, unitField]
  · norm_num [InWords, varianceWitness, U2_mean, unitField]
  · norm_num [InWords, varianceWitness, U2_mean, unitField]
  · simp only [varianceWitness, Option.some.injEq] at h
    subst h
    norm_num [Weights.cov, U2_mean, unitField, varianceWitness]
  · norm_num [Weights.cov, U2_mean, unitField]
  · norm_num [exposureChange, U2_mean, unitField]

/-! ### S7 and the tolerance boundary -/

def jointWitness (upper : Option ℤ) : MomentEvidence := ⟨2, (0, 0), (0, 0), (-2, 0), (0, 1), upper⟩

/-- `[-3/4, 1/4]` at `eps = 3/4` accepts with the lower end on the tolerance. -/
theorem s7_joint_accepts :
    interval (.Moments (jointWitness (some 4))) = .ok (-3, 1) ∧ verdict (-3) 1 3 = .Accept ∧
      interval (.Moments (jointWitness none)) = .ok (-4, 1) ∧ verdict (-4) 1 3 = .Unresolved :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tolerance_boundary :
    verdict (-3) 3 3 = .Accept ∧ verdict (-3) (-3) 3 = .Accept ∧ verdict 3 3 3 = .Accept ∧
      verdict (-4) (-4) 3 = .Violation ∧ verdict 4 4 3 = .Violation ∧
      verdict (-4) (-3) 3 = .Unresolved ∧ verdict 3 4 3 = .Unresolved :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Extreme admitted words -/

def TOP : ℤ := 2 ^ 62 - 1

def unitIdentity : ExposureIdentity Unit Unit Unit Unit Unit Unit := ⟨⟨(), []⟩, (), (), (), ()⟩

def extremeWitness : MomentEvidence := ⟨62, (-TOP, TOP), (-TOP, TOP), (-TOP, TOP), (0, TOP), some TOP⟩

theorem extreme_decide :
    decide ⟨unitIdentity, ⟨62, TOP⟩⟩ ⟨unitIdentity, .Moments extremeWitness⟩ =
      .ok ⟨⟨62, -TOP, 3 * 2 ^ 62 - 3⟩, .Unresolved⟩ := rfl

/-- At `q = 0` without `v_hi` the unclamped `2 m + t` reaches its largest magnitude. -/
theorem extreme_independent :
    interval (.Moments ⟨0, (-TOP, TOP), (-TOP, TOP), (-TOP, TOP), (0, TOP), none⟩) =
      .ok (-42535295865117307923698453892116250624, 42535295865117307928310139910543638527) ∧
      42535295865117307928310139910543638527 < (2 : ℤ) ^ 126 + 2 ^ 62 := ⟨rfl, by norm_num⟩

theorem extreme_ball :
    interval (.Ball ⟨62, TOP, TOP⟩) = .ok (-TOP, 3 * 2 ^ 62 - 3) := rfl

theorem limit_word_refused :
    admit_moments ⟨0, (0, 2 ^ 62), (0, 0), (0, 0), (0, 0), none⟩ = .error (.Range .RetainedMean) ∧
      admit_bits 63 = .error (.Range .FractionalBits) ∧
      admit_tolerance ⟨0, 2 ^ 62⟩ = .error (.Range .Tolerance) := ⟨rfl, rfl, rfl⟩

theorem floor_sqrt_top :
    floor_sqrt (2 ^ 126 - 1) = 2 ^ 63 - 1 ∧ floor_sqrt (2 ^ 124) = 2 ^ 62 ∧
      ceil_sqrt (2 ^ 124) = 2 ^ 62 ∧ ceil_sqrt (2 ^ 124 + 1) = 2 ^ 62 + 1 := ⟨rfl, rfl, rfl, rfl⟩

/-! ### Refusal classes -/

/-- (a) a malformed interval, (b) a negative tolerance, (c) a negative `v_hi` or `B^2`. -/
theorem refuses_visible_classes :
    admit_moments ⟨0, (1, 0), (0, 0), (0, 0), (0, 0), none⟩ = .error (.Malformed .RetainedMean) ∧
      admit_tolerance ⟨0, -1⟩ = .error .NegativeTolerance ∧
      admit_moments ⟨0, (0, 0), (0, 0), (0, 0), (0, 0), some (-1)⟩ =
        .error (.Inconsistent .RetainedVariance) ∧
      admit_ball ⟨0, -1, 0⟩ = .error (.Inconsistent .RetainedVariance) ∧
      admit_ball ⟨0, 0, -1⟩ = .error (.Inconsistent .OmittedVariance) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- (d) `t` empty at exact stage-1 precision: `E r ∈ [-1, 1]`, `E s = 1`, `E[r s] = E[s^2] = 0`. -/
theorem refuses_exact_empty_omitted :
    interval (.Moments ⟨0, (-1, 1), (1, 1), (0, 0), (0, 0), none⟩) =
      .error (.Inconsistent .OmittedVariance) := rfl

/-- (e) does not occur: the rounded `t` words are ordered and nonnegative after admission. -/
theorem rounded_omitted_nonempty {w : MomentEvidence} {stage : Stage} (hw : MomentAdmitted w)
    (h : moment_stage w = .ok stage) : 0 ≤ stage.t.1 ∧ stage.t.1 ≤ stage.t.2 :=
  ⟨(moment_stage_out_fits hw h).2.2.2.1, (moment_stage_out_fits hw h).2.2.2.2.1⟩

/-- (f) Cauchy-Schwarz empty on the rounded stage refuses: a returned interval comes with a real
point of the rounded box satisfying `x^2 ≤ V y`. -/
theorem joint_ok_point {stage : Stage} {V : ℤ} {bounds : ℤ × ℤ} (h : joint stage V = .ok bounds)
    (hV : 0 ≤ V) (hVr : V < 2 ^ 62) (ht0 : 0 ≤ stage.t.1) (ht : stage.t.1 ≤ stage.t.2)
    (ht1 : stage.t.2 < 2 ^ 62) (hm : stage.m.1 ≤ stage.m.2) :
    ∃ x : ℤ, stage.m.1 ≤ x ∧ x ≤ stage.m.2 ∧ x * x ≤ V * stage.t.2 := by
  have hR0 : 0 ≤ V * stage.t.2 := mul_nonneg hV (ht0.trans ht)
  have hR1 : V * stage.t.2 < 2 ^ 126 := by
    have : V * stage.t.2 < 2 ^ 62 * 2 ^ 62 := by nlinarith
    linarith
  obtain ⟨f0, _, f2, _⟩ := floor_sqrt_spec hR0 hR1
  unfold joint at h
  simp only [joint_reach] at h
  rw [if_neg (by push Not; exact ⟨ht0, ht⟩), if_neg (by push Not; exact hm)] at h
  by_cases hcs : stage.m.1 > floor_sqrt (V * stage.t.2) ∨ stage.m.2 < -floor_sqrt (V * stage.t.2)
  · rw [if_pos hcs] at h
    exact absurd h (by simp)
  push Not at hcs
  refine ⟨max stage.m.1 (min 0 stage.m.2), le_max_left _ _, max_le hm (min_le_right _ _), ?_⟩
  rcases le_or_gt stage.m.1 0 with h1 | h1
  · rcases le_or_gt 0 stage.m.2 with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1]; simpa using hR0
    · rw [min_eq_right h2.le, max_eq_right (by omega)]
      nlinarith
  · rw [max_eq_left (le_trans (min_le_left _ _) h1.le)]
    nlinarith

theorem refuses_rounded_cauchy_schwarz :
    joint ⟨(1, 1), (0, 0)⟩ 0 = .error (.Inconsistent .CauchySchwarz) := rfl

/-- The totality guards of `joint`: `t ≤ -1` (the theory's `negative_omitted_box_is_rejected`),
reversed `t` and reversed `m` words. Stage 1 and the ball never build these boxes. -/
theorem joint_guards :
    joint ⟨(0, 0), (-1, -1)⟩ 0 = .error (.Inconsistent .OmittedVariance) ∧
      joint ⟨(0, 0), (1, 0)⟩ 0 = .error (.Inconsistent .OmittedVariance) ∧
      joint ⟨(1, 0), (0, 0)⟩ 0 = .error (.Inconsistent .CauchySchwarz) := ⟨rfl, rfl, rfl⟩

/-- (g) The refusal is incomplete exactly off the complete classes. The exact box has
`m = 3/4`, `t = 1/4`, `v ≤ 1/2`, failing Cauchy-Schwarz; the rounded stage admits the point
`m = 1/2`, `t = 1/2` (words `x = 1`, `y = 1` over `2^1`). -/
def emptyWitness : MomentEvidence := ⟨1, (1, 1), (1, 1), (2, 2), (1, 1), some 1⟩

theorem empty_witness_decided :
    interval (.Moments emptyWitness) = .ok (3, 3) ∧ verdict 3 3 2 = .Violation ∧
      moment_stage emptyWitness = .ok ⟨(1, 2), (0, 1)⟩ ∧ (1 : ℤ) * 1 ≤ 1 * 1 :=
  ⟨rfl, rfl, rfl, by norm_num⟩

theorem empty_witness_no_source : ¬ (ExposureEvidence.Moments emptyWitness).Source := by
  rintro ⟨er, es, ers, ess, v, enc, src⟩
  obtain ⟨⟨r1, r2⟩, ⟨s1, s2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, hv⟩ := enc
  have hv' := hv 1 rfl
  simp only [emptyWitness] at r1 r2 s1 s2 c1 c2 d1 d2 hv'
  norm_num at r1 r2 s1 s2 c1 c2 d1 d2 hv'
  have er1 : er = 1 / 2 := le_antisymm r2 r1
  have es1 : es = 1 / 2 := le_antisymm s2 s1
  have ers1 : ers = 1 := le_antisymm c2 c1
  have ess1 : ess = 1 / 2 := le_antisymm d2 d1
  have hcs := src.cauchySchwarz
  rw [er1, es1, ers1, ess1] at hcs
  nlinarith

/-- Refusal misses an empty witness only at `v_hi > 0` and `t_hi > 0`, and does there. -/
theorem kernel_refusal_incomplete_exactly_off_complete :
    (admit_moments emptyWitness = .ok () ∧ interval (.Moments emptyWitness) = .ok (3, 3) ∧
      ¬ (ExposureEvidence.Moments emptyWitness).Source ∧
      emptyWitness.retained_variance_upper = some 1 ∧ 0 < omittedHigh emptyWitness) ∧
    ∀ w : MomentEvidence, admit_moments w = .ok () → ∀ bounds : ℤ × ℤ,
      interval (.Moments w) = .ok bounds → ¬ (ExposureEvidence.Moments w).Source →
      ∃ V, w.retained_variance_upper = some V ∧ 0 < V ∧ 0 < omittedHigh w :=
  ⟨⟨rfl, empty_witness_decided.1, empty_witness_no_source, rfl, by decide⟩,
    fun _ hadm _ h hno => interval_moments_incomplete hadm h hno⟩

/-! ### The kernel's named instances -/

def scaleOf : ExposureEvidence → ℕ
  | .Moments w => w.fractional_bits
  | .Ball w => w.fractional_bits

/-- `decide` on one fixed identity, the tolerance at the evidence's scale. -/
def run (evidence : ExposureEvidence) (tolerance : ℤ) : Except ExposureRefusal Outcome :=
  decide ⟨unitIdentity, ⟨scaleOf evidence, tolerance⟩⟩ ⟨unitIdentity, evidence⟩

def omittedEmpty : ExposureRefusal := .Inconsistent .OmittedVariance

def crossEmpty : ExposureRefusal := .Inconsistent .CauchySchwarz

/-- `empty_omitted_variance_never_reaches_a_verdict`: `E r ∈ [-1, 1]`, `E s = 1`,
`E[r s] = E[s^2] = 0` refuses at both scales under every `v_hi`; the sliver `t_hi = -1/2^8`
refuses at stage 1 although it rounds up to `0`; the joint guards; negative ball bounds. -/
theorem empty_omitted_refuses :
    (∀ v ∈ [none, some 0, some 1, some TOP],
      run (.Moments ⟨0, (-1, 1), (1, 1), (0, 0), (0, 0), v⟩) 2 = .error omittedEmpty) ∧
    (∀ v ∈ [none, some 0, some 16, some TOP],
      run (.Moments ⟨4, (-16, 16), (16, 16), (0, 0), (0, 0), v⟩) 32 = .error omittedEmpty) ∧
    run (.Moments ⟨4, (0, 0), (1, 1), (0, 0), (0, 0), some 1⟩) 16 = .error omittedEmpty ∧
    moment_stage ⟨4, (0, 0), (1, 1), (0, 0), (0, 0), some 1⟩ = .error omittedEmpty ∧
    joint ⟨(0, 0), (0, -1)⟩ 1 = .error omittedEmpty ∧
    joint ⟨(0, 0), (-1, 0)⟩ 1 = .error omittedEmpty ∧
    joint ⟨(0, 0), (2, 1)⟩ 1 = .error omittedEmpty ∧
    run (.Ball ⟨0, 1, -1⟩) 4 = .error omittedEmpty ∧
    run (.Ball ⟨0, -1, 1⟩) 4 = .error (.Inconsistent .RetainedVariance) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> intro v hv <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl <;> rfl

/-- `pinned_omitted_mean_carries_zero_covariance`: `E s ∈ [1, 2]` with `E[s^2] = 1` pins
`E s = 1`, `t = 0`, `m = 0`. `E[r s] = 2` refuses; `E[r s] = 1` (`r = s = 1`) decides `[0, 0]`. -/
theorem pinned_instances :
    run (.Moments ⟨0, (1, 1), (1, 2), (2, 2), (1, 1), none⟩) 0 = .error crossEmpty ∧
      run (.Moments ⟨0, (1, 1), (1, 2), (1, 1), (1, 1), none⟩) 0 = .ok ⟨⟨0, 0, 0⟩, .Accept⟩ :=
  ⟨rfl, rfl⟩

/-- `constant_retained_slope_needs_an_admissible_omitted_mean`: `v_hi = 0` forces `m = 0`;
`E[r s] = 2` needs `E s = 2`, where `t < 0`, and refuses. Neighbours: `E s = 0` with
`s = ±1`, and `E[s^2] = 4` at `s = 2`. -/
theorem constant_instances :
    run (.Moments ⟨0, (1, 1), (0, 2), (2, 2), (1, 1), some 0⟩) 1 = .error crossEmpty ∧
      run (.Moments ⟨0, (1, 1), (0, 2), (0, 0), (1, 1), some 0⟩) 1 = .ok ⟨⟨0, 0, 1⟩, .Accept⟩ ∧
      run (.Moments ⟨0, (1, 1), (0, 2), (2, 2), (4, 4), some 0⟩) 4 = .ok ⟨⟨0, 0, 4⟩, .Accept⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- `cauchy_schwarz_refusal_is_sound_but_not_complete`: the empty witness decides `[3/2, 3/2]`
vacuously; at `v_hi = 5/2` the moments of `r = (-1, 2)`, `s = (0, 1)` (`ΔV = 7/4`) decide
`[1, 5/2]`, a violation at `1/2`. -/
theorem cauchy_schwarz_instances :
    run (.Moments emptyWitness) 2 = .ok ⟨⟨1, 3, 3⟩, .Violation⟩ ∧
      run (.Moments emptyWitness) 3 = .ok ⟨⟨1, 3, 3⟩, .Accept⟩ ∧
      run (.Moments ⟨1, (1, 1), (1, 1), (2, 2), (1, 1), some 5⟩) 1 =
        .ok ⟨⟨1, 2, 5⟩, .Violation⟩ ∧ (2 : ℝ) / 2 ^ 1 ≤ 7 / 4 ∧ (7 : ℝ) / 4 ≤ 5 / 2 ^ 1 :=
  ⟨rfl, rfl, rfl, by norm_num, by norm_num⟩

/-- `verdicts_quantify_over_slope_pairs_not_the_acquisition`: `t = 1`, `m = 0` decides
Violation at `eps = 0` under every identity, also one retaining every mode; that the words
fit the acquisition is the producer premise `Encloses`. -/
theorem slope_pair_violation {Pa Ce Ma Re Sh Di : Type} [DecidableEq Pa] [DecidableEq Ce]
    [DecidableEq Ma] [DecidableEq Re] [DecidableEq Sh] [DecidableEq Di]
    (i : ExposureIdentity Pa Ce Ma Re Sh Di) :
    decide ⟨i, ⟨0, 0⟩⟩ ⟨i, .Moments ⟨0, (0, 0), (0, 0), (0, 0), (1, 1), none⟩⟩ =
      .ok ⟨⟨0, 1, 1⟩, .Violation⟩ := by
  unfold decide
  rw [show admit_tolerance ⟨0, 0⟩ = .ok () from rfl, match_identity_self]
  rfl

def numberClaim : ExposureClaim ℕ ℕ ℕ ℕ ℕ ℕ := ⟨⟨⟨0, [0]⟩, 0, 0, 0, 0⟩, ⟨0, 4⟩⟩

set_option maxRecDepth 4096 in
/-- `identity_parts_are_compared_literally_in_order`, each part a number: parameters, the
cells (a word, then the count), mask, rectangle, shutter, direction; then the decision. -/
theorem identity_order :
    decide numberClaim ⟨⟨⟨1, [1]⟩, 1, 1, 1, 1⟩, .Ball ⟨0, 1, 1⟩⟩ = .error (.Mismatch .Parameters) ∧
      decide numberClaim ⟨⟨⟨0, [1]⟩, 1, 1, 1, 1⟩, .Ball ⟨0, 1, 1⟩⟩ = .error (.Mismatch .Lineage) ∧
      decide numberClaim ⟨⟨⟨0, [0, 0]⟩, 1, 1, 1, 1⟩, .Ball ⟨0, 1, 1⟩⟩ =
        .error (.Mismatch .Lineage) ∧
      decide numberClaim ⟨⟨⟨0, [0]⟩, 1, 1, 1, 1⟩, .Ball ⟨0, 1, 1⟩⟩ = .error (.Mismatch .Mask) ∧
      decide numberClaim ⟨⟨⟨0, [0]⟩, 0, 1, 1, 1⟩, .Ball ⟨0, 1, 1⟩⟩ =
        .error (.Mismatch .Rectangle) ∧
      decide numberClaim ⟨⟨⟨0, [0]⟩, 0, 0, 1, 1⟩, .Ball ⟨0, 1, 1⟩⟩ = .error (.Mismatch .Shutter) ∧
      decide numberClaim ⟨⟨⟨0, [0]⟩, 0, 0, 0, 1⟩, .Ball ⟨0, 1, 1⟩⟩ =
        .error (.Mismatch .Direction) ∧
      decide numberClaim ⟨⟨⟨0, [0]⟩, 0, 0, 0, 0⟩, .Ball ⟨0, 1, 1⟩⟩ = .ok ⟨⟨0, -1, 3⟩, .Accept⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end Navier.FreeSurfaceResponse.ExposureCovariance.Regressions

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.moment_stage_eq_with' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.moment_stage_eq_with

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.nearest_model' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.nearest_model

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.nearest_variant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.nearest_variant

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.nearest_rounding_is_not_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.nearest_rounding_is_not_outward

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.truncation_model' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.truncation_model

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.truncation_variant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.truncation_variant

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.truncation_is_not_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.truncation_is_not_floor

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.unsigned_model' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.unsigned_model

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.unsigned_square_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.unsigned_square_is_unsound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.variance_upper_model' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.variance_upper_model

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.variance_lower_variant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.variance_lower_variant

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.lower_variance_cut_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.lower_variance_cut_is_unsound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.s7_joint_accepts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.s7_joint_accepts

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.tolerance_boundary' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.tolerance_boundary

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.extreme_decide' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.extreme_decide

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.extreme_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.extreme_independent

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.extreme_ball' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.extreme_ball

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.limit_word_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.limit_word_refused

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.floor_sqrt_top' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.floor_sqrt_top

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.refuses_visible_classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.refuses_visible_classes

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.refuses_exact_empty_omitted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.refuses_exact_empty_omitted

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.rounded_omitted_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.rounded_omitted_nonempty

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.joint_ok_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.joint_ok_point

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.refuses_rounded_cauchy_schwarz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.refuses_rounded_cauchy_schwarz

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.joint_guards' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.joint_guards

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.empty_witness_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.empty_witness_decided

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.empty_witness_no_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.empty_witness_no_source


/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.kernel_refusal_incomplete_exactly_off_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.kernel_refusal_incomplete_exactly_off_complete

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.empty_omitted_refuses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.empty_omitted_refuses

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.pinned_instances' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.pinned_instances

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.constant_instances' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.constant_instances

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.cauchy_schwarz_instances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.cauchy_schwarz_instances

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.slope_pair_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.slope_pair_violation

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.identity_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Regressions.identity_order
