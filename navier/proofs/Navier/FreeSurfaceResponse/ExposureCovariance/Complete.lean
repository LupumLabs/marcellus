import Navier.FreeSurfaceResponse.ExposureCovariance.Sound
import Navier.Semantics.FreeSurfaceExposureCovarianceHullFree

/-! The refusal is complete where the kernel claims it, for evidence that passed admission
(`admit_evidence`): for moments without `v_hi`, on the zero strata `t_hi = 0` and `v_hi = 0`,
and for balls, `interval` refuses exactly when no enclosed admissible source exists.
`RefusalComplete` classifies the admitted cases. Raw `interval` on unadmitted words promises
nothing: `interval (.Ball ⟨0, -1, 0⟩)` returns `(0, 0)` although a negative retained bound
admits no source; `admit_ball` rejects that evidence first. Without `v_hi` the stage's test is the hull theory's `FreeEmpty` of
the words over `2^q`, so the refusal is `freeHullDecision`'s rejection and, through
`sourceChanges_eq_range`, the absence of a finite weighted source. With `v_hi > 0` and
`t_hi > 0` the Cauchy-Schwarz test reads the outward box and is sound only. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

open Navier.Semantics.FreeSurfaceExposureCovariance (Admissible)
open Navier.Semantics.FreeSurfaceExposureCovarianceHull (Witness)

set_option autoImplicit false

noncomputable section

/-- Some admissible source `(E r, E s, E[r s], E[s^2], v)` that the evidence encloses. -/
def ExposureEvidence.Source (e : ExposureEvidence) : Prop :=
  ∃ er es ers ess v : ℝ, e.Encloses er es ers ess v ∧ Admissible v (ess - es ^ 2) (ers - er * es)

/-- The moment words over `2^q` as the hull theory's witness. -/
def MomentEvidence.hull (w : MomentEvidence) : Witness where
  aLo := w.retained_mean.1 / 2 ^ w.fractional_bits
  aHi := w.retained_mean.2 / 2 ^ w.fractional_bits
  bLo := w.omitted_mean.1 / 2 ^ w.fractional_bits
  bHi := w.omitted_mean.2 / 2 ^ w.fractional_bits
  cLo := w.cross.1 / 2 ^ w.fractional_bits
  cHi := w.cross.2 / 2 ^ w.fractional_bits
  dLo := w.omitted_square.1 / 2 ^ w.fractional_bits
  dHi := w.omitted_square.2 / 2 ^ w.fractional_bits

/-! ### Refinement to the hull theory -/

/-- Without `v_hi`, an enclosed admissible source is a point of the hull theory's `K`. -/
theorem source_iff_consistent {w : MomentEvidence} (hv : w.retained_variance_upper = none)
    {er es ers ess v : ℝ} :
    ((ExposureEvidence.Moments w).Encloses er es ers ess v ∧
      Admissible v (ess - es ^ 2) (ers - er * es)) ↔ w.hull.Consistent er es ers ess v := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, -⟩, src⟩
    exact ⟨⟨h1, h2, h3, h4⟩, src⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, src⟩
    exact ⟨(⟨h1, h2, h3, h4, fun u hu => by rw [hv] at hu; cases hu⟩ : w.Encloses er es ers ess v),
      src⟩

theorem hull_ordered {w : MomentEvidence} (hw : MomentAdmitted w) : w.hull.Ordered := by
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  have h (x y : ℤ) (hxy : x ≤ y) : (x : ℝ) / 2 ^ w.fractional_bits ≤ y / 2 ^ w.fractional_bits :=
    div_le_div_of_nonneg_right (by exact_mod_cast hxy) hD.le
  exact ⟨h _ _ hw.retained_mean.2.2, h _ _ hw.omitted_mean.2.2, h _ _ hw.cross.2.2,
    h _ _ hw.omitted_square.2.2⟩

/-- `b_near` is `nearest_zero` over `2^q`. -/
theorem hull_bNear {w : MomentEvidence} (hb : w.omitted_mean.1 ≤ w.omitted_mean.2) :
    w.hull.bNear = nearest_zero w.omitted_mean / 2 ^ w.fractional_bits := by
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  have nonneg (x : ℤ) (hx : 0 ≤ x) : (0 : ℝ) ≤ x / 2 ^ w.fractional_bits :=
    div_nonneg (by exact_mod_cast hx) hD.le
  have nonpos (x : ℤ) (hx : x ≤ 0) : (x : ℝ) / 2 ^ w.fractional_bits ≤ 0 := by
    rw [div_le_iff₀ hD, zero_mul]; exact_mod_cast hx
  have hb' : (w.omitted_mean.1 : ℝ) / 2 ^ w.fractional_bits ≤
      w.omitted_mean.2 / 2 ^ w.fractional_bits :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) hD.le
  simp only [Witness.bNear, MomentEvidence.hull, nearest_zero]
  split_ifs with p1 p2
  · rw [min_eq_left (nonneg _ (by omega)), max_eq_left (nonneg _ (by omega))]
  · rw [min_eq_right (nonpos _ (by omega)), max_eq_right hb']
  · rw [min_eq_left (nonneg _ (by omega)), max_eq_right (nonpos _ (by omega))]
    simp

/-- `d_hi - b_near^2` is `t_high` over `2^(2q)`. -/
theorem hull_omitted_gap {w : MomentEvidence} (hb : w.omitted_mean.1 ≤ w.omitted_mean.2) :
    w.hull.dHi - w.hull.bNear ^ 2 = (omittedHigh w : ℝ) / (2 ^ w.fractional_bits) ^ 2 := by
  have hD : (2 : ℝ) ^ w.fractional_bits ≠ 0 := by positivity
  rw [hull_bNear hb]
  simp only [MomentEvidence.hull, omittedHigh, square_fst_eq hb]
  push_cast
  field_simp

/-- `crossLow b_near` is `c_lo 2^q - pinned_hi` over `2^(2q)`. -/
theorem hull_crossLow {w : MomentEvidence} (hb : w.omitted_mean.1 ≤ w.omitted_mean.2) :
    w.hull.crossLow w.hull.bNear =
      ((w.cross.1 * 2 ^ w.fractional_bits - (pinned w).2 : ℤ) : ℝ) / (2 ^ w.fractional_bits) ^ 2 := by
  have hD : (2 : ℝ) ^ w.fractional_bits ≠ 0 := by positivity
  rw [hull_bNear hb]
  simp only [Witness.crossLow, MomentEvidence.hull, pinned, product, larger_eq_max, max_self]
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, max_div_div_right (by positivity)]
  field_simp

/-- `crossHigh b_near` is `c_hi 2^q - pinned_lo` over `2^(2q)`. -/
theorem hull_crossHigh {w : MomentEvidence} (hb : w.omitted_mean.1 ≤ w.omitted_mean.2) :
    w.hull.crossHigh w.hull.bNear =
      ((w.cross.2 * 2 ^ w.fractional_bits - (pinned w).1 : ℤ) : ℝ) / (2 ^ w.fractional_bits) ^ 2 := by
  have hD : (2 : ℝ) ^ w.fractional_bits ≠ 0 := by positivity
  rw [hull_bNear hb]
  simp only [Witness.crossHigh, MomentEvidence.hull, pinned, product, smaller_eq_min, min_self]
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, min_div_div_right (by positivity)]
  field_simp

/-- The hull theory's `FreeEmpty` of the words, as integer conditions. -/
theorem freeEmpty_iff {w : MomentEvidence} (hw : MomentAdmitted w) :
    w.hull.FreeEmpty ↔ omittedHigh w < 0 ∨
      (omittedHigh w = 0 ∧ ((pinned w).2 < w.cross.1 * 2 ^ w.fractional_bits ∨
        w.cross.2 * 2 ^ w.fractional_bits < (pinned w).1)) := by
  have hb := hw.omitted_mean.2.2
  have hP : (0 : ℝ) < (2 ^ w.fractional_bits) ^ 2 := by positivity
  have neg (z : ℤ) : (z : ℝ) / (2 ^ w.fractional_bits) ^ 2 < 0 ↔ z < 0 := by
    rw [div_lt_iff₀ hP, zero_mul, Int.cast_lt_zero]
  have pos (z : ℤ) : 0 < (z : ℝ) / (2 ^ w.fractional_bits) ^ 2 ↔ 0 < z := by
    rw [lt_div_iff₀ hP, zero_mul, Int.cast_pos]
  have zero (z : ℤ) : (z : ℝ) / (2 ^ w.fractional_bits) ^ 2 = 0 ↔ z = 0 := by
    rw [div_eq_zero_iff, Int.cast_eq_zero, or_iff_left hP.ne']
  have hlt : w.hull.dHi < w.hull.bNear ^ 2 ↔ omittedHigh w < 0 := by
    rw [← sub_neg, hull_omitted_gap hb, neg]
  have heq : w.hull.dHi = w.hull.bNear ^ 2 ↔ omittedHigh w = 0 := by
    rw [← sub_eq_zero, hull_omitted_gap hb, zero]
  have hlo : 0 < w.hull.crossLow w.hull.bNear ↔
      (pinned w).2 < w.cross.1 * 2 ^ w.fractional_bits := by
    rw [hull_crossLow hb, pos, sub_pos]
  have hhi : w.hull.crossHigh w.hull.bNear < 0 ↔
      w.cross.2 * 2 ^ w.fractional_bits < (pinned w).1 := by
    rw [hull_crossHigh hb, neg, sub_neg]
  unfold Witness.FreeEmpty
  rw [hlt, heq, hlo, hhi]
  simp only [hull_ordered hw, not_true_eq_false, false_or]

/-- Off the retained-constant stratum the stage refuses exactly on the hull theory's
`FreeEmpty`: the kernel's emptiness test and the theory's agree. -/
theorem moment_stage_error_iff_freeEmpty {w : MomentEvidence} (hw : MomentAdmitted w)
    (hv : w.retained_variance_upper ≠ some 0) :
    (∃ e, moment_stage w = .error e) ↔ w.hull.FreeEmpty := by
  rw [moment_stage_error_iff, freeEmpty_iff hw]
  constructor
  · rintro (h | h | ⟨-, h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hv
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-! ### Sources on the complete classes -/

/-- On `t_high = 0` a fitting point has `t = 0`, hence `m = 0`, and `v = 0` fits it. -/
theorem source_of_pinned {w : MomentEvidence} (hw : MomentAdmitted w) (h0 : omittedHigh w = 0)
    (hp : ¬ ((pinned w).2 < w.cross.1 * 2 ^ w.fractional_bits ∨
      w.cross.2 * 2 ^ w.fractional_bits < (pinned w).1)) :
    (ExposureEvidence.Moments w).Source := by
  have hne : ¬ w.hull.FreeEmpty := by
    rw [freeEmpty_iff hw]
    rintro (h | ⟨-, h⟩)
    · omega
    · exact hp h
  obtain ⟨a, b, c, d, v, ⟨ha, hb, hc, hd⟩, src⟩ := w.hull.exists_consistent_iff.mpr hne
  have heq : w.hull.dHi = w.hull.bNear ^ 2 := by
    rw [← sub_eq_zero, hull_omitted_gap hw.omitted_mean.2.2, h0]; simp
  have hsq := Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.bNear_sq_le
    (w := w.hull) hb
  have ht : d - b ^ 2 = 0 := le_antisymm (by linarith [hd.2]) src.omitted
  have hm := cross_zero_of_omitted src ht
  refine ⟨a, b, c, d, 0, (⟨ha, hb, hc, hd, fun u hu => ?_⟩ : w.Encloses a b c d 0),
    ⟨le_rfl, by rw [ht], by rw [hm, ht]; simp⟩⟩
  exact div_nonneg (by exact_mod_cast (hw.variance u hu).1) (by positivity)

/-- On `v_hi = 0` a passing retained-constant test gives the source `v = 0`, `m = 0`. -/
theorem source_of_constant {w : MomentEvidence} (hw : MomentAdmitted w)
    (hv : w.retained_variance_upper = some 0) (hpos : 0 < omittedHigh w)
    (hc : constant_retained_admits w (2 ^ w.fractional_bits) = true) :
    (ExposureEvidence.Moments w).Source := by
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  have hl0 : 0 ≤ w.omitted_square.2 * 2 ^ w.fractional_bits := by
    unfold omittedHigh at hpos; linarith [square_fst_nonneg w.omitted_mean]
  obtain ⟨a, b, a1, a2, b1, b2, c1, c2, hb2⟩ := (constant_retained_admits_iff (by positivity)
    hw.retained_mean.2.2 hw.cross.2.2 hl0
    ((omitted_limit_lt hw).trans (by norm_num))).mp hc
  push_cast at c1 c2 hb2
  have hd : (w.omitted_square.1 : ℝ) / 2 ^ w.fractional_bits ≤
      w.omitted_square.2 / 2 ^ w.fractional_bits :=
    div_le_div_of_nonneg_right (by exact_mod_cast hw.omitted_square.2.2) hD.le
  have hbsq : (b / 2 ^ w.fractional_bits) ^ 2 ≤ w.omitted_square.2 / 2 ^ w.fractional_bits := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hD]; nlinarith
  have hm : a * b / (2 ^ w.fractional_bits) ^ 2 -
      a / 2 ^ w.fractional_bits * (b / 2 ^ w.fractional_bits) = 0 := by
    rw [div_mul_div_comm, ← sq, sub_self]
  refine ⟨a / 2 ^ w.fractional_bits, b / 2 ^ w.fractional_bits,
    a * b / (2 ^ w.fractional_bits) ^ 2,
    max ((b / 2 ^ w.fractional_bits) ^ 2) (w.omitted_square.1 / 2 ^ w.fractional_bits), 0,
    (⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨le_max_right _ _, max_le hbsq hd⟩, fun u hu => ?_⟩ :
      w.Encloses _ _ _ _ 0),
    ⟨le_rfl, sub_nonneg.mpr (le_max_left _ _), by rw [hm]; simp⟩⟩
  · exact div_le_div_of_nonneg_right a1 hD.le
  · exact div_le_div_of_nonneg_right a2 hD.le
  · exact div_le_div_of_nonneg_right b1 hD.le
  · exact div_le_div_of_nonneg_right b2 hD.le
  · rw [div_le_div_iff₀ hD (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hD]; nlinarith
  · rw [hv, Option.some.injEq] at hu
    subst hu
    simp

/-- The classes on which the kernel claims a complete refusal. -/
def ExposureEvidence.RefusalComplete : ExposureEvidence → Prop
  | .Moments w => w.retained_variance_upper = none ∨ w.retained_variance_upper = some 0 ∨
      omittedHigh w ≤ 0
  | .Ball _ => True

/-- A stage that returns on a complete class has a source. -/
theorem source_of_moment_stage {w : MomentEvidence} (hw : MomentAdmitted w) {stage : Stage}
    (h : moment_stage w = .ok stage)
    (hc : (ExposureEvidence.Moments w).RefusalComplete) : (ExposureEvidence.Moments w).Source := by
  have hne : ¬ ∃ e, moment_stage w = .error e := by rintro ⟨e, he⟩; rw [h] at he; cases he
  have hne' := hne
  rw [moment_stage_error_iff] at hne
  rcases lt_trichotomy (omittedHigh w) 0 with hn | h0 | hp
  · exact absurd (Or.inl hn) hne
  · exact source_of_pinned hw h0 (fun hp => hne (Or.inr (Or.inl ⟨h0, hp⟩)))
  · rcases hc with hv | hv | hle
    · have hfe : ¬ w.hull.FreeEmpty := by
        rwa [← moment_stage_error_iff_freeEmpty hw (by simp [hv])]
      obtain ⟨a, b, c, d, v, hk⟩ := w.hull.exists_consistent_iff.mpr hfe
      exact ⟨a, b, c, d, v, (source_iff_consistent hv).mpr hk⟩
    · have hadm : constant_retained_admits w (2 ^ w.fractional_bits) = true := by
        by_contra hcon
        exact hne (Or.inr (Or.inr ⟨hp, hv, by simpa using hcon⟩))
      exact source_of_constant hw hv hp hadm
    · omega

/-! ### Completeness of `interval` -/

theorem interval_moments_complete {w : MomentEvidence} (hadm : admit_moments w = .ok ())
    (hc : (ExposureEvidence.Moments w).RefusalComplete) {bounds : ℤ × ℤ}
    (h : interval (.Moments w) = .ok bounds) : (ExposureEvidence.Moments w).Source := by
  unfold interval at h
  obtain ⟨stage, hst, -⟩ := bind_ok h
  exact source_of_moment_stage (admit_moments_ok hadm) hst hc

/-- On the complete moment classes `interval` refuses iff no enclosed source exists. -/
theorem interval_moments_refuses_iff {w : MomentEvidence} (hadm : admit_moments w = .ok ())
    (hc : (ExposureEvidence.Moments w).RefusalComplete) :
    (∃ e, interval (.Moments w) = .error e) ↔ ¬ (ExposureEvidence.Moments w).Source := by
  constructor
  · rintro ⟨e, he⟩ ⟨er, es, ers, ess, v, enc, src⟩
    exact interval_moments_refusal hadm he src enc
  · intro hno
    cases hi : interval (.Moments w) with
    | error e => exact ⟨e, rfl⟩
    | ok b => exact absurd (interval_moments_complete hadm hc hi) hno

theorem interval_moments_error_iff_stage {w : MomentEvidence}
    (hv : w.retained_variance_upper = none) :
    (∃ e, interval (.Moments w) = .error e) ↔ ∃ e, moment_stage w = .error e := by
  simp only [interval, hv]
  cases moment_stage w with
  | error e => simp [bind, Except.bind]
  | ok s => simp [bind, Except.bind]

/-- Without `v_hi` the refusal is the hull theory's rejection, at every `eps ≥ 0`: no finite
weighted source fits the words. -/
theorem interval_moments_free_rejected_iff {w : MomentEvidence} (hadm : admit_moments w = .ok ())
    (hv : w.retained_variance_upper = none) {eps : ℝ} (he : 0 ≤ eps) :
    (∃ e, interval (.Moments w) = .error e) ↔ w.hull.freeHullDecision eps = .rejected := by
  rw [Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_rejected_iff he,
    w.hull.sourceChanges_eq_empty_iff, interval_moments_error_iff_stage hv,
    moment_stage_error_iff_freeEmpty (admit_moments_ok hadm) (by simp [hv])]

/-- An admitted ball always returns, and the zero source fits it. -/
theorem interval_ball_complete {w : BallEvidence} (hadm : admit_ball w = .ok ()) :
    (∃ bounds, interval (.Ball w) = .ok bounds) ∧ (ExposureEvidence.Ball w).Source := by
  have hw := admit_ball_ok hadm
  refine ⟨?_, 0, 0, 0, 0, 0, (⟨?_, ?_⟩ : w.Encloses 0 (0 - 0 ^ 2)),
    ⟨le_rfl, by norm_num, by norm_num⟩⟩
  · cases hi : interval (.Ball w) with
    | error e => exact (interval_ball_refusal hadm hi).elim
    | ok b => exact ⟨b, rfl⟩
  · exact div_nonneg (by exact_mod_cast hw.retained.1) (by positivity)
  · norm_num
    exact div_nonneg (by exact_mod_cast hw.omitted.1) (by positivity)

/-- The refusal misses an empty witness only off the complete classes: `v_hi > 0` and
`t_high > 0`. -/
theorem interval_moments_incomplete {w : MomentEvidence} (hadm : admit_moments w = .ok ())
    {bounds : ℤ × ℤ} (h : interval (.Moments w) = .ok bounds)
    (hno : ¬ (ExposureEvidence.Moments w).Source) :
    ∃ V, w.retained_variance_upper = some V ∧ 0 < V ∧ 0 < omittedHigh w := by
  have hw := admit_moments_ok hadm
  cases hv : w.retained_variance_upper with
  | none => exact absurd (interval_moments_complete hadm (Or.inl hv) h) hno
  | some V =>
    refine ⟨V, rfl, ?_, ?_⟩
    · rcases (hw.variance V hv).1.lt_or_eq with hV | hV
      · exact hV
      · subst hV
        exact absurd (interval_moments_complete hadm (Or.inr (Or.inl hv)) h) hno
    · by_contra hle
      exact hno (interval_moments_complete hadm (Or.inr (Or.inr (not_lt.mp hle))) h)

theorem joint_error_cause {stage : Stage} {v : ℤ} {e : ExposureRefusal}
    (h : joint stage v = .error e) : ∃ c, e = .Inconsistent c := by
  unfold joint at h
  simp only at h
  split_ifs at h <;> simp only [Except.error.injEq] at h <;> exact ⟨_, h.symm⟩

/-- Every error of `interval` is `Inconsistent`. -/
theorem interval_error_cause {ev : ExposureEvidence} {e : ExposureRefusal}
    (h : interval ev = .error e) : ∃ c, e = .Inconsistent c := by
  cases ev with
  | Moments w =>
    unfold interval at h
    rcases bind_error h with h | ⟨stage, -, h⟩
    · exact moment_stage_error_cause h
    · cases hv : w.retained_variance_upper with
      | none => rw [hv] at h; cases h
      | some u => rw [hv] at h; exact joint_error_cause h
  | Ball w => exact joint_error_cause h

theorem interval_complete {ev : ExposureEvidence} {fb : ℕ} (he : admit_evidence ev = .ok fb)
    (hc : ev.RefusalComplete) {bounds : ℤ × ℤ} (h : interval ev = .ok bounds) : ev.Source := by
  cases ev with
  | Moments w => exact interval_moments_complete (admit_evidence_moments he).1 hc h
  | Ball w => exact (interval_ball_complete (admit_evidence_ball he).1).2

/-! ### The decision -/

section Decide

variable {Pa Ce Ma Re Sh Di : Type} [DecidableEq Pa] [DecidableEq Ce] [DecidableEq Ma]
  [DecidableEq Re] [DecidableEq Sh] [DecidableEq Di]

theorem match_identity_self (i : ExposureIdentity Pa Ce Ma Re Sh Di) :
    match_identity i i = .ok () := by
  unfold match_identity
  simp [(same_cells_iff i.lineage.cells i.lineage.cells).mpr rfl]

/-- On a complete class a decided verdict comes with an enclosed admissible source. -/
theorem decide_complete {claim : ExposureClaim Pa Ce Ma Re Sh Di}
    {witness : ExposureWitness Pa Ce Ma Re Sh Di} {out : Outcome}
    (h : decide claim witness = .ok out) (hc : witness.evidence.RefusalComplete) :
    witness.evidence.Source := by
  obtain ⟨-, -, he, bounds, hb, -⟩ := decide_ok h
  exact interval_complete he hc hb

/-- Past the tolerance, identity, admission and scale gates, on a complete class, `decide`
refuses `Inconsistent` iff no enclosed admissible source exists. -/
theorem decide_inconsistent_iff {claim : ExposureClaim Pa Ce Ma Re Sh Di}
    {witness : ExposureWitness Pa Ce Ma Re Sh Di} (ht : admit_tolerance claim.tolerance = .ok ())
    (hid : claim.identity = witness.identity)
    (he : admit_evidence witness.evidence = .ok claim.tolerance.fractional_bits)
    (hc : witness.evidence.RefusalComplete) :
    (∃ c, decide claim witness = .error (.Inconsistent c)) ↔ ¬ witness.evidence.Source := by
  constructor
  · rintro ⟨c, h⟩ ⟨er, es, ers, ess, v, enc, src⟩
    exact decide_inconsistent h src enc
  · intro hno
    cases hd : decide claim witness with
    | ok out => exact absurd (decide_complete hd hc) hno
    | error e =>
      unfold decide at hd
      rcases bind_error hd with h | ⟨_, _, h⟩
      · rw [ht] at h; cases h
      rcases bind_error h with h | ⟨_, _, h⟩
      · rw [hid, match_identity_self] at h; cases h
      rcases bind_error h with h | ⟨fb, hfb, h⟩
      · rw [he] at h; cases h
      rw [he] at hfb
      cases hfb
      rw [if_neg (not_not.mpr rfl)] at h
      rcases bind_error h with h | ⟨_, _, h⟩
      · obtain ⟨c, rfl⟩ := interval_error_cause h
        exact ⟨c, rfl⟩
      · cases h

end Decide

end

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.source_iff_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.source_iff_consistent

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.hull_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.hull_ordered

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.hull_bNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.hull_bNear

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.hull_omitted_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.hull_omitted_gap

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.hull_crossLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.hull_crossLow

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.hull_crossHigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.hull_crossHigh

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.freeEmpty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.freeEmpty_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_error_iff_freeEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_error_iff_freeEmpty

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.source_of_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.source_of_pinned

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.source_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.source_of_constant

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.source_of_moment_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.source_of_moment_stage

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_complete

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_refuses_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_refuses_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_error_iff_stage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_error_iff_stage

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_free_rejected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_free_rejected_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_ball_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_ball_complete

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_incomplete

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_error_cause' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_error_cause

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_error_cause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_error_cause

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_complete

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.match_identity_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.match_identity_self

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.decide_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.decide_complete

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.decide_inconsistent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.decide_inconsistent_iff
