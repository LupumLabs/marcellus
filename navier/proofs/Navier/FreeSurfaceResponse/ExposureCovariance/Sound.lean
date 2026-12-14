import Navier.FreeSurfaceResponse.ExposureCovariance.StageSound

/-! Soundness of the model against the exposure covariance theory. A source is a moment
tuple `(E r, E s, E[r s], E[s^2], v)` whose centered triple is admissible; finite weighted
spaces and probability measures give one. If the words enclose the source and `decide`
returns, the interval brackets `ΔV`, and the verdict is the theory's rule on that interval.
An `Inconsistent` refusal admits no source. Identity is compared before any arithmetic.
The producer premise is `Encloses`: that the words enclose the moments of the named
acquisition is not checked here. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

open Navier.Semantics.FreeSurfaceExposureCovariance (Admissible Weights)

set_option autoImplicit false

noncomputable section

/-! ### Intervals -/

/-- Scaled source point of a moment tuple. -/
theorem source_point {er es ers ess v V : ℝ} (q : ℕ) (src : Admissible v (ess - es ^ 2) (ers - er * es))
    (hv : v * 2 ^ q ≤ V) :
    ((ers - er * es) * 2 ^ q) ^ 2 ≤ V * ((ess - es ^ 2) * 2 ^ q) := by
  have hD : (0 : ℝ) < 2 ^ q := by positivity
  have h1 : ((ers - er * es) * 2 ^ q) ^ 2 ≤ (v * 2 ^ q) * ((ess - es ^ 2) * 2 ^ q) := by
    have := mul_le_mul_of_nonneg_left src.cauchySchwarz (sq_nonneg ((2 : ℝ) ^ q))
    calc ((ers - er * es) * 2 ^ q) ^ 2 = ((2 : ℝ) ^ q) ^ 2 * (ers - er * es) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ q) ^ 2 * (v * (ess - es ^ 2)) := this
      _ = _ := by ring
  exact h1.trans (mul_le_mul_of_nonneg_right hv (mul_nonneg src.omitted hD.le))

theorem interval_moments_sound {w : MomentEvidence} {bounds : ℤ × ℤ}
    (hadm : admit_moments w = .ok ()) (h : interval (.Moments w) = .ok bounds)
    {er es ers ess v : ℝ} (src : Admissible v (ess - es ^ 2) (ers - er * es))
    (enc : w.Encloses er es ers ess v) :
    (bounds.1 : ℝ) / 2 ^ w.fractional_bits ≤ exposureChange er es ers ess ∧
      exposureChange er es ers ess ≤ bounds.2 / 2 ^ w.fractional_bits := by
  have hw := admit_moments_ok hadm
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  unfold interval at h
  obtain ⟨stage, hst, h⟩ := bind_ok h
  obtain ⟨m1, m2, t1, t2, t0⟩ := moment_stage_sound hst enc src
  have hrange := moment_stage_range hst hw
  have hdv : exposureChange er es ers ess * 2 ^ w.fractional_bits =
      2 * ((ers - er * es) * 2 ^ w.fractional_bits) + (ess - es ^ 2) * 2 ^ w.fractional_bits := by
    unfold exposureChange; ring
  rw [div_le_iff₀ hD, le_div_iff₀ hD, hdv]
  cases hv : w.retained_variance_upper with
  | none =>
    rw [hv] at h
    simp only [Except.ok.injEq] at h
    subst h
    simp only [independent]
    push_cast
    constructor <;> linarith
  | some upper =>
    rw [hv] at h
    obtain ⟨u0, u1⟩ := hw.variance upper hv
    have hvU : v * 2 ^ w.fractional_bits ≤ upper := by
      have := enc.retained_variance upper hv
      rwa [le_div_iff₀ hD] at this
    exact joint_sound h u0 u1 t0 hrange.2 m1 m2 t1 t2 (source_point _ src hvU)

theorem interval_ball_sound {w : BallEvidence} {bounds : ℤ × ℤ} (hadm : admit_ball w = .ok ())
    (h : interval (.Ball w) = .ok bounds) {v t m : ℝ} (src : Admissible v t m)
    (enc : w.Encloses v t) :
    (bounds.1 : ℝ) / 2 ^ w.fractional_bits ≤ 2 * m + t ∧
      2 * m + t ≤ bounds.2 / 2 ^ w.fractional_bits := by
  have hw := admit_ball_ok hadm
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  set q := w.fractional_bits
  set V := w.retained_variance_upper
  set B := w.omitted_variance_upper
  have hvV : v * 2 ^ q ≤ V := (le_div_iff₀ hD).mp enc.retained_variance
  have htB : t * 2 ^ q ≤ B := (le_div_iff₀ hD).mp enc.omitted_variance
  have hcs : (m * 2 ^ q) ^ 2 ≤ V * (t * 2 ^ q) := by
    have := mul_le_mul_of_nonneg_left src.cauchySchwarz (sq_nonneg ((2 : ℝ) ^ q))
    have h1 : (m * 2 ^ q) ^ 2 ≤ (v * 2 ^ q) * (t * 2 ^ q) := by
      calc (m * 2 ^ q) ^ 2 = ((2 : ℝ) ^ q) ^ 2 * m ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ q) ^ 2 * (v * t) := this
        _ = _ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hvV (mul_nonneg src.omitted hD.le))
  have hVB0 : 0 ≤ V * B := mul_nonneg hw.retained.1 hw.omitted.1
  have hVB1 : V * B < 2 ^ 126 := by
    have : V * B < 2 ^ 62 * 2 ^ 62 := by
      have := hw.retained; have := hw.omitted; unfold LIMIT at *; nlinarith
    linarith
  have hV0 : (0 : ℝ) ≤ V := by exact_mod_cast hw.retained.1
  have hreach : |m * 2 ^ q| ≤ ceil_sqrt (V * B) := by
    apply abs_le_ceil_sqrt hVB0 hVB1
    push_cast
    exact hcs.trans (mul_le_mul_of_nonneg_left htB hV0)
  unfold interval at h
  rw [div_le_iff₀ hD, le_div_iff₀ hD, show (2 * m + t) * 2 ^ q = 2 * (m * 2 ^ q) + t * 2 ^ q by ring]
  have ht0 : (0 : ℝ) ≤ t * 2 ^ q := by have := src.omitted; positivity
  refine joint_sound h hw.retained.1 hw.retained.2 le_rfl hw.omitted.2 ?_ ?_ ?_ ?_ hcs
  · push_cast; exact (abs_le.mp hreach).1
  · exact (abs_le.mp hreach).2
  · simpa using ht0
  · exact_mod_cast htB

/-! ### Refusals -/

theorem interval_moments_refusal {w : MomentEvidence} {e : ExposureRefusal}
    (hadm : admit_moments w = .ok ()) (h : interval (.Moments w) = .error e)
    {er es ers ess v : ℝ} (src : Admissible v (ess - es ^ 2) (ers - er * es))
    (enc : w.Encloses er es ers ess v) : False := by
  have hw := admit_moments_ok hadm
  unfold interval at h
  rcases bind_error h with h | ⟨stage, hst, h⟩
  · exact moment_stage_refusal hw h enc src
  · obtain ⟨m1, m2, t1, t2, t0⟩ := moment_stage_sound hst enc src
    have hrange := moment_stage_range hst hw
    cases hv : w.retained_variance_upper with
    | none =>
      rw [hv] at h
      exact absurd h (by simp)
    | some upper =>
      rw [hv] at h
      obtain ⟨u0, u1⟩ := hw.variance upper hv
      have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
      have hvU : v * 2 ^ w.fractional_bits ≤ upper := by
        have := enc.retained_variance upper hv
        rwa [le_div_iff₀ hD] at this
      exact joint_refusal h u0 u1 t0 hrange.2 m1 m2 t1 t2 (source_point _ src hvU)

theorem interval_ball_refusal {w : BallEvidence} {e : ExposureRefusal}
    (hadm : admit_ball w = .ok ()) (h : interval (.Ball w) = .error e) : False := by
  have hw := admit_ball_ok hadm
  set V := w.retained_variance_upper
  set B := w.omitted_variance_upper
  have hVB0 : 0 ≤ V * B := mul_nonneg hw.retained.1 hw.omitted.1
  have hVB1 : V * B < 2 ^ 126 := by
    have : V * B < 2 ^ 62 * 2 ^ 62 := by
      have := hw.retained; have := hw.omitted; unfold LIMIT at *; nlinarith
    linarith
  have hc := ceil_sqrt_spec hVB0 hVB1
  have hf := floor_sqrt_spec hVB0 hVB1
  unfold interval joint at h
  simp only [joint_reach] at h
  have hc0 : 0 ≤ ceil_sqrt (w.retained_variance_upper * w.omitted_variance_upper) := hc.1
  rw [if_neg (by push Not; exact ⟨le_rfl, hw.omitted.1⟩), if_neg (by push Not; omega)] at h
  by_cases hcsr : -ceil_sqrt (V * B) > floor_sqrt (V * B) ∨ ceil_sqrt (V * B) < -floor_sqrt (V * B)
  · rcases hcsr with h1 | h1
    · have := hc.1; omega
    · have := hc.1; omega
  · rw [if_neg hcsr] at h
    exact absurd h (by simp)

/-! ### The theory's rule on the returned interval -/

def ExposureVerdict.toRule : ExposureVerdict → Navier.Semantics.FreeSurfaceExposureCovariance.Verdict
  | .Accept => .accept
  | .Violation => .violation
  | .Unresolved => .unresolved

theorem scaled_le {a b : ℤ} (q : ℕ) : (a : ℝ) / 2 ^ q ≤ (b : ℝ) / 2 ^ q ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Int.cast_le

theorem scaled_lt {a b : ℤ} (q : ℕ) : (a : ℝ) / 2 ^ q < (b : ℝ) / 2 ^ q ↔ a < b := by
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact Int.cast_lt

theorem neg_scaled (a : ℤ) (q : ℕ) : -((a : ℝ) / 2 ^ q) = ((-a : ℤ) : ℝ) / 2 ^ q := by
  push_cast; ring

/-- The model's verdict is the theory's rule on the scaled interval and tolerance. -/
theorem verdict_eq_rule {lower upper tolerance : ℤ} (q : ℕ) (hLU : lower ≤ upper)
    (htol : 0 ≤ tolerance) :
    (verdict lower upper tolerance).toRule =
      Navier.Semantics.FreeSurfaceExposureCovariance.verdict ((lower : ℝ) / 2 ^ q)
        ((upper : ℝ) / 2 ^ q) ((tolerance : ℝ) / 2 ^ q) := by
  open Navier.Semantics.FreeSurfaceExposureCovariance in
  have hw : WellFormed ((lower : ℝ) / 2 ^ q) ((upper : ℝ) / 2 ^ q) ((tolerance : ℝ) / 2 ^ q) :=
    ⟨(scaled_le q).mpr hLU, div_nonneg (by exact_mod_cast htol) (by positivity)⟩
  unfold verdict
  split_ifs with h1 h2
  · symm
    refine Navier.Semantics.FreeSurfaceExposureCovariance.verdict_accept_iff.mpr ⟨hw, ?_, ?_⟩
    · rw [neg_scaled, scaled_le]; exact h1.1
    · rw [scaled_le]; exact h1.2
  · symm
    refine Navier.Semantics.FreeSurfaceExposureCovariance.verdict_violation_iff.mpr ⟨hw, ?_⟩
    rcases h2 with h2 | h2
    · left; rw [neg_scaled, scaled_lt]; exact h2
    · right; rw [scaled_lt]; exact h2
  · symm
    refine Navier.Semantics.FreeSurfaceExposureCovariance.verdict_unresolved_iff.mpr ⟨hw, ?_, ?_⟩
    · rintro ⟨a, b⟩
      rw [neg_scaled, scaled_le] at a
      rw [scaled_le] at b
      exact h1 ⟨a, b⟩
    · rintro (a | a)
      · rw [neg_scaled, scaled_lt] at a; exact h2 (Or.inl a)
      · rw [scaled_lt] at a; exact h2 (Or.inr a)

/-! ### The decision -/

section Identity

variable {Ce : Type} [DecidableEq Ce]

/-- The Rust loop compares every index below `index + fuel` while `same` holds. -/
theorem same_cells_loop_iff (c w : List Ce) (fuel : ℕ) : ∀ (same : Bool) (index : ℕ),
    same_cells_loop c w same index fuel = true ↔
      same = true ∧ ∀ j, index ≤ j → j < index + fuel → j < c.length → c[j]? = w[j]? := by
  induction fuel with
  | zero =>
    intro same index
    simp only [same_cells_loop]
    exact ⟨fun h => ⟨h, fun j h1 h2 _ => absurd h2 (by omega)⟩, fun h => h.1⟩
  | succ fuel ih =>
    intro same index
    simp only [same_cells_loop]
    split_ifs with h
    · rw [ih]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨h0, hall⟩
        refine ⟨h.1, fun j h1 h2 h3 => ?_⟩
        rcases h1.lt_or_eq with h1 | h1
        · exact hall j h1 (by omega) h3
        · rw [← h1]; exact h0
      · rintro ⟨-, hall⟩
        exact ⟨hall index le_rfl (by omega) h.2, fun j h1 h2 h3 => hall j (by omega) (by omega) h3⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h
      constructor
      · intro hs
        exact ⟨hs, fun j h1 _ h3 => absurd (h hs) (by omega)⟩
      · exact fun h' => h'.1

/-- `same_cells` is equality of the cell slices. -/
theorem same_cells_iff (c w : List Ce) : same_cells c w = true ↔ c = w := by
  unfold same_cells
  rw [same_cells_loop_iff]
  simp only [decide_eq_true_eq, zero_le, true_implies, zero_add]
  constructor
  · rintro ⟨hl, hall⟩
    apply List.ext_getElem?
    intro n
    by_cases hn : n < c.length
    · exact hall n hn hn
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro rfl
    exact ⟨rfl, fun _ _ _ => rfl⟩

end Identity

section Decide

variable {Pa Ce Ma Re Sh Di : Type} [DecidableEq Pa] [DecidableEq Ce] [DecidableEq Ma]
  [DecidableEq Re] [DecidableEq Sh] [DecidableEq Di]

theorem match_identity_ok {claim witness : ExposureIdentity Pa Ce Ma Re Sh Di}
    (h : match_identity claim witness = .ok ()) : claim = witness := by
  unfold match_identity at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  push Not at h1 h3 h4 h5 h6
  have hc : claim.lineage.cells = witness.lineage.cells := by
    simpa [same_cells_iff] using h2
  obtain ⟨⟨p, c⟩, m, r, s, d⟩ := claim
  obtain ⟨⟨p', c'⟩, m', r', s', d'⟩ := witness
  simp_all

theorem match_identity_mismatch {claim witness : ExposureIdentity Pa Ce Ma Re Sh Di}
    (h : claim ≠ witness) : ∃ part, match_identity claim witness = .error (.Mismatch part) := by
  unfold match_identity
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · push Not at h1 h3 h4 h5 h6
    have hc : claim.lineage.cells = witness.lineage.cells := by
      simpa [same_cells_iff] using h2
    exfalso
    apply h
    obtain ⟨⟨p, c⟩, m, r, s, d⟩ := claim
    obtain ⟨⟨p', c'⟩, m', r', s', d'⟩ := witness
    simp_all

/-- The successful run, step by step. -/
theorem decide_ok {claim : ExposureClaim Pa Ce Ma Re Sh Di} {witness : ExposureWitness Pa Ce Ma Re Sh Di}
    {out : Outcome} (h : decide claim witness = .ok out) :
    admit_tolerance claim.tolerance = .ok () ∧ claim.identity = witness.identity ∧
      admit_evidence witness.evidence = .ok claim.tolerance.fractional_bits ∧
      ∃ bounds, interval witness.evidence = .ok bounds ∧
        out = ⟨⟨claim.tolerance.fractional_bits, bounds.1, bounds.2⟩,
          verdict bounds.1 bounds.2 claim.tolerance.numerator⟩ := by
  unfold decide at h
  obtain ⟨_, ht, h⟩ := bind_ok h
  obtain ⟨_, hi, h⟩ := bind_ok h
  obtain ⟨fb, he, h⟩ := bind_ok h
  split_ifs at h with hs
  push Not at hs
  obtain ⟨bounds, hb, h⟩ := bind_ok h
  simp only [Except.ok.injEq] at h
  subst hs
  exact ⟨ht, match_identity_ok hi, he, bounds, hb, h.symm⟩

theorem admit_evidence_moments {w : MomentEvidence} {fb : ℕ}
    (h : admit_evidence (.Moments w) = .ok fb) :
    admit_moments w = .ok () ∧ w.fractional_bits = fb := by
  unfold admit_evidence at h
  obtain ⟨_, ha, h⟩ := bind_ok h
  simp only [Except.ok.injEq] at h
  exact ⟨ha, h⟩

theorem admit_evidence_ball {w : BallEvidence} {fb : ℕ} (h : admit_evidence (.Ball w) = .ok fb) :
    admit_ball w = .ok () ∧ w.fractional_bits = fb := by
  unfold admit_evidence at h
  obtain ⟨_, ha, h⟩ := bind_ok h
  simp only [Except.ok.injEq] at h
  exact ⟨ha, h⟩

/-- Soundness of a successful decision for every enclosed admissible source. -/
theorem decide_sound {claim : ExposureClaim Pa Ce Ma Re Sh Di}
    {witness : ExposureWitness Pa Ce Ma Re Sh Di} {out : Outcome}
    (h : decide claim witness = .ok out) {er es ers ess v : ℝ}
    (src : Admissible v (ess - es ^ 2) (ers - er * es))
    (enc : witness.evidence.Encloses er es ers ess v) :
    claim.identity = witness.identity ∧
      out.interval.fractional_bits = claim.tolerance.fractional_bits ∧
      (out.interval.lower : ℝ) / 2 ^ out.interval.fractional_bits ≤ exposureChange er es ers ess ∧
      exposureChange er es ers ess ≤ (out.interval.upper : ℝ) / 2 ^ out.interval.fractional_bits ∧
      out.verdict.toRule = Navier.Semantics.FreeSurfaceExposureCovariance.verdict
        ((out.interval.lower : ℝ) / 2 ^ out.interval.fractional_bits)
        ((out.interval.upper : ℝ) / 2 ^ out.interval.fractional_bits)
        ((claim.tolerance.numerator : ℝ) / 2 ^ out.interval.fractional_bits) ∧
      (out.verdict = .Accept →
        |exposureChange er es ers ess| ≤ claim.tolerance.numerator / 2 ^ out.interval.fractional_bits) ∧
      (out.verdict = .Violation →
        (claim.tolerance.numerator : ℝ) / 2 ^ out.interval.fractional_bits <
          |exposureChange er es ers ess|) := by
  obtain ⟨ht, hid, he, bounds, hb, rfl⟩ := decide_ok h
  have htol : 0 ≤ claim.tolerance.numerator := by
    unfold admit_tolerance at ht
    obtain ⟨_, _, ht⟩ := bind_ok ht
    split_ifs at ht with h1
    exact not_lt.mp h1
  have hin : (bounds.1 : ℝ) / 2 ^ claim.tolerance.fractional_bits ≤ exposureChange er es ers ess ∧
      exposureChange er es ers ess ≤ bounds.2 / 2 ^ claim.tolerance.fractional_bits := by
    obtain ⟨wid, evidence⟩ := witness
    cases evidence with
    | Moments w =>
      obtain ⟨ha, hq⟩ := admit_evidence_moments he
      rw [← hq]
      exact interval_moments_sound ha hb src enc
    | Ball w =>
      obtain ⟨ha, hq⟩ := admit_evidence_ball he
      rw [← hq]
      have := interval_ball_sound ha hb src enc
      unfold exposureChange
      exact this
  have hLU : bounds.1 ≤ bounds.2 := (scaled_le claim.tolerance.fractional_bits).mp
    (hin.1.trans hin.2)
  have hrule := verdict_eq_rule claim.tolerance.fractional_bits hLU htol
  refine ⟨hid, rfl, hin.1, hin.2, hrule, fun ha => ?_, fun hv => ?_⟩
  · have : (verdict bounds.1 bounds.2 claim.tolerance.numerator).toRule = .accept := by
      simp only at ha; rw [ha]; rfl
    rw [hrule] at this
    exact Navier.Semantics.FreeSurfaceExposureCovariance.accept_sound this _ hin
  · have : (verdict bounds.1 bounds.2 claim.tolerance.numerator).toRule = .violation := by
      simp only at hv; rw [hv]; rfl
    rw [hrule] at this
    exact Navier.Semantics.FreeSurfaceExposureCovariance.violation_sound this _ hin

/-- An `Inconsistent` refusal admits no enclosed admissible source. -/
theorem decide_inconsistent {claim : ExposureClaim Pa Ce Ma Re Sh Di}
    {witness : ExposureWitness Pa Ce Ma Re Sh Di} {cause : ExposureInconsistency}
    (h : decide claim witness = .error (.Inconsistent cause)) {er es ers ess v : ℝ}
    (src : Admissible v (ess - es ^ 2) (ers - er * es))
    (enc : witness.evidence.Encloses er es ers ess v) : False := by
  unfold decide at h
  rcases bind_error h with h | ⟨_, _, h⟩
  · unfold admit_tolerance at h
    rcases bind_error h with h | ⟨_, _, h⟩
    · exact absurd (admit_bits_error h) (by simp)
    · split_ifs at h <;> simp at h
  rcases bind_error h with h | ⟨_, _, h⟩
  · unfold match_identity at h
    split_ifs at h <;> simp at h
  rcases bind_error h with h | ⟨fb, he, h⟩
  · -- admission
    cases hw : witness.evidence with
    | Moments w =>
      rw [hw] at h enc
      unfold admit_evidence at h
      rcases bind_error h with h | ⟨_, _, h⟩
      · unfold admit_moments at h
        rcases bind_error h with h | ⟨_, _, h⟩
        · exact absurd (admit_bits_error h) (by simp)
        rcases bind_error h with h | ⟨_, _, h⟩
        · rcases admit_interval_error h with h | h <;> simp at h
        rcases bind_error h with h | ⟨_, _, h⟩
        · rcases admit_interval_error h with h | h <;> simp at h
        rcases bind_error h with h | ⟨_, _, h⟩
        · rcases admit_interval_error h with h | h <;> simp at h
        rcases bind_error h with h | ⟨_, _, h⟩
        · rcases admit_interval_error h with h | h <;> simp at h
        cases hu : w.retained_variance_upper with
        | none => rw [hu] at h; simp at h
        | some upper =>
          rw [hu] at h
          have hneg := admit_upper_inconsistent h
          have hv := enc.retained_variance upper hu
          have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
          have : (upper : ℝ) / 2 ^ w.fractional_bits < 0 :=
            div_neg_of_neg_of_pos (by exact_mod_cast hneg) hD
          linarith [src.retained]
      · simp at h
    | Ball w =>
      rw [hw] at h enc
      unfold admit_evidence at h
      rcases bind_error h with h | ⟨_, _, h⟩
      · unfold admit_ball at h
        have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
        rcases bind_error h with h | ⟨_, _, h⟩
        · exact absurd (admit_bits_error h) (by simp)
        rcases bind_error h with h | ⟨_, _, h⟩
        · have hneg := admit_upper_inconsistent h
          have : (w.retained_variance_upper : ℝ) / 2 ^ w.fractional_bits < 0 :=
            div_neg_of_neg_of_pos (by exact_mod_cast hneg) hD
          linarith [src.retained, enc.retained_variance]
        · have hneg := admit_upper_inconsistent h
          have : (w.omitted_variance_upper : ℝ) / 2 ^ w.fractional_bits < 0 :=
            div_neg_of_neg_of_pos (by exact_mod_cast hneg) hD
          linarith [src.omitted, enc.omitted_variance]
      · simp at h
  · split_ifs at h with hs
    · simp at h
    · rcases bind_error h with h | ⟨_, _, h⟩
      · obtain ⟨wid, evidence⟩ := witness
        cases evidence with
        | Moments w => exact interval_moments_refusal (admit_evidence_moments he).1 h src enc
        | Ball w => exact interval_ball_refusal (admit_evidence_ball he).1 h
      · simp at h

/-- An identity mismatch refuses before the evidence is read: the outcome does not depend on it. -/
theorem decide_mismatch {claim : ExposureClaim Pa Ce Ma Re Sh Di}
    {witness : ExposureWitness Pa Ce Ma Re Sh Di} (hid : claim.identity ≠ witness.identity) :
    (∃ e, decide claim witness = .error e) ∧
      ∀ evidence, decide claim witness = decide claim { witness with evidence := evidence } := by
  obtain ⟨part, hp⟩ := match_identity_mismatch hid
  constructor
  · unfold decide
    cases ht : admit_tolerance claim.tolerance with
    | error e => exact ⟨e, by simp [bind, Except.bind]⟩
    | ok u => exact ⟨.Mismatch part, by simp [bind, Except.bind, hp]⟩
  · intro evidence
    unfold decide
    cases admit_tolerance claim.tolerance with
    | error e => simp [bind, Except.bind]
    | ok u => simp [bind, Except.bind, hp]

end Decide

/-! ### Sources -/

/-- Every finite weighted source is an admissible moment tuple with `ΔV = V(r+s) - V(r)`. -/
theorem weights_source {ι : Type*} [Fintype ι] (p : Weights ι) (r s : ι → ℝ) :
    Admissible (p.cov r r) (p.mean (fun i => s i ^ 2) - p.mean s ^ 2)
      (p.mean (fun i => r i * s i) - p.mean r * p.mean s) ∧
    exposureChange (p.mean r) (p.mean s) (p.mean fun i => r i * s i) (p.mean fun i => s i ^ 2) =
      p.cov (fun i => r i + s i) (fun i => r i + s i) - p.cov r r := by
  have h := p.admissible r s
  have hss : p.cov s s = p.mean (fun i => s i ^ 2) - p.mean s ^ 2 := by
    simp only [Weights.cov, sq]
  refine ⟨?_, ?_⟩
  · rw [← hss]; exact h
  · rw [p.change_eq, p.change_eq_moments]; rfl

section Measure

open MeasureTheory ProbabilityTheory

/-- Every square-integrable pair under a probability measure is an admissible moment tuple. -/
theorem measure_source {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r s : Ω → ℝ} (hr : MemLp r 2 μ) (hs : MemLp s 2 μ) :
    Admissible Var[r; μ] (μ[s ^ 2] - μ[s] ^ 2) (μ[r * s] - μ[r] * μ[s]) ∧
      exposureChange μ[r] μ[s] μ[r * s] μ[s ^ 2] = Var[r + s; μ] - Var[r; μ] := by
  have h := Navier.Semantics.FreeSurfaceExposureCovariance.measure_admissible hr hs
  rw [variance_eq_sub hs, covariance_eq_sub hr hs] at h
  refine ⟨h, ?_⟩
  rw [Navier.Semantics.FreeSurfaceExposureCovariance.measure_change hr hs]
  rfl

end Measure

end

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.source_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.source_point

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_ball_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_ball_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_moments_refusal

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.interval_ball_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.interval_ball_refusal

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.scaled_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.scaled_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.scaled_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.scaled_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.neg_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.neg_scaled

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.verdict_eq_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.verdict_eq_rule

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.match_identity_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.match_identity_ok

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.match_identity_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.match_identity_mismatch

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.decide_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.decide_ok

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_evidence_moments' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_evidence_moments

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.admit_evidence_ball' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.admit_evidence_ball

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.decide_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.decide_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.decide_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.decide_inconsistent

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.decide_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.decide_mismatch

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.weights_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.weights_source

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.measure_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.measure_source

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.same_cells_loop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.same_cells_loop_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.same_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.same_cells_iff
