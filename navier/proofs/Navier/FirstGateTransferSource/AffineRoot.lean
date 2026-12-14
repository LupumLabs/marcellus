import Navier.FirstGateTransferSource.AffineSample
import Navier.FirstGateTransferSource.Soundness

/-! Contact guarantees for the scalar branches of AffineEnvelope::root and
their binary64 endpoints at the guard comparison. -/

namespace Navier.FirstGateTransferSource

open Aeneas.Std NavierFirstGateTransferSource
open Navier.SourceProofs.Handoff.Rounding Set

/-- An available product upper bound at most four permits the full cap.
An unavailable or larger product uses the directed quotient lower bound. -/
noncomputable def affineRootTrial (cap : ℝ) (productUpper : Option ℝ)
    (quotientLower : ℝ) : ℝ :=
  if ∃ upper, productUpper = some upper ∧ upper ≤ 4 then cap else min cap quotientLower

theorem affineRootTrial_sound {slope magnitude cap quotientLower : ℝ}
    {productUpper : Option ℝ} (capNonneg : 0 ≤ cap) (magnitudeSound : |slope| ≤ magnitude)
    (productSound : ∀ upper, productUpper = some upper → magnitude * cap ≤ upper)
    (quotientSound : (¬ ∃ upper, productUpper = some upper ∧ upper ≤ 4) →
      0 < magnitude ∧ 0 ≤ quotientLower ∧ quotientLower ≤ 4 / magnitude) :
    affineRootTrial cap productUpper quotientLower ∈ Icc 0 cap ∧
      ∀ t ∈ Icc 0 (affineRootTrial cap productUpper quotientLower), |slope * t| ≤ 4 := by
  have magnitudeNonneg := (abs_nonneg slope).trans magnitudeSound
  have exponentBound {trial : ℝ} (trialBound : magnitude * trial ≤ 4) :
      ∀ t ∈ Icc 0 trial, |slope * t| ≤ 4 := by
    intro t ht
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right magnitudeSound ht.1).trans
      ((mul_le_mul_of_nonneg_left ht.2 magnitudeNonneg).trans trialBound)
  by_cases full : ∃ upper, productUpper = some upper ∧ upper ≤ 4
  · rw [affineRootTrial, if_pos full]
    obtain ⟨upper, available, within⟩ := full
    exact ⟨⟨capNonneg, le_rfl⟩, exponentBound ((productSound upper available).trans within)⟩
  · rw [affineRootTrial, if_neg full]
    obtain ⟨magnitudePos, quotientNonneg, quotientBound⟩ := quotientSound full
    have productBound : magnitude * quotientLower ≤ 4 := by
      rw [mul_comm]
      exact (le_div_iff₀ magnitudePos).mp quotientBound
    exact ⟨⟨le_min capNonneg quotientNonneg, min_le_left cap quotientLower⟩,
      exponentBound ((mul_le_mul_of_nonneg_left (min_le_right cap quotientLower)
        magnitudeNonneg).trans productBound)⟩

/-- A candidate with an unbounded upper endpoint gives a lower bound on any
prospective contact by the numerical cap. A finite upper endpoint witnesses
contact under the continued affine mode. -/
def RootPrefixResult.Certifies (flow : AffineFlow) (start target : ℝ)
    (positive : Bool) (cap : ℝ) : RootPrefixResult → Prop
  | .omitted => ∀ t ≤ cap, ¬ flow.FirstContact start target positive t
  | .conditional lower =>
      lower ∈ Icc 0 cap ∧ ∀ t ≤ cap, flow.FirstContact start target positive t → lower ≤ t
  | .finite lower upper =>
      0 ≤ lower ∧ lower ≤ upper ∧ upper ≤ cap ∧
        ∃ t ∈ Icc lower upper, flow.FirstContact start target positive t

theorem RootPrefixResult.Sound.affine_certifies {result : RootPrefixResult}
    {flow : AffineFlow} {start target cap : ℝ} {positive : Bool}
    (sound : result.Sound (flow.error start target positive) cap) :
    result.Certifies flow start target positive cap := by
  cases result with
  | omitted =>
      intro t byCap contact
      exact sound.omitted_no_root ⟨contact.time_nonneg, byCap⟩ contact.at_target
  | conditional lower =>
      exact ⟨sound.1, fun t byCap contact =>
        (sound.conditional_lower_lt ⟨contact.time_nonneg, byCap⟩ contact.at_target).le⟩
  | finite lower upper =>
      obtain ⟨lowerNonneg, ordered, upperLeCap, t, bracket, zero, earlier, _⟩ := sound
      have timePos := lowerNonneg.trans_lt bracket.1
      exact ⟨lowerNonneg, ordered, upperLeCap, t, ⟨bracket.1.le, bracket.2⟩,
        ⟨timePos.le, zero, fun atEntrance => ((ne_of_gt timePos) atEntrance).elim, earlier⟩⟩

theorem affineRoot_nonconstant_sound {flow : AffineFlow} {start target trial cap : ℝ}
    {positive : Bool} {oracle : RootErrorOracle} {midpoint : ℝ → ℝ → ℝ}
    (trialInCap : trial ∈ Icc 0 cap) (incoming : flow.error start target positive 0 < 0)
    (samples : oracle.Sound (flow.error start target positive) trial)
    (midpoints : RootMidpointSound midpoint trial) :
    (rootPrefix oracle midpoint 42 trial cap).Certifies flow start target positive cap := by
  have crosses : RootCrosses (flow.error start target positive) cap := by
    rcases le_or_gt (AffineFlow.directed positive (flow.rate start)) 0 with nonpos | pos
    · exact rootCrosses_of_negative
        (fun _ ht => AffineFlow.error_neg_of_rate_nonpos incoming nonpos ht.1)
    · exact rootCrosses_of_strictMonoOn
        ((AffineFlow.strictMono_error_of_rate_pos pos).strictMonoOn _)
  exact RootPrefixResult.Sound.affine_certifies
    (rootPrefix_sound 42 trialInCap.1 trialInCap.2 incoming
      (flow.continuous_error start target positive).continuousOn crosses samples midpoints)

/-- Replay one bisection from decoded native samples. Every midpoint queried by
this search must have a returned interval for the replay to succeed. -/
private noncomputable def replayAffineRootBisect (samples : ℝ → Option SampleInterval)
    (midpoint : ℝ → ℝ → ℝ) (lowerBound : Bool) : Nat → ℝ → ℝ → Option ℝ
  | 0, lower, upper => some (if lowerBound then lower else upper)
  | rounds + 1, lower, upper => do
      let mid := midpoint lower upper
      let sample ← samples mid
      if (if lowerBound then sample.upper else sample.lower) < 0 then
        replayAffineRootBisect samples midpoint lowerBound rounds mid upper
      else
        replayAffineRootBisect samples midpoint lowerBound rounds lower mid

/-- The nonconstant source branch on a partial table of decoded samples.
The outer option records successful evaluation of the trial and each
bisection that the source runs. -/
noncomputable def replayAffineRoot (samples : ℝ → Option SampleInterval)
    (midpoint : ℝ → ℝ → ℝ) (rounds : Nat) (trial cap : ℝ) : Option RootPrefixResult := do
  let atTrial ← samples trial
  if atTrial.upper < 0 then
    pure (if trial < cap then .conditional trial else .omitted)
  else
    let lower ← replayAffineRootBisect samples midpoint true rounds 0 trial
    if 0 ≤ atTrial.lower then
      let upper ← replayAffineRootBisect samples midpoint false rounds 0 trial
      pure (.finite lower upper)
    else
      pure (.conditional lower)

private theorem replayAffineRootBisect_agrees (flow : AffineFlow) (start target : ℝ)
    (positive : Bool) {samples : ℝ → Option SampleInterval} {midpoint : ℝ → ℝ → ℝ}
    (lowerBound : Bool) (rounds : Nat) {lower upper result : ℝ}
    (replayed : replayAffineRootBisect samples midpoint lowerBound rounds lower upper =
      some result) :
    rootBisect (RootErrorOracle.ofAffineSamples flow start target positive samples)
      midpoint lowerBound rounds lower upper = result := by
  induction rounds generalizing lower upper with
  | zero => simpa only [replayAffineRootBisect, Option.some.injEq, rootBisect] using replayed
  | succ rounds earlier =>
      cases sample : samples (midpoint lower upper) with
      | none => simp [replayAffineRootBisect, sample] at replayed
      | some interval =>
          by_cases negative : (if lowerBound then interval.upper else interval.lower) < 0
          · have next : replayAffineRootBisect samples midpoint lowerBound rounds
                (midpoint lower upper) upper = some result := by
              simpa [replayAffineRootBisect, sample, negative] using replayed
            simpa only [rootBisect, RootErrorOracle.ofAffineSamples, sample, if_pos negative]
              using earlier next
          · have next : replayAffineRootBisect samples midpoint lowerBound rounds
                lower (midpoint lower upper) = some result := by
              simpa [replayAffineRootBisect, sample, negative] using replayed
            simpa only [rootBisect, RootErrorOracle.ofAffineSamples, sample, if_neg negative]
              using earlier next

/-- A successful partial replay agrees with the total sign oracle on every
decision it makes, including when a midpoint repeats. -/
theorem replayAffineRoot_agrees (flow : AffineFlow) (start target : ℝ) (positive : Bool)
    {samples : ℝ → Option SampleInterval} {midpoint : ℝ → ℝ → ℝ}
    {rounds : Nat} {trial cap : ℝ} {result : RootPrefixResult}
    (replayed : replayAffineRoot samples midpoint rounds trial cap = some result) :
    rootPrefix (RootErrorOracle.ofAffineSamples flow start target positive samples)
      midpoint rounds trial cap = result := by
  cases atTrial : samples trial with
  | none => simp [replayAffineRoot, atTrial] at replayed
  | some interval =>
      have oracleUpper :
          (RootErrorOracle.ofAffineSamples flow start target positive samples).upper trial =
            interval.upper := by
        simp [RootErrorOracle.ofAffineSamples, atTrial]
      have oracleLower :
          (RootErrorOracle.ofAffineSamples flow start target positive samples).lower trial =
            interval.lower := by
        simp [RootErrorOracle.ofAffineSamples, atTrial]
      by_cases negative : interval.upper < 0
      · simpa [replayAffineRoot, rootPrefix, RootErrorOracle.ofAffineSamples, atTrial, negative]
          using replayed
      · cases lowerRun : replayAffineRootBisect samples midpoint true rounds 0 trial with
        | none => simp [replayAffineRoot, atTrial, negative, lowerRun] at replayed
        | some lower =>
            have lowerEq := replayAffineRootBisect_agrees flow start target positive true rounds
              lowerRun
            by_cases nonnegative : 0 ≤ interval.lower
            · cases upperRun : replayAffineRootBisect samples midpoint false rounds 0 trial with
              | none =>
                  simp [replayAffineRoot, atTrial, negative, lowerRun, nonnegative, upperRun]
                    at replayed
              | some upper =>
                  have upperEq := replayAffineRootBisect_agrees flow start target positive
                    false rounds upperRun
                  simp only [rootPrefix, oracleUpper, if_neg negative, oracleLower,
                    if_pos nonnegative, lowerEq, upperEq]
                  simpa [replayAffineRoot, atTrial, negative, lowerRun, nonnegative, upperRun]
                    using replayed
            · simp only [rootPrefix, oracleUpper, if_neg negative, oracleLower,
                if_neg nonnegative, lowerEq]
              simpa [replayAffineRoot, atTrial, negative, lowerRun, nonnegative] using replayed

theorem affineRoot_nonconstant_trace_sound {flow : AffineFlow} {start target trial cap : ℝ}
    {positive : Bool} {samples : ℝ → Option SampleInterval} {midpoint : ℝ → ℝ → ℝ}
    {slope rate : SampleInterval} {result : RootPrefixResult}
    (trialInCap : trial ∈ Icc 0 cap) (incoming : flow.error start target positive 0 < 0)
    (slopeInput : slope.Encloses flow.slope) (rateInput : rate.Encloses (flow.rate start))
    (traces : ∀ ⦃time interval⦄, time ∈ Icc 0 trial → samples time = some interval →
      Nonempty (AffineSampleTrace start target positive time slope rate interval))
    (midpoints : RootMidpointSound midpoint trial)
    (replayed : replayAffineRoot samples midpoint 42 trial cap = some result) :
    result.Certifies flow start target positive cap := by
  rw [← replayAffineRoot_agrees flow start target positive replayed]
  exact affineRoot_nonconstant_sound trialInCap incoming
    (RootErrorOracle.ofAffineSamples_sound slopeInput rateInput traces) midpoints

theorem affineRoot_incoming_of_order {flow : AffineFlow} {start target : ℝ} {positive : Bool}
    (ordered : if positive then start ≤ target else target ≤ start)
    (distinct : start ≠ target) : flow.error start target positive 0 < 0 := by
  rw [AffineFlow.error_zero]
  cases positive
  · exact neg_lt_zero.mpr (sub_pos.mpr (lt_of_le_of_ne ordered distinct.symm))
  · exact sub_neg.mpr (lt_of_le_of_ne ordered distinct)

noncomputable def affineRootBoundary (startRateUpper : ℝ) : RootPrefixResult :=
  if startRateUpper < 0 then .omitted else .conditional 0

theorem affineRoot_boundary_sound {flow : AffineFlow} {start target cap startRateUpper : ℝ}
    {positive : Bool} (capNonneg : 0 ≤ cap) (atEntrance : start = target)
    (startRateSound : AffineFlow.directed positive (flow.rate start) ≤ startRateUpper) :
    (affineRootBoundary startRateUpper).Certifies flow start target positive cap := by
  by_cases negative : startRateUpper < 0
  · rw [affineRootBoundary, if_pos negative]
    intro t _ contact
    exact (startRateSound.trans_lt negative).not_ge
      ((AffineFlow.firstContact_at_target_iff atEntrance).mp contact).2
  · rw [affineRootBoundary, if_neg negative]
    exact ⟨⟨le_rfl, capNonneg⟩, fun _ _ contact => contact.time_nonneg⟩

theorem affineRoot_rate_rejected {flow : AffineFlow}
    {start target cap startRateUpper targetRateUpper : ℝ} {positive : Bool}
    (incoming : flow.error start target positive 0 < 0)
    (startRateSound : AffineFlow.directed positive (flow.rate start) ≤ startRateUpper)
    (targetRateSound : AffineFlow.directed positive (flow.rate target) ≤ targetRateUpper)
    (rejected : startRateUpper ≤ 0 ∨ targetRateUpper ≤ 0) :
    RootPrefixResult.Certifies flow start target positive cap .omitted := by
  intro t _ contact
  have later := contact.time_pos_of_strict_entry incoming
  rcases rejected with startNonpos | targetNonpos
  · exact (contact.rate_pos later).not_ge (startRateSound.trans startNonpos)
  · exact (contact.target_rate_pos later).not_ge (targetRateSound.trans targetNonpos)

/-- The constant branch tests the two quotient endpoints against the cap. -/
noncomputable def affineRootConstant (lower upper cap : ℝ) : RootPrefixResult :=
  if lower ≤ cap then
    if upper ≤ cap then .finite lower upper else .conditional lower
  else
    .omitted

theorem affineRoot_constant_sound {flow : AffineFlow}
    {start target cap lower upper startRateLower startRateUpper : ℝ} {positive : Bool}
    (constant : flow.slope = 0) (incoming : flow.error start target positive 0 < 0)
    (startRateSound : startRateLower ≤ AffineFlow.directed positive (flow.rate start))
    (startRateAdmitted : 0 < startRateUpper)
    (divisionAdmitted : ¬ (startRateLower ≤ 0 ∧ 0 ≤ startRateUpper))
    (lowerNonneg : 0 ≤ lower)
    (quotientEnclosed : -flow.error start target positive 0 /
      AffineFlow.directed positive (flow.rate start) ∈ Icc lower upper) :
    (affineRootConstant lower upper cap).Certifies flow start target positive cap := by
  have startRateLowerPos : 0 < startRateLower :=
    lt_of_not_ge fun nonpos => divisionAdmitted ⟨nonpos, startRateAdmitted.le⟩
  have ratePos := startRateLowerPos.trans_le startRateSound
  have contactIff {t : ℝ} : flow.FirstContact start target positive t ↔
      t = -flow.error start target positive 0 / AffineFlow.directed positive (flow.rate start) :=
    AffineFlow.firstContact_of_zero_slope_iff constant incoming ratePos
  by_cases lowerByCap : lower ≤ cap
  · by_cases upperByCap : upper ≤ cap
    · rw [affineRootConstant, if_pos lowerByCap, if_pos upperByCap]
      exact ⟨lowerNonneg, quotientEnclosed.1.trans quotientEnclosed.2, upperByCap,
        _, quotientEnclosed, contactIff.mpr rfl⟩
    · rw [affineRootConstant, if_pos lowerByCap, if_neg upperByCap]
      exact ⟨⟨lowerNonneg, lowerByCap⟩, fun t _ contact =>
        (contactIff.mp contact).symm ▸ quotientEnclosed.1⟩
  · rw [affineRootConstant, if_neg lowerByCap]
    intro t byCap contact
    have lowerLeTime : lower ≤ t := (contactIff.mp contact).symm ▸ quotientEnclosed.1
    exact lowerByCap (lowerLeTime.trans byCap)

theorem AffineFlow.FirstContact.on_path {flow : AffineFlow} {start target cap t : ℝ}
    {positive : Bool} {path : ℝ → ℝ} (contact : flow.FirstContact start target positive t)
    (byCap : t ≤ cap) (starts : path 0 = start) (continuous : ContinuousOn path (Icc 0 cap))
    (ode : ∀ s ∈ Ioo 0 cap, HasDerivAt path (flow.rate (path s)) s) :
    path t = target ∧ ∀ s ∈ Ico 0 t, AffineFlow.directed positive (path s - target) < 0 := by
  have agrees := flow.eq_evolve_of_derivative_on (contact.time_nonneg.trans byCap) continuous ode
  rw [starts] at agrees
  refine ⟨?_, ?_⟩
  · rw [agrees ⟨contact.time_nonneg, byCap⟩]
    exact (flow.error_eq_zero_iff start target positive t).mp contact.at_target
  · intro s hs
    rw [agrees ⟨hs.1, hs.2.le.trans byCap⟩]
    exact contact.before_target s hs

theorem windowEncloses_of_finite {window : GuardWindow} {t : ℝ}
    (lowerFinite : FiniteWord window.lower) (upperFinite : FiniteWord window.upper)
    (bounds : t ∈ Icc (seconds window.lower) (seconds window.upper)) :
    WindowEncloses window t := by
  have ordered : window.lower ≤ window.upper := by
    apply (UScalar.le_equiv _ _).mpr
    exact le_of_not_gt fun reversed =>
      (seconds_strict upperFinite lowerFinite ((UScalar.lt_equiv _ _).mpr reversed)).not_ge
        (bounds.1.trans bounds.2)
  exact ⟨lowerFinite, Or.inl upperFinite, ordered, bounds.1, fun _ => bounds.2⟩

private theorem positiveInfinity_nonfinite : ¬ FiniteWord 0x7ff0000000000000#u64 := by
  unfold FiniteWord
  decide

theorem windowEncloses_of_conditional {window : GuardWindow} {t : ℝ}
    (lowerFinite : FiniteWord window.lower)
    (upperInfinite : window.upper = 0x7ff0000000000000#u64)
    (bound : seconds window.lower ≤ t) : WindowEncloses window t := by
  have ordered : window.lower ≤ window.upper := by
    rw [upperInfinite, UScalar.le_equiv]
    exact le_trans (show window.lower.val ≤ 9218868437227405311 from lowerFinite) (by decide)
  refine ⟨lowerFinite, Or.inr upperInfinite, ordered, bound, ?_⟩
  intro finite
  rw [upperInfinite] at finite
  exact (positiveInfinity_nonfinite finite).elim

/-- The adapter represents finite seconds by nonnegative binary64 words and
represents a prospective upper bound by positive infinity. -/
def RootPrefixResult.DecodedBy (window : GuardWindow) : RootPrefixResult → Prop
  | .omitted => False
  | .conditional lower =>
      FiniteWord window.lower ∧ seconds window.lower = lower ∧
        window.upper = 0x7ff0000000000000#u64
  | .finite lower upper =>
      FiniteWord window.lower ∧ FiniteWord window.upper ∧
        seconds window.lower = lower ∧ seconds window.upper = upper

theorem RootPrefixResult.DecodedBy.conditional_upper_nonfinite {window : GuardWindow} {lower : ℝ}
    (words : RootPrefixResult.DecodedBy window (.conditional lower)) : ¬ FiniteWord window.upper :=
  fun finite => positiveInfinity_nonfinite (words.2.2 ▸ finite)

theorem RootPrefixResult.Certifies.window_encloses {result : RootPrefixResult}
    {window : GuardWindow} {flow : AffineFlow} {start target cap t : ℝ} {positive : Bool}
    (certified : result.Certifies flow start target positive cap) (words : result.DecodedBy window)
    (byCap : t ≤ cap) (contact : flow.FirstContact start target positive t) :
    WindowEncloses window t := by
  cases result with
  | omitted => exact (certified t byCap contact).elim
  | conditional lower =>
      obtain ⟨lowerFinite, decoded, upperInfinite⟩ := words
      exact windowEncloses_of_conditional lowerFinite upperInfinite
        (decoded.symm ▸ certified.2 t byCap contact)
  | finite lower upper =>
      obtain ⟨lowerFinite, upperFinite, decodedLower, decodedUpper⟩ := words
      obtain ⟨witness, bracket, first⟩ := certified.2.2.2
      have same := AffineFlow.firstContact_unique contact first
      apply windowEncloses_of_finite lowerFinite upperFinite
      simpa only [decodedLower, decodedUpper, same] using bracket

theorem RootPrefixResult.Certifies.finite_window_contact
    {window : GuardWindow} {flow : AffineFlow} {start target cap lower upper : ℝ}
    {positive : Bool} (certified : RootPrefixResult.Certifies flow start target positive cap
      (.finite lower upper)) (words : RootPrefixResult.DecodedBy window (.finite lower upper)) :
    ∃ t ≤ cap, flow.FirstContact start target positive t ∧
      WindowEncloses window t ∧ FiniteWord window.upper := by
  obtain ⟨t, bracket, contact⟩ := certified.2.2.2
  have byCap := bracket.2.trans certified.2.2.1
  exact ⟨t, byCap, contact, certified.window_encloses words byCap contact, words.2.1⟩

theorem RootPrefixResult.Certifies.selected_window_contact {result : RootPrefixResult}
    {window : GuardWindow} {flow : AffineFlow} {start target cap : ℝ} {positive : Bool}
    (certified : result.Certifies flow start target positive cap) (words : result.DecodedBy window)
    (selectedFinite : FiniteWord window.upper) :
    ∃ t ≤ cap, flow.FirstContact start target positive t ∧ WindowEncloses window t := by
  cases result with
  | omitted => exact False.elim words
  | conditional lower => exact (words.conditional_upper_nonfinite selectedFinite).elim
  | finite lower upper =>
      obtain ⟨t, byCap, contact, enclosed, _⟩ := certified.finite_window_contact words
      exact ⟨t, byCap, contact, enclosed⟩

end Navier.FirstGateTransferSource
