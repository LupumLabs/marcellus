import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-! The nonconstant trial and independent bisections of AffineEnvelope::root.
The model starts after direction and constant-rate handling. Successful
interval evaluation and midpoint containment are inputs to the proof. -/

namespace Navier.FirstGateTransferSource

open Set

structure RootErrorOracle where
  lower : ℝ → ℝ
  upper : ℝ → ℝ

def RootErrorOracle.Sound (oracle : RootErrorOracle) (error : ℝ → ℝ) (trial : ℝ) : Prop :=
  ∀ t ∈ Icc 0 trial, oracle.lower t ≤ error t ∧ error t ≤ oracle.upper t

/-- Midpoints may equal either endpoint, including in a degenerate interval. -/
def RootMidpointSound (midpoint : ℝ → ℝ → ℝ) (trial : ℝ) : Prop :=
  ∀ ⦃lower upper : ℝ⦄, 0 ≤ lower → lower ≤ upper → upper ≤ trial →
    midpoint lower upper ∈ Icc lower upper

/-- Once the oriented error is nonnegative, it is strictly positive at each
later time through the numerical search cap. -/
def RootCrosses (error : ℝ → ℝ) (cap : ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ∈ Icc 0 cap → t ∈ Icc 0 cap → s < t →
    0 ≤ error s → 0 < error t

theorem rootCrosses_of_strictMonoOn {error : ℝ → ℝ} {cap : ℝ}
    (increasing : StrictMonoOn error (Icc 0 cap)) : RootCrosses error cap := by
  intro s t hs ht earlier nonnegative
  exact nonnegative.trans_lt (increasing hs ht earlier)

theorem rootCrosses_of_negative {error : ℝ → ℝ} {cap : ℝ}
    (negative : ∀ t ∈ Icc 0 cap, error t < 0) : RootCrosses error cap := by
  intro s _ hs _ _ nonnegative
  exact ((negative s hs).not_ge nonnegative).elim

private theorem RootCrosses.negative_through {error : ℝ → ℝ} {cap bound : ℝ}
    (crosses : RootCrosses error cap) (boundInCap : bound ∈ Icc 0 cap)
    (negative : error bound < 0) : ∀ t ∈ Icc 0 bound, error t < 0 := by
  intro t ht
  rcases ht.2.lt_or_eq with earlier | same
  · exact lt_of_not_ge fun nonnegative =>
      (crosses ⟨ht.1, ht.2.trans boundInCap.2⟩ boundInCap earlier nonnegative).not_ge
        negative.le
  · simpa only [same] using negative

private theorem RootCrosses.zero_le_of_nonneg {error : ℝ → ℝ} {cap t bound : ℝ}
    (crosses : RootCrosses error cap) (ht : t ∈ Icc 0 cap)
    (boundInCap : bound ∈ Icc 0 cap) (zero : error t = 0)
    (nonnegative : 0 ≤ error bound) : t ≤ bound := by
  apply le_of_not_gt
  intro earlier
  exact (ne_of_gt (crosses boundInCap ht earlier nonnegative)) zero

/-- Each search returns its certified endpoint after the prescribed number of
updates. The lower search tests the upper error bound and the upper search
tests the lower error bound. -/
noncomputable def rootBisect (oracle : RootErrorOracle) (midpoint : ℝ → ℝ → ℝ)
    (lowerBound : Bool) : Nat → ℝ → ℝ → ℝ
  | 0, lower, upper => if lowerBound then lower else upper
  | rounds + 1, lower, upper =>
      let mid := midpoint lower upper
      if (if lowerBound then oracle.upper mid else oracle.lower mid) < 0 then
        rootBisect oracle midpoint lowerBound rounds mid upper
      else
        rootBisect oracle midpoint lowerBound rounds lower mid

/-- The search stays inside its initial interval and retains the sign of its
certified endpoint. The lower endpoint has strictly negative error and the
upper endpoint can have zero error. -/
theorem rootBisect_sound {oracle : RootErrorOracle} {error : ℝ → ℝ} {trial : ℝ}
    {midpoint : ℝ → ℝ → ℝ} (samples : oracle.Sound error trial)
    (midpoints : RootMidpointSound midpoint trial) (lowerBound : Bool) (rounds : Nat)
    {lower upper : ℝ} (lowerNonneg : 0 ≤ lower) (ordered : lower ≤ upper)
    (upperLeTrial : upper ≤ trial)
    (certified : if lowerBound then error lower < 0 else 0 ≤ error upper) :
    rootBisect oracle midpoint lowerBound rounds lower upper ∈ Icc lower upper ∧
      (if lowerBound then error (rootBisect oracle midpoint lowerBound rounds lower upper) < 0
       else 0 ≤ error (rootBisect oracle midpoint lowerBound rounds lower upper)) := by
  induction rounds generalizing lower upper with
  | zero =>
      cases lowerBound
      · exact ⟨⟨ordered, le_rfl⟩, certified⟩
      · exact ⟨⟨le_rfl, ordered⟩, certified⟩
  | succ rounds ih =>
      let mid := midpoint lower upper
      have inside : mid ∈ Icc lower upper := midpoints lowerNonneg ordered upperLeTrial
      have midNonneg := lowerNonneg.trans inside.1
      have midLeTrial := inside.2.trans upperLeTrial
      have enclosed := samples mid ⟨midNonneg, midLeTrial⟩
      by_cases negative :
          (if lowerBound then oracle.upper (midpoint lower upper)
           else oracle.lower (midpoint lower upper)) < 0
      · have keep : if lowerBound then error mid < 0 else 0 ≤ error upper := by
          cases lowerBound
          · exact certified
          · exact enclosed.2.trans_lt negative
        obtain ⟨result, sign⟩ := ih midNonneg inside.2 upperLeTrial keep
        simp only [rootBisect, if_pos negative]
        exact ⟨⟨inside.1.trans result.1, result.2⟩, sign⟩
      · have keep : if lowerBound then error lower < 0 else 0 ≤ error mid := by
          cases lowerBound
          · exact (le_of_not_gt negative).trans enclosed.1
          · exact certified
        obtain ⟨result, sign⟩ := ih lowerNonneg inside.1 midLeTrial keep
        simp only [rootBisect, if_neg negative]
        exact ⟨⟨result.1, result.2.trans inside.2⟩, sign⟩

inductive RootPrefixResult where
  | omitted
  | conditional (lower : ℝ)
  | finite (lower upper : ℝ)

/-- The conditional result represents a lower endpoint with an infinite upper
endpoint. The actual source uses 42 updates for each search that it runs. -/
noncomputable def rootPrefix (oracle : RootErrorOracle) (midpoint : ℝ → ℝ → ℝ)
    (rounds : Nat) (trial cap : ℝ) : RootPrefixResult :=
  if oracle.upper trial < 0 then
    if trial < cap then .conditional trial else .omitted
  else
    let lower := rootBisect oracle midpoint true rounds 0 trial
    if 0 ≤ oracle.lower trial then
      .finite lower (rootBisect oracle midpoint false rounds 0 trial)
    else
      .conditional lower

theorem rootPrefix_full_negative {oracle : RootErrorOracle} {midpoint : ℝ → ℝ → ℝ}
    {rounds : Nat} {cap : ℝ} (negative : oracle.upper cap < 0) :
    rootPrefix oracle midpoint rounds cap cap = .omitted := by
  simp [rootPrefix, negative]

theorem rootPrefix_truncated_negative {oracle : RootErrorOracle} {midpoint : ℝ → ℝ → ℝ}
    {rounds : Nat} {trial cap : ℝ} (negative : oracle.upper trial < 0)
    (truncated : trial < cap) :
    rootPrefix oracle midpoint rounds trial cap = .conditional trial := by
  simp [rootPrefix, negative, truncated]

theorem rootPrefix_indeterminate {oracle : RootErrorOracle} {midpoint : ℝ → ℝ → ℝ}
    {rounds : Nat} {trial cap : ℝ} (upperNonneg : 0 ≤ oracle.upper trial)
    (lowerNeg : oracle.lower trial < 0) :
    rootPrefix oracle midpoint rounds trial cap =
      .conditional (rootBisect oracle midpoint true rounds 0 trial) := by
  simp [rootPrefix, not_lt.mpr upperNonneg, not_le.mpr lowerNeg]

theorem rootPrefix_finite {oracle : RootErrorOracle} {midpoint : ℝ → ℝ → ℝ}
    {rounds : Nat} {trial cap : ℝ} (upperNonneg : 0 ≤ oracle.upper trial)
    (lowerNonneg : 0 ≤ oracle.lower trial) :
    rootPrefix oracle midpoint rounds trial cap =
      .finite (rootBisect oracle midpoint true rounds 0 trial)
        (rootBisect oracle midpoint false rounds 0 trial) := by
  simp [rootPrefix, not_lt.mpr upperNonneg, lowerNonneg]

/-- Omission covers the inclusive cap. A conditional endpoint certifies a
negative prefix. A finite bracket contains the unique zero through the cap. -/
def RootPrefixResult.Sound (error : ℝ → ℝ) (cap : ℝ) : RootPrefixResult → Prop
  | .omitted => ∀ t ∈ Icc 0 cap, error t < 0
  | .conditional lower => lower ∈ Icc 0 cap ∧ ∀ t ∈ Icc 0 lower, error t < 0
  | .finite lower upper =>
      0 ≤ lower ∧ lower ≤ upper ∧ upper ≤ cap ∧
        ∃ t ∈ Ioc lower upper, error t = 0 ∧
          (∀ s ∈ Ico 0 t, error s < 0) ∧
          ∀ s ∈ Icc 0 cap, error s = 0 → s = t

theorem RootPrefixResult.Sound.omitted_no_root {error : ℝ → ℝ} {cap t : ℝ}
    (sound : RootPrefixResult.Sound error cap .omitted) (ht : t ∈ Icc 0 cap) :
    error t ≠ 0 :=
  ne_of_lt (sound t ht)

theorem RootPrefixResult.Sound.conditional_lower_lt {error : ℝ → ℝ} {cap lower t : ℝ}
    (sound : RootPrefixResult.Sound error cap (.conditional lower)) (ht : t ∈ Icc 0 cap)
    (zero : error t = 0) : lower < t :=
  lt_of_not_ge fun earlier => (ne_of_lt (sound.2 t ⟨ht.1, earlier⟩)) zero

theorem rootPrefix_sound {oracle : RootErrorOracle} {error : ℝ → ℝ} {trial cap : ℝ}
    {midpoint : ℝ → ℝ → ℝ} (rounds : Nat)
    (trialNonneg : 0 ≤ trial) (trialLeCap : trial ≤ cap) (initial : error 0 < 0)
    (continuous : ContinuousOn error (Icc 0 trial)) (crosses : RootCrosses error cap)
    (samples : oracle.Sound error trial) (midpoints : RootMidpointSound midpoint trial) :
    (rootPrefix oracle midpoint rounds trial cap).Sound error cap := by
  have atTrial := samples trial ⟨trialNonneg, le_rfl⟩
  have trialInCap : trial ∈ Icc 0 cap := ⟨trialNonneg, trialLeCap⟩
  by_cases negative : oracle.upper trial < 0
  · have negativeThroughTrial := crosses.negative_through trialInCap (atTrial.2.trans_lt negative)
    by_cases truncated : trial < cap
    · rw [rootPrefix_truncated_negative negative truncated]
      exact ⟨trialInCap, negativeThroughTrial⟩
    · have same : trial = cap := trialLeCap.antisymm (le_of_not_gt truncated)
      subst cap
      rw [rootPrefix_full_negative negative]
      exact negativeThroughTrial
  · let lower := rootBisect oracle midpoint true rounds 0 trial
    have lowerSound : lower ∈ Icc 0 trial ∧ error lower < 0 :=
      rootBisect_sound samples midpoints true rounds le_rfl trialNonneg le_rfl initial
    have lowerInCap : lower ∈ Icc 0 cap :=
      ⟨lowerSound.1.1, lowerSound.1.2.trans trialLeCap⟩
    have negativeThroughLower := crosses.negative_through lowerInCap lowerSound.2
    by_cases nonnegative : 0 ≤ oracle.lower trial
    · rw [rootPrefix_finite (le_of_not_gt negative) nonnegative]
      let upper := rootBisect oracle midpoint false rounds 0 trial
      have upperSound : upper ∈ Icc 0 trial ∧ 0 ≤ error upper :=
        rootBisect_sound samples midpoints false rounds le_rfl trialNonneg le_rfl
          (nonnegative.trans atTrial.1)
      obtain ⟨t, ht, zero⟩ := intermediate_value_Icc upperSound.1.1
        (continuous.mono (Icc_subset_Icc_right upperSound.1.2))
        (show (0 : ℝ) ∈ Icc (error 0) (error upper) from ⟨initial.le, upperSound.2⟩)
      have rootInCap : t ∈ Icc 0 cap := ⟨ht.1, ht.2.trans (upperSound.1.2.trans trialLeCap)⟩
      have lowerLtRoot : lower < t :=
        RootPrefixResult.Sound.conditional_lower_lt ⟨lowerInCap, negativeThroughLower⟩ rootInCap zero
      refine ⟨lowerInCap.1, lowerLtRoot.le.trans ht.2, upperSound.1.2.trans trialLeCap,
        t, ⟨lowerLtRoot, ht.2⟩, zero, ?_, ?_⟩
      · intro s hs
        exact lt_of_not_ge fun nonneg =>
          (ne_of_gt (crosses ⟨hs.1, hs.2.le.trans rootInCap.2⟩ rootInCap hs.2 nonneg)) zero
      · intro s hs sz
        exact (crosses.zero_le_of_nonneg hs rootInCap sz zero.ge).antisymm
          (crosses.zero_le_of_nonneg rootInCap hs zero sz.ge)
    · rw [rootPrefix_indeterminate (le_of_not_gt negative) (lt_of_not_ge nonnegative)]
      exact ⟨lowerInCap, negativeThroughLower⟩

end Navier.FirstGateTransferSource
