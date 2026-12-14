import Navier.FirstGateTransferSource.AffineFlow
import Navier.FirstGateTransferSource.AffinePhi
import Navier.FirstGateTransferSource.RootPrefix

/-! Successful interval steps of the affine sample evaluator in
`probe/transfer/interval.rs` give an enclosure of the oriented exact-real error. -/

namespace Navier.FirstGateTransferSource

open Set

noncomputable section

/-- The decoded finite endpoints of a successful native interval. -/
structure SampleInterval where
  lower : ℝ
  upper : ℝ

namespace SampleInterval

def Encloses (interval : SampleInterval) (value : ℝ) : Prop :=
  interval.lower ≤ value ∧ value ≤ interval.upper

def point (value : ℝ) : SampleInterval := ⟨value, value⟩

theorem point_encloses (value : ℝ) : (point value).Encloses value :=
  ⟨le_rfl, le_rfl⟩

def neg (interval : SampleInterval) : SampleInterval := ⟨-interval.upper, -interval.lower⟩

theorem Encloses.neg {interval : SampleInterval} {value : ℝ}
    (enclosed : interval.Encloses value) : interval.neg.Encloses (-value) :=
  ⟨neg_le_neg enclosed.2, neg_le_neg enclosed.1⟩

def magnitude (interval : SampleInterval) : ℝ :=
  max |interval.lower| |interval.upper|

theorem Encloses.abs_le_magnitude {interval : SampleInterval} {value : ℝ}
    (enclosed : interval.Encloses value) : |value| ≤ interval.magnitude := by
  have lower : -interval.lower ≤ interval.magnitude :=
    (neg_le_abs _).trans (le_max_left _ _)
  have upper : interval.upper ≤ interval.magnitude :=
    (le_abs_self _).trans (le_max_right _ _)
  exact abs_le.mpr ⟨(neg_le.mp lower).trans enclosed.1, enclosed.2.trans upper⟩

/-- The enclosure law for one successful native interval operation.
For division, success means the divisor interval excludes zero. -/
def Outward (operation : ℝ → ℝ → ℝ) (left right result : SampleInterval) : Prop :=
  ∀ ⦃a b : ℝ⦄, left.Encloses a → right.Encloses b → result.Encloses (operation a b)

end SampleInterval

open SampleInterval

/-- Successful subtraction and division steps of `AffineEnvelope::new`. -/
structure AffineSlopeTrace (lo hi lowerRate upperRate : ℝ) (slope : SampleInterval) where
  width : SampleInterval
  rateDifference : SampleInterval
  widthSub : Outward (· - ·) (point hi) (point lo) width
  rateSub : Outward (· - ·) (point upperRate) (point lowerRate) rateDifference
  widthExcludesZero : ¬ width.Encloses 0
  slopeDiv : Outward (· / ·) rateDifference width slope

theorem AffineSlopeTrace.sound {lo hi lowerRate upperRate : ℝ} {slope : SampleInterval}
    (trace : AffineSlopeTrace lo hi lowerRate upperRate slope) :
    slope.Encloses (AffineFlow.ofEndpoints lo hi lowerRate upperRate).slope :=
  trace.slopeDiv (trace.rateSub (point_encloses upperRate) (point_encloses lowerRate))
    (trace.widthSub (point_encloses hi) (point_encloses lo))

theorem AffineSlopeTrace.hi_ne_lo {lo hi lowerRate upperRate : ℝ} {slope : SampleInterval}
    (trace : AffineSlopeTrace lo hi lowerRate upperRate slope) : hi ≠ lo := by
  intro equal
  exact trace.widthExcludesZero
    ((sub_eq_zero.mpr equal) ▸ trace.widthSub (point_encloses hi) (point_encloses lo))

/-- The upper endpoint uses the stored rate directly. Other positions use a
displacement from the lower endpoint and the enclosed slope. -/
inductive AffineRateTrace (lo hi lowerRate upperRate x : ℝ)
    (slope output : SampleInterval) where
  | upper (atUpper : x = hi) (outputRate : output = point upperRate)
  | interpolate (displacement scaled : SampleInterval)
      (offsetSub : Outward (· - ·) (point x) (point lo) displacement)
      (scaleMul : Outward (· * ·) slope displacement scaled)
      (rateAdd : Outward (· + ·) (point lowerRate) scaled output)

theorem AffineRateTrace.sound {lo hi lowerRate upperRate x : ℝ}
    {slope output : SampleInterval} (trace : AffineRateTrace lo hi lowerRate upperRate x slope output)
    (width : hi ≠ lo) (slopeInput : slope.Encloses (AffineFlow.ofEndpoints lo hi lowerRate upperRate).slope) :
    output.Encloses ((AffineFlow.ofEndpoints lo hi lowerRate upperRate).rate x) := by
  cases trace with
  | upper atUpper outputRate =>
    have upper : (AffineFlow.ofEndpoints lo hi lowerRate upperRate).rate hi = upperRate := by
      rw [AffineFlow.rate_ofEndpoints, div_mul_cancel₀ _ (sub_ne_zero.mpr width)]
      ring
    rw [atUpper, upper, outputRate]
    exact point_encloses upperRate
  | interpolate _ _ offsetSub scaleMul rateAdd =>
    rw [AffineFlow.rate_ofEndpoints]
    exact rateAdd (point_encloses lowerRate)
      (scaleMul slopeInput (offsetSub (point_encloses x) (point_encloses lo)))

/-- Decoded outputs and outward bounds for one successful execution of the Taylor branch. -/
structure PhiTaylorTrace (argument output : SampleInterval) where
  term : ℕ → SampleInterval
  product : ℕ → SampleInterval
  sum : ℕ → SampleInterval
  firstProduct : SampleInterval
  firstOmitted : SampleInterval
  ratio : SampleInterval
  denominator : SampleInterval
  tail : SampleInterval
  domain : argument.magnitude ≤ 4
  termInitial : term 0 = point 1
  sumInitial : sum 0 = term 0
  termMul : ∀ n < 32, Outward (· * ·) (term n) argument (product n)
  termDiv : ∀ n < 32, Outward (· / ·) (product n) (point (↑(n + 2) : ℝ)) (term (n + 1))
  sumAdd : ∀ n < 32, Outward (· + ·) (sum n) (term (n + 1)) (sum (n + 1))
  firstMul : Outward (· * ·) (point (term 32).magnitude) (point argument.magnitude) firstProduct
  firstDiv : Outward (· / ·) firstProduct (point 34) firstOmitted
  ratioDiv : Outward (· / ·) (point argument.magnitude) (point 35) ratio
  denominatorSub : Outward (· - ·) (point 1) ratio denominator
  tailDiv : Outward (· / ·) firstOmitted denominator tail
  finishAdd : Outward (· + ·) (sum 32) ⟨-tail.upper, tail.upper⟩ output

theorem PhiTaylorTrace.sound {argument output : SampleInterval} {z : ℝ}
    (trace : PhiTaylorTrace argument output) (input : argument.Encloses z) :
    output.Encloses (affinePhi z) := by
  have termInitial : (trace.term 0).Encloses 1 := by
    rw [trace.termInitial]
    exact point_encloses 1
  have sumInitial : (trace.sum 0).Encloses 1 := trace.sumInitial.symm ▸ termInitial
  obtain ⟨termEnclosed, sumEnclosed⟩ :=
    affinePhi_loop_encloses Encloses (product := trace.product) input termInitial sumInitial
      trace.termMul (fun n active {p} hp => trace.termDiv n active hp (point_encloses _))
      trace.sumAdd (le_refl 32)
  have magnitude := point_encloses argument.magnitude
  have firstProduct := trace.firstMul (point_encloses (trace.term 32).magnitude) magnitude
  have firstOmitted := trace.firstDiv firstProduct (point_encloses 34)
  have ratio := trace.ratioDiv magnitude (point_encloses 35)
  have denominator := trace.denominatorSub (point_encloses 1) ratio
  have tailBound : affinePhiRemainder (trace.term 32).magnitude argument.magnitude ≤
      trace.tail.upper := (trace.tailDiv firstOmitted denominator).2
  have argumentBound := input.abs_le_magnitude
  have enlarged := affinePhiRemainder_mono_term termEnclosed.abs_le_magnitude
    ((abs_nonneg z).trans argumentBound) trace.domain
  have correction : (⟨-trace.tail.upper, trace.tail.upper⟩ : SampleInterval).Encloses
      (affinePhi z - affinePhiSum z 32) :=
    abs_le.mp ((affinePhi_taylor_bound argumentBound trace.domain).trans (enlarged.trans tailBound))
  simpa only [add_comm (affinePhiSum z 32), sub_add_cancel] using
    trace.finishAdd sumEnclosed correction

/-- The zero interval returns an exact one before the Taylor loop. -/
inductive PhiSampleTrace (argument output : SampleInterval) where
  | zero (argumentZero : argument = point 0) (outputOne : output = point 1)
  | taylor (trace : PhiTaylorTrace argument output)

theorem PhiSampleTrace.sound {argument output : SampleInterval} {z : ℝ}
    (trace : PhiSampleTrace argument output) (input : argument.Encloses z) :
    output.Encloses (affinePhi z) := by
  cases trace with
  | zero argumentZero outputOne =>
    rw [argumentZero] at input
    have zero : z = 0 := le_antisymm input.2 input.1
    rw [zero, affinePhi_zero, outputOne]
    exact point_encloses 1
  | taylor trace => exact trace.sound input

/-- One successful evaluation of the root search's error closure at `time`.
The slope and the starting velocity are the intervals used by `evolve`. -/
structure AffineSampleTrace (start target : ℝ) (positive : Bool) (time : ℝ)
    (slope rate result : SampleInterval) where
  rateTime : SampleInterval
  exponent : SampleInterval
  phi : SampleInterval
  displacement : SampleInterval
  position : SampleInterval
  error : SampleInterval
  rateTimeMul : Outward (· * ·) rate (point time) rateTime
  exponentMul : Outward (· * ·) slope (point time) exponent
  phiEvaluation : PhiSampleTrace exponent phi
  displacementMul : Outward (· * ·) rateTime phi displacement
  positionAdd : Outward (· + ·) (point start) displacement position
  targetSub : Outward (· - ·) position (point target) error
  orientation : result = if positive then error else error.neg

theorem AffineSampleTrace.sound {flow : AffineFlow} {start target time : ℝ} {positive : Bool}
    {slope rate result : SampleInterval}
    (trace : AffineSampleTrace start target positive time slope rate result)
    (slopeInput : slope.Encloses flow.slope) (rateInput : rate.Encloses (flow.rate start)) :
    result.Encloses (flow.error start target positive time) := by
  have rateTime := trace.rateTimeMul rateInput (point_encloses time)
  have exponent := trace.exponentMul slopeInput (point_encloses time)
  have displacement := trace.displacementMul rateTime (trace.phiEvaluation.sound exponent)
  have position := trace.positionAdd (point_encloses start) displacement
  have error := trace.targetSub position (point_encloses target)
  rw [trace.orientation, AffineFlow.error, flow.evolve_eq_phi]
  cases positive
  · exact error.neg
  · exact error

/-- Extend the decoded samples to an oracle by using the exact error off the trace. -/
def RootErrorOracle.ofAffineSamples (flow : AffineFlow) (start target : ℝ)
    (positive : Bool) (samples : ℝ → Option SampleInterval) : RootErrorOracle where
  lower time := match samples time with
    | some interval => interval.lower
    | none => flow.error start target positive time
  upper time := match samples time with
    | some interval => interval.upper
    | none => flow.error start target positive time

theorem RootErrorOracle.ofAffineSamples_sound {flow : AffineFlow} {start target trial : ℝ}
    {positive : Bool} {samples : ℝ → Option SampleInterval} {slope rate : SampleInterval}
    (slopeInput : slope.Encloses flow.slope) (rateInput : rate.Encloses (flow.rate start))
    (traces : ∀ ⦃time result⦄, time ∈ Icc 0 trial → samples time = some result →
      Nonempty (AffineSampleTrace start target positive time slope rate result)) :
    (RootErrorOracle.ofAffineSamples flow start target positive samples).Sound
      (flow.error start target positive) trial := by
  intro time inside
  cases sample : samples time with
  | none => simp [RootErrorOracle.ofAffineSamples, sample]
  | some result =>
    obtain ⟨trace⟩ := traces inside sample
    simpa only [RootErrorOracle.ofAffineSamples, sample, Encloses] using
      trace.sound slopeInput rateInput

end

end Navier.FirstGateTransferSource
