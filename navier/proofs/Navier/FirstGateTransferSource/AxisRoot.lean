import Navier.FirstGateTransferSource.AffineRoot
import Mathlib.Tactic.LinearCombination

/-! Combining the two scalar envelopes for a prospective guard in one cell and hold. -/

namespace Navier.FirstGateTransferSource

open Set AffineFlow

noncomputable section

private theorem directed_sub_le_iff (positive : Bool) (x y target : ℝ) :
    directed positive (x - target) ≤ directed positive (y - target) ↔
      directed positive x ≤ directed positive y := by
  cases positive
  · change -(x - target) ≤ -(y - target) ↔ -x ≤ -y
    rw [neg_le_neg_iff, neg_le_neg_iff, sub_le_sub_iff_right]
  · exact sub_le_sub_iff_right _

private theorem directed_rate_difference (flow : AffineFlow) (x y target : ℝ) (positive : Bool) :
    directed positive (flow.rate x) - directed positive (flow.rate y) =
      flow.slope * (directed positive (x - target) - directed positive (y - target)) := by
  cases positive <;> simp [rate, directed] <;> ring

private theorem hasDerivAt_directed_error (flow : AffineFlow) (start target : ℝ)
    (positive : Bool) (t : ℝ) :
    HasDerivAt (flow.error start target positive) (directed positive (flow.rate (flow.evolve start t))) t := by
  rw [directed_rate_evolve]
  exact flow.hasDerivAt_error start target positive t

/-- The integrating factor uses the faster slope. The rate comparison is
evaluated along the slower curve, on the interval where its location is known. -/
private theorem compare_directed_error {slower faster : AffineFlow}
    {slowStart fastStart target time lo hi : ℝ} {positive : Bool} (nonneg : 0 ≤ time)
    (ordered : directed positive slowStart ≤ directed positive fastStart)
    (rateOrder : ∀ x ∈ Icc lo hi, directed positive (slower.rate x) ≤ directed positive (faster.rate x))
    (located : ∀ t ∈ Icc 0 time, slower.evolve slowStart t ∈ Icc lo hi) :
    slower.error slowStart target positive time ≤ faster.error fastStart target positive time := by
  let slowError := slower.error slowStart target positive
  let fastError := faster.error fastStart target positive
  let weight := fun t => Real.exp (-faster.slope * t)
  let difference := fun t => weight t * (slowError t - fastError t)
  let forcing := fun t => weight t * (directed positive (slower.rate (slower.evolve slowStart t)) -
    directed positive (faster.rate (slower.evolve slowStart t)))
  have continuous : Continuous difference :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((slower.continuous_error ..).sub (faster.continuous_error ..))
  have derivative (t : ℝ) (_ : t ∈ interior (Icc 0 time)) :
      HasDerivWithinAt difference (forcing t) (interior (Icc 0 time)) t := by
    have weightDerivative : HasDerivAt weight (weight t * -faster.slope) t := by
      simpa only [weight, id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-faster.slope)).exp
    have product := weightDerivative.mul ((hasDerivAt_directed_error slower slowStart target positive t).sub
      (hasDerivAt_directed_error faster fastStart target positive t))
    apply product.hasDerivWithinAt.congr_deriv
    change weight t * -faster.slope * (slowError t - fastError t) + weight t *
      (directed positive (slower.rate (slower.evolve slowStart t)) -
        directed positive (faster.rate (faster.evolve fastStart t))) = forcing t
    dsimp only [forcing, slowError, fastError, error]
    linear_combination (weight t) * (directed_rate_difference faster
      (slower.evolve slowStart t) (faster.evolve fastStart t) target positive)
  have antitone := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) time)
    continuous.continuousOn derivative fun t ht => by
      have inside : t ∈ Ioo 0 time := by simpa only [interior_Icc] using ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (rateOrder _ (located t ⟨inside.1.le, inside.2.le⟩)))
  have initial : difference 0 ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    apply sub_nonpos.mpr
    simpa only [slowError, fastError, error_zero] using (directed_sub_le_iff positive _ _ target).mpr ordered
  have final := (antitone ⟨le_rfl, nonneg⟩ ⟨nonneg, le_rfl⟩ nonneg).trans initial
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right final (Real.exp_pos _))

private theorem located_through_contact {flow : AffineFlow} {start target time lo hi : ℝ}
    {positive : Bool} (startInCell : start ∈ Icc lo hi) (targetInCell : target ∈ Icc lo hi)
    (contact : flow.FirstContact start target positive time) :
    ∀ t ∈ Icc 0 time, flow.evolve start t ∈ Icc lo hi := by
  intro t ht
  have reached := (flow.error_eq_zero_iff start target positive time).mp contact.at_target
  have between : flow.error start target positive 0 ≤ flow.error start target positive t ∧
      flow.error start target positive t ≤ flow.error start target positive time := by
    by_cases zero : time = 0
    · have same : t = 0 := le_antisymm (ht.2.trans zero.le) ht.1
      simp [same, zero]
    have later := lt_of_le_of_ne contact.time_nonneg (Ne.symm zero)
    have monotone := (strictMono_error_of_rate_pos (target := target) (contact.rate_pos later)).monotone
    exact ⟨monotone ht.1, monotone ht.2⟩
  have fromStart : directed positive start ≤ directed positive (flow.evolve start t) := by
    apply (directed_sub_le_iff positive _ _ target).mp
    simpa only [error, evolve_zero] using between.1
  have toTarget : directed positive (flow.evolve start t) ≤ directed positive target := by
    apply (directed_sub_le_iff positive _ _ target).mp
    simpa only [error, reached] using between.2
  cases positive
  · have left : target ≤ flow.evolve start t := by simpa [directed] using toTarget
    have right : flow.evolve start t ≤ start := by simpa [directed] using fromStart
    exact ⟨targetInCell.1.trans left, right.trans startInCell.2⟩
  · exact ⟨startInCell.1.trans fromStart, toTarget.trans targetInCell.2⟩

private theorem target_rate_nonneg_at_contact {flow : AffineFlow} {start target time : ℝ}
    {positive : Bool} (contact : flow.FirstContact start target positive time) :
    0 ≤ directed positive (flow.rate target) := by
  by_cases zero : time = 0
  · have same : start = target := by
      simpa only [zero, evolve_zero] using
        (flow.error_eq_zero_iff start target positive time).mp contact.at_target
    rw [← same]
    exact contact.enters_at_zero zero
  exact (contact.target_rate_pos (lt_of_le_of_ne contact.time_nonneg (Ne.symm zero))).le

/-- A slower contact bounds a faster contact from above. Both velocity laws
need only be ordered on the closed cell containing the slower start and target. -/
theorem AffineFlow.firstContact_of_faster {slower faster : AffineFlow}
    {slowStart fastStart target time lo hi : ℝ} {positive : Bool}
    (slowStartInCell : slowStart ∈ Icc lo hi) (targetInCell : target ∈ Icc lo hi)
    (ordered : directed positive slowStart ≤ directed positive fastStart)
    (fastIncoming : directed positive fastStart ≤ directed positive target)
    (rateOrder : ∀ x ∈ Icc lo hi, directed positive (slower.rate x) ≤ directed positive (faster.rate x))
    (contact : slower.FirstContact slowStart target positive time) :
    ∃ t ∈ Icc 0 time, faster.FirstContact fastStart target positive t := by
  by_cases atEntrance : fastStart = target
  · refine ⟨0, ⟨le_rfl, contact.time_nonneg⟩, (firstContact_at_target_iff atEntrance).mpr ⟨rfl, ?_⟩⟩
    rw [atEntrance]
    exact (target_rate_nonneg_at_contact contact).trans (rateOrder target targetInCell)
  have fastBefore : faster.error fastStart target positive 0 < 0 :=
    affineRoot_incoming_of_order (by cases positive <;> simpa [directed] using fastIncoming) atEntrance
  have comparison := compare_directed_error contact.time_nonneg ordered rateOrder
    (located_through_contact slowStartInCell targetInCell contact) (target := target)
  rw [contact.at_target] at comparison
  exact firstContact_of_error_nonneg contact.time_nonneg fastBefore comparison

private theorem rate_interpolation (flow : AffineFlow) {lo hi : ℝ} (x : ℝ) (width : lo < hi) :
    flow.rate x = (1 - (x - lo) / (hi - lo)) * flow.rate lo + (x - lo) / (hi - lo) * flow.rate hi := by
  simp only [rate]
  field_simp [sub_ne_zero.mpr width.ne']
  ring

private theorem rate_order_on_cell {lower upper : AffineFlow} {lo hi x : ℝ} (width : lo < hi)
    (inside : x ∈ Icc lo hi) (left : lower.rate lo ≤ upper.rate lo) (right : lower.rate hi ≤ upper.rate hi) :
    lower.rate x ≤ upper.rate x := by
  have rightWeight : 0 ≤ (x - lo) / (hi - lo) := div_nonneg (sub_nonneg.mpr inside.1) (sub_pos.mpr width).le
  have leftWeight : 0 ≤ 1 - (x - lo) / (hi - lo) := sub_nonneg.mpr
    ((div_le_one₀ (sub_pos.mpr width)).2 (sub_le_sub_right inside.2 lo))
  rw [rate_interpolation lower x width, rate_interpolation upper x width]
  exact add_le_add (mul_le_mul_of_nonneg_left left leftWeight) (mul_le_mul_of_nonneg_left right rightWeight)

/-- The voxel planes, the two endpoint-rate intervals, and the incoming interval on one axis. -/
structure AxisRootBounds where
  cellLower : ℝ
  cellUpper : ℝ
  leftRateLower : ℝ
  leftRateUpper : ℝ
  rightRateLower : ℝ
  rightRateUpper : ℝ
  startLower : ℝ
  startUpper : ℝ

namespace AxisRootBounds

def lowerFlow (bounds : AxisRootBounds) : AffineFlow :=
  ofEndpoints bounds.cellLower bounds.cellUpper bounds.leftRateLower bounds.rightRateLower

def upperFlow (bounds : AxisRootBounds) : AffineFlow :=
  ofEndpoints bounds.cellLower bounds.cellUpper bounds.leftRateUpper bounds.rightRateUpper

def fast (bounds : AxisRootBounds) (positive : Bool) : AffineFlow × ℝ :=
  if positive then (bounds.upperFlow, bounds.startUpper) else (bounds.lowerFlow, bounds.startLower)

def slow (bounds : AxisRootBounds) (positive : Bool) : AffineFlow × ℝ :=
  if positive then (bounds.lowerFlow, bounds.startLower) else (bounds.upperFlow, bounds.startUpper)

structure Covers (bounds : AxisRootBounds) (flow : AffineFlow) (start target : ℝ) (positive : Bool) : Prop where
  width : bounds.cellLower < bounds.cellUpper
  start_lower_in_cell : bounds.cellLower ≤ bounds.startLower
  start_upper_in_cell : bounds.startUpper ≤ bounds.cellUpper
  initial : start ∈ Icc bounds.startLower bounds.startUpper
  target_in_cell : target ∈ Icc bounds.cellLower bounds.cellUpper
  incoming : directed positive (bounds.fast positive).2 ≤ directed positive target
  left_rate : flow.rate bounds.cellLower ∈ Icc bounds.leftRateLower bounds.leftRateUpper
  right_rate : flow.rate bounds.cellUpper ∈ Icc bounds.rightRateLower bounds.rightRateUpper

private theorem Covers.rate_bounds {bounds : AxisRootBounds} {flow : AffineFlow} {start target x : ℝ}
    {positive : Bool} (covers : bounds.Covers flow start target positive)
    (inside : x ∈ Icc bounds.cellLower bounds.cellUpper) :
    bounds.lowerFlow.rate x ≤ flow.rate x ∧ flow.rate x ≤ bounds.upperFlow.rate x := by
  refine ⟨rate_order_on_cell covers.width inside ?_ ?_, rate_order_on_cell covers.width inside ?_ ?_⟩
  · simpa only [lowerFlow, rate_ofEndpoints_left] using covers.left_rate.1
  · simpa only [lowerFlow, rate_ofEndpoints_right covers.width] using covers.right_rate.1
  · simpa only [upperFlow, rate_ofEndpoints_left] using covers.left_rate.2
  · simpa only [upperFlow, rate_ofEndpoints_right covers.width] using covers.right_rate.2

private theorem Covers.starts_ordered {bounds : AxisRootBounds} {flow : AffineFlow} {start target : ℝ}
    {positive : Bool} (covers : bounds.Covers flow start target positive) :
    directed positive (bounds.slow positive).2 ≤ directed positive start ∧
      directed positive start ≤ directed positive (bounds.fast positive).2 := by
  cases positive
  · exact ⟨neg_le_neg covers.initial.2, neg_le_neg covers.initial.1⟩
  · exact covers.initial

private theorem Covers.fast_contact {bounds : AxisRootBounds} {flow : AffineFlow} {start target t : ℝ}
    {positive : Bool} (covers : bounds.Covers flow start target positive)
    (contact : flow.FirstContact start target positive t) :
    ∃ s ∈ Icc 0 t, (bounds.fast positive).1.FirstContact (bounds.fast positive).2 target positive s := by
  have startInCell : start ∈ Icc bounds.cellLower bounds.cellUpper :=
    ⟨covers.start_lower_in_cell.trans covers.initial.1, covers.initial.2.trans covers.start_upper_in_cell⟩
  apply AffineFlow.firstContact_of_faster startInCell covers.target_in_cell
    covers.starts_ordered.2 covers.incoming _ contact
  intro x inside
  have rates := covers.rate_bounds inside
  cases positive
  · exact neg_le_neg rates.1
  · exact rates.2

private theorem Covers.contact_of_slow {bounds : AxisRootBounds} {flow : AffineFlow} {start target t : ℝ}
    {positive : Bool} (covers : bounds.Covers flow start target positive)
    (contact : (bounds.slow positive).1.FirstContact (bounds.slow positive).2 target positive t) :
    ∃ s ∈ Icc 0 t, flow.FirstContact start target positive s := by
  have slowStartInCell : (bounds.slow positive).2 ∈ Icc bounds.cellLower bounds.cellUpper := by
    have ordered := covers.initial.1.trans covers.initial.2
    cases positive
    · exact ⟨covers.start_lower_in_cell.trans ordered, covers.start_upper_in_cell⟩
    · exact ⟨covers.start_lower_in_cell, ordered.trans covers.start_upper_in_cell⟩
  apply AffineFlow.firstContact_of_faster slowStartInCell covers.target_in_cell
    covers.starts_ordered.1 (covers.starts_ordered.2.trans covers.incoming) _ contact
  intro x inside
  have rates := covers.rate_bounds inside
  cases positive
  · exact neg_le_neg rates.2
  · exact rates.1

end AxisRootBounds

private def axisRootWithLower (lower : ℝ) : RootPrefixResult → RootPrefixResult
  | .finite _ upper => .finite lower upper
  | .omitted | .conditional _ => .conditional lower

/-- The fast result supplies presence and the lower endpoint. The slow result
supplies the upper endpoint when it is finite. -/
def axisRoot (fast slow : RootPrefixResult) : RootPrefixResult :=
  match fast with
  | .omitted => .omitted
  | .conditional lower | .finite lower _ => axisRootWithLower lower slow

private theorem axisRootWithLower_sound {flow slower : AffineFlow} {start slowStart target cap lower : ℝ}
    {positive : Bool} {slow : RootPrefixResult} (lowerInCap : lower ∈ Icc 0 cap)
    (lowerBound : ∀ t ≤ cap, flow.FirstContact start target positive t → lower ≤ t)
    (contactOfSlow : ∀ t, slower.FirstContact slowStart target positive t →
      ∃ s ∈ Icc 0 t, flow.FirstContact start target positive s)
    (slowSound : slow.Certifies slower slowStart target positive cap) :
    (axisRootWithLower lower slow).Certifies flow start target positive cap := by
  cases slow with
  | omitted => exact ⟨lowerInCap, lowerBound⟩
  | conditional _ => exact ⟨lowerInCap, lowerBound⟩
  | finite _ upper =>
    obtain ⟨_, _, upperLeCap, t, bracket, slowContact⟩ := slowSound
    obtain ⟨s, bySlow, contact⟩ := contactOfSlow t slowContact
    have byUpper := bySlow.2.trans bracket.2
    have afterLower := lowerBound s (byUpper.trans upperLeCap) contact
    exact ⟨lowerInCap.1, afterLower.trans byUpper, upperLeCap, s, ⟨afterLower, byUpper⟩, contact⟩

/-- `AxisFlow::first_root` gives a certified prospective contact result for the
exact field. An omitted fast result does not require evaluating the slow envelope. -/
theorem axisRoot_sound {bounds : AxisRootBounds} {flow : AffineFlow} {start target cap : ℝ}
    {positive : Bool} {fast slow : RootPrefixResult} (covers : bounds.Covers flow start target positive)
    (fastSound : fast.Certifies (bounds.fast positive).1 (bounds.fast positive).2 target positive cap)
    (slowSound : fast ≠ .omitted →
      slow.Certifies (bounds.slow positive).1 (bounds.slow positive).2 target positive cap) :
    (axisRoot fast slow).Certifies flow start target positive cap := by
  have transferLower {lower : ℝ} (bound : ∀ t ≤ cap,
      (bounds.fast positive).1.FirstContact (bounds.fast positive).2 target positive t → lower ≤ t)
      (t : ℝ) (byCap : t ≤ cap) (contact : flow.FirstContact start target positive t) : lower ≤ t := by
    obtain ⟨s, earlier, fastContact⟩ := covers.fast_contact contact
    exact (bound s (earlier.2.trans byCap) fastContact).trans earlier.2
  cases fast with
  | omitted =>
    intro t byCap contact
    obtain ⟨s, earlier, fastContact⟩ := covers.fast_contact contact
    exact fastSound s (earlier.2.trans byCap) fastContact
  | conditional lower =>
    exact axisRootWithLower_sound fastSound.1 (transferLower fastSound.2)
      (fun _ => covers.contact_of_slow) (slowSound (by simp))
  | finite lower upper =>
    obtain ⟨nonneg, ordered, byCap, t, bracket, fastContact⟩ := fastSound
    have bound (s : ℝ) (_ : s ≤ cap)
        (other : (bounds.fast positive).1.FirstContact (bounds.fast positive).2 target positive s) :
        lower ≤ s := firstContact_unique fastContact other ▸ bracket.1
    exact axisRootWithLower_sound ⟨nonneg, ordered.trans byCap⟩ (transferLower bound)
      (fun _ => covers.contact_of_slow) (slowSound (by simp))

private def reverseBounds : AxisRootBounds := ⟨0, 1, -2, -1, -2, -1, 1 / 2, 3 / 4⟩

private def reverseField : AffineFlow := ⟨-3 / 2, 0⟩

/-- In negative orientation the lower velocity and lower coordinate give the
fast bound. The upper velocity and upper coordinate give the slow bound. -/
theorem axisRoot_reverse_uncertain_rates :
    RootPrefixResult.Certifies reverseField (2 / 3) 0 false 1
      (axisRoot (.finite (1 / 4) (1 / 4)) (.finite (3 / 4) (3 / 4))) ∧
    reverseField.FirstContact (2 / 3) 0 false (4 / 9) := by
  have covers : reverseBounds.Covers reverseField (2 / 3) 0 false := by
    constructor <;> norm_num [reverseBounds, reverseField, AxisRootBounds.fast, directed, rate, mem_Icc]
  have fast : (reverseBounds.fast false).1.FirstContact (reverseBounds.fast false).2 0 false (1 / 4) := by
    refine (firstContact_of_zero_slope_iff ?_ ?_ ?_).mpr ?_ <;>
      norm_num [reverseBounds, AxisRootBounds.fast, AxisRootBounds.lowerFlow, ofEndpoints, directed, rate]
  have slow : (reverseBounds.slow false).1.FirstContact (reverseBounds.slow false).2 0 false (3 / 4) := by
    refine (firstContact_of_zero_slope_iff ?_ ?_ ?_).mpr ?_ <;>
      norm_num [reverseBounds, AxisRootBounds.slow, AxisRootBounds.upperFlow, ofEndpoints, directed, rate]
  constructor
  · apply axisRoot_sound covers
    · exact ⟨by norm_num, le_rfl, by norm_num, 1 / 4, ⟨le_rfl, le_rfl⟩, fast⟩
    · exact fun _ => ⟨by norm_num, le_rfl, by norm_num, 3 / 4, ⟨le_rfl, le_rfl⟩, slow⟩
  · refine (firstContact_of_zero_slope_iff ?_ ?_ ?_).mpr ?_ <;>
      norm_num [reverseField, rate, directed]

end

end Navier.FirstGateTransferSource
