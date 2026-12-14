import Navier.ZeroNormalFaceSource.Generated
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

namespace Navier.ZeroNormalFaceSource

open Aeneas.Std Aeneas.Std.Result NavierZeroNormalFaceSource

abbrev wordScale : ℤ := 16777216

def clockProduct (i : ZeroNormalFaceInput) : ℤ :=
  i.a.axial_at_origin.val * (i.clock.deadline.val - i.clock.launch.val)

def distanceProduct (i : ZeroNormalFaceInput) : ℤ :=
  wordScale * (i.finish_x.val - i.start_x.val)

def gateProduct (i : ZeroNormalFaceInput) : ℤ :=
  i.a.axial_at_origin.val * i.gate_lower.val

def referenceProduct (i : ZeroNormalFaceInput) : ℤ :=
  i.a.lateral_at_origin.val * i.finish_x.val

def axialProduct (mode : ZeroNormalFaceMode) (x : I64) : ℤ :=
  mode.axial_at_origin.val * wordScale + mode.axial_slope.val * x.val

structure CheckedCalibration (i : ZeroNormalFaceInput) : Prop where
  launchOnFace : i.start_z.val = 0
  normalZeroA : i.a.normal_at_face.val = 0
  normalZeroB : i.b.normal_at_face.val = 0
  patchXLower : i.patch.x_lower.val < i.start_x.val
  finishAhead : i.start_x.val < i.finish_x.val
  patchXUpper : i.finish_x.val < i.patch.x_upper.val
  patchYLower : i.patch.y_lower.val < i.start_y.val
  patchYUpper : i.start_y.val < i.patch.y_upper.val
  holdStartNonneg : 0 ≤ i.clock.hold_start.val
  holdStart : i.clock.hold_start.val ≤ i.clock.launch.val
  launchBeforeTick : i.clock.launch.val < i.clock.hold_end.val
  deadlineAfterLaunch : i.clock.launch.val ≤ i.clock.deadline.val
  deadlineInHold : i.clock.deadline.val ≤ i.clock.hold_end.val
  gateOrdered : i.gate_lower.val ≤ i.gate_upper.val
  axialBasePos : 0 < i.a.axial_at_origin.val
  lateralBasePos : 0 < i.a.lateral_at_origin.val
  sameAxialBase : i.a.axial_at_origin.val = i.b.axial_at_origin.val
  sameLateralBase : i.a.lateral_at_origin.val = i.b.lateral_at_origin.val
  oppositeSlopes : i.a.axial_slope.val * i.b.axial_slope.val < 0
  lateralSlopeA : i.a.axial_slope.val = 2 * i.a.lateral_slope.val
  lateralSlopeB : i.b.axial_slope.val = 2 * i.b.lateral_slope.val
  positiveLaunchX : 0 < i.start_x.val
  launchOnReference : i.a.axial_at_origin.val * i.start_y.val =
    i.a.lateral_at_origin.val * i.start_x.val
  forwardAStart : 0 < axialProduct i.a i.start_x
  forwardAFinish : 0 < axialProduct i.a i.finish_x
  forwardBStart : 0 < axialProduct i.b i.start_x
  forwardBFinish : 0 < axialProduct i.b i.finish_x
  byCriticalTime : clockProduct i ≤ distanceProduct i
  aboveCriticalY : referenceProduct i ≤ gateProduct i

def CheckedVerdict (i : ZeroNormalFaceInput) : ZeroNormalFaceVerdict → Prop
  | .Excluded => clockProduct i < distanceProduct i ∨ referenceProduct i < gateProduct i
  | .RelaxedOnlyHit => clockProduct i = distanceProduct i ∧
      referenceProduct i = gateProduct i ∧
      referenceProduct i < i.a.axial_at_origin.val * i.patch.y_upper.val

private abbrev Return := core.result.Result ZeroNormalFaceVerdict ZeroNormalFaceRefusal

private theorem bind_ok {α β : Type} {op : Result α} {next : α → Result β}
    {output : β} (call : (op >>= next) = .ok output) :
    ∃ value, op = .ok value ∧ next value = .ok output := by
  cases op <;> simp_all

private theorem matched {op : Result Bool} {next : Result Return}
    {refusal : ZeroNormalFaceRefusal} {verdict : ZeroNormalFaceVerdict}
    (call : (op >>= fun b => if b then next else .ok (.Err refusal)) = .ok (.Ok verdict)) :
    op = .ok true ∧ next = .ok (.Ok verdict) := by
  obtain ⟨b, hb, h⟩ := bind_ok call
  cases b <;> simp_all

private theorem pass_true {condition : Prop} [Decidable condition] {next : Result Return}
    {refusal : ZeroNormalFaceRefusal} {verdict : ZeroNormalFaceVerdict}
    (call : (if condition then next else .ok (.Err refusal)) = .ok (.Ok verdict)) :
    condition ∧ next = .ok (.Ok verdict) := by
  by_cases h : condition
  · rw [if_pos h] at call
    exact ⟨h, call⟩
  · rw [if_neg h] at call
    cases call

private theorem pass_false {condition : Prop} [Decidable condition] {next : Result Return}
    {refusal : ZeroNormalFaceRefusal} {verdict : ZeroNormalFaceVerdict}
    (call : (if condition then .ok (.Err refusal) else next) = .ok (.Ok verdict)) :
    ¬condition ∧ next = .ok (.Ok verdict) := by
  by_cases h : condition
  · rw [if_pos h] at call
    cases call
  · rw [if_neg h] at call
    exact ⟨h, call⟩

private theorem scale_value : ZERO_NORMAL_FACE_DENOMINATOR.val = wordScale := by
  norm_num [ZERO_NORMAL_FACE_DENOMINATOR]

private theorem product_value {a b : I64} {r : I128} (call : product a b = .ok r) :
    r.val = a.val * b.val := by
  unfold product at call
  simp only [lift, bind_tc_ok] at call
  change IScalar.mul _ _ = .ok r at call
  have spec := IScalar.mul_equiv (core.convert.num.FromI128I64.from a)
    (core.convert.num.FromI128I64.from b)
  rw [call] at spec
  simpa only [core.convert.num.FromI128I64.from_val_eq] using spec.2.2.1

private theorem scaled_difference_value {a b c : I64} {r : I128}
    (call : scaled_difference a b c = .ok r) : r.val = a.val * (b.val - c.val) := by
  unfold scaled_difference at call
  obtain ⟨m, hm, call⟩ := bind_ok call
  obtain ⟨n, hn, call⟩ := bind_ok call
  have spec := IScalar.sub_equiv m n
  rw [call] at spec
  rw [spec.2.1, product_value hm, product_value hn, mul_sub]

private theorem positive_axial_value {mode : ZeroNormalFaceMode} {x : I64}
    (call : positive_axial mode x = .ok true) : 0 < axialProduct mode x := by
  unfold positive_axial at call
  obtain ⟨m, hm, call⟩ := bind_ok call
  obtain ⟨n, hn, call⟩ := bind_ok call
  obtain ⟨speed, hs, call⟩ := bind_ok call
  have spec := IScalar.add_equiv m n
  rw [hs] at spec
  have positive : (0#i128) < speed := by simpa using call
  simpa [axialProduct, spec.2.1, product_value hm, product_value hn, scale_value] using
    (IScalar.lt_equiv _ _).mp positive

private theorem matching_slope_value {mode : ZeroNormalFaceMode}
    (call : matching_slope mode = .ok true) :
    mode.axial_slope.val = 2 * mode.lateral_slope.val := by
  unfold matching_slope at call
  simp only [lift, bind_tc_ok] at call
  obtain ⟨r, hr, call⟩ := bind_ok call
  have eq : core.convert.num.FromI128I64.from mode.axial_slope = r := by simpa using call
  simpa [core.convert.num.FromI128I64.from_val_eq, product_value hr] using
    congrArg IScalar.val eq

set_option maxHeartbeats 1000000 in
/-- A successful return from the emitted checker establishes every word condition.
The statement uses the returned classification when specifying strictness. -/
theorem check_words_sound {i : ZeroNormalFaceInput} {verdict : ZeroNormalFaceVerdict}
    (accepted : check_zero_normal_face i = .ok (.Ok verdict)) :
    CheckedCalibration i ∧ CheckedVerdict i verdict := by
  unfold check_zero_normal_face at accepted
  obtain ⟨startZ, accepted⟩ := pass_false accepted
  obtain ⟨normalA, accepted⟩ := pass_false accepted
  obtain ⟨normalB, accepted⟩ := pass_false accepted
  obtain ⟨patchXL, accepted⟩ := pass_true accepted
  obtain ⟨finishAhead, accepted⟩ := pass_true accepted
  obtain ⟨patchXU, accepted⟩ := pass_true accepted
  obtain ⟨patchYL, accepted⟩ := pass_true accepted
  obtain ⟨patchYU, accepted⟩ := pass_true accepted
  obtain ⟨holdStartNonneg, accepted⟩ := pass_true accepted
  obtain ⟨holdStart, accepted⟩ := pass_true accepted
  obtain ⟨launchBeforeTick, accepted⟩ := pass_true accepted
  obtain ⟨deadlineAfterLaunch, accepted⟩ := pass_true accepted
  obtain ⟨deadlineInHold, accepted⟩ := pass_true accepted
  obtain ⟨validGate, accepted⟩ := pass_false accepted
  obtain ⟨vPos, accepted⟩ := pass_true accepted
  obtain ⟨wPos, accepted⟩ := pass_true accepted
  obtain ⟨sameV, accepted⟩ := pass_true accepted
  obtain ⟨sameW, accepted⟩ := pass_true accepted
  obtain ⟨opposite, oppositeValue, accepted⟩ := bind_ok accepted
  obtain ⟨oppositeNeg, accepted⟩ := pass_true accepted
  obtain ⟨slopeA, accepted⟩ := matched accepted
  obtain ⟨slopeB, accepted⟩ := matched accepted
  obtain ⟨xPos, accepted⟩ := pass_false accepted
  obtain ⟨vy, vyValue, accepted⟩ := bind_ok accepted
  obtain ⟨wx, wxValue, accepted⟩ := bind_ok accepted
  obtain ⟨launchCalibrated, accepted⟩ := pass_false accepted
  obtain ⟨forwardAStart, accepted⟩ := matched accepted
  obtain ⟨forwardAFinish, accepted⟩ := matched accepted
  obtain ⟨forwardBStart, accepted⟩ := matched accepted
  obtain ⟨forwardBFinish, accepted⟩ := matched accepted
  obtain ⟨deadline, deadlineValue, accepted⟩ := bind_ok accepted
  obtain ⟨criticalTime, criticalTimeValue, accepted⟩ := bind_ok accepted
  obtain ⟨beforeTime, accepted⟩ := pass_false accepted
  obtain ⟨gate, gateValue, accepted⟩ := bind_ok accepted
  obtain ⟨criticalY, criticalYValue, accepted⟩ := bind_ok accepted
  obtain ⟨aboveGate, accepted⟩ := pass_false accepted

  have deadlineEq : deadline.val = clockProduct i := scaled_difference_value deadlineValue
  have timeEq : criticalTime.val = distanceProduct i := by
    rw [scaled_difference_value criticalTimeValue, scale_value, distanceProduct]
  have gateEq : gate.val = gateProduct i := product_value gateValue
  have referenceEq : criticalY.val = referenceProduct i := product_value criticalYValue
  have byTime : clockProduct i ≤ distanceProduct i := by
    simpa [deadlineEq, timeEq] using (IScalar.le_equiv _ _).mp (le_of_not_gt beforeTime)
  have highGate : referenceProduct i ≤ gateProduct i := by
    simpa [gateEq, referenceEq] using (IScalar.le_equiv _ _).mp (le_of_not_gt aboveGate)

  refine ⟨{
    launchOnFace := ?_, normalZeroA := ?_, normalZeroB := ?_
    patchXLower := (IScalar.lt_equiv _ _).mp patchXL
    finishAhead := (IScalar.lt_equiv _ _).mp finishAhead
    patchXUpper := (IScalar.lt_equiv _ _).mp patchXU
    patchYLower := (IScalar.lt_equiv _ _).mp patchYL
    patchYUpper := (IScalar.lt_equiv _ _).mp patchYU
    holdStartNonneg := ?_
    holdStart := (IScalar.le_equiv _ _).mp holdStart
    launchBeforeTick := (IScalar.lt_equiv _ _).mp launchBeforeTick
    deadlineAfterLaunch := (IScalar.le_equiv _ _).mp deadlineAfterLaunch
    deadlineInHold := (IScalar.le_equiv _ _).mp deadlineInHold
    gateOrdered := (IScalar.le_equiv _ _).mp (le_of_not_gt validGate)
    axialBasePos := ?_, lateralBasePos := ?_
    sameAxialBase := congrArg IScalar.val sameV
    sameLateralBase := congrArg IScalar.val sameW
    oppositeSlopes := ?_
    lateralSlopeA := matching_slope_value slopeA
    lateralSlopeB := matching_slope_value slopeB
    positiveLaunchX := ?_, launchOnReference := ?_
    forwardAStart := positive_axial_value forwardAStart
    forwardAFinish := positive_axial_value forwardAFinish
    forwardBStart := positive_axial_value forwardBStart
    forwardBFinish := positive_axial_value forwardBFinish
    byCriticalTime := byTime, aboveCriticalY := highGate }, ?_⟩
  · simpa using startZ
  · simpa using normalA
  · simpa using normalB
  · simpa using (IScalar.le_equiv _ _).mp holdStartNonneg
  · simpa using (IScalar.lt_equiv _ _).mp vPos
  · simpa using (IScalar.lt_equiv _ _).mp wPos
  · simpa [product_value oppositeValue] using (IScalar.lt_equiv _ _).mp oppositeNeg
  · simpa using (IScalar.lt_equiv _ _).mp (lt_of_not_ge xPos)
  · simpa [product_value vyValue, product_value wxValue] using launchCalibrated
  · split at accepted
    · rename_i strictTime
      cases accepted
      exact Or.inl (by simpa [deadlineEq, timeEq] using (IScalar.lt_equiv _ _).mp strictTime)
    · rename_i weakTime
      split at accepted
      · rename_i strictGate
        cases accepted
        exact Or.inr (by simpa [gateEq, referenceEq] using (IScalar.lt_equiv _ _).mp strictGate)
      · rename_i weakGate
        obtain ⟨side, sideValue, accepted⟩ := bind_ok accepted
        obtain ⟨clear, accepted⟩ := pass_false accepted
        cases accepted
        refine ⟨le_antisymm byTime ?_, le_antisymm highGate ?_, ?_⟩
        · simpa [deadlineEq, timeEq] using (IScalar.le_equiv _ _).mp (le_of_not_gt weakTime)
        · simpa [gateEq, referenceEq] using (IScalar.le_equiv _ _).mp (le_of_not_gt weakGate)
        · simpa [referenceEq, product_value sideValue] using (IScalar.lt_equiv _ _).mp
            (lt_of_not_ge clear)

private theorem i64_range (a : I64) : -(2 : ℤ)^63 ≤ a.val ∧ a.val < (2 : ℤ)^63 :=
  ⟨a.hmin, a.hmax⟩

private theorem i64_magnitude (a : I64) : |a.val| ≤ (2 : ℤ)^63 :=
  abs_le.mpr ⟨(i64_range a).1, (i64_range a).2.le⟩

theorem product_representable (a b : I64) :
    IScalar.min .I128 ≤ a.val * b.val ∧ a.val * b.val ≤ IScalar.max .I128 := by
  have magnitude := mul_le_mul (i64_magnitude a) (i64_magnitude b) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at magnitude
  have bounds := abs_le.mp magnitude
  norm_num [I128.min_eq, I128.max_eq] at bounds ⊢
  omega

theorem scaled_difference_representable (a b c : I64) :
    IScalar.min .I128 ≤ a.val * (b.val - c.val) ∧
      a.val * (b.val - c.val) ≤ IScalar.max .I128 := by
  have bBounds := i64_range b
  have cBounds := i64_range c
  have delta : |b.val - c.val| ≤ (2 : ℤ)^64 - 1 := by
    apply abs_le.mpr
    omega
  have magnitude := mul_le_mul (i64_magnitude a) delta (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at magnitude
  have bounds := abs_le.mp magnitude
  norm_num [I128.min_eq, I128.max_eq] at bounds ⊢
  omega

end Navier.ZeroNormalFaceSource
