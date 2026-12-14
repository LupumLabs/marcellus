import Navier.FirstEventSource.Generated
import Navier.Tunnel.FirstEvent.Theorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The emitted Rust computation establishes the real arithmetic obligations. -/

namespace Navier.FirstEventSource

open Aeneas.Std Aeneas.Std.Result NavierFirstEventSource
open Navier.Tunnel.FirstEvent

/-- A common length unit decodes position words in metres and velocity words in metres per second. -/
noncomputable def decodeWord (unit : ℝ) (word : I64) : ℝ := (word.val : ℝ) * unit

noncomputable def decodeTime (denominator tick : I64) : ℝ := (tick.val : ℝ) / denominator.val

def sourceAxis (input : FirstEventInput) : Axis → AxisBounds
  | .x => input.x
  | .y => input.y
  | .z => input.z

noncomputable def decode (unit : ℝ) (input : FirstEventInput) : Certificate where
  start i := decodeWord unit (sourceAxis input i).start
  corridor := ⟨fun i => decodeWord unit (sourceAxis input i).corridor_lower,
    fun i => decodeWord unit (sourceAxis input i).corridor_upper⟩
  velocityLower i := decodeWord unit (sourceAxis input i).velocity_lower
  velocityUpper i := decodeWord unit (sourceAxis input i).velocity_upper
  finish := decodeWord unit input.finish
  gateLower := decodeWord unit input.gate_lower
  gateUpper := decodeWord unit input.gate_upper
  earliest := decodeTime input.time_denominator input.earliest_tick
  latest := decodeTime input.time_denominator input.latest_tick
  horizon := decodeTime input.time_denominator input.horizon_tick

def decodeClass : FirstFinishClass → FinishClass
  | .GateHit => .gateHit
  | .GateMiss => .gateMiss

private theorem bind_ok {α β : Type} {op : Result α} {next : α → Result β}
    {output : β} (call : (op >>= next) = .ok output) :
    ∃ value, op = .ok value ∧ next value = .ok output := by
  cases op <;> simp_all

private theorem bind_true {α : Type} {op : Result Bool} {next : Result α} {refusal output : α}
    (call : (op >>= fun b => if b then next else .ok refusal) = .ok output)
    (different : refusal ≠ output) : op = .ok true ∧ next = .ok output := by
  obtain ⟨b, hb, call⟩ := bind_ok call
  cases b
  · exact (different (Result.ok.inj call)).elim
  · exact ⟨hb, call⟩

private theorem pass_guard {test : Prop} [Decidable test]
    {next : Result (core.result.Result FirstFinishClass FirstEventRefusal)}
    {refusal : FirstEventRefusal} {cls : FirstFinishClass}
    (call : (if test then .ok (.Err refusal) else next) = .ok (.Ok cls)) :
    ¬ test ∧ next = .ok (.Ok cls) := by
  by_cases h : test
  · rw [if_pos h] at call
    cases Result.ok.inj call
  · rw [if_neg h] at call
    exact ⟨h, call⟩

private theorem value_le {ty : IScalarTy} {a b : IScalar ty} (h : a ≤ b) :
    (a.val : ℝ) ≤ (b.val : ℝ) :=
  Int.cast_le.mpr ((IScalar.le_equiv a b).mp h)

private theorem value_lt {ty : IScalarTy} {a b : IScalar ty} (h : a < b) :
    (a.val : ℝ) < (b.val : ℝ) :=
  Int.cast_lt.mpr ((IScalar.lt_equiv a b).mp h)

private theorem zero_value : ((0#i64).val : ℝ) = 0 := by norm_num

private theorem time_le {d a b : I64} (positive : 0 < (d.val : ℝ)) (h : a ≤ b) :
    decodeTime d a ≤ decodeTime d b := div_le_div_of_nonneg_right (value_le h) positive.le

private theorem time_lt {d a b : I64} (positive : 0 < (d.val : ℝ)) (h : a < b) :
    decodeTime d a < decodeTime d b := div_lt_div_of_pos_right (value_lt h) positive

private theorem time_zero (d : I64) : decodeTime d 0#i64 = 0 := by
  rw [decodeTime, zero_value, zero_div]

private theorem word_le {s : ℝ} {a b : I64} (positive : 0 < s) (h : a ≤ b) :
    decodeWord s a ≤ decodeWord s b := mul_le_mul_of_nonneg_right (value_le h) positive.le

private theorem product_value {a b : I64} {r : I128} (call : wide_product a b = .ok r) :
    r.val = a.val * b.val := by
  unfold wide_product at call
  simp only [lift, bind_tc_ok] at call
  change IScalar.mul _ _ = .ok r at call
  have spec := IScalar.mul_equiv (core.convert.num.FromI128I64.from a) (core.convert.num.FromI128I64.from b)
  rw [call] at spec
  simpa only [core.convert.num.FromI128I64.from_val_eq] using spec.2.2.1

private theorem endpoint_value {p v t d : I64} {r : I128}
    (call : scaled_endpoint p v t d = .ok r) :
    r.val = p.val * d.val + v.val * t.val := by
  unfold scaled_endpoint at call
  obtain ⟨pScaled, hp, call⟩ := bind_ok call
  obtain ⟨vScaled, hv, call⟩ := bind_ok call
  have spec := IScalar.add_equiv pScaled vScaled
  rw [call] at spec
  simpa only [product_value hp, product_value hv] using spec.2.1

private theorem product_real (unit : ℝ) {w d : I64} {r : I128} (hd : 0 < (d.val : ℝ))
    (call : wide_product w d = .ok r) :
    (r.val : ℝ) * (unit / d.val) = decodeWord unit w := by
  simp only [product_value call, Int.cast_mul, decodeWord]
  field_simp [hd.ne']

private theorem endpoint_real (unit : ℝ) {p v t d : I64} {r : I128} (hd : 0 < (d.val : ℝ))
    (call : scaled_endpoint p v t d = .ok r) :
    (r.val : ℝ) * (unit / d.val) = decodeWord unit p + decodeWord unit v * decodeTime d t := by
  simp only [endpoint_value call, Int.cast_add, Int.cast_mul, decodeWord, decodeTime]
  field_simp [hd.ne']

private theorem lower_real {unit : ℝ} {p v a b d : I64} {r : I128}
    (hu : 0 < unit) (hd : 0 < (d.val : ℝ)) (ordered : a ≤ b)
    (call : lower_endpoint p v a b d = .ok r) :
    (r.val : ℝ) * (unit / d.val) = decodeWord unit p +
      min (decodeWord unit v * decodeTime d a) (decodeWord unit v * decodeTime d b) := by
  unfold lower_endpoint at call
  have times := time_le hd ordered
  by_cases neg : v < 0#i64
  · simp only [if_pos neg, bind_tc_ok] at call
    have nonpositive : decodeWord unit v ≤ 0 := by
      have hv := word_le hu neg.le
      simpa only [decodeWord, zero_value, zero_mul] using hv
    rw [endpoint_real unit hd call, min_eq_right (mul_le_mul_of_nonpos_left times nonpositive)]
  · simp only [if_neg neg, bind_tc_ok] at call
    have nonnegative : 0 ≤ decodeWord unit v := by
      have hv := word_le hu (le_of_not_gt neg)
      simpa only [decodeWord, zero_value, zero_mul] using hv
    rw [endpoint_real unit hd call, min_eq_left (mul_le_mul_of_nonneg_left times nonnegative)]

private theorem upper_real {unit : ℝ} {p v a b d : I64} {r : I128}
    (hu : 0 < unit) (hd : 0 < (d.val : ℝ)) (ordered : a ≤ b)
    (call : upper_endpoint p v a b d = .ok r) :
    (r.val : ℝ) * (unit / d.val) = decodeWord unit p +
      max (decodeWord unit v * decodeTime d a) (decodeWord unit v * decodeTime d b) := by
  unfold upper_endpoint at call
  have times := time_le hd ordered
  by_cases neg : v < 0#i64
  · simp only [if_pos neg, bind_tc_ok] at call
    have nonpositive : decodeWord unit v ≤ 0 := by
      have hv := word_le hu neg.le
      simpa only [decodeWord, zero_value, zero_mul] using hv
    rw [endpoint_real unit hd call, max_eq_left (mul_le_mul_of_nonpos_left times nonpositive)]
  · simp only [if_neg neg, bind_tc_ok] at call
    have nonnegative : 0 ≤ decodeWord unit v := by
      have hv := word_le hu (le_of_not_gt neg)
      simpa only [decodeWord, zero_value, zero_mul] using hv
    rw [endpoint_real unit hd call, max_eq_right (mul_le_mul_of_nonneg_left times nonnegative)]

private theorem finish_real {unit : ℝ} {i : FirstEventInput}
    (hu : 0 < unit) (hd : 0 < (i.time_denominator.val : ℝ))
    (call : finish_bracketed i = .ok true) :
    (decode unit i).start .x + (decode unit i).velocityUpper .x * (decode unit i).earliest
      ≤ (decode unit i).finish ∧
    (decode unit i).finish ≤
      (decode unit i).start .x + (decode unit i).velocityLower .x * (decode unit i).latest := by
  unfold finish_bracketed at call
  obtain ⟨finish, hFinish, call⟩ := bind_ok call
  obtain ⟨atEarliest, hEarliest, call⟩ := bind_ok call
  obtain ⟨atLatest, hLatest, call⟩ := bind_ok call
  split at call
  · rename_i before
    have after : finish ≤ atLatest := of_decide_eq_true (Result.ok.inj call)
    have factor := (div_pos hu hd).le
    have lower := mul_le_mul_of_nonneg_right (value_le before) factor
    have upper := mul_le_mul_of_nonneg_right (value_le after) factor
    rw [endpoint_real unit hd hEarliest, product_real unit hd hFinish] at lower
    rw [product_real unit hd hFinish, endpoint_real unit hd hLatest] at upper
    exact ⟨lower, upper⟩
  · cases Result.ok.inj call

private theorem inside_real {unit : ℝ} {a : AxisBounds} {b d : I64}
    (hu : 0 < unit) (hd : 0 < (d.val : ℝ)) (nonnegative : 0#i64 ≤ b)
    (call : inside_axis a b d = .ok true) :
    decodeWord unit a.corridor_lower <
      decodeWord unit a.start + min 0 (decodeWord unit a.velocity_lower * decodeTime d b) ∧
    decodeWord unit a.start + max 0 (decodeWord unit a.velocity_upper * decodeTime d b) <
      decodeWord unit a.corridor_upper := by
  unfold inside_axis at call
  obtain ⟨low, hLow, call⟩ := bind_ok call
  obtain ⟨high, hHigh, call⟩ := bind_ok call
  obtain ⟨edgeLow, hEdgeLow, call⟩ := bind_ok call
  split at call
  · rename_i above
    obtain ⟨edgeHigh, hEdgeHigh, call⟩ := bind_ok call
    have below : high < edgeHigh := of_decide_eq_true (Result.ok.inj call)
    have factor := div_pos hu hd
    have lo := mul_lt_mul_of_pos_right (value_lt above) factor
    have hi := mul_lt_mul_of_pos_right (value_lt below) factor
    rw [product_real unit hd hEdgeLow, lower_real hu hd nonnegative hLow, time_zero, mul_zero] at lo
    rw [upper_real hu hd nonnegative hHigh, product_real unit hd hEdgeHigh, time_zero, mul_zero] at hi
    exact ⟨lo, hi⟩
  · cases Result.ok.inj call

private theorem gate_real {unit : ℝ} {i : FirstEventInput} {cls : FirstFinishClass}
    (hu : 0 < unit) (hd : 0 < (i.time_denominator.val : ℝ)) (ordered : i.earliest_tick ≤ i.latest_tick)
    (call : classify_gate i = .ok (.Ok cls)) :
    (decode unit i).gateLower ≤ (decode unit i).gateUpper ∧
      (decode unit i).Certifies (decodeClass cls) := by
  unfold classify_gate at call
  split at call
  · cases Result.ok.inj call
  rename_i order
  obtain ⟨gateLow, hGateLow, call⟩ := bind_ok call
  obtain ⟨gateHigh, hGateHigh, call⟩ := bind_ok call
  obtain ⟨low, hLow, call⟩ := bind_ok call
  obtain ⟨high, hHigh, call⟩ := bind_ok call
  have factor := div_pos hu hd
  have lowVal : (low.val : ℝ) * (unit / i.time_denominator.val) = (decode unit i).terminalLower :=
    lower_real hu hd ordered hLow
  have highVal : (high.val : ℝ) * (unit / i.time_denominator.val) = (decode unit i).terminalUpper :=
    upper_real hu hd ordered hHigh
  refine ⟨word_le hu (le_of_not_gt order), ?_⟩
  have miss (missCall : (if high < gateLow then .ok (.Ok .GateMiss)
      else if gateHigh < low then .ok (.Ok .GateMiss) else .ok (.Err .UncertifiedGate) :
        Result (core.result.Result FirstFinishClass FirstEventRefusal)) = .ok (.Ok cls)) : (decode unit i).Certifies (decodeClass cls) := by
    by_cases left : high < gateLow
    · simp only [if_pos left] at missCall
      cases Result.ok.inj missCall
      apply Or.inl
      have h := mul_lt_mul_of_pos_right (value_lt left) factor
      rwa [highVal, product_real unit hd hGateLow] at h
    · simp only [if_neg left] at missCall
      split at missCall
      · rename_i right
        cases Result.ok.inj missCall
        apply Or.inr
        have h := mul_lt_mul_of_pos_right (value_lt right) factor
        rwa [product_real unit hd hGateHigh, lowVal] at h
      · cases Result.ok.inj missCall
  by_cases lo : gateLow ≤ low
  · simp only [if_pos lo] at call
    by_cases hi : high ≤ gateHigh
    · simp only [if_pos hi] at call
      cases Result.ok.inj call
      have lower := mul_le_mul_of_nonneg_right (value_le lo) factor.le
      have upper := mul_le_mul_of_nonneg_right (value_le hi) factor.le
      rw [product_real unit hd hGateLow, lowVal] at lower
      rw [highVal, product_real unit hd hGateHigh] at upper
      exact ⟨lower, upper⟩
    · simp only [if_neg hi] at call
      exact miss call
  · simp only [if_neg lo] at call
    exact miss call

/-- Every successful emitted result gives the inequalities for the first finish,
including the classification in the closed lateral gate. -/
theorem check_first_event_sound {unit : ℝ} {i : FirstEventInput} {cls : FirstFinishClass}
    (hu : 0 < unit) (accepted : check_first_event i = .ok (.Ok cls)) :
    (decode unit i).Arithmetic ∧ (decode unit i).Certifies (decodeClass cls) := by
  unfold check_first_event at accepted
  obtain ⟨denominator, accepted⟩ := pass_guard accepted
  obtain ⟨earliest, accepted⟩ := pass_guard accepted
  obtain ⟨ordered, accepted⟩ := pass_guard accepted
  obtain ⟨horizon, accepted⟩ := pass_guard accepted
  obtain ⟨forward, accepted⟩ := pass_guard accepted
  obtain ⟨x, accepted⟩ := pass_guard accepted
  obtain ⟨y, accepted⟩ := pass_guard accepted
  obtain ⟨z, accepted⟩ := pass_guard accepted
  obtain ⟨finish, accepted⟩ := bind_true accepted (by intro h; cases h)
  obtain ⟨inX, accepted⟩ := bind_true accepted (by intro h; cases h)
  obtain ⟨inY, accepted⟩ := bind_true accepted (by intro h; cases h)
  obtain ⟨inZ, accepted⟩ := bind_true accepted (by intro h; cases h)
  have hd : 0 < (i.time_denominator.val : ℝ) := by
    simpa only [zero_value] using value_lt (lt_of_not_ge denominator)
  have ha : 0#i64 < i.earliest_tick := lt_of_not_ge earliest
  have ht : i.earliest_tick ≤ i.latest_tick := le_of_not_gt ordered
  have hb := ha.le.trans ht
  have ⟨gateOrder, gate⟩ := gate_real hu hd ht accepted
  have ⟨finishLower, finishUpper⟩ := finish_real hu hd finish
  have inside := fun axis => inside_real (a := axis) hu hd hb
  refine ⟨{
    earliest_pos := ?_
    time_order := time_le hd ht
    before_horizon := time_lt hd (lt_of_not_ge horizon)
    forward := ?_
    velocity_order := ?_
    finish_lower := finishLower
    finish_upper := finishUpper
    corridor_lower := ?_
    corridor_upper := ?_
    gate_order := gateOrder
  }, gate⟩
  · change 0 < decodeTime i.time_denominator i.earliest_tick
    simpa only [time_zero] using time_lt hd ha
  · have positive : 0 < (i.x.velocity_lower.val : ℝ) := by
      simpa only [zero_value] using value_lt (lt_of_not_ge forward)
    exact mul_pos positive hu
  · intro axis
    cases axis
    · exact word_le hu (le_of_not_gt x)
    · exact word_le hu (le_of_not_gt y)
    · exact word_le hu (le_of_not_gt z)
  · intro axis
    cases axis
    · exact (inside _ inX).1
    · exact (inside _ inY).1
    · exact (inside _ inZ).1
  · intro axis
    cases axis
    · exact (inside _ inX).2
    · exact (inside _ inY).2
    · exact (inside _ inZ).2

/-- Under the geometric and continuation hypotheses, the emitted class holds at the first
finish for every continuation that prolongs to a physical event or to the horizon. -/
theorem check_first_event_first_finish {unit : ℝ} {i : FirstEventInput} {cls : FirstFinishClass}
    {g : Geometry} {p : Path} (hu : 0 < unit) (accepted : check_first_event i = .ok (.Ok cls))
    (coverage : g.Covers (decode unit i)) (follows : p.Follows (decode unit i))
    (prolongs : p.Prolongs g (decode unit i)) :
    ∃ τ, FirstFinish g (decode unit i) p (decodeClass cls) τ := by
  obtain ⟨arithmetic, gate⟩ := check_first_event_sound hu accepted
  exact firstFinish arithmetic gate coverage follows prolongs

/-- A physically stopped continuation reaches this first finish at its stopping time. -/
theorem check_first_event_stopping_time {unit : ℝ} {i : FirstEventInput} {cls : FirstFinishClass}
    {g : Geometry} (hu : 0 < unit) (accepted : check_first_event i = .ok (.Ok cls))
    (coverage : g.Covers (decode unit i)) (q : StoppedPath g (decode unit i)) :
    FirstFinish g (decode unit i) q.path (decodeClass cls) q.path.endTime := by
  obtain ⟨arithmetic, gate⟩ := check_first_event_sound hu accepted
  exact q.firstFinish arithmetic gate coverage

end Navier.FirstEventSource
