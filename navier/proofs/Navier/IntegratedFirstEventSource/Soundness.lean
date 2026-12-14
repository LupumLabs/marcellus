import Navier.IntegratedFirstEventSource.Funs
import Navier.Tunnel.FirstEvent.Integrated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The captured integrated-error checker establishes the real certificate inequalities. -/

namespace Navier.IntegratedFirstEventSource

open Aeneas.Std Aeneas.Std.Result NavierIntegratedFirstEventSource
open NavierIntegratedFirstEventSource.integrated_first_event
open NavierIntegratedFirstEventSource.first_event
open Navier.Tunnel.FirstEvent

noncomputable def decodeWord (unit : ℝ) (word : I64) : ℝ := (word.val : ℝ) * unit

noncomputable def decodeRadius (unit : ℝ) (word : U64) : ℝ := (word.val : ℝ) * unit

noncomputable def decodeTime (denominator tick : U32) : ℝ := (tick.val : ℝ) / denominator.val

def sourceAxis (input : IntegratedFirstEventInput) : Axis → IntegratedAxisBounds
  | .x => input.x
  | .y => input.y
  | .z => input.z

/-- The length unit decodes both positions and radii. The time unit is one second. -/
noncomputable def decode (unit : ℝ) (input : IntegratedFirstEventInput) : Integrated.Certificate where
  start i := decodeWord unit (sourceAxis input i).start
  corridor := ⟨fun i => decodeWord unit (sourceAxis input i).corridor_lower,
    fun i => decodeWord unit (sourceAxis input i).corridor_upper⟩
  velocity i := decodeWord unit (sourceAxis input i).velocity
  radius i := decodeRadius unit (sourceAxis input i).radius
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

private abbrev Outcome := core.result.Result FirstFinishClass FirstEventRefusal

private theorem pass_guard {test : Prop} [Decidable test] {next : Result Outcome}
    {refusal : FirstEventRefusal} {cls : FirstFinishClass}
    (call : (if test then .ok (.Err refusal) else next) = .ok (.Ok cls)) :
    ¬ test ∧ next = .ok (.Ok cls) := by
  by_cases h : test
  · rw [if_pos h] at call
    cases Result.ok.inj call
  · rw [if_neg h] at call
    exact ⟨h, call⟩

private theorem bind_true {op : Result Bool} {next : Result Outcome}
    {refusal : FirstEventRefusal} {cls : FirstFinishClass}
    (call : (op >>= fun b => if b then next else .ok (.Err refusal)) = .ok (.Ok cls)) :
    op = .ok true ∧ next = .ok (.Ok cls) := by
  obtain ⟨b, hb, call⟩ := bind_ok call
  cases b
  · cases Result.ok.inj call
  · exact ⟨hb, call⟩

private theorem widen_signed (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem widen_tick (x : U32) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact bmod_pow_numBits_eq_of_lt .I128 _ (by scalar_tac) (by scalar_tac)

private theorem widen_radius (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact bmod_pow_numBits_eq_of_lt .I128 _ (by scalar_tac) (by scalar_tac)

private theorem mul_value {a b out : I128} (call : a * b = Result.ok out) :
    out.val = a.val * b.val := by
  change IScalar.mul a b = .ok out at call
  have spec := IScalar.mul_equiv a b
  rw [call] at spec
  exact spec.2.2.1

private theorem add_value {a b out : I128} (call : a + b = Result.ok out) :
    out.val = a.val + b.val := by
  have spec := IScalar.add_equiv a b
  rw [call] at spec
  exact spec.2.1

private theorem sub_value {a b out : I128} (call : a - b = Result.ok out) :
    out.val = a.val - b.val := by
  have spec := IScalar.sub_equiv a b
  rw [call] at spec
  exact spec.2.1

private theorem scale_value {w : I64} {k : U32} {r : I128} (call : scale w k = .ok r) :
    r.val = w.val * k.val := by
  simp only [scale, lift, bind_tc_ok] at call
  rw [mul_value call, widen_signed, widen_tick]

private noncomputable def scaled (unit : ℝ) (denominator : U32) (word : I128) : ℝ :=
  (word.val : ℝ) * (unit / denominator.val)

private theorem scaled_lt {unit : ℝ} {d : U32} {x y : I128}
    (factor : 0 < unit / (d.val : ℝ)) (h : x < y) : scaled unit d x < scaled unit d y :=
  mul_lt_mul_of_pos_right (Int.cast_lt.mpr ((IScalar.lt_equiv x y).mp h)) factor

private theorem scaled_le {unit : ℝ} {d : U32} {x y : I128}
    (factor : 0 < unit / (d.val : ℝ)) (h : x ≤ y) : scaled unit d x ≤ scaled unit d y :=
  mul_le_mul_of_nonneg_right (Int.cast_le.mpr ((IScalar.le_equiv x y).mp h)) factor.le

private theorem scale_real (unit : ℝ) {w : I64} {d : U32} {r : I128} (hd : 0 < (d.val : ℝ))
    (call : scale w d = .ok r) : scaled unit d r = decodeWord unit w := by
  simp only [scaled, scale_value call, Int.cast_mul, Int.cast_natCast, decodeWord]
  field_simp [hd.ne']

private theorem displacement_real (unit : ℝ) {v : I64} {t d : U32} {r : I128}
    (call : scale v t = .ok r) :
    scaled unit d r = decodeWord unit v * decodeTime d t := by
  simp only [scaled, scale_value call, Int.cast_mul, Int.cast_natCast, decodeWord, decodeTime]
  ring

private theorem radius_real (unit : ℝ) {r : U64} {d : U32} {w : I128} (hd : 0 < (d.val : ℝ))
    (call : UScalar.hcast .I128 r * UScalar.hcast .I128 d = Result.ok w) :
    scaled unit d w = decodeRadius unit r := by
  simp only [scaled, mul_value call, widen_radius, widen_tick, Int.cast_mul, Int.cast_natCast,
    decodeRadius]
  field_simp [hd.ne']

private theorem time_zero (d : U32) : decodeTime d 0#u32 = 0 := by
  norm_num [decodeTime]

private theorem time_le {d a b : U32} (hd : 0 < (d.val : ℝ)) (h : a ≤ b) :
    decodeTime d a ≤ decodeTime d b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr ((UScalar.le_equiv a b).mp h)) hd.le

private theorem interval_real {unit : ℝ} {a : IntegratedAxisBounds} {t₁ t₂ d : U32}
    {lo hi : I128} (hu : 0 < unit) (hd : 0 < (d.val : ℝ))
    (call : axis_interval a t₁ t₂ d = .ok (lo, hi)) :
    scaled unit d lo = decodeWord unit a.start +
      min (decodeWord unit a.velocity * decodeTime d t₁)
        (decodeWord unit a.velocity * decodeTime d t₂) - decodeRadius unit a.radius ∧
    scaled unit d hi = decodeWord unit a.start +
      max (decodeWord unit a.velocity * decodeTime d t₁)
        (decodeWord unit a.velocity * decodeTime d t₂) + decodeRadius unit a.radius := by
  unfold axis_interval at call
  simp only [lift, bind_tc_ok] at call
  obtain ⟨start, hstart, call⟩ := bind_ok call
  obtain ⟨radius, hradius, call⟩ := bind_ok call
  obtain ⟨first, hfirst, call⟩ := bind_ok call
  obtain ⟨last, hlast, call⟩ := bind_ok call
  obtain ⟨⟨low, high⟩, hcorner, call⟩ := bind_ok call
  obtain ⟨lower, hlower, call⟩ := bind_ok call
  obtain ⟨outLow, hlow, call⟩ := bind_ok call
  obtain ⟨upper, hupper, call⟩ := bind_ok call
  obtain ⟨outHigh, hhigh, call⟩ := bind_ok call
  cases Result.ok.inj call
  have corners :
      scaled unit d low = min (scaled unit d first) (scaled unit d last) ∧
      scaled unit d high = max (scaled unit d first) (scaled unit d last) := by
    split at hcorner
    · rename_i order
      cases Result.ok.inj hcorner
      have h := scaled_le (div_pos hu hd) order
      rw [min_eq_left h, max_eq_right h]
      exact ⟨rfl, rfl⟩
    · rename_i order
      cases Result.ok.inj hcorner
      have h := scaled_le (div_pos hu hd) (le_of_not_ge order)
      rw [min_eq_right h, max_eq_left h]
      exact ⟨rfl, rfl⟩
  have lowerSum : scaled unit d lo = scaled unit d start + scaled unit d low - scaled unit d radius := by
    simp only [scaled, sub_value hlow, add_value hlower, Int.cast_sub, Int.cast_add, sub_mul, add_mul]
  have upperSum : scaled unit d hi = scaled unit d start + scaled unit d high + scaled unit d radius := by
    simp only [scaled, add_value hhigh, add_value hupper, Int.cast_add, add_mul]
  rw [lowerSum, upperSum, corners.1, corners.2, scale_real unit hd hstart,
    radius_real unit hd hradius, displacement_real unit hfirst, displacement_real unit hlast]
  exact ⟨rfl, rfl⟩

private theorem finish_real {unit : ℝ} {i : IntegratedFirstEventInput}
    (hu : 0 < unit) (hd : 0 < (i.time_denominator.val : ℝ))
    (call : finish_bracketed i = .ok true) :
    let c := decode unit i
    c.start .x + max 0 (c.velocity .x * c.earliest) + c.radius .x < c.finish ∧
      c.finish ≤ c.nominal c.latest .x - c.radius .x := by
  unfold finish_bracketed at call
  obtain ⟨finish, hfinish, call⟩ := bind_ok call
  obtain ⟨⟨_, earlyHigh⟩, hearly, call⟩ := bind_ok call
  obtain ⟨⟨latestLow, _⟩, hlatest, call⟩ := bind_ok call
  split at call
  · rename_i early
    have late : finish ≤ latestLow := of_decide_eq_true (Result.ok.inj call)
    have below := scaled_lt (div_pos hu hd) early
    have above := scaled_le (div_pos hu hd) late
    rw [(interval_real hu hd hearly).2, time_zero, mul_zero, scale_real unit hd hfinish] at below
    rw [(interval_real hu hd hlatest).1, min_self, scale_real unit hd hfinish] at above
    exact ⟨below, above⟩
  · cases Result.ok.inj call

private theorem inside_real {unit : ℝ} {a : IntegratedAxisBounds} {t d : U32}
    (hu : 0 < unit) (hd : 0 < (d.val : ℝ)) (call : inside_axis a t d = .ok true) :
    decodeWord unit a.corridor_lower <
      decodeWord unit a.start + min 0 (decodeWord unit a.velocity * decodeTime d t) -
        decodeRadius unit a.radius ∧
    decodeWord unit a.start + max 0 (decodeWord unit a.velocity * decodeTime d t) +
        decodeRadius unit a.radius < decodeWord unit a.corridor_upper := by
  unfold inside_axis at call
  obtain ⟨⟨low, high⟩, hinterval, call⟩ := bind_ok call
  obtain ⟨wallLow, hwallLow, call⟩ := bind_ok call
  split at call
  · rename_i above
    obtain ⟨wallHigh, hwallHigh, call⟩ := bind_ok call
    have below : high < wallHigh := of_decide_eq_true (Result.ok.inj call)
    have lower := scaled_lt (div_pos hu hd) above
    have upper := scaled_lt (div_pos hu hd) below
    have interval := interval_real hu hd hinterval
    rw [scale_real unit hd hwallLow, interval.1, time_zero, mul_zero] at lower
    rw [scale_real unit hd hwallHigh, interval.2, time_zero, mul_zero] at upper
    exact ⟨lower, upper⟩
  · cases Result.ok.inj call

private theorem gate_real {unit : ℝ} {i : IntegratedFirstEventInput} {cls : FirstFinishClass}
    (hu : 0 < unit) (hd : 0 < (i.time_denominator.val : ℝ))
    (call : classify_gate i = .ok (.Ok cls)) :
    (decode unit i).gateLower ≤ (decode unit i).gateUpper ∧
      (decode unit i).Certifies (decodeClass cls) := by
  unfold classify_gate at call
  obtain ⟨order, call⟩ := pass_guard call
  obtain ⟨gateLow, hgateLow, call⟩ := bind_ok call
  obtain ⟨gateHigh, hgateHigh, call⟩ := bind_ok call
  obtain ⟨⟨low, high⟩, hinterval, call⟩ := bind_ok call
  have interval := interval_real hu hd hinterval
  let c := decode unit i
  have lo : scaled unit i.time_denominator low = c.terminalLower := by
    rw [Integrated.Certificate.terminalLower, Integrated.Certificate.nominal,
      Integrated.Certificate.nominal, min_add_add_left]
    exact interval.1
  have hi : scaled unit i.time_denominator high = c.terminalUpper := by
    rw [Integrated.Certificate.terminalUpper, Integrated.Certificate.nominal,
      Integrated.Certificate.nominal, max_add_add_left]
    exact interval.2
  have left : scaled unit i.time_denominator gateLow = c.gateLower := scale_real unit hd hgateLow
  have right : scaled unit i.time_denominator gateHigh = c.gateUpper := scale_real unit hd hgateHigh
  refine ⟨mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr ((IScalar.le_equiv ..).mp (le_of_not_gt order))) hu.le, ?_⟩
  let missDecision : Result Outcome :=
    if high < gateLow then .ok (.Ok .GateMiss)
    else if gateHigh < low then .ok (.Ok .GateMiss)
    else .ok (.Err .UncertifiedGate)
  have miss (call : missDecision = .ok (.Ok cls)) :
      c.Certifies (decodeClass cls) := by
    dsimp only [missDecision] at call
    split at call
    · rename_i h
      cases Result.ok.inj call
      have outside := scaled_lt (div_pos hu hd) h
      rw [hi, left] at outside
      exact Or.inl outside
    · split at call
      · rename_i h
        cases Result.ok.inj call
        have outside := scaled_lt (div_pos hu hd) h
        rw [right, lo] at outside
        exact Or.inr outside
      · cases Result.ok.inj call
  change (if gateLow ≤ low then
    if high ≤ gateHigh then .ok (.Ok .GateHit) else missDecision
    else missDecision) = .ok (.Ok cls) at call
  split at call
  · rename_i hlow
    split at call
    · rename_i hhigh
      cases Result.ok.inj call
      have lower := scaled_le (div_pos hu hd) hlow
      have upper := scaled_le (div_pos hu hd) hhigh
      rw [left, lo] at lower
      rw [hi, right] at upper
      exact ⟨lower, upper⟩
    · exact miss call
  · exact miss call

/-- Every accepted execution supplies the inequalities of the real displacement certificate. -/
theorem check_integrated_first_event_sound {unit : ℝ} {i : IntegratedFirstEventInput}
    {cls : FirstFinishClass} (hu : 0 < unit) (accepted : check_integrated_first_event i = .ok (.Ok cls)) :
    (decode unit i).Arithmetic ∧ (decode unit i).Certifies (decodeClass cls) := by
  unfold check_integrated_first_event at accepted
  obtain ⟨denominator, accepted⟩ := pass_guard accepted
  obtain ⟨ordered, accepted⟩ := pass_guard accepted
  obtain ⟨byHorizon, accepted⟩ := pass_guard accepted
  obtain ⟨finish, accepted⟩ := bind_true accepted
  obtain ⟨inX, accepted⟩ := bind_true accepted
  obtain ⟨inY, accepted⟩ := bind_true accepted
  obtain ⟨inZ, accepted⟩ := bind_true accepted
  have hd : 0 < (i.time_denominator.val : ℝ) := by
    have positive : 0 < i.time_denominator.val := by scalar_tac
    exact Nat.cast_pos.mpr positive
  have ⟨gateOrder, gate⟩ := gate_real hu hd accepted
  have ⟨finishExcluded, finishForced⟩ := finish_real hu hd finish
  have inX := inside_real hu hd inX
  have inY := inside_real hu hd inY
  have inZ := inside_real hu hd inZ
  refine ⟨{
    earliest_nonneg := div_nonneg (Nat.cast_nonneg _) hd.le
    time_order := time_le hd (le_of_not_gt ordered)
    by_horizon := time_le hd (le_of_not_gt byHorizon)
    radius_nonneg := fun _ => mul_nonneg (Nat.cast_nonneg _) hu.le
    finish_excluded := finishExcluded
    finish_forced := finishForced
    corridor_lower := ?_
    corridor_upper := ?_
    gate_order := gateOrder
  }, gate⟩
  · intro axis
    cases axis
    · exact inX.1
    · exact inY.1
    · exact inZ.1
  · intro axis
    cases axis
    · exact inX.2
    · exact inY.2
    · exact inZ.2

/-- Under the path, coverage and budget hypotheses, the emitted class holds at the first finish. -/
theorem check_integrated_first_event_first_finish {unit : ℝ} {i : IntegratedFirstEventInput}
    {cls : FirstFinishClass} {g : Geometry} {p : Path} (hu : 0 < unit)
    (accepted : check_integrated_first_event i = .ok (.Ok cls))
    (coverage : g.Covers (decode unit i).toCourse) (dynamics : Integrated.Dynamics p (decode unit i))
    (budget : Integrated.Budget (decode unit i).latest (decode unit i).radius)
    (enclosed : budget.Encloses p) (available : Integrated.Available p g (decode unit i)) :
    ∃ τ, Integrated.FirstFinish g (decode unit i) p (decodeClass cls) τ := by
  obtain ⟨arithmetic, gate⟩ := check_integrated_first_event_sound hu accepted
  exact Integrated.firstFinish arithmetic gate coverage dynamics budget enclosed available

end Navier.IntegratedFirstEventSource
