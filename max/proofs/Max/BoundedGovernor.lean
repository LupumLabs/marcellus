import Max.Generated.BoundedGovernorSource

/-! Capped integration, reversal and decay through the extracted governor. -/

namespace Max.Bounded

open Aeneas Aeneas.Std Result WP
open MaxBoundedGovernorSource MaxBoundedGovernorSource.governor

set_option autoImplicit false
open scoped Classical

abbrev State := BoundedGovernor

def Admits (limit band rise fall : I16) : Prop :=
  0 < limit.val ∧ 0 ≤ band.val ∧ band.val < 32767 ∧ 0 < rise.val ∧ 0 < fall.val

structure Valid (s : State) : Prop where
  config : Admits s.limit s.deadband s.rise s.fall
  bounds : -s.limit.val ≤ s.bias.val ∧ s.bias.val ≤ s.limit.val

private theorem limits (x : I16) : -32768 ≤ x.val ∧ x.val ≤ 32767 := by scalar_tac

theorem initial (l d r f : I16) :
    bounded l d r f = ok (if Admits l d r f then some ⟨l, d, r, f, 0#i16⟩ else none) := by
  have := limits d
  have h : d = core.num.I16.MAX ↔ d.val = 32767 := IScalar.eq_equiv _ _
  simp only [bounded, BoundedGovernor.new, h, Admits]
  split_ifs <;> first | rfl | scalar_tac

theorem created {l d r f : I16} {s : State} (h : bounded l d r f = ok (some s)) :
    Valid s ∧ bounded_bias s = ok 0#i16 := by
  rw [initial] at h
  split at h
  · rename_i good
    have pos := good.1
    cases h
    exact ⟨⟨good, by change -l.val ≤ 0 ∧ 0 ≤ l.val; omega⟩, rfl⟩
  · cases h

def target (s : State) (e : ℤ) : ℤ :=
  let d := s.deadband.val
  if d < e then min s.limit.val (s.bias.val + min (e - d) s.rise.val)
  else if e < -d then max (-s.limit.val) (s.bias.val + max (e + d) (-s.fall.val))
  else s.bias.val.tdiv 2

def request (d e bias : ℤ) : ℤ :=
  if d < e then max 0 bias else if e < -d then min 0 bias else 0

structure Transition (s : State) (e a : I16) (t : State) : Prop where
  retained : t = { s with bias := t.bias }
  stored : t.bias.val = target s e.val
  action : a.val = request s.deadband.val e.val t.bias.val

private theorem narrow (x : I32) (h : -32768 ≤ x.val ∧ x.val ≤ 32767) :
    (IScalar.cast .I16 x).val = x.val := by
  have exactCast := IScalar.cast_inBounds_spec .I16 x (by
    simpa [I16.min_eq, I16.max_eq] using h)
  simpa only [lift, spec_ok] using exactCast

private theorem clamp (x lo hi : I32) (h : lo.val ≤ hi.val) :
    ∃ r, core.cmp.impls.OrdI32.clamp x lo hi = ok r ∧
      r.val = max lo.val (min hi.val x.val) := by
  simp only [core.cmp.impls.OrdI32.clamp, IScalar.clamp, massert, h, if_true, bind_tc_ok]
  split_ifs <;> exact ⟨_, rfl, by omega⟩

private abbrev wide := core.convert.num.FromI32I16.from

private theorem negate (x : I16) :
    ∃ y, (-. wide x) = ok y ∧ y.val = -x.val := by
  have safe : (wide x).val ≠ IScalar.min .I32 := by
    have := limits x
    rw [core.convert.num.FromI32I16.from_val_eq]
    simp only [IScalar.min, IScalarTy.numBits]
    omega
  obtain ⟨y, run, v⟩ := spec_imp_exists (IScalar.neg_step (wide x) safe)
  exact ⟨y, run, by rw [v, core.convert.num.FromI32I16.from_val_eq]⟩

private theorem add (bias : I16) (delta : I32) (h : -32768 ≤ delta.val ∧ delta.val ≤ 32767) :
    ∃ z, wide bias + delta = ok z ∧ z.val = bias.val + delta.val := by
  have := limits bias
  have same : (wide bias).val = bias.val := core.convert.num.FromI32I16.from_val_eq bias
  obtain ⟨z, run, v⟩ := spec_imp_exists (I32.add_spec (x := wide bias) (y := delta)
    (by rw [I32.min_eq]; omega) (by rw [I32.max_eq]; omega))
  exact ⟨z, run, by rw [v, same]⟩

private theorem saturate (x : I32) (l : I16) (pos : 0 < l.val) :
    ∃ lo y, (-. wide l) = ok lo ∧ core.cmp.impls.OrdI32.clamp x lo (wide l) = ok y ∧
      (IScalar.cast .I16 y).val = max (-l.val) (min l.val x.val) := by
  obtain ⟨lo, run, lv⟩ := negate l
  have same : (wide l).val = l.val := core.convert.num.FromI32I16.from_val_eq l
  obtain ⟨y, sat, val⟩ := clamp x lo (wide l) (by omega)
  have := limits l
  exact ⟨lo, y, run, sat, by rw [narrow y (by omega), val, lv, same]⟩

private theorem min32 (x y : I32) :
    core.cmp.min core.cmp.OrdI32 x y = ok (core.cmp.impls.OrdI32.min x y) := rfl

private theorem max32 (x y : I32) :
    core.cmp.max core.cmp.OrdI32 x y = ok (core.cmp.impls.OrdI32.max x y) := rfl

private theorem min16 (x y : I16) :
    core.cmp.min core.cmp.OrdI16 x y = ok (core.cmp.impls.OrdI16.min x y) := rfl

private theorem max16 (x y : I16) :
    core.cmp.max core.cmp.OrdI16 x y = ok (core.cmp.impls.OrdI16.max x y) := rfl

/-- The integration fits i32 and clamping makes every narrowing exact. -/
theorem total {s : State} (valid : Valid s) (e : I16) :
    ∃ a t, bounded_step s e = ok (a, t) ∧ Transition s e a t := by
  obtain ⟨cap, band, upper, rise, fall⟩ := valid.config
  have bounds := valid.bounds
  have he := limits e
  have hr := limits s.rise
  have hf := limits s.fall
  have x : (wide e).val = e.val := core.convert.num.FromI32I16.from_val_eq _
  have d : (wide s.deadband).val = s.deadband.val := core.convert.num.FromI32I16.from_val_eq _
  simp only [bounded_step, BoundedGovernor.Insts.MaxGovernorGovernor.step, lift, bind_tc_ok,
    min32, max32, min16, max16]
  by_cases up : s.deadband.val < e.val
  · have test : wide e > wide s.deadband := (IScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨excess, sub, ev⟩ := spec_imp_exists (I32.sub_spec (x := wide e) (y := wide s.deadband)
      (by rw [I32.min_eq]; omega) (by rw [I32.max_eq]; omega))
    let δ := core.cmp.impls.OrdI32.min excess (wide s.rise)
    have dv : δ.val = min (e.val - s.deadband.val) s.rise.val := by
      unfold δ
      rw [core.cmp.impls.OrdI32.min_val, ev, x, d, core.convert.num.FromI32I16.from_val_eq]
    obtain ⟨sum, addition, sv⟩ := add s.bias δ (by omega)
    unfold δ at addition
    obtain ⟨lo, y, lower, sat, v⟩ := saturate sum s.limit cap
    simp only [test, if_true, sub, addition, lower, sat, bind_tc_ok]
    refine ⟨_, _, rfl, rfl, ?_, ?_⟩
    · simp only [target, up, if_true, v]
      omega
    · simp [request, up]
  obtain ⟨negBand, neg, nb⟩ := negate s.deadband
  have first : ¬wide e > wide s.deadband := by rw [gt_iff_lt, IScalar.lt_equiv]; omega
  simp only [first, if_false, neg, bind_tc_ok]
  by_cases down : e.val < -s.deadband.val
  · have test : wide e < negBand := (IScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨excess, more, ev⟩ := spec_imp_exists (I32.add_spec (x := wide e) (y := wide s.deadband)
      (by rw [I32.min_eq]; omega) (by rw [I32.max_eq]; omega))
    obtain ⟨negFall, nf, fv⟩ := negate s.fall
    let δ := core.cmp.impls.OrdI32.max excess negFall
    have dv : δ.val = max (e.val + s.deadband.val) (-s.fall.val) := by
      unfold δ
      rw [core.cmp.impls.OrdI32.max_val, ev, x, d, fv]
    obtain ⟨sum, addition, sv⟩ := add s.bias δ (by omega)
    unfold δ at addition
    obtain ⟨lo, y, lower, sat, v⟩ := saturate sum s.limit cap
    simp only [test, if_true, more, nf, addition, lower, sat, bind_tc_ok]
    refine ⟨_, _, rfl, rfl, ?_, ?_⟩
    · simp only [target, up, down, if_false, if_true, v]
      omega
    · simp [request, up, down]
  · have test : ¬wide e < negBand := by rw [IScalar.lt_equiv]; omega
    obtain ⟨half, div, hv⟩ := spec_imp_exists
      (I16.div_spec (x := s.bias) (y := 2#i16) (by decide) (by simp))
    simp only [test, if_false, div, bind_tc_ok]
    refine ⟨_, _, rfl, rfl, ?_, ?_⟩
    · simpa [target, up, down] using hv
    · simp [request, up, down]

variable {s t : State} {e a : I16}

private theorem half (x : ℤ) : 2 * |x.tdiv 2| ≤ |x| := by
  have pos (y : ℤ) (h : 0 ≤ y) : 2 * |y.tdiv 2| ≤ |y| := by
    rw [abs_of_nonneg h, abs_of_nonneg (Int.tdiv_nonneg h (by decide)), mul_comm]
    simpa [h] using Int.tdiv_mul_le y (by decide : (2 : ℤ) ≠ 0)
  rcases le_total 0 x with h | h
  · exact pos _ h
  · simpa [Int.neg_tdiv] using pos (-x) (by omega)

theorem Transition.valid (h : Transition s e a t) (v : Valid s) : Valid t := by
  have conf := v.config
  have bounds := v.bounds
  have contraction := half s.bias.val
  simp only [abs_eq_max_neg] at contraction
  rw [h.retained]
  refine ⟨conf, ?_⟩
  change -s.limit.val ≤ t.bias.val ∧ t.bias.val ≤ s.limit.val
  rw [h.stored]
  obtain ⟨_, _, _, _, _⟩ := conf
  simp only [target]
  split_ifs <;> omega

/-- The action is bounded and never points against the current demand. -/
theorem Transition.safe (h : Transition s e a t) (v : Valid s) :
    -s.limit.val ≤ a.val ∧ a.val ≤ s.limit.val ∧
      (a.val = 0 ∨ (0 < a.val ∧ s.deadband.val < e.val) ∨
        (a.val < 0 ∧ e.val < -s.deadband.val)) := by
  have cap := (h.valid v).bounds
  rw [h.retained] at cap
  change -s.limit.val ≤ t.bias.val ∧ t.bias.val ≤ s.limit.val at cap
  rw [h.action]
  unfold request
  split_ifs <;> omega

def Quiet (s : State) (e : I16) := -s.deadband.val ≤ e.val ∧ e.val ≤ s.deadband.val

theorem Transition.quiet (h : Transition s e a t) (band : Quiet s e) :
    a = 0#i16 ∧ 2 * |t.bias.val| ≤ |s.bias.val| := by
  have hi : ¬s.deadband.val < e.val := not_lt.mpr band.2
  have lo : ¬e.val < -s.deadband.val := not_lt.mpr band.1
  constructor
  · exact IScalar.eq_of_val_eq (by simp [h.action, request, hi, lo])
  · simpa [h.stored, target, hi, lo] using half s.bias.val

/-- The previous action is replaced on every tick and never feeds back. -/
def run : List I16 → I16 × State → Result (I16 × State)
  | [], p => ok p
  | e :: es, p => do
    let q ← bounded_step p.2 e
    run es q

theorem histories (xs : List I16) (v : Valid s) (last : I16) :
    ∃ b u, run xs (last, s) = ok (b, u) ∧ Valid u := by
  induction xs generalizing s last with
  | nil => exact ⟨last, s, rfl, v⟩
  | cons e es ih =>
    obtain ⟨a, t, step, h⟩ := total v e
    obtain ⟨b, u, steps, valid⟩ := ih (h.valid v) a
    exact ⟨b, u, by simp [run, step, steps], valid⟩

private theorem coast (xs : List I16) (v : Valid s) (quiet : ∀ i ∈ xs, Quiet s i) :
    ∃ u, run xs (0#i16, s) = ok (0#i16, u) ∧ u = { s with bias := u.bias } ∧
      2 ^ xs.length * |u.bias.val| ≤ |s.bias.val| := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨a, t, step, h⟩ := total v e
    obtain ⟨zero, decay⟩ := h.quiet (quiet e (by simp))
    have rest (i) (hi : i ∈ es) : Quiet t i := by
      rw [h.retained]
      exact quiet i (by simp [hi])
    obtain ⟨u, steps, kept, bound⟩ := ih (h.valid v) rest
    refine ⟨u, by simp [run, step, zero, steps], ?_, ?_⟩
    · rw [h.retained] at kept
      exact kept
    · rw [List.length_cons, pow_succ, mul_comm _ (2 : ℤ), mul_assoc]
      exact (mul_le_mul_of_nonneg_left bound (by decide)).trans decay

/-- Even the largest allowed bias vanishes after fifteen quiet samples. -/
theorem settles (xs : List I16) (v : Valid s) (quiet : ∀ i ∈ xs, Quiet s i)
    (long : 15 ≤ xs.length) :
    run xs (0#i16, s) = ok (0#i16, { s with bias := 0#i16 }) := by
  obtain ⟨u, steps, kept, bound⟩ := coast xs v quiet
  have floor : (32768 : ℤ) ≤ 2 ^ xs.length :=
    pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) long
  have small := (mul_le_mul_of_nonneg_right floor (abs_nonneg u.bias.val)).trans bound
  have range := v.bounds
  have high := limits s.limit
  simp only [abs_eq_max_neg] at small
  have zero : u.bias = 0#i16 := IScalar.eq_of_val_eq (by change u.bias.val = 0; omega)
  rw [steps, kept, zero]

/-- Work in the direction of demand so both reversal bounds use one induction. -/
def toward (positive : Bool) (x : ℤ) := if positive then x else -x

def Demand (positive : Bool) (s : State) (e : I16) :=
  s.deadband.val < toward positive e.val

theorem Transition.progress (h : Transition s e a t) (v : Valid s)
    {p : Bool} (demand : Demand p s e) :
    min s.limit.val (toward p s.bias.val + 1) ≤ toward p t.bias.val ∧
      toward p a.val = max 0 (toward p t.bias.val) := by
  obtain ⟨_, band, _, rise, fall⟩ := v.config
  rw [h.action, h.stored]
  cases p <;> simp only [Demand, toward, target, request, Bool.false_eq_true, if_true, if_false]
    at demand ⊢ <;> split_ifs <;> omega

theorem Transition.saturated (h : Transition s e a t) (v : Valid s)
    {p : Bool} (demand : Demand p s e) (rail : toward p s.bias.val = s.limit.val) :
    t = s ∧ a = s.bias := by
  obtain ⟨lower, action⟩ := h.progress v demand
  have range := (h.valid v).bounds
  have cap : t.limit = s.limit := by rw [h.retained]
  have pos := v.config.1
  have same : t.bias = s.bias := by
    apply IScalar.eq_of_val_eq
    rw [cap] at range
    cases p <;> simp [toward] at lower rail <;> omega
  constructor
  · rw [h.retained, same]
  · apply IScalar.eq_of_val_eq
    rw [same] at action
    cases p <;> simp [toward] at action rail <;> omega

private theorem progress (xs : List I16) (v : Valid s) (p : Bool)
    (held : ∀ i ∈ xs, Demand p s i) (last : I16) :
    ∃ b u, run xs (last, s) = ok (b, u) ∧
      min s.limit.val (toward p s.bias.val + xs.length) ≤ toward p u.bias.val ∧
      toward p u.bias.val ≤ s.limit.val ∧
      (0 < xs.length → toward p b.val = max 0 (toward p u.bias.val)) := by
  induction xs generalizing s last with
  | nil =>
    have bound := v.bounds
    refine ⟨last, s, rfl, ?_, ?_, by simp⟩
    · simp
    · cases p <;> simp [toward] <;> omega
  | cons e es ih =>
    obtain ⟨a, t, step, h⟩ := total v e
    obtain ⟨lower, action⟩ := h.progress v (held e (by simp))
    have rest (i) (hi : i ∈ es) : Demand p t i := by
      rw [h.retained]
      exact held i (by simp [hi])
    obtain ⟨b, u, steps, low, high, issued⟩ := ih (h.valid v) rest a
    have cap : t.limit = s.limit := by rw [h.retained]
    rw [cap] at low high
    refine ⟨b, u, by simp [run, step, steps], ?_, high, fun _ => ?_⟩
    · rw [List.length_cons]
      omega
    · cases es with
      | nil =>
        simp only [run, ok.injEq, Prod.mk.injEq] at steps
        rw [← steps.1, ← steps.2]
        exact action
      | cons => exact issued (by simp)

/-- Every sustained excess, even one count per tick, overcomes a fully
opposite history and reaches the requested rail in at most twice the limit. -/
theorem reverses (xs : List I16) (v : Valid s) (p : Bool) (held : ∀ i ∈ xs, Demand p s i)
    (long : s.limit.val + 1 ≤ (xs.length : ℤ)) :
    ∃ b u, run xs (0#i16, s) = ok (b, u) ∧ 0 < toward p b.val ∧
      (2 * s.limit.val ≤ (xs.length : ℤ) →
        toward p b.val = s.limit.val ∧ toward p u.bias.val = s.limit.val) := by
  obtain ⟨b, u, steps, low, high, action⟩ := progress xs v p held 0#i16
  have pos := v.config.1
  have bound := v.bounds
  have start : -s.limit.val ≤ toward p s.bias.val := by cases p <;> simp [toward] <;> omega
  have issued := action (by omega)
  exact ⟨b, u, steps, by omega, by omega⟩

end Max.Bounded


/-- info: 'Max.Bounded.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Bounded.initial


/-- info: 'Max.Bounded.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Bounded.total


/-- info: 'Max.Bounded.Transition.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Bounded.Transition.safe


/-- info: 'Max.Bounded.Transition.saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Bounded.Transition.saturated


/-- info: 'Max.Bounded.histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Bounded.histories


/-- info: 'Max.Bounded.settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Bounded.settles


/-- info: 'Max.Bounded.reverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Bounded.reverses
