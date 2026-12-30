import Max.Generated.SampleClockSource
import Max.Arithmetic.CompactBinary64
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sample is owned by the nearest grid state, ties to the earlier step. -/

namespace Max.Experiment.Clock

open Aeneas Aeneas.Std Result WP
open MaxSampleClockSource.experiment.clock
open Max.CompactBinary64

set_option autoImplicit false
set_option exponentiation.threshold 2200

/-- Positive finite encodings, ordered by their unsigned words. -/
def Admitted (dt period : U64) : Prop :=
  0 < dt.val ∧ dt.val ≤ period.val ∧ period.val < 2047 * 2^52

def ticks (t : U64) := (valueUnits t).natAbs

private theorem ordered {dt p : U64} (h : Admitted dt p) :
    0 < ticks dt ∧ ticks dt ≤ ticks p := by
  obtain ⟨pos, le, hi⟩ := h
  have d : magnitudeCode dt = dt.val := by rw [magnitudeCode_eq, Nat.mod_eq_of_lt (by omega)]
  have e : magnitudeCode p = p.val := by rw [magnitudeCode_eq, Nat.mod_eq_of_lt (by omega)]
  constructor
  · exact Int.natAbs_pos.mpr (by rw [Ne, valueUnits_zero_iff, d]; omega)
  · have same : ¬|valueUnits p| < |valueUnits dt| := by
      rw [abs_lt_iff_code_lt, e, d]
      omega
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at same
    unfold ticks
    omega

private theorem decode (w : U64) (pos : 0 < w.val) (hi : w.val < 2047 * 2^52) :
    ∃ m s : U64, parts w = ok (m, s) ∧ s.val = w.val / 2^52 - 1 ∧
      0 < m.val ∧ m.val < 2^53 ∧ ticks w = m.val * 2^s.val := by
  let hidden := 4503599627370496#u64
  have hidden_eq : parts.HIDDEN = ok hidden := by unfold parts.HIDDEN; rfl
  have hn : hidden.val ≠ 0 := by decide
  obtain ⟨e, div, ev⟩ := spec_imp_exists (U64.div_spec w hn)
  have tiny : w.val / 2^52 < 2^11 := by omega
  have value := natAbs_valueUnits_fields w
  rw [Nat.mod_eq_of_lt tiny] at value
  dsimp only at value
  change e.val = w.val / 2^52 at ev
  simp only [parts, hidden_eq, bind_tc_ok, div]
  split
  · next zero =>
    have small : w.val < 2^52 := by rw [zero] at ev; scalar_tac
    refine ⟨_, _, rfl, ?_, pos, by omega, ?_⟩
    · change 0 = _; omega
    · rw [ticks, value, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
      rfl
  · next nz =>
    have positive : 0 < e.val := by scalar_tac
    obtain ⟨f, rem, fv⟩ := spec_imp_exists (U64.rem_spec w hn)
    change f.val = w.val % 2^52 at fv
    have digit : f.val < 2^52 := by omega
    obtain ⟨m, add, mv⟩ := spec_imp_exists (U64.add_spec (x := hidden) (y := f) (by
      rw [show hidden.val = 2^52 by rfl]
      scalar_tac))
    change m.val = 2^52 + f.val at mv
    obtain ⟨s, sub, sv, _⟩ := spec_imp_exists (U64.sub_spec (x := e) (y := 1#u64) positive)
    change s.val = e.val - 1 at sv
    simp only [rem, add, sub, bind_tc_ok]
    refine ⟨_, _, rfl, by omega, by omega, by omega, ?_⟩
    rw [ticks, value, if_neg (by omega), mv, fv, sv, ev]

def last (n d p : Nat) := (2*n + 1) * d / (2*p)

private theorem index_bound {d p : Nat} (hd : 0 < d) (le : d ≤ p) (n : Nat) :
    last n d p ≤ n := by
  apply Nat.lt_succ_iff.mp
  rw [last, Nat.div_lt_iff_lt_mul (by omega)]
  have m := Nat.mul_le_mul_left (2*n+1) le
  nlinarith only [m, le, hd]

private theorem ratio (n a b s e : Nat) (order : s ≤ e) :
    (2*n+1) * a / b / 2^(e-s+1) = last n (a * 2^s) (b * 2^e) := by
  have d : 2 * (b * 2^e) = (b * 2^(e-s+1)) * 2^s := by
    rw [mul_assoc b, ← pow_add, show e-s+1+s = e+1 by omega, pow_succ]
    ring
  rw [Nat.div_div_eq_div_mul, last, d, ← mul_assoc (2*n+1),
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)]

private theorem divide (n a b shift : U64) (hn : n.val ≤ 2^53)
    (ha : a.val < 2^53) (hb : 0 < b.val) (hs : shift.val < 128) :
    ∃ q : U128, intervals n a b shift = ok (UScalar.cast .U64 q) ∧
      q.val = (2*n.val + 1) * a.val / b.val / 2^shift.val := by
  obtain ⟨x, mul, xv⟩ := spec_imp_exists (U64.mul_spec (x := 2#u64) (y := n) (by scalar_tac))
  change x.val = 2 * n.val at xv
  obtain ⟨y, add, yv⟩ := spec_imp_exists (U64.add_spec (x := x) (y := 1#u64) (by scalar_tac))
  change y.val = x.val + 1 at yv
  have fits : y.val * a.val ≤ U128.max := by
    have bound := Nat.mul_le_mul (show y.val ≤ 2^55 by omega) ha.le
    exact bound.trans (by rw [U128.max_eq]; decide)
  obtain ⟨num, prod, val⟩ := spec_imp_exists (U128.mul_spec
    (x := core.convert.num.FromU128U64.from y) (y := core.convert.num.FromU128U64.from a)
    (by simpa only [core.convert.num.FromU128U64.from_val_eq] using fits))
  obtain ⟨v, div, vv⟩ := spec_imp_exists (U128.div_spec num
    (y := core.convert.num.FromU128U64.from b)
    (by rw [core.convert.num.FromU128U64.from_val_eq]; omega))
  obtain ⟨q, shr, qv, _⟩ := spec_imp_exists (U128.ShiftRight_spec v shift hs)
  refine ⟨q, ?_, ?_⟩
  · simp only [intervals, if_neg (show ¬shift ≥ 128#u64 by scalar_tac), mul, add,
      lift, prod, div, shr, bind_tc_ok]
  · rw [qv, Nat.shiftRight_eq_div_pow, vv, val]
    simp only [core.convert.num.FromU128U64.from_val_eq, yv, xv]

theorem through_exact (n dt p : U64) (hn : n.val ≤ 2^53) (h : Admitted dt p) :
    ∃ j : U64, through n dt p = ok j ∧ j.val = last n.val (ticks dt) (ticks p) := by
  obtain ⟨pd, le⟩ := ordered h
  have limit := (index_bound pd le n.val).trans hn
  obtain ⟨pos, order, hi⟩ := h
  obtain ⟨a, s, small, sv, _, av, da⟩ := decode dt pos (by omega)
  obtain ⟨b, e, large, ev, bp, _, pb⟩ := decode p (by omega) hi
  have ord : s.val ≤ e.val := by omega
  obtain ⟨gap, sub, gv, _⟩ := spec_imp_exists (U64.sub_spec ord)
  obtain ⟨shift, add, sh⟩ := spec_imp_exists
    (U64.add_spec (x := gap) (y := 1#u64) (by scalar_tac))
  change shift.val = gap.val + 1 at sh
  have exactRatio : (2*n.val + 1)*a.val / b.val / 2^shift.val =
      last n.val (ticks dt) (ticks p) := by
    rw [da, pb, sh, gv, ratio _ _ _ _ _ ord]
  have computation : through n dt p = intervals n a b shift := by
    simp only [through, small, large, bind_tc_ok]
    change (do let i ← e - s; let power ← i + 1#u64; intervals n a b power) = _
    rw [sub, bind_tc_ok, add, bind_tc_ok]
  rw [computation]
  by_cases beyond : shift ≥ 128#u64
  · rw [intervals, if_pos beyond]
    have big : 128 ≤ shift.val := by scalar_tac
    have short : (2*n.val + 1) * a.val / b.val < 2^shift.val := by
      have bound := Nat.mul_le_mul (show 2*n.val+1 ≤ 2^55 by omega) av.le
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt bound
        (lt_of_lt_of_le (by decide : 2^55 * 2^53 < (2:Nat)^128)
          (Nat.pow_le_pow_right (by decide) big)))
    exact ⟨_, rfl, (Nat.div_eq_of_lt short).symm.trans exactRatio⟩
  · obtain ⟨q, run, val⟩ := divide n a b shift hn av bp (by scalar_tac)
    have exactValue := val.trans exactRatio
    have fits : q.val < 2^64 := by omega
    refine ⟨_, run, ?_⟩
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 q fits, exactValue]

/-- The earlier endpoint owns an exact midpoint. No subtraction at time zero. -/
def Window (n k d p : Nat) : Prop :=
  2*n*d < 2*k*p + d ∧ 2*k*p ≤ 2*n*d + d

def selected (n d p : Nat) : Option Nat :=
  let k := last n d p
  if n = 0 ∨ last (n-1) d p < k then some k else none

private theorem window_iff {d p : Nat} (hd : 0 < d) (le : d ≤ p) (n k : Nat) :
    Window n k d p ↔ (n = 0 ∨ last (n-1) d p < k) ∧ k ≤ last n d p := by
  have hp : 0 < 2*p := by omega
  cases n with
  | zero =>
    simp only [Window, last, Nat.le_div_iff_mul_le hp, true_or, true_and]
    constructor
    · intro h; linarith only [h.2]
    · intro h; constructor <;> linarith only [h, hd, Nat.zero_le (k*p)]
  | succ n =>
    simp only [Window, last, Nat.succ_ne_zero, false_or, Nat.succ_sub_one,
      Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith only [a, b]

private theorem increments {d p : Nat} (hd : 0 < d) (le : d ≤ p) (n : Nat) :
    last (n+1) d p ≤ last n d p + 1 := by
  have hp : 0 < 2*p := by omega
  have bound : last n d p < last n d p + 1 := Nat.lt_succ_self _
  conv_lhs at bound => unfold last
  rw [Nat.div_lt_iff_lt_mul hp] at bound
  apply Nat.lt_succ_iff.mp
  conv_lhs => unfold last
  rw [Nat.div_lt_iff_lt_mul hp]
  linarith only [bound, le]

theorem nearest {d p : Nat} (hd : 0 < d) (le : d ≤ p) (n k : Nat) :
    selected n d p = some k ↔ Window n k d p := by
  rw [window_iff hd le]
  simp only [selected]
  cases n with
  | zero =>
    have bound := index_bound hd le 0
    simp only [true_or, if_true, Option.some.injEq, true_and]
    omega
  | succ n =>
    have inc := increments hd le n
    simp only [Nat.succ_ne_zero, false_or, Nat.succ_sub_one]
    by_cases moved : last n d p < last (n+1) d p
    · rw [if_pos moved, Option.some.injEq]
      omega
    · rw [if_neg moved]
      constructor
      · intro impossible; cases impossible
      · rintro ⟨a, b⟩
        omega

/-- Every target through the last half step occurs exactly once. -/
theorem coverage {d p : Nat} (hd : 0 < d) (le : d ≤ p) (steps k : Nat)
    (endTime : k ≤ last steps d p) :
    ∃! n, n ≤ steps ∧ Window n k d p := by
  have existsStep : ∃ n, n ≤ steps ∧ Window n k d p := by
    induction steps with
    | zero => exact ⟨0, le_rfl, (window_iff hd le ..).mpr ⟨Or.inl rfl, endTime⟩⟩
    | succ n ih =>
      by_cases prev : k ≤ last n d p
      · obtain ⟨j, early, win⟩ := ih prev
        exact ⟨j, Nat.le_succ_of_le early, win⟩
      · exact ⟨n+1, le_rfl, (window_iff hd le ..).mpr ⟨Or.inr (by simpa using prev), endTime⟩⟩
  have earlier (n m : Nat) (a : Window n k d p) (b : Window m k d p) : m ≤ n := by
    by_contra! h
    have gap := Nat.mul_le_mul_right d h
    linarith only [a.2, b.1, gap]
  obtain ⟨n, hn, win⟩ := existsStep
  exact ⟨n, ⟨hn, win⟩, fun m hm => le_antisymm (earlier n m win hm.2) (earlier m n hm.2 win)⟩

/-- Complete behavior of the captured selector in minimum subnormal units. -/
theorem sample_exact (n dt p : U64) (hn : n.val ≤ 2^53) (h : Admitted dt p) :
    ∃ out, sample n dt p = ok out ∧ ∀ k : Nat,
      out.map (fun i => i.val) = some k ↔ Window n.val k (ticks dt) (ticks p) := by
  obtain ⟨i, run, iv⟩ := through_exact n dt p hn h
  obtain ⟨hd, le⟩ := ordered h
  simp only [sample, run, bind_tc_ok, ← nearest hd le, selected]
  split
  · next zero =>
    have nv : n.val = 0 := by rw [zero]; rfl
    refine ⟨_, rfl, fun k => ?_⟩
    simp [iv, nv]
  · next nz =>
    have positive : 0 < n.val := by scalar_tac
    obtain ⟨prev, sub, pv, _⟩ := spec_imp_exists (U64.sub_spec (x := n) (y := 1#u64) positive)
    change prev.val = n.val - 1 at pv
    obtain ⟨j, before, jv⟩ := through_exact prev dt p (by omega) h
    have test : j < i ↔ last (n.val-1) (ticks dt) (ticks p) <
        last n.val (ticks dt) (ticks p) := by rw [← pv, ← jv, ← iv]; rfl
    simp only [sub, bind_tc_ok, before, Nat.ne_of_gt positive, false_or, ← test]
    split <;> exact ⟨_, rfl, fun k => by simp [iv]⟩

end Max.Experiment.Clock

/-- info: 'Max.Experiment.Clock.through_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Clock.through_exact

/-- info: 'Max.Experiment.Clock.sample_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Clock.sample_exact

/-- info: 'Max.Experiment.Clock.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Clock.coverage
