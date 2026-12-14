import Mhd.Generated.HallSquare
import Mathlib.Data.List.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! The Hall CT square accumulator rounds each squared sample upward at a shared scale.
The fold below calls the captured function on every sample and propagates rejection. -/

namespace Mhd.HallSquare

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallSquare

set_option autoImplicit false

/-- The integer charge at the common scale, including the zero case. -/
def charge (m lag : ℕ) : ℕ :=
  if m = 0 then 0 else (m * m - 1) / 2 ^ (42 + 2 * lag) + 1

/-- The charge is the *least* integer covering the square. -/
theorem charge_le_iff (m lag n : ℕ) :
    charge m lag ≤ n ↔ m * m ≤ n * 2 ^ (42 + 2 * lag) := by
  by_cases h : m = 0
  · simp [charge, h]
  have hp := Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero h)
  rw [charge, if_neg h, ← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul (by simp)]
  omega

private theorem square_lt {m : ℕ} (hm : m < 2 ^ 53) : m * m < 2 ^ 106 := by
  simpa only [← pow_add] using Nat.mul_lt_mul_of_lt_of_lt hm hm

theorem charge_bound {m : ℕ} (hm : m < 2 ^ 53) (lag : ℕ) : charge m lag ≤ 2 ^ 64 := by
  rw [charge_le_iff, ← pow_add]
  exact (square_lt hm).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem lag_charge {m lag : ℕ} (hm : m < 2 ^ 53) (hn : m ≠ 0) (hl : 32 ≤ lag) :
    charge m lag = 1 := by
  have h : m * m < 2 ^ (42 + 2 * lag) :=
    (square_lt hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [charge, if_neg hn, Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) h)]

private def Checked (sum : U128) (m : U64) (lag : U32) (r : Option U128) : Prop :=
  match r with
  | none => 2 ^ 53 ≤ m.val ∨ 2 ^ 128 ≤ sum.val + charge m.val lag.val
  | some out => m.val < 2 ^ 53 ∧ out.val = sum.val + charge m.val lag.val

private theorem checked_charge (sum : U128) {m : U64} {lag : U32} {c : U128}
    (hm : m.val < 2 ^ 53) (hc : c.val = charge m.val lag.val) :
    Checked sum m lag (U128.checked_add sum c) := by
  have h := U128.checked_add_bv_spec sum c
  cases he : U128.checked_add sum c with
  | none =>
    rw [he] at h
    right
    rw [← hc]
    change U128.max < sum.val + c.val at h
    rw [U128.max_eq] at h
    exact h
  | some out =>
    rw [he] at h
    exact ⟨hm, by rw [← hc]; exact h.2.1⟩

private theorem add_square_eval (sum : U128) (m : U64) (lag : U32) :
    ∃ r, add_square sum m lag = ok r ∧ Checked sum m lag r := by
  obtain ⟨limit, elimit, vlimit, _⟩ := spec_imp_exists
    (U64.ShiftLeft_IScalar_spec 1#u64 53#i32 (by decide) (by decide))
  have vlim : limit.val = 2 ^ 53 := by
    rw [vlimit, U64.size, U64.numBits, Nat.shiftLeft_eq]
    rfl
  simp only [add_square, elimit, bind_tc_ok, ge_iff_le, UScalar.le_equiv, vlim,
    UScalar.eq_equiv, show (0#u64).val = 0 from rfl, show (32#u32).val = 32 from rfl]
  split
  · rename_i hinvalid
    exact ⟨none, rfl, Or.inl hinvalid⟩
  rename_i hvalid
  have hm := Nat.lt_of_not_le hvalid
  split
  · rename_i hz
    exact ⟨some sum, rfl, hm, by simp [charge, hz]⟩
  rename_i hn
  split
  · rename_i hl
    exact ⟨_, rfl, checked_charge sum hm (lag_charge hm hn hl).symm⟩
  rename_i hl
  let a := UScalar.cast .U128 m
  have va : a.val = m.val := by
    rw [show a = UScalar.cast .U128 m from rfl, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (hm.trans (by decide))
  have hs := square_lt hm
  obtain ⟨b, eb, vb⟩ := spec_imp_exists (U128.mul_spec (x := a) (y := a)
    (by rw [va, U128.max_eq]; omega))
  have hp := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn)
  obtain ⟨d, ed, vd, _⟩ := spec_imp_exists (U128.sub_spec (x := b) (y := 1#u128)
    (by rw [vb, va]; exact hp))
  obtain ⟨t, et, vt⟩ := spec_imp_exists (U32.mul_spec (x := 2#u32) (y := lag)
    (by simp [U32.max_eq]; omega))
  obtain ⟨s, es, vs⟩ := spec_imp_exists (U32.add_spec (x := 42#u32) (y := t)
    (by simp [U32.max_eq, vt]; omega))
  have vs' : s.val = 42 + 2 * lag.val := by rw [vs, vt]; rfl
  obtain ⟨q, eq, vq, _⟩ := spec_imp_exists (U128.ShiftRight_spec d s (by omega))
  have hq : q.val + 1 = charge m.val lag.val := by
    rw [vq, Nat.shiftRight_eq_div_pow, vs', vd, vb, va, charge, if_neg hn]
    rfl
  obtain ⟨c, ec, vc⟩ := spec_imp_exists (U128.add_spec (x := q) (y := 1#u128)
    (by
      rw [show (1#u128).val = 1 from rfl, hq, U128.max_eq]
      exact (charge_bound hm _).trans (by decide)))
  refine ⟨U128.checked_add sum c, ?_, checked_charge sum hm (vc.trans hq)⟩
  simp only [lift, bind_tc_ok, ← show a = UScalar.cast .U128 m from rfl, eb, ed, et, es, eq, ec]

/-- Acceptance is equivalent to a valid significand and an exact, unwrapped addition. -/
theorem add_square_spec {sum out : U128} {m : U64} {lag : U32} :
    add_square sum m lag = ok (some out) ↔
      m.val < 2 ^ 53 ∧ out.val = sum.val + charge m.val lag.val := by
  obtain ⟨r, hr, hs⟩ := add_square_eval sum m lag
  rw [hr]
  cases r with
  | none =>
    have ho : out.val < 2 ^ 128 := out.hmax
    simp only [Checked] at hs
    simp only [Result.ok.injEq, reduceCtorEq, false_iff]
    omega
  | some z =>
    simp only [Checked] at hs
    simp only [Result.ok.injEq, Option.some.injEq, UScalar.eq_equiv]
    omega

/-- Rejection occurs precisely for an invalid significand or a sum beyond u128. -/
theorem add_square_reject_iff {sum : U128} {m : U64} {lag : U32} :
    add_square sum m lag = ok none ↔
      2 ^ 53 ≤ m.val ∨ 2 ^ 128 ≤ sum.val + charge m.val lag.val := by
  obtain ⟨r, hr, hs⟩ := add_square_eval sum m lag
  rw [hr]
  cases r with
  | none => exact iff_of_true rfl hs
  | some z =>
    have hz : z.val < 2 ^ 128 := z.hmax
    simp only [Checked] at hs
    simp only [Result.ok.injEq, reduceCtorEq, false_iff]
    omega

/-- Valid samples succeed whenever the exact sum fits. -/
theorem add_square_total {sum : U128} {m : U64} {lag : U32} (hm : m.val < 2 ^ 53)
    (hfit : sum.val + charge m.val lag.val < 2 ^ 128) :
    ∃ out, add_square sum m lag = ok (some out) ∧ out.val = sum.val + charge m.val lag.val := by
  obtain ⟨r, hr, hs⟩ := add_square_eval sum m lag
  cases r with
  | none => simp only [Checked] at hs; omega
  | some z => exact ⟨z, hr, hs.2⟩

/-- Stream of (significand, lag) pairs evaluated by the captured Rust operation. -/
def accumulate (sum : U128) : List (U64 × U32) → Result (Option U128)
  | [] => ok (some sum)
  | (m, lag) :: xs => do
    let result ← add_square sum m lag
    match result with
    | none => ok none
    | some z => accumulate z xs

/-- Sum of the least upward integer charges for a stream. -/
def charges (xs : List (U64 × U32)) : ℕ :=
  (xs.map fun s => charge s.1.val s.2.val).sum

theorem accumulate_spec {xs : List (U64 × U32)} {sum out : U128}
    (h : accumulate sum xs = ok (some out)) :
    (∀ s ∈ xs, s.1.val < 2 ^ 53) ∧ out.val = sum.val + charges xs := by
  induction xs generalizing sum with
  | nil =>
    simp only [accumulate, Result.ok.injEq, Option.some.injEq] at h
    simp [charges, h]
  | cons s xs ih =>
    obtain ⟨m, lag⟩ := s
    obtain ⟨r, hr, hs⟩ := add_square_eval sum m lag
    cases r with
    | none => simp [accumulate, hr] at h
    | some z =>
      simp only [accumulate, hr, bind_tc_ok] at h
      obtain ⟨ht, hv⟩ := ih h
      refine ⟨List.forall_mem_cons.mpr ⟨hs.1, ht⟩, ?_⟩
      simp only [charges, List.map_cons, List.sum_cons, hv, hs.2, Nat.add_assoc]

private theorem accumulate_fit {xs : List (U64 × U32)} {sum : U128}
    (hm : ∀ s ∈ xs, s.1.val < 2 ^ 53) (hfit : sum.val + charges xs < 2 ^ 128) :
    ∃ out, accumulate sum xs = ok (some out) := by
  induction xs generalizing sum with
  | nil => exact ⟨sum, rfl⟩
  | cons s xs ih =>
    obtain ⟨m, lag⟩ := s
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hm
    change m.val < 2 ^ 53 at hh
    rw [show charges ((m, lag) :: xs) = charge m.val lag.val + charges xs by
      simp [charges], ← Nat.add_assoc] at hfit
    obtain ⟨z, hz, vz⟩ := add_square_total (sum := sum) (lag := lag) hh (by omega)
    obtain ⟨out, ho⟩ := ih (sum := z) ht (by omega)
    exact ⟨out, by simp only [accumulate, hz, bind_tc_ok, ho]⟩

theorem charges_bound {xs : List (U64 × U32)} (hm : ∀ s ∈ xs, s.1.val < 2 ^ 53) :
    charges xs ≤ xs.length * 2 ^ 64 := by
  induction xs with
  | nil => simp [charges]
  | cons s xs ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hm
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    simp only [charges, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (charge_bound hh _) (ih ht)

/-- A stream with a u64 sample count always fits in a u128 accumulator started at zero. -/
theorem accumulate_total {xs : List (U64 × U32)}
    (hm : ∀ s ∈ xs, s.1.val < 2 ^ 53) (hlen : xs.length < 2 ^ 64) :
    ∃ out, accumulate 0#u128 xs = ok (some out) ∧ out.val = charges xs := by
  have hfit : (0#u128).val + charges xs < 2 ^ 128 := by
    rw [show (0#u128).val = 0 from rfl, Nat.zero_add]
    exact (charges_bound hm).trans_lt
      (show xs.length * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 from Nat.mul_lt_mul_of_pos_right hlen (by decide))
  obtain ⟨out, ho⟩ := accumulate_fit hm hfit
  exact ⟨out, ho, by simpa using (accumulate_spec ho).2⟩

/-- Rescaling a charge gives a real upper bound even when the sample is signed. -/
theorem charge_enclosure {x : ℝ} {m lag : ℕ} {p : ℤ}
    (hx : |x| ≤ (m : ℝ) * (2 : ℝ) ^ (p - lag - 52)) :
    x ^ 2 ≤ (charge m lag : ℝ) * (2 : ℝ) ^ (2 * p - 62) := by
  have h := (charge_le_iff m lag (charge m lag)).mp le_rfl
  have hr : (m : ℝ) ^ 2 ≤ (charge m lag : ℝ) * (2 : ℝ) ^ (42 + 2 * lag : ℕ) := by
    rw [sq]
    exact_mod_cast h
  refine (sq_le_sq.mpr (hx.trans (le_abs_self _))).trans ?_
  rw [mul_pow, sq ((2 : ℝ) ^ _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine (mul_le_mul_of_nonneg_right hr (zpow_pos (by norm_num) _).le).trans_eq ?_
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  omega

/-- One accepted update preserves the upper bound, including the running total. -/
theorem add_square_enclosure {sum out : U128} {m : U64} {lag : U32} {x : ℝ} {p : ℤ}
    (h : add_square sum m lag = ok (some out))
    (hx : |x| ≤ (m.val : ℝ) * (2 : ℝ) ^ (p - lag.val - 52)) :
    (sum.val : ℝ) * (2 : ℝ) ^ (2 * p - 62) + x ^ 2 ≤
      (out.val : ℝ) * (2 : ℝ) ^ (2 * p - 62) := by
  rw [(add_square_spec.mp h).2, Nat.cast_add, add_mul]
  exact add_le_add le_rfl (charge_enclosure hx)

/-- The exponent is common to the stream. Each lag is the gap from this exponent
to the sample's own exponent. The represented magnitude may itself be an upper bound. -/
def Covers (p : ℤ) (x : ℝ) (s : U64 × U32) : Prop :=
  |x| ≤ (s.1.val : ℝ) * (2 : ℝ) ^ (p - s.2.val - 52)

/-- Every accepted stream encloses the sum of squares of the corresponding real values.
The pointwise relation enforces equal lengths and preserves sample order. -/
theorem accumulate_enclosure {xs : List (U64 × U32)} {out : U128} {values : List ℝ} {p : ℤ}
    (h : accumulate 0#u128 xs = ok (some out))
    (hx : List.Forall₂ (Covers p) values xs) :
    (values.map fun x => x ^ 2).sum ≤ (out.val : ℝ) * (2 : ℝ) ^ (2 * p - 62) := by
  have hv : out.val = charges xs := by simpa using (accumulate_spec h).2
  rw [hv]
  clear h hv
  induction hx with
  | nil => simp [charges]
  | cons hh _ ih =>
    simp only [charges, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact add_le_add (charge_enclosure hh) ih

/-- Valid inputs of u64 length yield a successful fold and a real enclosure. -/
theorem accumulate_total_enclosure {xs : List (U64 × U32)} {values : List ℝ} {p : ℤ}
    (hm : ∀ s ∈ xs, s.1.val < 2 ^ 53) (hlen : xs.length < 2 ^ 64)
    (hx : List.Forall₂ (Covers p) values xs) :
    ∃ out, accumulate 0#u128 xs = ok (some out) ∧
      (values.map fun x => x ^ 2).sum ≤ (out.val : ℝ) * (2 : ℝ) ^ (2 * p - 62) := by
  obtain ⟨out, ho, _⟩ := accumulate_total hm hlen
  exact ⟨out, ho, accumulate_enclosure ho hx⟩

end Mhd.HallSquare

/-- info: 'Mhd.HallSquare.add_square_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.add_square_spec

/-- info: 'Mhd.HallSquare.add_square_reject_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.add_square_reject_iff

/-- info: 'Mhd.HallSquare.add_square_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.add_square_total

/-- info: 'Mhd.HallSquare.accumulate_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.accumulate_spec

/-- info: 'Mhd.HallSquare.accumulate_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.accumulate_total

/-- info: 'Mhd.HallSquare.add_square_enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.add_square_enclosure

/-- info: 'Mhd.HallSquare.accumulate_enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.accumulate_enclosure

/-- info: 'Mhd.HallSquare.accumulate_total_enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallSquare.accumulate_total_enclosure
