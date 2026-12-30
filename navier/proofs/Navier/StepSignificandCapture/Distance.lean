import Navier.StepSignificandCapture.Drag
import Navier.StepSignificandCapture.Difference
import Navier.StepSignificandCapture.Sum

/-! Signed differences for drag and buoyancy. The signed zeros agree.
Opposite finite endpoints may require an exponent above 1023. -/

namespace Navier.StepSignificandCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture
open Navier.StepReciprocalCapture Navier.SourceProofs.Word
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.Signed (signedWord)

set_option autoImplicit false
noncomputable section

def Rounded (x : ℝ) (p : U64 × I32) : Prop :=
  (x = 0 ∧ p = (0#u64, 0#i32)) ∨ Ceiling x p.1 p.2.val

theorem decode_rounded (a : U64) (live : a.val < infinity) :
    significand.decode a ⦃ p => Rounded (seconds a) p ⦄ := by
  obtain ⟨p, run, value⟩ := spec_imp_exists (decode_spec a live)
  rw [run, spec_ok]
  split at value
  · have eq : a = 0#u64 := by scalar_tac
    refine .inl ⟨?_, value⟩
    rw [eq, seconds, show magnitude 0#u64 = 0 by decide]
    simp
  obtain ⟨_, _, m, norm, rep⟩ := value
  refine .inr ⟨m, norm, ?_, rep.ge⟩
  rw [← rep, preceding]
  exact sub_lt_self _ (zpow_pos (by norm_num) _)

private theorem strict {a b : U64} (ha : a.val < infinity) (hb : b.val < infinity)
    (order : a.val < b.val) : seconds a < seconds b := by
  obtain ⟨i, q, raw, eq, hi, lo, _⟩ := decompose a ha
  have bound := grid_gt b hb i q lo hi.le (raw ▸ order)
  have lt : magnitude a < magnitude b := by
    rw [eq]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) (Nat.two_pow_pos i)).trans_le bound
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr lt) (zpow_pos (by norm_num) _)

private theorem exponent_order {a b : U64} {m n : ℕ} (ha : Normal a m) (hb : Normal b n)
    {e f : ℤ} (order : rate n f ≤ rate m e) : f ≤ e := by
  by_contra! reverse
  apply not_lt.mpr order
  calc
    _ < ((2*bit : ℕ) : ℝ) * 2^(e-52) :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ha.high) (zpow_pos (by norm_num) _)
    _ = (bit:ℝ) * 2^(e-52+1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
      ring
    _ ≤ rate n f := mul_le_mul (Nat.cast_le.mpr hb.low)
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (zpow_pos (by norm_num) _).le (by positivity)

def combine (opposite : Bool) (x y : ℝ) : ℝ := if opposite then x + y else x - y

private theorem finish (e shift : I32) (sig : U64) (x : ℝ)
    (lo : -1074 ≤ e.val) (hi : e.val ≤ 1023)
    (lower : -53 ≤ shift.val) (upper : shift.val ≤ 2)
    (bound : Ceiling x sig (e.val + shift.val)) :
    (do
      let f ← e + shift
      ok (sig, f)) ⦃ p => Rounded x p ⦄ := by
  obtain ⟨f, run, eq⟩ := spec_imp_exists
    (I32.add_spec (x := e) (y := shift) (by scalar_tac) (by scalar_tac))
  simp only [run, bind_tc_ok, spec_ok, Rounded, eq]
  exact .inr bound


theorem ordered_distance (a b : U64) (opposite : Bool) (ha : a.val < infinity)
    (le : b.val ≤ a.val) :
    significand.distance_ordered a b opposite
      ⦃ p => Rounded (combine opposite (seconds a) (seconds b)) p ⦄ := by
  have hb := le.trans_lt ha
  have zero : seconds 0#u64 = 0 := by
    rw [seconds, show magnitude 0#u64 = 0 by decide]
    simp
  by_cases small : b = 0#u64
  · have eq : combine opposite (seconds a) (seconds b) = seconds a := by
      cases opposite <;> simp [combine, small, zero]
    rw [eq, significand.distance_ordered, if_pos small]
    exact decode_rounded a ha
  have bpos : b.val ≠ 0 := by scalar_tac
  have apos : a.val ≠ 0 := by omega
  obtain ⟨⟨x, e⟩, first, hx⟩ := spec_imp_exists (decode_spec a ha)
  obtain ⟨⟨y, f⟩, second, hy⟩ := spec_imp_exists (decode_spec b hb)
  rw [if_neg apos] at hx
  rw [if_neg bpos] at hy
  obtain ⟨emin, emax, m, mx, ex⟩ := hx
  obtain ⟨fmin, fmax, n, ny, fy⟩ := hy
  dsimp only at emin emax fmin fmax mx ny ex fy
  have rev : seconds b ≤ seconds a := by
    rcases le.eq_or_lt with eq|lt
    · have same : a = b := by scalar_tac
      rw [same]
    · exact (strict hb ha lt).le
  have exp := exponent_order mx ny (fy.le.trans (rev.trans ex.ge))
  obtain ⟨i, sub, diff⟩ := spec_imp_exists
    (I32.sub_spec (x := e) (y := f) (by scalar_tac) (by scalar_tac))
  let g := IScalar.hcast .U32 i
  have cast : (g.val:ℤ) = i.val := by
    have h := IScalar.hcast_inBounds_spec .U32 i (by scalar_tac)
    simpa only [lift, spec_ok] using h
  have gap : e.val - g.val = f.val := by omega
  induction opposite with
  | true =>
    obtain ⟨⟨s, t⟩, call, lo, hi, bound⟩ := spec_imp_exists (sum_spec x y m n mx ny g)
    specialize bound e.val
    rw [gap, ex, fy] at bound
    unfold g at call
    simp! only [significand.distance_ordered, if_neg small, if_true, first, second, sub,
      lift, bind_tc_ok, call]
    exact finish e t s _ emin emax (by dsimp at lo; omega) hi bound
  | false =>
    by_cases equal : a = b
    · simp [significand.distance_ordered, equal, small, combine, Rounded]
    have more : g.val = 0 → n < m := by
      intro h
      have same : e.val = f.val := by omega
      have lt : rate n f.val < rate m e.val := by
        rw [fy, ex]
        exact strict hb ha (by scalar_tac)
      rw [same, rate, rate, mul_lt_mul_iff_left₀ (zpow_pos (by norm_num : (0:ℝ) < 2) _)] at lt
      exact Nat.cast_lt.mp lt
    obtain ⟨⟨s, t⟩, call, lo, hi, bound⟩ := spec_imp_exists
      (difference_spec x y m n mx ny g more)
    specialize bound e.val
    rw [gap, ex, fy] at bound
    unfold g at call
    simp! only [significand.distance_ordered, if_neg small, Bool.false_eq_true,
      if_false, if_neg equal, first, second, sub, lift, bind_tc_ok, call]
    exact finish e t s _ emin emax lo (by dsimp at hi; omega) bound


theorem unsigned_live (w : U64) (live : exponent w < 2047) :
    (unsigned w).val < infinity := by
  have lim : (unsigned w).val < 2^63 := by
    rw [unsigned_value]
    exact Nat.mod_lt _ (by decide)
  have field : (unsigned w).val / 2^52 < 2^11 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^52)).mpr lim
  rw [← unsigned_exponent, exponent, Nat.mod_eq_of_lt field] at live
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^52)).mp live

private theorem orientation (w s : U64) (hs : s.val = w.val / 2^63) :
    Drag.velocity w = if s = 0#u64 then seconds (unsigned w) else -seconds (unsigned w) := by
  have zero : s = 0#u64 ↔ w.val / 2^63 = 0 := by scalar_tac
  simp only [Drag.velocity, signedWord, Drag.unit, pow_zero, one_mul, seconds, unsigned_magnitude,
    zero]
  split <;> simp

private theorem signed_distance (a b s t : U64) (ha : (unsigned a).val < infinity)
    (hb : (unsigned b).val < infinity) (le : (unsigned b).val ≤ (unsigned a).val)
    (sa : s.val = a.val / 2^63) (sb : t.val = b.val / 2^63) :
    |Drag.velocity a - Drag.velocity b| =
      combine (s != t) (seconds (unsigned a)) (seconds (unsigned b)) := by
  have order : seconds (unsigned b) ≤ seconds (unsigned a) := by
    rcases le.eq_or_lt with eq|lt
    · rw [show unsigned b = unsigned a by scalar_tac]
    · exact (strict hb ha lt).le
  have pos := duration_nonneg (unsigned b)
  have sbit : s = 0#u64 ∨ s = 1#u64 := by scalar_tac
  have tbit : t = 0#u64 ∨ t = 1#u64 := by scalar_tac
  rw [orientation _ _ sa, orientation _ _ sb]
  rcases sbit with rfl | rfl <;> rcases tbit with rfl | rfl <;>
    simp [combine, show 0#u64 ≠ 1#u64 by decide, show 1#u64 ≠ 0#u64 by decide] <;>
    first | linarith | (rw [abs_of_nonpos (by linarith)]; linarith)

/-- No ordered-magnitude or sign precondition on the two input words. -/
theorem distance_spec (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047) :
    significand.distance a b ⦃ p => Rounded |Drag.velocity a - Drag.velocity b| p ⦄ := by
  have high : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl
  have mask : (~~~9223372036854775808#u64 : U64) = 9223372036854775807#u64 := rfl
  obtain ⟨s, first, hs, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec a 63#i32 (by decide) (by decide))
  obtain ⟨t, second, ht, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec b 63#i32 (by decide) (by decide))
  have sa : s.val = a.val / 2^63 := by simpa [Nat.shiftRight_eq_div_pow] using hs
  have sb : t.val = b.val / 2^63 := by simpa [Nat.shiftRight_eq_div_pow] using ht
  have la := unsigned_live a ha
  have lb := unsigned_live b hb
  have un (w : U64) : w &&& 9223372036854775807#u64 = unsigned w := rfl
  simp only [significand.distance, high, bind_tc_ok, lift, mask, first, second, un]
  split
  · have le : (unsigned b).val ≤ (unsigned a).val := by assumption
    rw [signed_distance _ _ _ _ la lb le sa sb]
    exact ordered_distance _ _ _ la le
  · have le : (unsigned a).val ≤ (unsigned b).val := by scalar_tac
    rw [abs_sub_comm, signed_distance _ _ _ _ lb la le sb sa, bne_comm]
    exact ordered_distance _ _ _ lb le

end

/-- info: 'Navier.StepSignificandCapture.ordered_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordered_distance

/-- info: 'Navier.StepSignificandCapture.distance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distance_spec

end Navier.StepSignificandCapture
