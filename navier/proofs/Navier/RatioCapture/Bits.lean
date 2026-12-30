import Navier.RatioCapture.Search
import Navier.ExactRoundCapture.NearestEven

/-! The captured search on nonnegative finite encodings. The midpoint at
MAX is the overflow threshold, including the tie. -/

namespace Navier.RatioCapture

open Aeneas Aeneas.Std Result WP NavierRatioCapture
open Navier.Semantics.BinaryEncoding
open Navier.ExactSumCapture (negative realValue)
open Navier.ExactRoundCapture
open Navier.SourceProofs.Word (exponent)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (decoded_word)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def lastFinite : U64 := 9218868437227405311#u64

private theorem small {w : U64} (h : w.val ≤ lastFinite.val) :
    raw w = w.val ∧ negative w = false ∧ exponent w < 2047 := by
  have bound : w.val < 2^63 := h.trans_lt (by decide)
  have unmask : raw w = w.val := Nat.mod_eq_of_lt bound
  refine ⟨unmask, ?_, (finite_iff w).mpr (by rw [unmask]; exact h.trans_lt (by decide))⟩
  simp only [negative, Nat.div_eq_of_lt bound, ne_eq, not_true_eq_false, decide_false]

private theorem increasing {a b : U64} (h : a.val < b.val) (hb : b.val ≤ lastFinite.val) :
    realValue a < realValue b := by
  obtain ⟨ra, sa, fa⟩ := small (h.le.trans hb)
  obtain ⟨rb, sb, fb⟩ := small hb
  have mag := decode_strict_mono (decoded_word a fa) (decoded_word b fb) (by change raw a < raw b; rwa [ra, rb])
  rw [value_eq, value_eq, sa, sb]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr mag) (spacing_pos 0)

private theorem max_threshold :
    realValue lastFinite + 2^970 = overflow := by
  have valid : Valid .binary64 2045 (2^53-1) := by unfold Valid; decide
  obtain ⟨_, sign, finite⟩ := small (le_refl lastFinite.val)
  rw [encoded_value valid (by rfl) finite, sign, overflow_eq]
  have h : spacing 2045 = (2:ℝ)^971 := by
    change (2:ℝ)^((971:ℕ) : ℤ) = _
    rw [zpow_natCast]
  norm_num [signedBy, h]

def Below (x : ℝ) (i : ℕ) : Prop := ∃ w : U64, w.val = i ∧ realValue w ≤ x

/-- Only the order tests supplied by the residual arithmetic are assumed. -/
theorem bracket {x : ℝ} (pos : 0 ≤ x) {T : Type} (fn : core.ops.function.Fn T U64 Bool)
    (ctx : T) (test : ∀ w : U64, w.val ≤ lastFinite.val →
      ∃ b, fn.call ctx w = ok b ∧ (b = true ↔ realValue w ≤ x)) :
    search.floor fn lastFinite ctx ⦃ r => Greatest (Below x) lastFinite r ⦄ := by
  apply floor_spec
  · intro w hw
    obtain ⟨b, call, eq⟩ := test w hw
    refine ⟨b, call, eq.trans ⟨fun h => ⟨w, rfl, h⟩, ?_⟩⟩
    rintro ⟨v, e, hv⟩
    exact (show v = w by simpa only [UScalar.eq_equiv] using e) ▸ hv
  · refine ⟨0#u64, rfl, ?_⟩
    have hz : realValue 0#u64 = 0 := by
      rw [value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
      simp [signedBy]
    rwa [hz]
  · rintro i _ le bound ⟨w, rfl, hw⟩
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨w, rfl, hw⟩
    let v : U64 := UScalar.ofNatCore i (lt.trans w.hBounds)
    have bits : v.val = i := UScalar.ofNatCore_val_eq _
    exact ⟨v, bits, (increasing (bits.trans_lt lt) bound).le.trans hw⟩

/-- At the top binade the next encoding denotes infinity. -/
def cutoff (lo : U64) (h : lo.val ≤ lastFinite.val) : ℝ :=
  if lo.val = lastFinite.val then realValue lo + 2^970
  else (realValue lo + realValue (UScalar.ofNatCore (lo.val+1)
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ h) (by decide)))) / 2

private theorem choose {x l r : ℝ} {i : ℕ} (lower : l ≤ x) (upper : x < r) :
    (Preferred x l r i → ¬ ((l+r)/2 < x ∨ (x = (l+r)/2 ∧ i % 2 = 1))) ∧
    (Preferred x r l (i+1) → (l+r)/2 < x ∨ (x = (l+r)/2 ∧ i % 2 = 1)) := by
  have left := abs_of_nonneg (sub_nonneg.mpr lower)
  have right := abs_of_nonpos (sub_nonpos.mpr upper.le)
  constructor
  · rintro ⟨best, even⟩ (gt | ⟨eq, odd⟩)
    · linarith
    · have par := (even (by linarith)).resolve_left (lower.trans_lt upper).ne
      omega
  · rintro ⟨best, even⟩
    rcases lt_or_ge ((l+r)/2) x with h | h
    · exact Or.inl h
    have par := (even (by linarith)).resolve_left (lower.trans_lt upper).ne'
    exact Or.inr ⟨by linarith, by omega⟩

theorem midpoint {x : ℝ} (pos : 0 ≤ x) {lo : U64} (cut : Greatest (Below x) lastFinite lo) :
    let m := cutoff lo cut.2.1
    (nearestEven x false).val =
      if m < x ∨ (x = m ∧ lo.val % 2 = 1) then lo.val+1 else lo.val := by
  obtain ⟨⟨v, eq, below⟩, bound, greatest⟩ := cut
  have low : realValue lo ≤ x := (show v = lo by simpa only [UScalar.eq_equiv] using eq) ▸ below
  let w := nearestEven x false
  have c := nearestEven_correct x false
  have sign : negative w = false := c.sign.trans (by simp [resultSign, not_lt.mpr pos])
  have mask : raw w = w.val := by
    simp [negative] at sign
    exact Nat.mod_eq_of_lt sign
  have high := c.infinite
  change raw w = lastFinite.val + 1 ↔ overflow ≤ |x| at high
  rw [mask, abs_of_nonneg pos] at high
  have cap : raw w ≤ lastFinite.val + 1 := c.bounded
  rw [mask] at cap
  have fit : x < overflow → exponent w < 2047 :=
    fun h => c.finite.mpr (by rwa [abs_of_nonneg pos])
  have not_lower (finite : exponent w < 2047) : lo.val ≤ w.val := by
    by_contra! lt
    have less := increasing lt bound
    have minimal := (c.nearest finite lo (small bound).2.2).minimal
    change |x - realValue w| ≤ _ at minimal
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at minimal
    linarith
  by_cases last : lo.val = lastFinite.val
  · have e : lo = lastFinite := by simpa only [UScalar.eq_equiv] using last
    subst lo
    have odd : lastFinite.val % 2 = 1 := by decide
    simp only [cutoff, if_true, max_threshold, odd, and_true]
    split
    next h => exact high.mpr (by rcases h with lt | eq <;> linarith)
    next h =>
      have hlt : x < overflow := by push Not at h; exact lt_of_le_of_ne h.1 h.2
      change w.val = _
      have le := not_lower (fit hlt)
      have ne := mt high.mp hlt.not_ge
      omega
  let hi : U64 := UScalar.ofNatCore (lo.val+1) (by have := lastFinite.hBounds; omega)
  have step : hi.val = lo.val+1 := UScalar.ofNatCore_val_eq _
  have hb : hi.val ≤ lastFinite.val := by omega
  have above : x < realValue hi := by
    by_contra! le
    have := greatest hi.val hb ⟨hi, rfl, le⟩
    omega
  have finite : exponent w < 2047 := by
    apply fit
    have m : realValue hi ≤ realValue lastFinite := by
      rcases hb.eq_or_lt with eq | lt
      · rw [show hi = lastFinite by simpa only [UScalar.eq_equiv] using eq]
      · exact (increasing lt le_rfl).le
    linarith [max_threshold, show (0:ℝ) < 2^970 by positivity]
  have wb : w.val ≤ lastFinite.val := by
    have fw := (finite_iff w).mp finite
    rw [mask] at fw
    exact Nat.le_of_lt_succ (show w.val < lastFinite.val+1 from fw)
  have not_higher : w.val ≤ hi.val := by
    by_contra! gt
    have more := increasing gt wb
    have minimal := (c.nearest finite hi (small hb).2.2).minimal
    change |x - realValue w| ≤ _ at minimal
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at minimal
    linarith
  simp only [cutoff, if_neg last]
  change w.val = if (realValue lo + realValue hi)/2 < x ∨
    (x = (realValue lo + realValue hi)/2 ∧ lo.val % 2 = 1) then lo.val+1 else lo.val
  have decide := choose (i := lo.val) low above
  have le := not_lower finite
  rcases show w.val = lo.val ∨ w.val = hi.val by omega with hl | hr
  · have best : Preferred x (realValue w) (realValue hi) w.val :=
      c.nearest finite _ (small hb).2.2
    rw [show w = lo by simpa only [UScalar.eq_equiv] using hl] at best
    rw [if_neg (decide.1 best), hl]
  · have best : Preferred x (realValue w) (realValue lo) w.val :=
      c.nearest finite _ (small bound).2.2
    rw [show w = hi by simpa only [UScalar.eq_equiv] using hr, step] at best
    rw [if_pos (decide.2 best), hr, step]

end
/-- info: 'Navier.RatioCapture.bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bracket

/-- info: 'Navier.RatioCapture.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint

end Navier.RatioCapture
