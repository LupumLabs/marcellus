import Navier.TraceCapture.Excess

/-! The decision holds precisely when every pair of sampled values is
within the stated tolerance, using the largest observed magnitude. -/

namespace Navier.TraceCapture

open Aeneas Aeneas.Std Result WP NavierTraceCapture
open Navier.ExactSumCapture (realValue)
open Navier.ExactSumCapture.Worker (negated negated_spec)
open Navier.ProbeCapture (cp Finite)

set_option autoImplicit false
noncomputable section
open scoped Classical

def neg : core.ops.arith.Neg U64 U64 := ⟨fun x => ok (negated x)⟩

def Peak (xs : List U64) (r : ℝ) : Prop :=
  (∃ x ∈ xs, |realValue x| = r) ∧ ∀ x ∈ xs, |realValue x| ≤ r

def Within (xs : List U64) (limit : ℝ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, |realValue x - realValue y| ≤ limit

variable {xs : List U64} {lo hi : U64}

theorem Extrema.peak (h : Extrema xs lo hi) :
    Peak xs (max (realValue hi) (-realValue lo)) := by
  constructor
  · have order := (h.covers lo h.low).2
    rcases le_total (realValue hi) (-realValue lo) with l | r
    · exact ⟨lo, h.low, by rw [max_eq_right l, abs_of_nonpos (by linarith)]⟩
    · exact ⟨hi, h.high, by rw [max_eq_left r, abs_of_nonneg (by linarith)]⟩
  · intro x member
    obtain ⟨l, r⟩ := h.covers x member
    exact abs_le.mpr ⟨by linarith [le_max_right (realValue hi) (-realValue lo)],
      r.trans (le_max_left _ _)⟩

theorem Extrema.within (h : Extrema xs lo hi) (limit : ℝ) :
    realValue hi - realValue lo ≤ limit ↔ Within xs limit := by
  constructor
  · intro le x hx y hy
    obtain ⟨xl, xh⟩ := h.covers x hx
    obtain ⟨yl, yh⟩ := h.covers y hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro all
    exact (le_abs_self _).trans (all hi h.high lo h.low)

private theorem finite_neg {a : U64} (h : Finite a) : Finite (negated a) := by
  unfold Navier.ProbeCapture.Finite
  rw [(negated_spec a).1]
  exact h

private theorem compare_range (h : Extrema xs lo hi) (finite : ∀ x ∈ xs, Finite x)
    {a r scale : U64} (ha : Finite a) (hr : Finite r) (hs : Finite scale)
    (peak : Peak xs (realValue scale)) :
    test.call () ((hi, negated lo, negated a), (negated r, scale)) ⦃ pass =>
      ∃ m, Peak xs m ∧ (pass = true ↔ Within xs (realValue a + realValue r * m)) ⦄ := by
  obtain ⟨b, call, ok⟩ := spec_imp_exists
    (sign_test (finite _ h.high) (finite_neg (finite _ h.low)) (finite_neg ha) (finite_neg hr) hs)
  rw [call, spec_ok]
  refine ⟨realValue scale, peak, ?_⟩
  rw [ok, ← h.within, (negated_spec lo).2, (negated_spec a).2, (negated_spec r).2]
  constructor <;> intro le <;> linarith

theorem steady (first : U64) (rest : Samples) (a r : U64)
    (finite : ∀ x ∈ first :: rest.val.map Prod.snd, Finite x) (ha : Finite a) (hr : Finite r) :
    kernel.steady cp cmp neg test first rest a r () ⦃ pass =>
      ∃ m, Peak (first :: rest.val.map Prod.snd) m ∧
        (pass = true ↔ Within (first :: rest.val.map Prod.snd) (realValue a + realValue r * m)) ⦄ := by
  obtain ⟨⟨lo, hi⟩, call, h⟩ := spec_imp_exists (bounds first rest)
  dsimp only at h
  have peak := h.peak
  unfold kernel.steady
  rw [call]
  simp! only [cmp, neg, bind_tc_ok, decide_eq_true_eq, (negated_spec lo).2]
  split
  next lt =>
    rw [max_eq_right lt.le, ← (negated_spec lo).2] at peak
    exact compare_range h finite ha hr (finite_neg (finite _ h.low)) peak
  next ge =>
    rw [max_eq_left (not_lt.mp ge)] at peak
    exact compare_range h finite ha hr (finite _ h.high) peak

end

/-- info: 'Navier.TraceCapture.Extrema.peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Extrema.peak

/-- info: 'Navier.TraceCapture.Extrema.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Extrema.within

/-- info: 'Navier.TraceCapture.steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms steady

end Navier.TraceCapture
