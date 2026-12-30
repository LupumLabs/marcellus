import Navier.ExactRoundCapture.NearestEven

/-! The final rounded word bounds the spacings needed at every earlier target.
A carry to the next binade only increases that bound. -/

namespace Navier.SamplingCapture

open Aeneas Aeneas.Std
open Navier.ExactRoundCapture
open Navier.ExactSumCapture (realValue negative)
open Navier.Semantics.BinaryEncoding
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def scale (w : U64) := exponent w - 1

private theorem field (w : U64) : raw w / 2^52 = exponent w := by
  rw [raw, show (2 : ℕ)^63 = 2^52 * 2^11 by decide, Nat.mod_mul_right_div_self]
  rfl

private theorem read_grid {w : U64} {s n : ℕ} (pos : negative w = false)
    (finite : exponent w < 2047) (eq : raw w = s * 2^52 + n)
    (normal : s = 0 ∨ 2^52 ≤ n) (size : n ≤ 2^53) (bound : s ≤ 2045) :
    realValue w = n * spacing s := by
  have valid : Valid .binary64 s n := ⟨bound, size, normal⟩
  rw [encoded_value valid eq finite, pos]
  rfl

/-- The successor gap, including across a carry. At MAX take the predecessor
gap instead. The hypotheses specify the neighbouring words by their bits. -/
theorem neighbour_gap (w v : U64) (pw : negative w = false) (pv : negative v = false)
    (fw : exponent w < 2047) (fv : exponent v < 2047)
    (adjacent : if raw w = 2047 * 2^52 - 1 then raw v + 1 = raw w else raw v = raw w + 1) :
    (if raw w = 2047 * 2^52 - 1 then realValue w - realValue v
     else realValue v - realValue w) = spacing (scale w) := by
  let s := scale w
  let n := raw w - s * 2^52
  have hs : s = raw w / 2^52 - 1 := by rw [field]; rfl
  have top : raw w < 2047 * 2^52 := (finite_iff w).mp fw
  have bound : s ≤ 2045 := by omega
  have hw := read_grid (s := s) (n := n) pw fw (by omega) (by omega) (by omega) bound
  split at adjacent <;> rename_i side
  · have hv := read_grid (s := s) (n := n - 1) pv fv (by omega) (by omega) (by omega) bound
    rw [if_pos side, hw, hv, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    change _ = spacing s
    ring
  · have hv := read_grid (s := s) (n := n + 1) pv fv (by omega) (by omega) (by omega) bound
    rw [if_neg side, hw, hv, Nat.cast_add, Nat.cast_one]
    change _ = spacing s
    ring

private theorem sign {x : ℝ} (pos : 0 ≤ x) : resultSign x false = false := by
  simp [resultSign, not_lt.mpr pos]

theorem below (x : ℝ) (pos : 0 ≤ x) (finite : exponent (nearestEven x false) < 2047) :
    x < 2^53 * spacing (scale (nearestEven x false)) := by
  have small := (nearestEven_correct x false).finite.mp finite
  rw [abs_of_nonneg pos] at small
  obtain ⟨w, hw⟩ := rounded_exists x false pos
  cases hw with
  | beyond huge => rw [overflow_eq] at small; linarith
  | lattice s n valid _ low high near _ =>
    obtain ⟨bits, _⟩ := grid_value pos (sign pos) small valid low high near
    have rawBits : raw (nearestEven x false) = s * 2^52 + n := by
      apply raw_eq (neg := false) valid
      simpa [Navier.Semantics.BinaryEncoding.bits] using bits
    have normal : s = 0 ∨ 2^52 ≤ n := valid.2.2
    have le : s ≤ scale (nearestEven x false) := by
      rw [scale, ← field, rawBits]
      omega
    exact high.trans_le (mul_le_mul_of_nonneg_left (spacing_mono le) (by positivity))

/-- Earlier targets have at most half a final spacing of error. Multiples
of the final spacing are exactly representable on every finer grid. -/
theorem round_clock {x : ℝ} {k : ℕ} (pos : 0 ≤ x) (small : x < overflow)
    (below : x < 2^53 * spacing k) :
    exponent (nearestEven x false) < 2047 ∧
    2 * |x - realValue (nearestEven x false)| ≤ spacing k ∧
    (∀ m : ℕ, x = m * spacing k → realValue (nearestEven x false) = x) := by
  obtain ⟨w, hw⟩ := rounded_exists x false pos
  cases hw with
  | beyond huge => rw [overflow_eq] at small; linarith
  | lattice s n valid _ low high near _ =>
    have le : s ≤ k := by
      by_contra! large
      have ge := low.resolve_left (by omega)
      have gap := spacing_mono (show k + 1 ≤ s by omega)
      rw [spacing_succ] at gap
      linarith
    obtain ⟨_, finite, read⟩ := grid_value pos (sign pos) small valid low high near
    rw [read]
    refine ⟨finite, near.absolute.1.trans (spacing_mono le), ?_⟩
    intro m eq
    have finer : x = (↑(m * 2^(k - s) : ℕ) : ℝ) * spacing s := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← spacing_mul s k le, ← eq]
    have best := (near.same_grid (m * 2^(k - s))).minimal
    rw [← finer, sub_self, abs_zero] at best
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp best)).symm

end

/-- info: 'Navier.SamplingCapture.neighbour_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neighbour_gap

/-- info: 'Navier.SamplingCapture.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms below

/-- info: 'Navier.SamplingCapture.round_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms round_clock

end Navier.SamplingCapture
