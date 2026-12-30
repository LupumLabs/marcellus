import Navier.RK3Capture.GroupSamples
import Navier.RK3Capture.CellReports

/-! The shared ledger sum rounds the exact signed balance once. Its
grid is the least binary64 subnormal, so only exact cancellation can
give a zero word. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (spacing spacing_pos overflow_eq)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.ExactSumCapture.Worker (negated negated_spec)

namespace Ledger

def read (xs : List U64) (scratch : Storage) := report (serial xs).run scratch

structure Sum (xs : List U64) (x : ℝ) (word : U64) : Prop where
  runs : ∀ scratch, read xs scratch = ok word
  correct : Correct x (decide (x < 0)) word
  zero : ExactRoundCapture.raw word = 0 ↔ x = 0
  canonical : x = 0 → word.val = 0

private theorem grid (xs : List U64) :
    (xs.map realValue).sum = ((xs.map signedWord).sum : ℤ) * spacing 0 := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    have unit : spacing 0 = ((2 : ℝ)^1074)⁻¹ := by
      rw [spacing, Nat.cast_zero, zero_sub, zpow_neg, ← zpow_natCast (2 : ℝ) 1074]
      rfl
    simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul]
    rw [realValue, rationalWord, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat, unit, div_eq_mul_inv]

theorem one_round (xs : List U64) (finite : FiniteInputs xs)
    (count : xs.length < 2^192) : ∃ word, Sum xs (xs.map realValue).sum word := by
  obtain ⟨win, data, call, good, eq⟩ := serial_exact xs finite (finite_capacity xs finite count)
  obtain ⟨word, correct, runs⟩ := same_total call call good eq
  have zero : ExactRoundCapture.raw word = 0 ↔ (xs.map realValue).sum = 0 := by
    rw [correct.zero, grid, abs_mul, abs_of_pos (spacing_pos 0)]
    let z := (xs.map signedWord).sum
    by_cases hz : z = 0
    · simp [show (xs.map signedWord).sum = 0 from hz, (spacing_pos 0).le]
    have h : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have le := le_mul_of_one_le_left (spacing_pos 0).le h
    have nz := mul_ne_zero ((Int.cast_ne_zero (α := ℝ)).mpr hz) (spacing_pos 0).ne'
    have away : ¬2 * (|(z : ℝ)| * spacing 0) ≤ spacing 0 := by
      linarith only [le, spacing_pos 0]
    exact iff_of_false away nz
  refine ⟨word, fun scratch => (runs scratch).1, correct, zero, ?_⟩
  intro cancels
  have sign := correct.sign
  rw [cancels, show decide ((0 : ℝ) < 0) = false by simp] at sign
  have hi : word.val / 2^63 = 0 := by simpa [negative] using sign
  have lo := zero.mpr cancels
  unfold ExactRoundCapture.raw at lo
  omega

theorem Sum.finite {xs : List U64} {x : ℝ} {w : U64} (r : Sum xs x w) :
    exponent w < 2047 ↔ |x| < (2 : ℝ)^1024 - 2^970 := by
  rw [r.correct.finite, overflow_eq]

end Ledger

/-- Only the applied work is subtracted. The three separate work
diagnostics use different arithmetic and do not generally add to it. -/
structure EnergyWord where
  before : Weighted.Sample
  after : Weighted.Sample
  dissipated : Weighted.Sample
  driven : Weighted.Sample
  wall : Weighted.Sample

namespace EnergyWord

variable (r : EnergyWord)

def terms : List U64 := [r.after.bits, negated r.before.bits, r.dissipated.bits,
  negated r.driven.bits, negated r.wall.bits]

def remainder : ℝ :=
  r.after.value - r.before.value + r.dissipated.value - r.driven.value - r.wall.value

theorem residual : ∃ word, Ledger.Sum r.terms r.remainder word := by
  have live : FiniteInputs r.terms := by
    intro x hx
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact r.after.finite
    · rw [(negated_spec _).1]
      exact r.before.finite
    · exact r.dissipated.finite
    · rw [(negated_spec _).1]
      exact r.driven.finite
    · rw [(negated_spec _).1]
      exact r.wall.finite
  have same : (r.terms.map realValue).sum = r.remainder := by
    simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      (negated_spec _).2, remainder, Weighted.Sample.value]
    ring
  rw [← same]
  exact Ledger.one_round _ live (by change 5 < 2^192; decide)

theorem observed {word : U64} {scratch : Storage} (call : Ledger.read r.terms scratch = ok word) :
    Ledger.Sum r.terms r.remainder word := by
  obtain ⟨result, h⟩ := r.residual
  rwa [Result.ok.inj ((h.runs scratch).symm.trans call)] at h

end EnergyWord

/-- info: 'Navier.RK3Capture.Ledger.one_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ledger.one_round

/-- info: 'Navier.RK3Capture.Ledger.Sum.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ledger.Sum.finite

/-- info: 'Navier.RK3Capture.EnergyWord.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.residual

/-- info: 'Navier.RK3Capture.EnergyWord.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.observed

end
end Navier.RK3Capture
