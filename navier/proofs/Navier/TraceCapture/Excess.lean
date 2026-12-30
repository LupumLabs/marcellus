import Navier.TraceCapture.Range
import Navier.ExactSumCapture.FaceTerms
import Navier.ExactSumCapture.Order
import Navier.ExactSumCapture.Ledger

/-! Sign of the exact excess. Every term and the product fit the integer
ledger even when the range and the tolerance both overflow binary64. -/

namespace Navier.TraceCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.ExactSumCapture
open Navier.ExactRoundCapture (nearestEven integer)
open Navier.ProbeCapture (Finite)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

abbrev Terms := (U64 × U64 × U64) × (U64 × U64)

def excess (a b c x y : U64) : Plan :=
  let p := (((Plan.zero.add a).add b).add c)
  if realValue x = 0 ∨ realValue y = 0 then p
  else p.product (.triple (nearestEven 1 false) x y)

def nonpositive : Terms → Result Bool
  | ((a, b, c), (x, y)) => do
    let state ← (excess a b c x y).run
    let s ← kulisch.sign state.1
    ok (decide (s ≤ 0#i8))

def test : core.ops.function.Fn Unit Terms Bool :=
  ⟨⟨⟨fun _ => nonpositive⟩, fun _ t => do let b ← nonpositive t; ok (b, ())⟩, fun _ => nonpositive⟩

theorem sign_test {a b c x y : U64}
    (ha : Finite a) (hb : Finite b) (hc : Finite c) (hx : Finite x) (hy : Finite y) :
    test.call () ((a, b, c), (x, y)) ⦃ pass =>
      pass = true ↔ realValue a + realValue b + realValue c + realValue x * realValue y ≤ 0 ⦄ := by
  have one : Finite (nearestEven 1 false) ∧ realValue (nearestEven 1 false) = 1 := by
    simpa only [Navier.ProbeCapture.Finite, Nat.cast_one] using integer 1 (by decide)
  let p := excess a b c x y
  have ready : p.admitted := by
    unfold p excess
    split
    · exact ⟨⟨⟨trivial, ha⟩, hb⟩, hc⟩
    · exact ⟨⟨⟨⟨trivial, ha⟩, hb⟩, hc⟩, one.1, hx, hy⟩
  have small : p.smallPartials := by
    unfold p excess
    split <;> simp [Plan.smallPartials]
  have size : p.terms.length < 2^192 := by
    unfold p excess
    split <;> simp [Plan.terms]
  obtain ⟨w, xs, run, valid, exactSum⟩ := p.exact_sum ready (p.capacity ready small size)
  obtain ⟨s, result, sign⟩ := spec_imp_exists (sign_spec xs w valid.1)
  have value : p.real = realValue a + realValue b + realValue c + realValue x * realValue y := by
    unfold p excess
    split
    next zero =>
      rcases zero with z | z <;> simp [Plan.real, z]
    next => simp [Plan.real, Contribution.real, one.2]
  simp only [test, nonpositive, ← show p = excess a b c x y from rfl, run, result, bind_tc_ok,
    spec_ok, decide_eq_true_eq]
  rw [← value, ← p.denotes ready, ← exactSum, div_le_iff₀ (by positivity), zero_mul,
    Int.cast_nonpos]
  change s.val ≤ (0 : ℤ) ↔ _
  rw [sign, ← not_lt, Int.sign_pos_iff, not_lt]

end

/-- info: 'Navier.TraceCapture.sign_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sign_test

end Navier.TraceCapture
