import Navier.HomPolyCapture.Meaning.HallProduct
import Navier.Hall.Lower
import Navier.Hall.Replay

/-!
# Captured replay of both determinants at every live Hall sample

The same six natural operands per mode travel to the extracted gate
and the real enclosure proof. The width proof precedes each limb cast.
-/

namespace Navier.HomPolyCapture.Meaning.Hall

open Aeneas Aeneas.Std Navier.Analysis.Hall BlockCheck Witness Necessity Finset

set_option autoImplicit false

private def encode (w : Words) : Block :=
  ⟨30#u32, word w.x, word w.y, word w.r⟩

def receipt (j : ℕ) : Mode :=
  ⟨encode (row j).outer, encode (row j).inner⟩

private theorem transport {w : Words} (fits : Row.fits w) (ok : w.ok) :
    (encode w).Accepted ∧ ∀ {x y r : ℝ}, w.Bounds x y r → (encode w).Encloses x y r := by
  obtain ⟨a, b, c⟩ : w.x < 2 ^ 64 ∧ w.y < 2 ^ 64 ∧ w.r < 2 ^ 64 := of_decide_eq_true fits
  constructor
  · rw [Block.accepted_iff]
    simpa only [encode, word_val a, word_val b, word_val c] using
      (of_decide_eq_true ok : w.r * w.r < w.x * w.y)
  intro x y r bound
  simpa only [Words.Bounds, Block.Encloses, Block.value, encode, word_val a, word_val b, word_val c,
    show (30#u32).val = 30 from rfl] using bound

/-- All 600 comparisons succeed with the very operands that enclose
the two real blocks. No input receipt is assumed. -/
theorem receipt_spec {j : ℕ} (hj : j ∈ Icc 1 300) :
    let A := low.polynomial.eval (sample j ^ 2)
    let B := high.polynomial.eval (sample j ^ 2)
    (receipt j).Accepted ∧ (receipt j).Encloses 720000 (sample j)
      (51 / 100 * A + 49 / 100 * B) (5013 / 5000 * A) (1999 / 2000 * A) := by
  obtain ⟨oa, ob, fa, fb, e⟩ := verified hj
  obtain ⟨l, r, window⟩ := e
  obtain ⟨ol, el⟩ := transport fa oa
  obtain ⟨or', er⟩ := transport fb ob
  exact ⟨⟨ol, or'⟩, el l, er r, window⟩

/-- Recover strict modal feasibility using the captured acceptance path. -/
theorem realized : Radius.Realized (Icc 1 300) sample 720000 221 := by
  refine Radius.of_pair (fun _ hi => sample_pos hi) degrees.1 degrees.2
    low.origin high.origin ?_
  intro j hj
  obtain ⟨ok, bound⟩ := receipt_spec hj
  exact (receipt j).tests ok bound

/-- The physical conclusion via the extracted product gate. -/
theorem captured_minimum_radius {K : ℝ} (factor : K ∈ Set.Icc (2 : ℝ) 18) :
    Threshold.Exact (K * 600 ^ 2) 442 :=
  Threshold.exact_radius Lower.sub Lower.size Lower.obstruction (by norm_num)
    realized ⟨by linarith only [factor.1], by linarith only [factor.2]⟩

end Navier.HomPolyCapture.Meaning.Hall

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.receipt_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.receipt_spec

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.realized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.realized

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.captured_minimum_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.captured_minimum_radius
