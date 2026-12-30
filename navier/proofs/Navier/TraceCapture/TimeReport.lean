import Navier.TraceCapture.Area
import Navier.RatioCapture.Products

/-! Exact word reductions for the two trace queries. -/

namespace Navier.TraceCapture

open Aeneas Aeneas.Std Result WP NavierTraceCapture
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (Acc Good amount OnGrid negated_spec)
open Navier.ExactRoundCapture (Correct)
open Navier.SourceProofs.Word (exponent)
open Navier.ProbeCapture (cp)
open Navier.DragCapture (Reduces serialPlan)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def half : U64 := 4602678819172646912#u64
def one : U64 := 4607182418800017408#u64
def two : U64 := 4611686018427387904#u64

open Navier.Semantics.BinaryEncoding (magnitudeBits)
open Navier.ExactRoundCapture (raw encoded_value signedBy spacing)

private theorem powers : realValue half = 1 / 2 ∧ realValue one = 1 ∧ realValue two = 2 := by
  have power (s : ℕ) (valid : Navier.Semantics.BinaryEncoding.Valid .binary64 s (2^52)) (word : U64)
        (bits : raw word = magnitudeBits .binary64 s (2^52))
        (finite : exponent word < 2047) (sign : negative word = false) :
        realValue word = 2^52 * spacing s := by
      rw [encoded_value valid bits finite, sign]
      norm_num [signedBy]
  constructor
  · rw [power 1021 (by unfold Navier.Semantics.BinaryEncoding.Valid; decide) half rfl
      (by decide) (by decide)]
    norm_num [Navier.ExactRoundCapture.spacing]
  constructor
  · rw [power 1022 (by unfold Navier.Semantics.BinaryEncoding.Valid; decide) one rfl
      (by decide) (by decide)]
    norm_num [Navier.ExactRoundCapture.spacing]
  · rw [power 1023 (by unfold Navier.Semantics.BinaryEncoding.Valid; decide) two rfl
      (by decide) (by decide)]
    norm_num [Navier.ExactRoundCapture.spacing]

private theorem exact_products {xs : List Contribution} (valid : Navier.DragCapture.finite xs)
    (bound : xs.length < 2^192) :
    Worker.Represents (serialPlan xs).run (xs.map Contribution.real).sum := by
  obtain ⟨ok, small, n, eq⟩ := (Reduces.serial xs).exact valid
  let p := serialPlan xs
  obtain ⟨w, v, call, good, sum⟩ := p.exact_sum ok (p.capacity ok small (n ▸ bound))
  rw [Worker.Represents, call, spec_ok]
  refine ⟨good, ?_⟩
  change (stored v w : ℝ) / 2^4352 = _
  rw [sum, p.denotes ok, eq]

def numerator (p : Reading) (rest : Samples) : Result Acc := do
  let xs ← kernel.trapezoids cp emit p rest []
  (serialPlan xs).run

theorem accumulated (p : Reading) (rest : Samples)
    (finite : ∀ r ∈ p :: rest.val, finiteReading r) :
    Worker.Represents (numerator p rest) (twiceArea p rest.val) := by
  obtain ⟨xs, run, rfl⟩ := spec_imp_exists (trapezoids p rest)
  obtain ⟨good, size, eq⟩ := intervals p rest.val finite
  have bounded : rest.val.length ≤ Usize.max := rest.property
  have width : Usize.max ≤ 2^64 := by
    rw [Usize.max, Usize.numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp only [numerator, run, bind_tc_ok, ← eq]
  exact exact_products good (by omega)

theorem integral (p : Reading) (rest : Samples)
    (finite : ∀ r ∈ p :: rest.val, finiteReading r) (scratch : Report.Scratch) :
    Report.scaled (numerator p rest) half one 1#u32 scratch ⦃ w =>
      Correct (twiceArea p rest.val / 2) (decide (twiceArea p rest.val < 0)) w ⦄ := by
  obtain ⟨acc, run, valid, sum⟩ := spec_imp_exists (accumulated p rest finite)
  have result := Report.scaled_total_div acc half one 1#u32 scratch valid
    (by decide) (by decide) (by decide)
  simp only [Report.scaled, run, bind_tc_ok]
  simpa only [sum, powers.1, powers.2.1, Report.productSign, show negative half = false by decide,
    show negative one = false by decide, Bool.xor_false, show (1#u32).val = 1 by rfl,
    Nat.cast_one, mul_one, div_one, ← mul_div_assoc] using result

def denominator (p : Reading) (rest : List Reading) : Result Acc :=
  (serialPlan (products two (finalTime p rest) p.1)).run

private theorem final_finite {p : Reading} {rest : List Reading}
    (finite : ∀ r ∈ p :: rest, finiteReading r) : exponent (finalTime p rest) < 2047 := by
  induction rest generalizing p with
  | nil => exact (finite p (by simp)).1
  | cons q qs ih =>
    rw [finalTime]
    exact ih fun x hx => finite x (List.mem_cons_of_mem _ hx)

theorem duration {p : Reading} {rest : List Reading}
    (finite : ∀ r ∈ p :: rest, finiteReading r) :
    Worker.Represents (denominator p rest) (2 * span p rest) := by
  have fa := (finite p (by simp)).1
  have fb := final_finite finite
  have ft : exponent two < 2047 := by decide
  have valid : Navier.DragCapture.finite (products two (finalTime p rest) p.1) := by
    simp [Navier.DragCapture.finite, products, Contribution.finite, fa, fb, ft, (negated_spec p.1).1]
  have result := exact_products valid (by simp [products])
  have value : ((products two (finalTime p rest) p.1).map Contribution.real).sum =
      2 * span p rest := by
    simp [products, Contribution.real, discount, span, (negated_spec p.1).2, powers.2.2]
    ring
  rw [value] at result
  exact result

/-- Both accumulators meet the hypotheses of RatioCapture.rounded.
Neither the elapsed time nor the integral has to fit in a float. -/
theorem mean_inputs (p : Reading) (rest : Samples)
    (finite : ∀ r ∈ p :: rest.val, finiteReading r)
    (inc : ordered p rest.val) (more : rest.val ≠ []) :
    (do
      let n ← numerator p rest
      let d ← denominator p rest.val
      ok (n, d)) ⦃ r => Navier.RatioCapture.Inputs r.1 r.2
        (twiceArea p rest.val) (2 * span p rest.val) ⦄ := by
  obtain ⟨n, run, good, area⟩ := spec_imp_exists (accumulated p rest finite)
  obtain ⟨d, calcD, valid, duration⟩ := spec_imp_exists (duration finite)
  have pos : 0 < 2 * span p rest.val := mul_pos (by norm_num) (positive inc more)
  have len : |2 * span p rest.val| ≤ 2^1026 := by
    rw [abs_of_pos pos, span]
    have a := abs_le.mp (Worker.real_bound _ (finite p (by simp)).1)
    have b := abs_le.mp (Worker.real_bound _ (final_finite finite))
    linarith
  have range : |timeMean p rest.val| ≤ 2^1024 :=
    abs_le.mpr (between inc more fun x hx => abs_le.mp (Worker.real_bound _ (finite x hx).2))
  simp only [run, calcD, bind_tc_ok, spec_ok]
  refine ⟨good, valid, area, duration, pos.ne', ?_, ?_, ?_⟩
  · have estimate := mul_le_mul range len (abs_nonneg _) (by positivity)
    rw [← abs_mul, timeMean, div_mul_cancel₀ _ pos.ne', ← pow_add] at estimate
    exact estimate.trans (pow_le_pow_right₀ (by norm_num) (by decide))
  · exact len.trans (pow_le_pow_right₀ (by norm_num) (by decide))
  · have grid : OnGrid 1074 (span p rest.val) := by
      rw [span, sub_eq_add_neg]
      exact (OnGrid.word _).add (OnGrid.word _).neg
    have scale : OnGrid 0 2 := ⟨2, by norm_num⟩
    exact ⟨1074, by decide, scale.mul grid⟩

end
/-- info: 'Navier.TraceCapture.accumulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accumulated

/-- info: 'Navier.TraceCapture.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral

/-- info: 'Navier.TraceCapture.duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms duration

/-- info: 'Navier.TraceCapture.mean_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mean_inputs

end Navier.TraceCapture
