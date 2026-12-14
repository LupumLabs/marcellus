import Mhd.Hall.HallStreamingCoverage
import Mhd.Replay.HallTerminalReplay

/-!
# Signed streaming Hall interval

Successful accumulator calls give the exact sums of the admitted words. The
producer relates the decoded slabs to a retained rate and supplies a bound for
the discarded rate integral over that same window.
-/

namespace Mhd.HallStreamingReplay

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallTerminal.hall_terminal.kernel
open Mhd.HallStreamingCoverage
open Mhd.HallTerminalReplay (accumulate_stream_spec enclose_stream_spec verdictFor verdictFor_div)
open MeasureTheory

/-- A trace of accepted accumulator calls with their decoded physical times.
The signed center and quadrature radius of each slab come from the exact words. -/
inductive Accumulates : StreamSum → List Slab → StreamSum → Prop
  | nil (sum : StreamSum) : Accumulates sum [] sum
  | cons {first next last : StreamSum} {start stop : ℝ} {word : I128} {quad : U64}
      {rest : List Slab} :
      accumulate_stream first word quad = ok (some next) →
      Accumulates next rest last →
      Accumulates first (⟨start, stop, word.val, quad.val⟩ :: rest) last

theorem Accumulates.values {first last : StreamSum} {slabs : List Slab}
    (run : Accumulates first slabs last) :
    last.center.val = first.center.val + totalCenter slabs ∧
    last.quadrature.val = first.quadrature.val + totalQuadrature slabs := by
  induction run with
  | nil => simp [totalCenter, totalQuadrature]
  | cons step _ ih =>
    obtain ⟨hc, hq⟩ := accumulate_stream_spec _ _ _ _ step
    simp only [totalCenter, totalQuadrature, List.map_cons, List.sum_cons, ← add_assoc]
    constructor
    · rw [ih.1, hc]
      rfl
    · rw [ih.2, hq]
      rfl

/-- Producer coverage for one completed path. Rates integrate on the decoded
physical window, and the omitted-mode radius is paid once over that window. -/
structure Coverage (sum : StreamSum) (omitted : U64) (a b den exchange : ℝ) where
  slabs : List Slab
  retainedRate : ℝ → ℝ
  accumulated : Accumulates ⟨0#i128, 0#u64⟩ slabs sum
  partition : Partition a b slabs
  integrable : IntervalIntegrable retainedRate volume a b
  quadrature : ∀ slab ∈ slabs, CoversSlab retainedRate den slab
  omittedModes : |exchange - (∫ t in a..b, retainedRate t)| ≤ (omitted.val : ℝ) / den

theorem Coverage.enclosure {sum : StreamSum} {omitted : U64} {a b den exchange : ℝ}
    (coverage : Coverage sum omitted a b den exchange) :
    |exchange - (sum.center.val : ℝ) / den| ≤
      ((sum.quadrature.val + omitted.val : ℕ) : ℝ) / den := by
  obtain ⟨hc, hq⟩ := coverage.accumulated.values
  change sum.center.val = 0 + totalCenter coverage.slabs at hc
  change sum.quadrature.val = 0 + totalQuadrature coverage.slabs at hq
  simp only [zero_add] at hc hq
  rw [hc, hq]
  exact covered_exchange coverage.partition coverage.integrable coverage.quadrature
    coverage.omittedModes

/-- The extracted streaming decision bounds fine exchange minus coarse exchange
when both sets of producer evidence cover the same decoded physical window. -/
theorem covered_output (fine coarse : StreamSum) (fineOmitted coarseOmitted tol : U64)
    (out : SignedInterval)
    (run : enclose_stream fine coarse fineOmitted coarseOmitted tol = ok (some out))
    {a b den fineExchange coarseExchange : ℝ} (denPos : 0 < den)
    (hf : Coverage fine fineOmitted a b den fineExchange)
    (hc : Coverage coarse coarseOmitted a b den coarseExchange) :
    (out.lower.val : ℝ) / den ≤ fineExchange - coarseExchange ∧
      fineExchange - coarseExchange ≤ (out.upper.val : ℝ) / den ∧
      out.verdict = verdictFor ((out.lower.val : ℝ) / den) ((out.upper.val : ℝ) / den)
        ((tol.val : ℝ) / den) := by
  obtain ⟨center, lo, hi, verdict⟩ := enclose_stream_spec _ _ _ _ _ _ run
  have ⟨fl, fu⟩ := abs_le.mp hf.enclosure
  have ⟨cl, cu⟩ := abs_le.mp hc.enclosure
  simp only [Nat.cast_add, add_div] at fl fu cl cu
  refine ⟨?_, ?_, verdict.trans (verdictFor_div _ _ _ denPos)⟩
  · simp only [lo, center, Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_div, add_div]
    linarith only [fl, cu]
  · simp only [hi, center, Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_div, add_div]
    linarith only [fu, cl]

/-- info: 'Mhd.HallStreamingReplay.covered_output' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered_output

end Mhd.HallStreamingReplay
