import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Summable signed Gaussian envelopes and their omitted finite-mode tails. -/

namespace Navier.Semantics.GaussianSeries

open Finset Filter
open scoped Topology

noncomputable section

def envelope (a : ℝ) (k : ℤ) : ℝ := Real.exp (-a * (k : ℝ) ^ 2)

theorem envelope_nonnegative (a : ℝ) (k : ℤ) : 0 ≤ envelope a k := (Real.exp_pos _).le

theorem envelope_summable {a : ℝ} (positive : 0 < a) : Summable (envelope a) := by
  have natural : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr positive)
    intro n
    exact_mod_cast (show n ≤ n ^ 2 by nlinarith)
  apply summable_int_iff_summable_nat_and_neg.mpr
  simpa only [envelope, Int.cast_natCast, Int.cast_neg, neg_sq] using And.intro natural natural

/-- Subtracting the retained sum makes the same tail usable for any disjoint finite set. -/
def tail (a : ℝ) (modes : Finset ℤ) : ℝ := (∑' k, envelope a k) - ∑ k ∈ modes, envelope a k

theorem tail_nonnegative {a : ℝ} (positive : 0 < a) (modes : Finset ℤ) : 0 ≤ tail a modes :=
  sub_nonneg.mpr ((envelope_summable positive).sum_le_tsum modes
    (fun k _ => envelope_nonnegative a k))

theorem tail_limit {a : ℝ} (positive : 0 < a) :
    Tendsto (tail a) atTop (𝓝 0) := by
  change Tendsto (fun modes : Finset ℤ => (∑' k, envelope a k) -
    ∑ k ∈ modes, envelope a k) atTop (𝓝 0)
  simpa only [sub_self, SummationFilter.unconditional_filter] using
    (envelope_summable positive).hasSum.const_sub (∑' k, envelope a k)

theorem sum_disjoint_le_tail {a : ℝ} (positive : 0 < a) (retained omitted : Finset ℤ)
    (disjoint : Disjoint omitted retained) :
    (∑ k ∈ omitted, envelope a k) ≤ tail a retained := by
  have bound := (envelope_summable positive).sum_le_tsum (omitted ∪ retained)
    (fun k _ => envelope_nonnegative a k)
  rw [sum_union disjoint] at bound
  exact (le_sub_iff_add_le).mpr bound

theorem norm_sum_le_tail {a : ℝ} (positive : 0 < a) (retained omitted : Finset ℤ)
    (disjoint : Disjoint omitted retained) (f : ℤ → ℂ)
    (bound : ∀ k ∈ omitted, ‖f k‖ ≤ envelope a k) :
    ‖∑ k ∈ omitted, f k‖ ≤ tail a retained :=
  (norm_sum_le_of_le _ bound).trans (sum_disjoint_le_tail positive retained omitted disjoint)

theorem norm_tsum_sub_sum_le_tail {a : ℝ} (positive : 0 < a) (modes : Finset ℤ)
    (f : ℤ → ℂ) (bound : ∀ k, ‖f k‖ ≤ envelope a k) :
    ‖(∑' k, f k) - ∑ k ∈ modes, f k‖ ≤ tail a modes := by
  have norms : Summable (fun k => ‖f k‖) :=
    (envelope_summable positive).of_nonneg_of_le (fun _ => norm_nonneg _) bound
  rw [← norms.of_norm.sum_add_tsum_subtype_compl modes, add_sub_cancel_left]
  have split := (envelope_summable positive).sum_add_tsum_subtype_compl modes
  have identity : tail a modes = ∑' k : {k // k ∉ modes}, envelope a k := by
    unfold tail
    rw [← split, add_sub_cancel_left]
  rw [identity]
  exact (norm_tsum_le_tsum_norm (norms.subtype _)).trans
    ((norms.subtype _).tsum_le_tsum (fun k => bound k) ((envelope_summable positive).subtype _))

end
end Navier.Semantics.GaussianSeries


/-- info: 'Navier.Semantics.GaussianSeries.envelope_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.GaussianSeries.envelope_nonnegative

/-- info: 'Navier.Semantics.GaussianSeries.envelope_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.GaussianSeries.envelope_summable

/-- info: 'Navier.Semantics.GaussianSeries.tail_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.GaussianSeries.tail_nonnegative

/-- info: 'Navier.Semantics.GaussianSeries.tail_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.GaussianSeries.tail_limit

/-- info: 'Navier.Semantics.GaussianSeries.sum_disjoint_le_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.GaussianSeries.sum_disjoint_le_tail

/-- info: 'Navier.Semantics.GaussianSeries.norm_sum_le_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.GaussianSeries.norm_sum_le_tail

/-- info: 'Navier.Semantics.GaussianSeries.norm_tsum_sub_sum_le_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.GaussianSeries.norm_tsum_sub_sum_le_tail
