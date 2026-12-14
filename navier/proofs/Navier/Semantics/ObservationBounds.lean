import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Finite shell-amount envelopes. No PDE propagation or Rust correspondence claim. -/

namespace Navier.Semantics.ObservationBounds

open Finset

noncomputable section

def leastPrefix (volume width low : ℝ) : ℝ := max 0 (width - (volume - low))

def greatestPrefix (width high : ℝ) : ℝ := min width high

/-- Prefix and remainder capacity suffice; no pointwise boundary trace is used. -/
theorem prefix_bounds (volume width low high occupied remainder : ℝ)
    (hprefix : occupied ∈ Set.Icc (0 : ℝ) width)
    (hremainder : remainder ∈ Set.Icc (0 : ℝ) (volume - width))
    (hamount : occupied + remainder ∈ Set.Icc low high) :
    occupied ∈ Set.Icc (leastPrefix volume width low) (greatestPrefix width high) := by
  refine ⟨max_le hprefix.1 ?_, le_min hprefix.2 ?_⟩
  · linarith [hremainder.2, hamount.1]
  · linarith [hremainder.1, hamount.2]

theorem total_bounds {n : ℕ} (low amount high : Fin n → ℝ)
    (admitted : ∀ i, amount i ∈ Set.Icc (low i) (high i)) :
    (∑ i, amount i) ∈ Set.Icc (∑ i, low i) (∑ i, high i) := by
  constructor
  · exact sum_le_sum (fun i _ => (admitted i).1)
  · exact sum_le_sum (fun i _ => (admitted i).2)

/-- Previously completed shells contribute their total interval before the local prefix. -/
theorem deficit_bounds (base lowTotal total highTotal volume width low high occupied remainder : ℝ)
    (htotal : total ∈ Set.Icc lowTotal highTotal)
    (hprefix : occupied ∈ Set.Icc (0 : ℝ) width)
    (hremainder : remainder ∈ Set.Icc (0 : ℝ) (volume - width))
    (hamount : occupied + remainder ∈ Set.Icc low high) :
    base - total - occupied ∈ Set.Icc
      (base - highTotal - greatestPrefix width high)
      (base - lowTotal - leastPrefix volume width low) := by
  have bounds := prefix_bounds volume width low high occupied remainder hprefix hremainder hamount
  constructor <;> linarith [htotal.1, htotal.2, bounds.1, bounds.2]

theorem closed_wall_bounds {n : ℕ} (base : ℝ) (low amount high : Fin n → ℝ)
    (admitted : ∀ i, amount i ∈ Set.Icc (low i) (high i)) :
    base - (∑ i, amount i) ∈ Set.Icc (base - ∑ i, high i) (base - ∑ i, low i) := by
  have totals := total_bounds low amount high admitted
  constructor <;> linarith [totals.1, totals.2]

theorem widening_prefix (volume width low wideLow high wideHigh : ℝ)
    (hlow : wideLow ≤ low) (hhigh : high ≤ wideHigh) :
    leastPrefix volume width wideLow ≤ leastPrefix volume width low ∧
      greatestPrefix width high ≤ greatestPrefix width wideHigh := by
  exact ⟨max_le_max le_rfl (by linarith), min_le_min le_rfl hhigh⟩

/-- Physical saturation supplies the first inequality; this lemma propagates amount uncertainty. -/
theorem capacity_bound (eps volume lowTotal total release : ℝ)
    (heps : eps < 1) (htotal : lowTotal ≤ total)
    (hrelease : release ≤ (volume - total) / (1 - eps)) :
    release ≤ (volume - lowTotal) / (1 - eps) := by
  exact hrelease.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

end

end Navier.Semantics.ObservationBounds

/-- info: 'Navier.Semantics.ObservationBounds.prefix_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ObservationBounds.prefix_bounds

/-- info: 'Navier.Semantics.ObservationBounds.total_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ObservationBounds.total_bounds

/-- info: 'Navier.Semantics.ObservationBounds.deficit_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ObservationBounds.deficit_bounds

/-- info: 'Navier.Semantics.ObservationBounds.closed_wall_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ObservationBounds.closed_wall_bounds

/-- info: 'Navier.Semantics.ObservationBounds.widening_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ObservationBounds.widening_prefix

/-- info: 'Navier.Semantics.ObservationBounds.capacity_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ObservationBounds.capacity_bound
