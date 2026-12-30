import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWeight

/-! # A summable angular price or one exceptional threshold suffices

A division-free estimate works over the extended nonnegative reals.
The price for a tail of size at least j is tested against j times
j+1 for each positive j.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSeries

open Electrostatics RaySurface RayIntegral RayAtlas RayAngle RayPartition
open MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {f : ℕ → ℝ≥0∞} {C m : ℝ≥0∞}

theorem telescope (d : ℕ) (cap : ∀ l < d, (l+1:ℝ≥0∞)*(l+2)*f l ≤ C) :
    (d+1:ℝ≥0∞) * (∑ l ∈ Finset.range d, f l) ≤ d * C := by
  induction d with
  | zero => simp
  | succ d ih =>
    have prev := ih (fun l hl => cap l (by omega))
    have now := cap d (by omega)
    rw [Finset.sum_range_succ,Nat.cast_succ]
    apply (ENNReal.mul_le_mul_iff_right (by positivity : (d+1:ℝ≥0∞) ≠ 0)
      (by finiteness)).mp
    calc
      _ = (d+2:ℝ≥0∞) * ((d+1) * ∑ l ∈ Finset.range d, f l) +
          (d+1)*(d+2)*f d := by ring
      _ ≤ (d+2:ℝ≥0∞) * (d*C) + C := add_le_add (mul_le_mul_right prev _) now
      _ = _ := by ring

theorem series (d : ℕ) (cap : ∀ l < d, (l+1:ℝ≥0∞)*(l+2)*f l ≤ C) :
    ∑ l ∈ Finset.range d, f l ≤ C := by
  apply (ENNReal.mul_le_mul_iff_right (by positivity : (d+1:ℝ≥0∞) ≠ 0)
    (by finiteness)).mp
  exact (telescope d cap).trans (mul_le_mul_left le_self_add _)

theorem threshold (d k : ℕ) (low : ∀ l, f l ≤ m) (anti : Antitone f) :
    ∑ l ∈ Finset.range d, f l ≤ k * m + d * f k := by
  have piece (l) : f l ≤ (if l < k then m else 0) + f k := by
    split
    · exact (low l).trans le_self_add
    · next h => exact (anti (not_lt.mp h)).trans le_add_self
  apply (Finset.sum_le_sum (s := Finset.range d) (fun l _ => piece l)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Finset.card_range]
  have sub : (Finset.range d).filter (fun l => l < k) ⊆ Finset.range k :=
    fun _ hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
  have h := Finset.card_le_card sub
  rw [Finset.card_range] at h
  exact add_le_add (mul_le_mul_left (Nat.cast_le.mpr h) _) le_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSeries
