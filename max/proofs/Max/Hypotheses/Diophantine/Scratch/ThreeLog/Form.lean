import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Relabel

/-! # The ordinary alternative for the rational product

For positive principal bases the denominator of the signed product is a unit
at the selected prime. Its rational valuation after subtracting one therefore
agrees exactly with the valuation of the uncancelled integer difference.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Form

open scoped Padic
open Pullback Character Cleared Schedule Envelope Ordinary
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

def value (γ c : Triple) : ℚ :=
  (γ 0 : ℚ) ^ c 0 * (γ 1 : ℚ) ^ c 1 * (γ 2 : ℚ) ^ c 2

variable {γ c : Triple} {p s n B : ℕ} {S : RealLogSpec}

theorem split {z : ℚ} (hz : z ≠ 0) (m : ℤ) : z ^ m = z ^ m.toNat / z ^ (-m).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz, Int.toNat_sub_toNat_neg]

theorem quotient (hg : ∀ i, 0 < γ i) (c : Triple) :
    value γ c = (weight γ (positive c) : ℚ) / weight γ (positive (-c)) := by
  have h (i) := Int.cast_ne_zero (α := ℚ) |>.mpr (hg i).ne'
  rw [value, split (h 0), split (h 1), split (h 2), div_mul_div_comm, div_mul_div_comm]
  simp only [weight, positive, Pi.neg_apply, Int.cast_mul, Int.cast_pow]

theorem subtract (hg : ∀ i, 0 < γ i) (c : Triple) :
    value γ c - 1 = (difference γ c : ℚ) / weight γ (positive (-c)) := by
  rw [quotient hg, div_sub_one (Int.cast_ne_zero.mpr (Small.weight_pos hg _).ne'),
    difference, Int.cast_sub]

theorem nontrivial (hg : ∀ i, 0 < γ i) : value γ c ≠ 1 ↔ difference γ c ≠ 0 := by
  rw [← sub_ne_zero, subtract hg, div_ne_zero_iff, Int.cast_ne_zero, Int.cast_ne_zero,
    and_iff_left (Small.weight_pos hg _).ne']

variable [hp : Fact p.Prime]

theorem units (hs : 0 < s) (h : ∀ i, (p : ℤ) ^ s ∣ γ i - 1) (j : Index) :
    ¬(p : ℤ) ∣ weight γ j := by
  obtain ⟨b, hb⟩ := represent h
  have hu : IsUnit (weight γ j : ℤ_[p]) := by
    rw [← natural hs hb]
    exact Character.unit ..
  exact fun hd => (PadicInt.not_isUnit_iff.mpr (PadicInt.norm_intCast_lt_one_iff.mpr hd)) hu

theorem valuation (hs : 0 < s) (hg : ∀ i, 0 < γ i) (h : ∀ i, (p : ℤ) ^ s ∣ γ i - 1)
    (hn : difference γ c ≠ 0) :
    padicValRat p (value γ c - 1) = (padicValInt p (difference γ c) : ℤ) := by
  rw [subtract hg, padicValRat.div (Int.cast_ne_zero.mpr hn)
    (Int.cast_ne_zero.mpr (Small.weight_pos hg _).ne'), padicValRat.of_int, padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd (units hs h _), Nat.cast_zero, sub_zero]

/-- Exact three-logarithm ordinary valuation bound or a short relation. -/
theorem alternative (h : Data S p s n B γ c) (hg : ∀ i, 1 < γ i) :
    padicValRat p (value γ c - 1) < (cutoff s n : ℤ) ∨ Relation c (100 * n) := by
  rw [valuation h.depth h.bases h.principal h.nonzero, Int.ofNat_lt]
  exact Relabel.alternative h hg

/-- The short-relation branch has bound 500 times the scheduled row height.
The remaining branch is strictly below the cubic envelope. -/
theorem cubic (h : Data S p s n B γ c) (hg : ∀ i, 1 < γ i) :
    padicValRat p (value γ c - 1) < (s : ℤ) * 1000000000000000 * n ^ 3 ∨
      ∃ a, IsPrimitive3 a ∧ Orthogonal a c ∧ vecInfNorm a < 50000 * n := by
  rcases alternative h hg with low | relation
  · exact Or.inl (low.trans_le (by exact_mod_cast cutoff_le s n))
  rw [Relation, ← mul_assoc] at relation
  exact Or.inr relation

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Form
