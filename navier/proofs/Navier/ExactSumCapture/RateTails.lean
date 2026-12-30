import Navier.ExactSumCapture.RateWindow

/-! Strict bounds and signs for the omitted terms. The low pair
may cancel to zero or leave a term of either sign. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open kulisch (Term)

namespace Stage

/-- The two observations used when scaling and borrowing. -/
structure Tracks (s : I8) (x : ℝ) : Prop where
  zero : s = 0#i8 ↔ x = 0
  negative : s < 0#i8 ↔ x < 0

theorem Tracks.add {s x y} (h : Tracks s x) (smaller : |y| < |x|) : Tracks s (x + y) := by
  have ne := abs_pos.mp ((abs_nonneg y).trans_lt smaller)
  rcases lt_or_gt_of_ne ne with neg | pos
  · rw [abs_of_neg neg] at smaller
    have sum : x + y < 0 := by linarith [(abs_lt.mp smaller).2]
    exact ⟨h.zero.trans (iff_of_false neg.ne sum.ne), h.negative.trans (iff_of_true neg sum)⟩
  · rw [abs_of_pos pos] at smaller
    have sum : 0 < x + y := by linarith [(abs_lt.mp smaller).1]
    exact ⟨h.zero.trans (iff_of_false pos.ne' sum.ne'),
      h.negative.trans (iff_of_false pos.not_gt sum.not_gt)⟩

theorem Holds.sign {r : Window × Storage} {p : I32} {x : ℝ} {n : ℕ}
    (h : Holds r p x n) : kulisch.sign r.1 ⦃ s => Tracks s x ⦄ := by
  obtain ⟨z, eq, _, real⟩ := h.exact
  obtain ⟨s, run, bit⟩ := spec_imp_exists (sign_spec r.2 r.1 h.good.1)
  rw [eq] at bit
  rw [run, spec_ok, real]
  have pos := spacing_pos p
  rcases lt_trichotomy z 0 with neg | rfl | gt
  · rw [Int.sign_eq_neg_one_of_neg (mul_neg_of_neg_of_pos neg (by positivity))] at bit
    have down := mul_neg_of_neg_of_pos (show (z : ℝ) < 0 by exact_mod_cast neg) pos
    exact ⟨iff_of_false (by scalar_tac) down.ne, iff_of_true (by scalar_tac) down⟩
  · simp only [zero_mul, Int.sign_zero] at bit
    exact ⟨iff_of_true (IScalar.eq_of_val_eq bit) (by simp), iff_of_false (by scalar_tac) (by simp)⟩
  · rw [Int.sign_eq_one_of_pos (mul_pos gt (by positivity))] at bit
    have up := mul_pos (show 0 < (z : ℝ) by exact_mod_cast gt) pos
    exact ⟨iff_of_false (by scalar_tac) up.ne', iff_of_false (by scalar_tac) up.not_gt⟩

theorem polarity (t : Term) : kulisch.polarity t ⦃ s => Tracks s (value t) ⦄ := by
  have pos := spacing_pos t.power
  rw [kulisch.polarity]
  by_cases zero : t.units = 0#u128
  · rw [if_pos zero, spec_ok]
    have eq : value t = 0 := by simp [value, units, zero]
    rw [eq]
    exact ⟨by simp, by simp⟩
  have nz : 0 < t.units.val := Nat.pos_of_ne_zero fun eq => zero (UScalar.eq_of_val_eq eq)
  have up := mul_pos (show (0 : ℝ) < t.units.val by exact_mod_cast nz) pos
  rw [if_neg zero]
  change _ ⦃ s => Tracks s (↑(direction t.negative * (t.units.val : ℤ)) * spacing t.power) ⦄
  by_cases neg : t.negative = true
  · rw [if_pos neg, spec_ok]
    simp only [direction, neg, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_mul, one_mul]
    have down := neg_neg_of_pos up
    exact ⟨iff_of_false (by decide) down.ne, iff_of_true (by decide) down⟩
  · rw [if_neg neg, spec_ok, direction, if_neg neg, one_mul, Int.cast_natCast]
    exact ⟨iff_of_false (by decide) up.ne', iff_of_false (by decide) up.not_gt⟩

theorem leading {a b : Term} (ha : Bounded a) (hb : Bounded b)
    (far : 320 < a.power.val - b.power.val) :
    -(2^20) ≤ a.power.val ∧ spacing a.power ≤ |value a| := by
  have power := ha.power
  have low := hb.range
  have nz : a.units.val ≠ 0 := by intro zero; rw [if_pos zero] at power; omega
  have one : (1 : ℝ) ≤ |(units a : ℝ)| := by
    have bound : 1 ≤ (units a).natAbs := by rw [units_abs]; omega
    rw [← Int.ofNat_le] at bound
    exact_mod_cast (show (1 : ℤ) ≤ |units a| by simpa using bound)
  rw [if_neg nz] at power
  refine ⟨power.1, ?_⟩
  change spacing a.power ≤ |(units a : ℝ) * spacing a.power|
  rw [abs_mul, abs_of_pos (spacing_pos _)]
  exact le_mul_of_one_le_left (spacing_pos _).le one

/-- Reserve one bit for a second distant term. Each contribution
has strictly fewer than one group unit after scaling by 2^236. -/
theorem distant {p : I32} {b : Term} (hb : Bounded b) (far : 320 < p.val - b.power.val) :
    |value b| * 2^236 < spacing p := by
  have bound : |(units b : ℝ)| < 2^85 := by
    have z : |units b| < (2 : ℤ)^85 := by
      rw [← Int.natCast_natAbs, units_abs]; exact_mod_cast hb.small
    exact_mod_cast z
  change |(units b : ℝ) * spacing b.power| * 2^236 < spacing p
  rw [abs_mul, abs_of_pos (spacing_pos b.power)]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right bound
    (spacing_pos b.power)) (show (0 : ℝ) < 2^236 by positivity)) ?_
  unfold spacing
  rw [← zpow_natCast (2 : ℝ) 85, ← zpow_natCast (2 : ℝ) 236,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem tail_sign {b c : Term} (hb : Bounded b) (hc : Bounded c) (le : c.power.val ≤ b.power.val) :
    kulisch.tail_sign b c ⦃ s => Tracks s (value b + value c) ⦄ := by
  rw [kulisch.tail_sign, separated_spec hb hc]
  by_cases far : 320 < b.power.val - c.power.val
  · obtain ⟨s, call, h⟩ := spec_imp_exists (polarity b)
    simp only [decide_eq_true far, bind_tc_ok, ↓reduceIte, call, spec_ok]
    apply h.add
    have lt := distant hc far
    exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2^236))
      (lt.trans_le (leading hb hc far).2)
  · obtain ⟨⟨w, xs⟩, call, h⟩ := spec_imp_exists (pair_at c.power hb hc le le_rfl (by omega))
    unfold zeroWords at call
    simp! only [decide_eq_false far, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, call]
    exact h.sign

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.Holds.sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.Holds.sign

/-- info: 'Navier.ExactSumCapture.Stage.distant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.distant

/-- info: 'Navier.ExactSumCapture.Stage.tail_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.tail_sign

end
end Navier.ExactSumCapture
