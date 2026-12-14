import Navier.Semantics.UnitSign.LeafCount
import Navier.Semantics.UnitSign.Elevation

/-! L9: the logarithm in the elevation bound is necessary. For `k ≥ 1` let
`p_k = (A X - 1)^2 + B`, `A = 2^(3k)`, `B = 2^(2k)`: one conjugate pair `2^(-3k) ± i 2^(-2k)`,
steep above the end `0`. At degree `2` the middle coefficient on `[low, low + w]` is
`(A low - 1)^2 + B + w A (A low - 1)`; it is negative exactly on the cells `[0, 2^(-j)]`, `j < k`,
so `L_2 = k + 1`. At every degree `R` with `2^(k+1) ≤ R` and `2 R ≤ 2^(3k)` the whole interval
passes (`b_1 = 1 + B - 2 A / R ≥ 1`, and `A^2 j (j - 1) ≥ 2 A j (R - 1)` for `j ≥ 2`), so
`L_R = 1`. With `k = ⌊log₂ R⌋ - 1` this saves `⌊log₂ R⌋ - 1` leaves for every `R ≥ 8`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Greedy

set_option autoImplicit false

noncomputable section

namespace ElevationBound

/-- `(2^(3k) X - 1)^2 + 2^(2k)`. -/
def logFamily (k : ℕ) : ℝ[X] := (C ((2 : ℝ) ^ (3 * k)) * X - 1) ^ 2 + C ((2 : ℝ) ^ (2 * k))

theorem logFamily_eq (k : ℕ) :
    logFamily k = C (((2 : ℝ) ^ (3 * k)) ^ 2) * X ^ 2 + C (-2 * (2 : ℝ) ^ (3 * k)) * X +
      C (1 + (2 : ℝ) ^ (2 * k)) := by
  simp only [logFamily, map_pow, map_mul, map_neg, map_add, map_one, map_ofNat]
  ring

theorem logFamily_natDegree (k : ℕ) : (logFamily k).natDegree = 2 := by
  rw [logFamily_eq]
  compute_degree!

theorem logFamily_eval (k : ℕ) (u : ℝ) :
    (logFamily k).eval u = ((2 : ℝ) ^ (3 * k) * u - 1) ^ 2 + (2 : ℝ) ^ (2 * k) := by
  simp [logFamily]

theorem logFamily_pos (k : ℕ) (u : ℝ) : 0 < (logFamily k).eval u := by
  rw [logFamily_eval]
  positivity

theorem logFamily_middle (k : ℕ) (low w : ℝ) :
    restricted 2 (logFamily k) low w 1 = ((2 : ℝ) ^ (3 * k) * low - 1) ^ 2 + (2 : ℝ) ^ (2 * k) +
      w * (2 : ℝ) ^ (3 * k) * ((2 : ℝ) ^ (3 * k) * low - 1) := by
  rw [restricted_middle, logFamily_eq, quadratic_coeff_zero, quadratic_coeff_one,
    quadratic_coeff_two]
  ring

/-- The whole interval passes at every degree `R` with `2 A ≤ B R` and `2 R ≤ A`. -/
theorem logFamily_passes {k R : ℕ} (hR : 2 ≤ R)
    (h1 : 2 * (2 : ℝ) ^ (3 * k) ≤ (2 : ℝ) ^ (2 * k) * R) (h2 : 2 * (R : ℝ) ≤ (2 : ℝ) ^ (3 * k)) :
    Passes R (logFamily k) 0 1 := by
  have hdeg : (logFamily k).natDegree ≤ R := (logFamily_natDegree k).le.trans hR
  refine ⟨fun j => ?_, by rw [restricted_first hdeg]; exact logFamily_pos k 0,
    by rw [restricted_last hdeg]; exact logFamily_pos k _⟩
  rw [restricted_unit, bernstein_quadratic hR (logFamily_natDegree k).le, logFamily_eq,
    quadratic_coeff_zero, quadratic_coeff_one, quadratic_coeff_two]
  set A := (2 : ℝ) ^ (3 * k)
  set B := (2 : ℝ) ^ (2 * k)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hRR : (0 : ℝ) < R * (R - 1) := by nlinarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have key : 0 ≤ (1 + B) * (R * (R - 1)) - 2 * A * j * (R - 1) + A ^ 2 * (j * (j - 1)) := by
    rcases Nat.lt_or_ge (j : ℕ) 2 with hj | hj
    · interval_cases hv : (j : ℕ)
      · simp only [Nat.cast_zero]
        nlinarith
      · simp only [Nat.cast_one]
        nlinarith
    · have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
      have : 0 ≤ A * j * (A * (j - 1) - 2 * (R - 1)) := by
        apply mul_nonneg (by positivity)
        nlinarith
      nlinarith
  have heq : 1 + B + -2 * A * j / R + A ^ 2 * (j * (j - 1)) / (R * (R - 1)) =
      ((1 + B) * (R * (R - 1)) - 2 * A * j * (R - 1) + A ^ 2 * (j * (j - 1))) /
        (R * (R - 1)) := by
    have hR0 : (R : ℝ) ≠ 0 := by linarith
    have hR1 : (R : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [heq]
  exact div_nonneg key hRR.le

/-- Exactly the cells `[0, 2^(-j)]`, `j < k`, fail at degree `2`. -/
theorem logFamily_rejected {k : ℕ} (hk : 1 ≤ k) :
    Rejected 2 (logFamily k) = {c | c.index = 0 ∧ c.depth < k} := by
  have hdeg := (logFamily_natDegree k).le
  set A := (2 : ℝ) ^ (3 * k)
  set B := (2 : ℝ) ^ (2 * k)
  have hAB : A = B * 2 ^ k := by
    simp only [A, B, ← pow_add]
    congr 1
    ring
  have hB4 : (4 : ℝ) ≤ B := by
    have : (2 : ℝ) ^ 2 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith
  have hpass (c : Leaf) : LeafPositive 2 (logFamily k) c ↔
      0 ≤ restricted 2 (logFamily k) c.low c.width 1 := by
    constructor
    · exact fun h => h.1 1
    · intro h
      exact passes_two hdeg (logFamily_pos k _) h (logFamily_pos k _)
  ext c
  simp only [Rejected, Set.mem_setOf_eq, hpass, logFamily_middle, not_le]
  have hW : (0 : ℝ) < 2 ^ c.depth := by positivity
  constructor
  · rintro ⟨hc, hneg⟩
    by_contra hnot
    apply (not_lt.mpr _) hneg
    have hwid : 0 < c.width := c.width_pos
    by_cases hi : c.index = 0
    · have hj : k ≤ c.depth := by
        by_contra hj
        exact hnot ⟨hi, not_le.mp hj⟩
      have hlow : c.low = 0 := by simp [Leaf.low, hi]
      rw [hlow]
      have hK : (2 : ℝ) ^ k ≤ 2 ^ c.depth := pow_le_pow_right₀ (by norm_num) hj
      have hwA : c.width * A ≤ B := by
        unfold Leaf.width
        rw [hAB, div_mul_eq_mul_div, one_mul, div_le_iff₀ hW]
        nlinarith
      nlinarith
    · have hi1 : (1 : ℝ) ≤ c.index := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      have hlow : c.width ≤ c.low := by
        unfold Leaf.width Leaf.low
        exact div_le_div_of_nonneg_right hi1 hW.le
      have hlow0 : 0 ≤ c.low := by unfold Leaf.low; positivity
      rcases le_or_gt 0 (A * c.low - 1) with ht | ht
      · have : 0 ≤ c.width * A * (A * c.low - 1) := mul_nonneg (by positivity) ht
        nlinarith
      · have hAw : A * c.width < 1 := by nlinarith
        have ht1 : -1 ≤ A * c.low - 1 := by nlinarith
        nlinarith
  · rintro ⟨hi, hj⟩
    refine ⟨by rw [hi]; positivity, ?_⟩
    have hlow : c.low = 0 := by simp [Leaf.low, hi]
    rw [hlow]
    have hK : (2 : ℝ) * 2 ^ c.depth ≤ 2 ^ k := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hj
    have hwA : 2 * B ≤ c.width * A := by
      unfold Leaf.width
      rw [hAB, div_mul_eq_mul_div, one_mul, le_div_iff₀ hW]
      nlinarith
    nlinarith

theorem logFamily_rejected_card {k : ℕ} (hk : 1 ≤ k) :
    (Rejected 2 (logFamily k)).ncard = k := by
  rw [logFamily_rejected hk]
  have hset : {c : Leaf | c.index = 0 ∧ c.depth < k} =
      ((range k).image fun j => (⟨j, 0⟩ : Leaf) : Set Leaf) := by
    ext c
    simp only [Set.mem_setOf_eq, coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨c.depth, hj, leaf_eq rfl hi.symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨rfl, hj⟩
  rw [hset, Set.ncard_coe_finset, card_image_of_injective _ fun a b h => by
    simpa using congrArg Leaf.depth h, card_range]

theorem logFamily_rejected_high {k R : ℕ} (hR1 : 2 ^ (k + 1) ≤ R) (hR2 : 2 * R ≤ 2 ^ (3 * k)) :
    Rejected R (logFamily k) = ∅ := by
  have hR : 2 ≤ R := le_trans (by
    have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this) hR1
  have hdeg : (logFamily k).natDegree ≤ R := (logFamily_natDegree k).le.trans hR
  have h1 : 2 * (2 : ℝ) ^ (3 * k) ≤ (2 : ℝ) ^ (2 * k) * R := by
    have : (2 : ℝ) ^ (k + 1) ≤ R := by exact_mod_cast hR1
    have e : 2 * (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * 2 ^ (k + 1) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : 2 * (R : ℝ) ≤ (2 : ℝ) ^ (3 * k) := by exact_mod_cast hR2
  have hroot : LeafPositive R (logFamily k) root := by
    unfold LeafPositive
    simpa [root, Leaf.low, Leaf.width] using logFamily_passes hR h1 h2
  refine Set.eq_empty_of_forall_notMem fun c hc => hc.2 ?_
  have hb := below_root_iff.mpr hc.1
  exact leafPositive_sub hdeg hroot hb.within.1 hb.within.2

theorem logFamily_roots_card {k : ℕ} (hk : 1 ≤ k) : (Charge.roots (logFamily k)).card = 1 := by
  have hle := charge_roots_card (logFamily k)
  rw [logFamily_natDegree] at hle
  have hdeg := (logFamily_natDegree k).le
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (logFamily k).eval u := fun u _ => logFamily_pos k u
  have hrej : root ∈ Rejected 2 (logFamily k) := by
    rw [logFamily_rejected hk]
    exact ⟨rfl, by simp [root]; omega⟩
  obtain ⟨z, hz, -⟩ := Charge.exists_blame hpos (LeafCount.hcircle hdeg hpos) hrej
  have := Finset.card_pos.mpr ⟨z, hz⟩
  omega

end ElevationBound

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.logFamily_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.logFamily_rejected

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.logFamily_rejected_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.logFamily_rejected_high
