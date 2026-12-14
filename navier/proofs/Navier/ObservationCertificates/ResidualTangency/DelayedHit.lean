import Navier.ObservationCertificates.ResidualTangency
import Navier.ObservationCertificates.ResidualTangency.RationalRotation

/-! An exact contact can negate the source after an arbitrarily long
strictly positive prefix. -/

namespace Navier.ObservationCertificates.ResidualTangency

open ResidualOrbitRotation

noncomputable section

private theorem gap_lower {n : ℕ} (hn : 0 < n) :
    1 / (5 : ℝ) ^ n ≤ phaseGap rationalRotation 1 n := by
  have torsion : IsOfFinOrder (1 : Circle) := isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, by simp⟩
  have distinct : rationalRotation ^ n ≠ 1 :=
    no_positive_hit_of_torsion_target rationalRotation_infinite_order torsion hn
  have distinct' : ((rationalRotation ^ n : Circle) : ℂ) ≠ (↑(1 : Circle) : ℂ) :=
    fun h => distinct (Circle.coe_injective h)
  have hp : 0 < phaseGap rationalRotation 1 n := by
    rw [phaseGap_eq_half_norm_sq]
    exact div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr distinct')) _) (by norm_num)
  simp only [phaseGap, Circle.coe_one, map_one, mul_one, rationalRotation_re_pow] at hp ⊢
  have den_pos : 0 < (5 : ℝ) ^ n := by positivity
  have re_lt : (↑(rotationNumerator ^ n).re : ℝ) < 5 ^ n := by
    simpa only [one_mul] using (div_lt_iff₀ den_pos).mp (sub_pos.mp hp)
  have int_bound : (1 : ℤ) ≤ 5 ^ n - (rotationNumerator ^ n).re := by
    have re_lt_int : (rotationNumerator ^ n).re < (5 : ℤ) ^ n := by exact_mod_cast re_lt
    omega
  calc
    _ ≤ ((5 : ℝ) ^ n - ↑(rotationNumerator ^ n).re) / 5 ^ n :=
      (div_le_div_iff_of_pos_right den_pos).mpr (by exact_mod_cast int_bound)
    _ = _ := by rw [sub_div, div_self den_pos.ne']

private theorem earlier_gap {n hit : ℕ} (early : n < hit) :
    phaseGap rationalRotation (rationalRotation ^ hit) n =
      phaseGap rationalRotation 1 (hit - n) := by
  have split : rationalRotation ^ hit = rationalRotation ^ n * rationalRotation ^ (hit - n) := by
    rw [← pow_add, Nat.add_sub_of_le early.le]
  have shift : rationalRotation ^ n * (rationalRotation ^ hit)⁻¹ =
      (rationalRotation ^ (hit - n))⁻¹ := by
    rw [split, mul_inv_rev]
    group
  unfold phaseGap
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, shift, Circle.coe_inv_eq_conj]
  simp only [Complex.conj_re, Circle.coe_one, map_one, mul_one]

/-- The negative remainder has strictly smaller radius than the rotation. -/
def delayedSource (hit n : ℕ) : ℝ :=
  (1 / 2) ^ n * phaseGap rationalRotation (rationalRotation ^ hit) n -
    (1 / (2 * 5 ^ hit)) * (1 / 4) ^ n

theorem delayedSource_positive_before {n hit : ℕ} (early : n < hit) :
    0 < delayedSource hit n := by
  have gap : (1 : ℝ) / 5 ^ hit ≤ phaseGap rationalRotation (rationalRotation ^ hit) n := by
    rw [earlier_gap early]
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (gap_lower (by omega))
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have positive : 0 < (1 / (2 * 5 ^ hit : ℝ)) * (1 / 2) ^ n := by positivity
  have dominant := mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)
  have remainder := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) n)
    (by positivity : (0 : ℝ) ≤ 1 / (2 * 5 ^ hit))
  have twice : (1 / 2 : ℝ) ^ n * (1 / 5 ^ hit) = 2 * ((1 / (2 * 5 ^ hit)) * (1 / 2) ^ n) := by
    field_simp
  unfold delayedSource
  linarith only [dominant, remainder, positive, twice]

theorem delayedSource_at_hit (hit : ℕ) : delayedSource hit hit = -1 / (2 * 20 ^ hit) := by
  rw [delayedSource, phaseGap_eq_half_norm_sq, sub_self, norm_zero, zero_pow (by decide),
    zero_div, mul_zero, zero_sub, div_pow, one_pow,
    show (20 : ℝ) ^ hit = 5 ^ hit * 4 ^ hit by rw [← mul_pow]; norm_num]
  field_simp

theorem delayedSource_first_failure (hit : ℕ) :
    (∀ n, n < hit → 0 < delayedSource hit n) ∧ delayedSource hit hit < 0 ∧
      (∀ n, rationalRotation ^ n = rationalRotation ^ hit ↔ n = hit) := by
  refine ⟨fun _ hn => delayedSource_positive_before hn, ?_, fun _ =>
    hit_iff_index rationalRotation_infinite_order rfl⟩
  rw [delayedSource_at_hit]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

end

end Navier.ObservationCertificates.ResidualTangency

/-- info: 'Navier.ObservationCertificates.ResidualTangency.delayedSource_first_failure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualTangency.delayedSource_first_failure
