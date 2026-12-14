import Max.BackwardEuler.BackwardEulerCoupledMoments

/-! # The sharp product cutoff when the first pure moment is missing -/

namespace Max.BackwardEulerCoupled

open Set
open scoped BigOperators

set_option autoImplicit false
noncomputable section

variable {K : Type*} [Fintype K]

/-- The unit Euler table for rates zero, one, and two with the `(1,0)`
entry omitted. -/
def matchesMissingPureUnitTable (w x y : K → ℝ) : Prop :=
  ∀ i j : Fin 3, (i, j) ≠ (1, 0) →
    moment w x y i.val j.val = unitMoment i.val * unitMoment j.val

/-- A normalized law on base pairs bounded by the joint product cutoff. -/
structure MissingPureLaw (q : ℝ) (w x y : K → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  mass : ∑ k, w k = 1
  support : ∀ k, x k ∈ Ioc 0 1 ∧ y k ∈ Ioc 0 1 ∧ q ≤ x k * y k
  observed : matchesMissingPureUnitTable w x y

/-- The largest attainable product cutoff. -/
def missingPureCutoff : ℝ := (18 + 4 * Real.sqrt 3) / 207

private theorem sqrt_three_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem five_fourths_lt_sqrt_three : (5 / 4 : ℝ) < Real.sqrt 3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private theorem sqrt_three_lt_two : Real.sqrt 3 < 2 :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

/-- The omitted first moment permits a strictly larger product cutoff. -/
theorem one_ninth_lt_missingPureCutoff : (1 / 9 : ℝ) < missingPureCutoff := by
  unfold missingPureCutoff
  linarith only [five_fourths_lt_sqrt_three]

private theorem missingPureCutoff_pos : 0 < missingPureCutoff :=
  (by norm_num : (0 : ℝ) < 1 / 9).trans one_ninth_lt_missingPureCutoff

private theorem missingPureCutoff_lt_quarter : missingPureCutoff < 1 / 4 := by
  unfold missingPureCutoff
  linarith only [sqrt_three_lt_two]

private theorem cutoff_factor_identity :
    missingPureCutoff * (3 / 8 - Real.sqrt 3 / 12) = 1 / 36 := by
  unfold missingPureCutoff
  linear_combination -(1 / 621 : ℝ) * sqrt_three_sq

private def separator (q x y : ℝ) : ℝ :=
  (1 - x) * (1 - y) * (x * y - q) +
    (q / (2 * Real.sqrt 3)) * ((1 - Real.sqrt 3 * x) * (1 - (3 / 2) * y)) ^ 2

private theorem separator_nonneg {q x y : ℝ} (hq : 0 ≤ q)
    (hx : x ≤ 1) (hy : y ≤ 1) (hxy : q ≤ x * y) : 0 ≤ separator q x y :=
  add_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (sub_nonneg.mpr hxy))
    (mul_nonneg (div_nonneg hq (by positivity)) (sq_nonneg _))

private theorem divide_two_sqrt_three (q : ℝ) :
    q / (2 * Real.sqrt 3) = q * (Real.sqrt 3 / 6) := by
  apply (div_eq_iff (show 2 * Real.sqrt 3 ≠ 0 by positivity)).2
  linear_combination -(q / 3) * sqrt_three_sq

/-- The factored separator has zero coefficient at the missing monomial.
The other eight coefficients multiply exactly the visible monomials. -/
private theorem separator_expansion (q x y : ℝ) :
    let c := q * (Real.sqrt 3 / 6)
    separator q x y =
      (c - q) * (x ^ 0 * y ^ 0) +
      (q - 3 * c) * (x ^ 0 * y ^ 1) +
      (9 / 4 * c) * (x ^ 0 * y ^ 2) +
      (1 + 2 * q) * (x ^ 1 * y ^ 1) +
      (-1 - 9 / 4 * q) * (x ^ 1 * y ^ 2) +
      (3 * c) * (x ^ 2 * y ^ 0) +
      (-1 - 9 * c) * (x ^ 2 * y ^ 1) +
      (1 + 27 / 4 * c) * (x ^ 2 * y ^ 2) := by
  dsimp only
  rw [separator, divide_two_sqrt_three, mul_pow]
  have square : (1 - Real.sqrt 3 * x) ^ 2 = 1 - 2 * Real.sqrt 3 * x + 3 * x ^ 2 := by
    linear_combination x ^ 2 * sqrt_three_sq
  rw [square]
  linear_combination (-(q * x) / 3 * (1 - (3 / 2) * y) ^ 2) * sqrt_three_sq

private theorem sum_scaled_moment (w x y : K → ℝ) (c : ℝ) (i j : ℕ) :
    (∑ k, w k * (c * (x k ^ i * y k ^ j))) = c * moment w x y i j := by
  rw [moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_left_comm _ _ _

private theorem separator_mean {w x y : K → ℝ} (h : matchesMissingPureUnitTable w x y)
    (q : ℝ) :
    (∑ k, w k * separator q (x k) (y k)) = 1 / 36 - q * (3 / 8 - Real.sqrt 3 / 12) := by
  have m00 := h 0 0 (by decide)
  have m01 := h 0 1 (by decide)
  have m02 := h 0 2 (by decide)
  have m11 := h 1 1 (by decide)
  have m12 := h 1 2 (by decide)
  have m20 := h 2 0 (by decide)
  have m21 := h 2 1 (by decide)
  have m22 := h 2 2 (by decide)
  norm_num [unitMoment] at m00 m01 m02 m11 m12 m20 m21 m22
  simp only [separator_expansion, mul_add, Finset.sum_add_distrib, sum_scaled_moment]
  rw [m00, m01, m02, m11, m12, m20, m21, m22]
  ring

/-- Nonnegativity of the separator bounds every finite law using only the
moments the observation mask retains. -/
theorem MissingPureLaw.cutoff_le {q : ℝ} {w x y : K → ℝ} (h : MissingPureLaw q w x y) :
    q ≤ missingPureCutoff := by
  by_cases hq : 0 ≤ q
  · have mean_nonneg : 0 ≤ ∑ k, w k * separator q (x k) (y k) := by
      apply Finset.sum_nonneg
      intro k _
      obtain ⟨hx, hy, hxy⟩ := h.support k
      exact mul_nonneg (h.nonneg k) (separator_nonneg hq hx.2 hy.2 hxy)
    rw [separator_mean h.observed] at mean_nonneg
    have factor_pos : 0 < 3 / 8 - Real.sqrt 3 / 12 := by linarith only [sqrt_three_lt_two]
    apply (mul_le_mul_iff_of_pos_right factor_pos).mp
    rw [cutoff_factor_identity]
    exact sub_nonneg.mp mean_nonneg
  · exact (lt_of_not_ge hq).le.trans missingPureCutoff_pos.le

/-- The four positive atoms on the two zero lines of the separator
attain the cutoff. -/
theorem missingPure_cutoff_attained :
    ∃ (w x y : Fin 4 → ℝ), (∀ k, 0 < w k) ∧ MissingPureLaw missingPureCutoff w x y := by
  set r := Real.sqrt 3 with hr
  have r_sq : r ^ 2 = 3 := by simpa only [hr] using sqrt_three_sq
  have r_gt_one : 1 < r := by rw [hr]; linarith only [five_fourths_lt_sqrt_three]
  have r_lt_two : r < 2 := by simpa only [hr] using sqrt_three_lt_two
  have r_pos : 0 < r := zero_lt_one.trans r_gt_one
  let a : ℝ := r⁻¹
  let b : ℝ := 2 / 3
  let c := missingPureCutoff / a
  let d := missingPureCutoff / b
  let x : Fin 4 → ℝ := ![1, d, a, a]
  let y : Fin 4 → ℝ := ![b, b, 1, c]
  let w : Fin 4 → ℝ := ![(42 - 9 * r) / 208, (88 - 17 * r) / 208,
    (8 + 9 * r) / 179, (473 + 107 * r) / 1432]
  have half_lt_a : (1 / 2 : ℝ) < a := by
    simpa only [a, one_div] using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) r_pos).mpr r_lt_two
  have a_pos : 0 < a := inv_pos.mpr r_pos
  have b_pos : 0 < b := by norm_num [b]
  have cutoff_lt_a : missingPureCutoff < a :=
    missingPureCutoff_lt_quarter.trans (by linarith only [half_lt_a])
  have cutoff_lt_b : missingPureCutoff < b :=
    missingPureCutoff_lt_quarter.trans (by norm_num [b])
  have ha : a ∈ Ioc 0 1 := ⟨a_pos, (inv_lt_one_of_one_lt₀ r_gt_one).le⟩
  have hb : b ∈ Ioc 0 1 := ⟨b_pos, by norm_num [b]⟩
  have hc : c ∈ Ioc 0 1 :=
    ⟨div_pos missingPureCutoff_pos a_pos, ((div_lt_one a_pos).mpr cutoff_lt_a).le⟩
  have hd : d ∈ Ioc 0 1 :=
    ⟨div_pos missingPureCutoff_pos b_pos, ((div_lt_one b_pos).mpr cutoff_lt_b).le⟩
  have db : d * b = missingPureCutoff := div_mul_cancel₀ _ b_pos.ne'
  have ac : a * c = missingPureCutoff := by rw [mul_comm]; exact div_mul_cancel₀ _ a_pos.ne'
  have hw (k : Fin 4) : 0 < w k := by
    fin_cases k <;> norm_num [w, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      linarith only [r_gt_one, r_lt_two]
  refine ⟨w, x, y, hw, ⟨fun k => (hw k).le, ?_, ?_, ?_⟩⟩
  · norm_num [w, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  · intro k
    fin_cases k
    · change (1 : ℝ) ∈ Ioc 0 1 ∧ b ∈ Ioc 0 1 ∧ missingPureCutoff ≤ 1 * b
      exact ⟨⟨zero_lt_one, le_rfl⟩, hb, by simpa only [one_mul] using cutoff_lt_b.le⟩
    · change d ∈ Ioc 0 1 ∧ b ∈ Ioc 0 1 ∧ missingPureCutoff ≤ d * b
      exact ⟨hd, hb, db.ge⟩
    · change a ∈ Ioc 0 1 ∧ (1 : ℝ) ∈ Ioc 0 1 ∧ missingPureCutoff ≤ a * 1
      exact ⟨ha, ⟨zero_lt_one, le_rfl⟩, by simpa only [mul_one] using cutoff_lt_a.le⟩
    · change a ∈ Ioc 0 1 ∧ c ∈ Ioc 0 1 ∧ missingPureCutoff ≤ a * c
      exact ⟨ha, hc, ac.ge⟩
  · have a_eq : a = r / 3 := by
      change r⁻¹ = r / 3
      rw [← one_div, div_eq_iff r_pos.ne']
      linear_combination -(1 / 3 : ℝ) * r_sq
    have c_eq : c = (12 + 18 * r) / 207 := by
      change missingPureCutoff / r⁻¹ = _
      rw [div_inv_eq_mul, missingPureCutoff, ← hr]
      linear_combination (4 / 207 : ℝ) * r_sq
    have r_cube : r ^ 3 = 3 * r := by linear_combination r * r_sq
    have r_fourth : r ^ 4 = 9 := by linear_combination (r ^ 2 + 3) * r_sq
    have r_fifth : r ^ 5 = 9 * r := by linear_combination (r ^ 3 + 3 * r) * r_sq
    intro i j observed
    fin_cases i <;> fin_cases j
    all_goals try exact (observed rfl).elim
    all_goals
      norm_num [moment, w, x, y, a_eq, b, c_eq, d, missingPureCutoff, ← hr, unitMoment,
        Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
    all_goals ring_nf
    all_goals norm_num [r_sq, r_cube, r_fourth, r_fifth]
    all_goals ring

/-- The sharp cutoff for finite laws with the indicated moment omitted. -/
theorem exists_missingPureLaw_iff (q : ℝ) :
    (∃ (K : Type) (_ : Fintype K) (w x y : K → ℝ), MissingPureLaw q w x y) ↔
      q ≤ missingPureCutoff := by
  constructor
  · rintro ⟨K, inst, w, x, y, h⟩
    exact h.cutoff_le
  · intro hq
    obtain ⟨w, x, y, _, h⟩ := missingPure_cutoff_attained
    refine ⟨Fin 4, inferInstance, w, x, y, ⟨h.nonneg, h.mass, ?_, h.observed⟩⟩
    intro k
    obtain ⟨hx, hy, hxy⟩ := h.support k
    exact ⟨hx, hy, hq.trans hxy⟩

/-- info: 'Max.BackwardEulerCoupled.MissingPureLaw.cutoff_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MissingPureLaw.cutoff_le

/-- info: 'Max.BackwardEulerCoupled.missingPure_cutoff_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missingPure_cutoff_attained

/-- info: 'Max.BackwardEulerCoupled.exists_missingPureLaw_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_missingPureLaw_iff

end

end Max.BackwardEulerCoupled
