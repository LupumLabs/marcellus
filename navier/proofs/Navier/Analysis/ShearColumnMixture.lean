import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
#. Finite mixtures of column readings

The spend and the phase-aligned real reading are scalar data. The chord
uses atoms of the given mixture, so it also applies to approximating
families without compactness or attainment of the column optimum.
The final counterexample concerns scalar response curves only.
-/

namespace Navier.Shear.Nonlinear.ColumnMixture

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {s : Finset ι} {w r A : ι → ℝ} {m V : ℝ}

/-- Starting at a supported atom, keep it if possible. Otherwise some other
supported atom has strictly positive residual. -/
private theorem nonneg_residual (hw : ∀ i ∈ s, 0 ≤ w i) {d : ι → ℝ}
    (hd : ∑ i ∈ s, w i * d i = 0) {k : ι} (hk : k ∈ s) (hp : 0 < w k) :
    ∃ i ∈ s, 0 < w i ∧ 0 ≤ d i ∧ (i = k ∨ 0 < d i) := by
  rcases le_or_gt 0 (d k) with h | h
  · exact ⟨k, hk, hp, h, Or.inl rfl⟩
  obtain ⟨i, hi, hpos⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hd
    ⟨k, hk, (mul_neg_of_pos_of_neg hp h).ne⟩
  have hdi := pos_of_mul_pos_right hpos (hw i hi)
  exact ⟨i, hi, pos_of_mul_pos_left hpos hdi.le, hdi.le, Or.inr hdi⟩

/-- A chord of the input atoms preserves the exact mean spend and does
at least as well as the mixture. In particular any upper budget survives.
The two indices may coincide when a single column suffices. -/
theorem exists_chord (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (spend : ∑ i ∈ s, w i * r i = m) (score : ∑ i ∈ s, w i * A i = V) :
    ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
        a * r i + b * r j = m ∧ V ≤ a * A i + b * A j := by
  obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero (mass.trans_ne one_ne_zero)
  have low : ∑ i ∈ s, w i * (m - r i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, mass, one_mul, spend, sub_self]
  obtain ⟨l, hl, hwl, hrl, _⟩ := nonneg_residual hw low hk ((hw k hk).lt_of_ne hk'.symm)
  -- Subtract any line through (m,V) dominating the higher-spend atoms.
  have lower (β : ℝ) (upper : ∀ j ∈ s, 0 < w j → m < r j → A j - V ≤ β * (r j - m)) :
      ∃ i ∈ s, 0 < w i ∧ r i ≤ m ∧ β * (r i - m) ≤ A i - V := by
    have hsum : ∑ i ∈ s, w i * (A i - V - β * (r i - m)) = 0 := by
      simp only [mul_sub, mul_left_comm (w _) β, sum_sub_distrib, ← sum_mul, ← mul_sum,
        mass, one_mul, spend, score, sub_self]
    obtain ⟨i, hi, hwi, hdi, h⟩ := nonneg_residual hw hsum hl hwl
    refine ⟨i, hi, hwi, ?_, sub_nonneg.mp hdi⟩
    rcases h with rfl | hpos
    · exact sub_nonneg.mp hrl
    exact le_of_not_gt fun hr => (sub_pos.mp hpos).not_ge (upper i hi hwi hr)
  let high := s.filter fun j => 0 < w j ∧ m < r j
  by_cases h : high.Nonempty
  · -- The steepest secant gives such a line touching a higher-spend atom.
    obtain ⟨j, hj, hmax⟩ := high.exists_max_image (fun j => (A j - V) / (r j - m)) h
    obtain ⟨hjs, hwj, hrj⟩ := mem_filter.mp hj
    let β := (A j - V) / (r j - m)
    have touch : A j - V = β * (r j - m) := (div_mul_cancel₀ _ (sub_pos.mpr hrj).ne').symm
    obtain ⟨i, hi, hwi, hri, hAi⟩ := lower β fun k hk hwk hrk =>
      (div_le_iff₀ (sub_pos.mpr hrk)).mp (hmax k (mem_filter.mpr ⟨hk, hwk, hrk⟩))
    have gap := sub_pos.mpr (hri.trans_lt hrj)
    refine ⟨i, hi, j, hjs, hwi, hwj, (r j - m) / (r j - r i), (m - r i) / (r j - r i),
      div_nonneg (sub_nonneg.mpr hrj.le) gap.le, div_nonneg (sub_nonneg.mpr hri) gap.le,
      ?_, ?_, ?_⟩
    · rw [← add_div, show r j - m + (m - r i) = r j - r i by ring, div_self gap.ne']
    · field_simp
      ring
    · field_simp
      linarith only [mul_le_mul_of_nonneg_left hAi (sub_nonneg.mpr hrj.le),
        congrArg (fun x => (m - r i) * x) touch]
  · -- If no atom spends more, all supported atoms spend exactly the mean.
    have cap (i : ι) (hi : i ∈ s) (hwi : 0 < w i) : r i ≤ m :=
      le_of_not_gt fun hri => h ⟨i, mem_filter.mpr ⟨hi, hwi, hri⟩⟩
    obtain ⟨i, hi, hwi, _, hAi⟩ := lower 0 fun j hj hwj hrj => (hrj.not_ge (cap j hj hwj)).elim
    have heq := (sum_eq_zero_iff_of_nonneg (fun j hj => by
      rcases (hw j hj).eq_or_lt with hz | hp
      · simp [← hz]
      exact mul_nonneg hp.le (sub_nonneg.mpr (cap j hj hp)))).mp low i hi
    have hri := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hwi.ne')
    exact ⟨i, hi, i, hi, hwi, hwi, 1, 0, zero_le_one, le_rfl, by simp, by simp [hri],
      by simpa [sub_nonneg] using hAi⟩

/-- Split the heavier drift contribution. The moment to cancel is signed. -/
private theorem split_weight {a d t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ |a * d|) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = a ∧ x * d + y * (-d) + t = 0 := by
  by_cases hd : d = 0
  · have hzero : t = 0 := abs_nonpos_iff.mp (by simpa [hd] using ht)
    exact ⟨a, 0, ha, le_rfl, add_zero _, by simp [hd, hzero]⟩
  have bound : |t / d| ≤ a := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hd)]
    simpa only [abs_mul, abs_of_nonneg ha] using ht
  obtain ⟨lo, hi⟩ := abs_le.mp bound
  refine ⟨(a - t / d) / 2, (a + t / d) / 2, by linarith, by linarith, by ring, ?_⟩
  field_simp
  ring

/-- Given a sign-symmetric library, the three columns are atom `i`, its
reflection, and atom `j`. Only one reflection is needed, even for arbitrary
signed drifts and zero moments. The spend and score use the same weights. -/
theorem exists_balanced_three {d : ι → ℝ} {feasible : ℝ → ℝ → ℝ → Prop}
    (atom : ∀ i ∈ s, feasible (r i) (d i) (A i))
    (reflect : ∀ x z y, feasible x z y → feasible x (-z) y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (spend : ∑ i ∈ s, w i * r i = m) (score : ∑ i ∈ s, w i * A i = V) :
    ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ feasible (r i) (-d i) (A i) ∧
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧
        x * d i + y * (-d i) + z * d j = 0 ∧
        (x + y) * r i + z * r j = m ∧ V ≤ (x + y) * A i + z * A j := by
  obtain ⟨i, hi, j, hj, hwi, hwj, a, b, ha, hb, hab, hr, hA⟩ := exists_chord hw mass spend score
  rcases le_total |b * d j| |a * d i| with h | h
  · obtain ⟨x, y, hx, hy, hxy, hd⟩ := split_weight ha h
    subst a
    exact ⟨i, hi, j, hj, hwi, hwj, reflect _ _ _ (atom i hi), x, y, b, hx, hy, hb, hab, hd, hr, hA⟩
  · obtain ⟨x, y, hx, hy, hxy, hd⟩ := split_weight hb h
    subst b
    exact ⟨j, hj, i, hi, hwj, hwi, reflect _ _ _ (atom j hj), x, y, a, hx, hy, ha,
      (add_comm _ _).trans hab, hd, (add_comm _ _).trans hr, hA.trans_eq (add_comm _ _)⟩

namespace DistantChord

open Real

/-- An extra branch turns on beyond the tested interval and saturates. -/
def response (x : ℝ) : ℝ := max (√x) (min 4 (4 * (x - 2)))

theorem continuous : Continuous response := by unfold response; fun_prop

theorem monotone : Monotone response := by
  intro x y h
  exact max_le_max (sqrt_le_sqrt h) (min_le_min le_rfl (by linarith))

theorem near {x : ℝ} (hx : x ≤ 2) : response x = √x := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith [sqrt_nonneg x]))

theorem tail {x : ℝ} (hx : 16 ≤ x) : response x = √x := by
  exact max_eq_left ((min_le_left _ _).trans (le_sqrt_of_sq_le (by linarith)))

/-- At budget one, every nontrivial mixture supported on [0,2] loses.
The loss is strict even with arbitrarily small weight off the budget. -/
theorem short_mixture_loses (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (range : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 2) (spend : ∑ i ∈ s, w i * r i ≤ 1)
    (off : ∃ i ∈ s, 0 < w i ∧ r i ≠ 1) :
    ∑ i ∈ s, w i * response (r i) < response 1 := by
  have gap (i : ι) (hi : i ∈ s) :
      w i * (1 + r i) - 2 * (w i * response (r i)) = w i * (√(r i) - 1) ^ 2 := by
    rw [near (range i hi).2]
    linarith only [congrArg (fun x => w i * x) (sq_sqrt (range i hi).1)]
  obtain ⟨j, hj, hwj, hrj⟩ := off
  have hn : √(r j) - 1 ≠ 0 := by
    intro he
    apply hrj
    rw [← sq_sqrt (range j hj).1, sub_eq_zero.mp he, one_pow]
  have hlt : (∑ i ∈ s, 2 * (w i * response (r i))) < ∑ i ∈ s, w i * (1 + r i) := by
    apply sum_lt_sum
    · intro i hi
      rw [← sub_nonneg, gap i hi]
      exact mul_nonneg (hw i hi) (sq_nonneg _)
    · exact ⟨j, hj, sub_pos.mp ((gap j hj).symm ▸ mul_pos hwj (sq_pos_of_ne_zero hn))⟩
  simp only [← mul_sum, mul_add, mul_one, sum_add_distrib, mass] at hlt
  rw [near (by norm_num : (1 : ℝ) ≤ 2), sqrt_one]
  linarith only [spend, hlt]

/-- The distant chord from zero to three wins at exactly the same budget. -/
theorem distant_chord_wins :
    (2 / 3 : ℝ) * 0 + 1 / 3 * 3 = 1 ∧
    2 / 3 * response 0 + 1 / 3 * response 3 = 4 / 3 ∧ response 1 < 4 / 3 := by
  have h3 : response 3 = 4 := by
    have h : √(3 : ℝ) ≤ 4 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    norm_num [response, max_eq_right h]
  rw [near (by norm_num : (0 : ℝ) ≤ 2), h3, near (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

end DistantChord

end

end Navier.Shear.Nonlinear.ColumnMixture

/-- info: 'Navier.Shear.Nonlinear.ColumnMixture.exists_chord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ColumnMixture.exists_chord

/-- info: 'Navier.Shear.Nonlinear.ColumnMixture.exists_balanced_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ColumnMixture.exists_balanced_three

/-- info: 'Navier.Shear.Nonlinear.ColumnMixture.DistantChord.short_mixture_loses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ColumnMixture.DistantChord.short_mixture_loses

/-- info: 'Navier.Shear.Nonlinear.ColumnMixture.DistantChord.distant_chord_wins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ColumnMixture.DistantChord.distant_chord_wins
