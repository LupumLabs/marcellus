import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar evidence for the temperature matching row after solving the regular half-line problems. -/

namespace Mhd.CompositeShockMatching

open scoped ContDiff

/-- The evaluated smooth-box inputs meet the two strict scalar radii checks
at `λ = 10⁻²³`. The orbit, inverse, and derivative bounds supply these inputs. -/
theorem smooth_box_radii_checks :
    let B : ℝ := 14000000
    let M₂ : ℝ := 135405
    let C_Y : ℝ := 26901 / 50
    let C_N : ℝ := 1014279 / 25
    let r : ℝ := 1 / 3791340000000
    let threshold : ℝ := 1 / 10 ^ 23
    0 < r ∧ r ≤ 1 / 200 ∧
      B * C_Y * threshold + (B * C_N * threshold - 1) * r + B * M₂ * r ^ 2 / 2 < 0 ∧
      B * C_N * threshold + B * M₂ * r < 1 := by
  norm_num

/-- In the orientation `H_R - H_L`, a stationary matched jump unfolds toward negative residual.
`logRatio` and `slope` are the log velocity ratio and reduced matching derivative. -/
theorem projected_coefficient_at_degenerate_jump
    {jump temperature conductivity coupling logRatio slope : ℝ}
    (hT : 0 < temperature) (hκ : 0 < conductivity) (hc : 0 < coupling)
    (hj : jump ≠ 0) (hmatch : jump + temperature * logRatio = 0) (hslope : slope = 0) :
    let μ := coupling * jump / (2 * conductivity) * (logRatio - slope)
    μ = -(coupling * jump ^ 2) / (2 * conductivity * temperature) ∧ μ < 0 := by
  have hlog : logRatio = -jump / temperature := (eq_div_iff hT.ne').2 (by linarith)
  have hid : coupling * jump / (2 * conductivity) * (logRatio - slope) =
      -(coupling * jump ^ 2) / (2 * conductivity * temperature) := by
    rw [hlog, hslope, sub_zero]
    field_simp [hκ.ne', hT.ne']
  refine ⟨hid, ?_⟩
  rw [hid]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hc (sq_pos_of_ne_zero hj))) (by positivity)

open Set in
/-- Endpoint signs and strict convexity certify the two roots of the reduced matching row. -/
theorem exactly_two_roots_of_strictConvexOn {f : ℝ → ℝ} {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (hcont : ContinuousOn f (Icc a b))
    (hconv : StrictConvexOn ℝ (Icc a b) f) (ha : 0 < f a) (hc : f c < 0) (hb : 0 < f b) :
    ∃ l ∈ Ioo a c, ∃ r ∈ Ioo c b, ∀ x ∈ Icc a b, f x = 0 ↔ x = l ∨ x = r := by
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc' hac.le
    (hcont.mono (Icc_subset_Icc_right hcb.le)) (show 0 ∈ Icc (f c) (f a) from ⟨hc.le, ha.le⟩)
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hcb.le
    (hcont.mono (Icc_subset_Icc_left hac.le)) (show 0 ∈ Icc (f c) (f b) from ⟨hc.le, hb.le⟩)
  have hl' : l ∈ Ioo a c := ⟨lt_of_le_of_ne hl.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hl.2 (by rintro rfl; linarith)⟩
  have hr' : r ∈ Ioo c b := ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩
  have hl_mem : l ∈ Icc a b := ⟨hl.1, hl.2.trans hcb.le⟩
  have hr_mem : r ∈ Icc a b := ⟨hac.le.trans hr.1, hr.2⟩
  have hlr := hl'.2.trans hr'.1
  have no_middle {x y z : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) (hxy : x < y)
      (hyz : y < z) (hfx : f x = 0) (hfz : f z = 0) : f y < 0 := by
    have hd : 0 < z - x := sub_pos.mpr (hxy.trans hyz)
    have hseg : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
      change (z - y) / (z - x) * x + (y - x) / (z - x) * z = y
      field_simp [hd.ne']
      ring
    have hweights : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by
      rw [← add_div, div_eq_iff hd.ne']
      ring
    have h := hconv.2 hx hz (hxy.trans hyz).ne (div_pos (sub_pos.mpr hyz) hd)
      (div_pos (sub_pos.mpr hxy) hd) hweights
    simpa only [hseg, hfx, hfz, smul_zero, add_zero] using h
  refine ⟨l, hl', r, hr', fun x hx => ⟨?_, ?_⟩⟩
  · intro hfx
    rcases lt_trichotomy x l with hxl | rfl | hlx
    · exact ((no_middle hx hr_mem hxl hlr hfx hfr).ne hfl).elim
    · exact Or.inl rfl
    · rcases lt_trichotomy x r with hxr | rfl | hrx
      · exact ((no_middle hl_mem hr_mem hlx hxr hfl hfr).ne hfx).elim
      · exact Or.inr rfl
      · exact ((no_middle hl_mem hx hlr hrx hfl hfx).ne hfr).elim
  · rintro (rfl | rfl)
    · exact hfl
    · exact hfr

/-- The positive fold `x² - ε²` has a slow inverse of size `1 / (2 ε)` at its positive root.
The fast matching system is independent of this row. -/
theorem fold_has_no_uniform_inverse :
    ∀ K > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      let f := fun x : ℝ => x ^ 2 - ε ^ 2
      f ε = 0 ∧ HasDerivAt f (2 * ε) ε ∧ 0 < 2 * ε ∧ K < (2 * ε)⁻¹ := by
  intro K hK
  let ε := 1 / (2 * (K + 1))
  have hden : 0 < 2 * (K + 1) := by linarith
  have hε : 0 < ε := one_div_pos.mpr hden
  refine ⟨ε, ⟨hε, (div_lt_iff₀ hden).2 (by linarith)⟩, by simp, ?_, by positivity, ?_⟩
  · simpa using ((hasDerivAt_id ε).pow 2).sub_const (ε ^ 2)
  · rw [show 2 * ε = 1 / (K + 1) by dsimp [ε]; field_simp [(by linarith : K + 1 ≠ 0)]]
    simp

/-- An `O(ℓ²)` value error can leave four roots near a quadratic fold, with `ℓ = ε²`.
The rational perturbation is smooth on the entire real line. -/
theorem value_error_alone_allows_four_roots {ε : ℝ} (hε : 0 < ε) (he : ε < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |f x - (x ^ 2 - ε ^ 2)| ≤ 4 * ε ^ 4) ∧
      f (-ε) = 0 ∧ f (ε - ε ^ 3) = 0 ∧ f ε = 0 ∧ f (ε + ε ^ 3) = 0 ∧
      -ε < ε - ε ^ 3 ∧ ε - ε ^ 3 < ε ∧ ε < ε + ε ^ 3 := by
  let δ := ε ^ 3
  have hd : 0 < δ := pow_pos hε _
  have hden (x : ℝ) : 0 < (x - ε) ^ 2 + δ ^ 2 := by positivity
  let f (x : ℝ) := (x ^ 2 - ε ^ 2) * ((x - ε) ^ 2 - δ ^ 2) / ((x - ε) ^ 2 + δ ^ 2)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (x ^ 2 - ε ^ 2) * ((x - ε) ^ 2 - δ ^ 2)).div
      (by fun_prop) fun x => (hden x).ne'
  · intro x
    let t := x - ε
    have hfactor : x ^ 2 - ε ^ 2 = t ^ 2 + 2 * ε * t := by dsimp [t]; ring
    have hdiff : f x - (x ^ 2 - ε ^ 2) =
        -(2 * δ ^ 2) * (t ^ 2 + 2 * ε * t) / (t ^ 2 + δ ^ 2) := by
      dsimp only [f, t] at *
      rw [hfactor]
      field_simp [(hden x).ne']
      ring
    have hδsq : δ ^ 2 ≤ ε ^ 4 := by
      have hesq : ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr he.le)]
      calc
        δ ^ 2 = ε ^ 4 * ε ^ 2 := by dsimp [δ]; ring
        _ ≤ ε ^ 4 * 1 := mul_le_mul_of_nonneg_left hesq (by positivity)
        _ = ε ^ 4 := mul_one _
    have hdiff_bound : |t ^ 2 + 2 * ε * t| ≤ t ^ 2 + 2 * ε * |t| := by
      calc
        _ ≤ |t ^ 2| + |2 * ε * t| := abs_add_le _ _
        _ = t ^ 2 + 2 * ε * |t| := by
          rw [abs_of_nonneg (sq_nonneg t), abs_mul (2 * ε) t, abs_of_pos (by positivity : 0 < 2 * ε)]
    rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * δ ^ 2),
      abs_of_pos (hden x), div_le_iff₀ (hden x)]
    calc
      2 * δ ^ 2 * |t ^ 2 + 2 * ε * t| ≤ 2 * δ ^ 2 * (t ^ 2 + 2 * ε * |t|) :=
        mul_le_mul_of_nonneg_left hdiff_bound (by positivity)
      _ ≤ 2 * δ ^ 2 * (t ^ 2 + δ ^ 2) + 2 * ε * δ * (t ^ 2 + δ ^ 2) := by
        have ht : 2 * δ * |t| ≤ t ^ 2 + δ ^ 2 := by
          nlinarith only [sq_nonneg (|t| - δ), sq_abs t]
        nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * ε * δ by positivity),
          show 0 ≤ δ ^ 2 * δ ^ 2 by positivity]
      _ ≤ 4 * ε ^ 4 * (t ^ 2 + δ ^ 2) := by
        have hεδ : ε * δ = ε ^ 4 := by dsimp [δ]; ring
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · simp [f]
  · change f (ε - δ) = 0
    simp [f, show ε - δ - ε = -δ by ring]
  · simp [f]
  · change f (ε + δ) = 0
    simp [f, show ε + δ - ε = δ by ring]
  · have hδ : δ < ε := by
      have he2 : ε ^ 2 < 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr he.le)]
      simpa [δ, pow_succ] using mul_lt_mul_of_pos_right he2 hε
    linarith

end Mhd.CompositeShockMatching
