import Mathlib.Analysis.Seminorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform seminorm bound from five samples of a quartic -/

namespace Mhd.QuarticSamples

noncomputable section


-- Cardinal polynomials for 0, 1, 2, 3, 4. Reflection supplies the last two.
private def w₀ (t : ℝ) := (1 - t) * (2 - t) * (3 - t) * (4 - t) / 24
private def w₁ (t : ℝ) := t * (2 - t) * (3 - t) * (4 - t) / 6
private def w₂ (t : ℝ) := t * (t - 1) * (3 - t) * (4 - t) / 4

private def weightSum (t : ℝ) :=
  |w₀ t| + |w₁ t| + |w₂ t| + |w₁ (4 - t)| + |w₀ (4 - t)|

private theorem weightSum_reflect (t : ℝ) : weightSum (4 - t) = weightSum t := by
  have h : w₂ (4 - t) = w₂ t := by unfold w₂; ring
  unfold weightSum
  rw [sub_sub_cancel, h]
  abel

private theorem weightSum_left {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2) :
    weightSum t ≤ 9 / 4 := by
  have h₂ : 0 ≤ 2 - t := by linarith
  have h₃ : 0 ≤ 3 - t := by linarith
  have h₄ : 0 ≤ 4 - t := by linarith
  have r₁ : w₁ (4 - t) = t * (1 - t) * (2 - t) * (4 - t) / 6 := by
    unfold w₁
    ring
  have r₀ : w₀ (4 - t) = t * (t - 1) * (2 - t) * (3 - t) / 24 := by
    unfold w₀
    ring
  rw [weightSum, r₁, r₀]
  simp only [w₀, w₁, w₂, abs_div, abs_mul, abs_of_nonneg ht, abs_of_nonneg h₂,
    abs_of_nonneg h₃, abs_of_nonneg h₄, abs_sub_comm t 1]
  norm_num
  rcases le_total t 1 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    -- A sum of squares and a nonnegative multiple of 1 - t on [0, 1].
    linarith only [sq_nonneg (t - 1 / 2), sq_nonneg (t - 1 / 2 + 1 / 6),
      sq_nonneg ((t - 1 / 2) ^ 2), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (t - 1 / 2))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hb : 0 ≤ 1 / 4 - (t - 3 / 2) ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) h₂]
    linarith only [sq_nonneg (t - 3 / 2), mul_nonneg hb (sq_nonneg (t - 3 / 2))]

private theorem weightSum_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    weightSum (4 * s) ≤ 9 / 4 := by
  obtain ⟨h₀, h₁⟩ := hs
  rcases le_total (4 * s) 2 with h | h
  · exact weightSum_left (by linarith) h
  rw [← weightSum_reflect]
  exact weightSum_left (by linarith) (by linarith)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Five equidistant samples control any vector-valued quartic in any real seminorm. -/
theorem quartic_samples_le (N : Seminorm ℝ V) (f : ℝ → V)
    (hf : ∃ a b c d e : V, ∀ s : ℝ,
      f s = a + s • b + s ^ 2 • c + s ^ 3 • d + s ^ 4 • e)
    {M : ℝ} (h₀ : N (f 0) ≤ M) (h₁ : N (f (1 / 4)) ≤ M)
    (h₂ : N (f (1 / 2)) ≤ M) (h₃ : N (f (3 / 4)) ≤ M) (h₄ : N (f 1) ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : N (f s) ≤ 9 / 4 * M := by
  have he : f s = w₀ (4 * s) • f 0 + w₁ (4 * s) • f (1 / 4) +
      w₂ (4 * s) • f (1 / 2) + w₁ (4 - 4 * s) • f (3 / 4) + w₀ (4 - 4 * s) • f 1 := by
    obtain ⟨a, b, c, d, e, hf⟩ := hf
    simp only [hf, w₀, w₁, w₂]
    module
  have hbound (r : ℝ) {u : V} (hu : N u ≤ M) : N (r • u) ≤ |r| * M := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weightSum_le hs) ((apply_nonneg N _).trans h₀))
  simp only [weightSum, add_mul]
  refine (map_add_le_add N _ _).trans (add_le_add ?_ (hbound _ h₄))
  refine (map_add_le_add N _ _).trans (add_le_add ?_ (hbound _ h₃))
  refine (map_add_le_add N _ _).trans (add_le_add ?_ (hbound _ h₂))
  exact (map_add_le_add N _ _).trans (add_le_add (hbound _ h₀) (hbound _ h₁))

/-- info: 'Mhd.QuarticSamples.quartic_samples_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartic_samples_le

end

end Mhd.QuarticSamples
