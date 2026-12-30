import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A strict two-radius estimate for the inverse cube

Taking a secant of the inverse cube as a function of squared radius
leaves a positive factor. After dividing by this factor, the sum of the
two endpoint weights is proportional to `meanSq`. Its square root moves
strictly less than one if both radii move by at most one and the initial
radii are distinct.
-/

namespace Max.Hypotheses.PolyMax.Balance

set_option autoImplicit false
noncomputable section

def meanSq (u v : ℝ) : ℝ :=
  3 * (u ^ 3 + v ^ 3) * (u + v) / (4 * (u ^ 2 + u * v + v ^ 2))

private def partial₁ (u v : ℝ) : ℝ :=
  3 * u * (u + v) * (u ^ 3 + u ^ 2 * v + 2 * u * v ^ 2 - v ^ 3) /
    (2 * (u ^ 2 + u * v + v ^ 2) ^ 2)

variable {u v : ℝ}

theorem meanSq_pos (hu : 0 < u) (hv : 0 < v) : 0 < meanSq u v := by
  unfold meanSq
  positivity

theorem meanSq_scale (u v : ℝ) {s : ℝ} (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    meanSq (s * u) (s * v) = s ^ 2 * meanSq u v := by
  unfold meanSq
  field_simp

private theorem comparison (hu : 0 < u) (hv : 0 < v) :
    meanSq u v - ((u + v) / 2) ^ 2 =
      (u - v) ^ 2 * (u + v) ^ 2 / (2 * (u ^ 2 + u * v + v ^ 2)) := by
  unfold meanSq
  field_simp
  ring

private theorem diagonal (hu : 0 < u) (hv : 0 < v) :
    4 * meanSq u v - (partial₁ u v + partial₁ v u) ^ 2 =
      3 * (u - v) ^ 2 * (u + v) ^ 2 *
        (u ^ 6 + 10 * u ^ 5 * v + 11 * u ^ 4 * v ^ 2 + 28 * u ^ 3 * v ^ 3 +
          11 * u ^ 2 * v ^ 4 + 10 * u * v ^ 5 + v ^ 6) /
        (4 * (u ^ 2 + u * v + v ^ 2) ^ 4) := by
  unfold meanSq partial₁
  rw [show v ^ 2 + v * u + u ^ 2 = u ^ 2 + u * v + v ^ 2 by ring]
  field_simp
  ring

private theorem antidiagonal (hu : 0 < u) (hv : 0 < v) :
    4 * meanSq u v - (partial₁ u v - partial₁ v u) ^ 2 =
      3 * (u + v) ^ 2 *
        (u ^ 6 * (u - 2 * v) ^ 2 + v ^ 6 * (v - 2 * u) ^ 2 +
          28 * u ^ 5 * v ^ 3 + 50 * u ^ 4 * v ^ 4 + 28 * u ^ 3 * v ^ 5) /
        (4 * (u ^ 2 + u * v + v ^ 2) ^ 4) := by
  unfold meanSq partial₁
  rw [show v ^ 2 + v * u + u ^ 2 = u ^ 2 + u * v + v ^ 2 by ring]
  field_simp
  ring

private theorem deriv_bounds (hu : 0 < u) (hv : 0 < v) :
    |partial₁ u v + partial₁ v u| ≤ 2 * √(meanSq u v) ∧
    (u ≠ v → |partial₁ u v + partial₁ v u| < 2 * √(meanSq u v)) ∧
    |partial₁ u v - partial₁ v u| < 2 * √(meanSq u v) := by
  have pos := meanSq_pos hu hv
  have h := Real.sq_sqrt pos.le
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, h]
    norm_num
    rw [← sub_nonneg, diagonal hu hv]
    positivity
  · intro ne
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, h]
    norm_num
    rw [← sub_pos, diagonal hu hv]
    have := sub_ne_zero.mpr ne
    positivity
  · rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, h]
    norm_num
    rw [← sub_pos, antidiagonal hu hv]
    positivity

private theorem slope_lt {a b h k c : ℝ} (hc : 0 < c) (hab : |a + b| ≤ c)
    (hab' : h = k → |a + b| < c) (hd : |a - b| < c) (hh : |h| ≤ 1) (hk : |k| ≤ 1) :
    |a * h + b * k| < c := by
  by_cases he : h = k
  · rw [he, ← add_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans_lt (hab' he)
  have sum : |h + k| + |h - k| ≤ 2 := by
    rw [abs_le] at hh hk
    rcases le_total 0 (h + k) with hp | hp <;>
      rcases le_total 0 (h - k) with hm | hm <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hp, hm] <;> linarith
  have hpos := abs_pos.mpr (sub_ne_zero.mpr he)
  have eq : 2 * (a * h + b * k) = (a + b) * (h + k) + (a - b) * (h - k) := by ring
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ) by norm_num)
  calc
    _ = |(a + b) * (h + k) + (a - b) * (h - k)| := by
      rw [← eq, abs_mul, abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
    _ ≤ _ := abs_add_le _ _
    _ < c * |h + k| + c * |h - k| := by
      rw [abs_mul, abs_mul]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
        (mul_lt_mul_of_pos_right hd hpos)
    _ ≤ _ := by rw [← mul_add, mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left sum hc.le

private theorem mean_deriv {f g : ℝ → ℝ} {s a b : ℝ} (hf : HasDerivAt f a s)
    (hg : HasDerivAt g b s) (hu : 0 < f s) (hv : 0 < g s) :
    HasDerivAt (fun t => √(meanSq (f t) (g t)))
      ((partial₁ (f s) (g s) * a + partial₁ (g s) (f s) * b) /
        (2 * √(meanSq (f s) (g s)))) s := by
  refine HasDerivAt.sqrt (f := fun t => meanSq (f t) (g t))
    (f' := partial₁ (f s) (g s) * a + partial₁ (g s) (f s) * b) ?_ (meanSq_pos hu hv).ne'
  have dn : 4 * ((f s) ^ 2 + f s * g s + (g s) ^ 2) ≠ 0 := by positivity
  have h := (((((hf.fun_pow 3).add (hg.fun_pow 3)).const_mul 3).mul (hf.add hg))).fun_div
    ((((hf.fun_pow 2).add (hf.mul hg)).add (hg.fun_pow 2)).const_mul 4) dn
  convert h using 1 <;> try rfl
  unfold partial₁
  norm_num
  rw [show (g s) ^ 2 + g s * f s + (f s) ^ 2 = (f s) ^ 2 + f s * g s + (g s) ^ 2 by ring]
  field_simp
  ring

private theorem strict_move {a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ne : u ≠ v)
    (ha : 0 < a) (hb : 0 < b) (h : |a - u| ≤ 1) (k : |b - v| ≤ 1) :
    |√(meanSq a b) - √(meanSq u v)| < 1 := by
  let f (s : ℝ) := u + s * (a - u)
  let g (s : ℝ) := v + s * (b - v)
  let F (s : ℝ) := √(meanSq (f s) (g s))
  let G (s : ℝ) := (partial₁ (f s) (g s) * (a - u) + partial₁ (g s) (f s) * (b - v)) /
    (2 * √(meanSq (f s) (g s)))
  have fp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < f s := by
    unfold f
    rcases eq_or_lt_of_le hs.1 with h | h
    · simpa [← h] using hu
    nlinarith [mul_pos h ha, mul_nonneg (sub_nonneg.mpr hs.2) hu.le]
  have gp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < g s := by
    unfold g
    rcases eq_or_lt_of_le hs.1 with h | h
    · simpa [← h] using hv
    nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.mpr hs.2) hv.le]
  have d (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (G s) s := by
    have df : HasDerivAt f (a - u) s := by
      simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (a - u)).const_add u)
    have dg : HasDerivAt g (b - v) s := by
      simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (b - v)).const_add v)
    exact mean_deriv df dg (fp s hs) (gp s hs)
  obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => d s (Set.Ioo_subset_Icc_self hs))
  have hs' := Set.Ioo_subset_Icc_self hs
  have hpos := meanSq_pos (fp s hs') (gp s hs')
  obtain ⟨le, lt, diff⟩ := deriv_bounds (fp s hs') (gp s hs')
  have pos : 0 < 2 * √(meanSq (f s) (g s)) := by positivity
  have small : |G s| < 1 := by
    unfold G
    rw [abs_div, abs_of_pos pos, div_lt_one pos]
    apply slope_lt pos le _ diff h k
    intro he
    apply lt
    unfold f g
    rw [he]
    exact fun eq => ne (add_right_cancel eq)
  rw [eq] at small
  simpa [F, f, g] using small

/-- A strict triangle test in squared coordinates. The two radii at the
first endpoint must be different. The other triangle inequalities may
all be non-strict. -/
theorem mean_triangle {a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ne : u ≠ v)
    (ha : 0 < a) (hb : 0 < b) (h : |a - u| ≤ 1) (k : |b - v| ≤ 1)
    (h' : 1 ≤ a + u) (k' : 1 ≤ b + v) :
    (meanSq a b - 1 - meanSq u v) ^ 2 < 4 * meanSq u v := by
  have h₁ : (u + v) / 2 < √(meanSq u v) := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), Real.sq_sqrt (meanSq_pos hu hv).le,
      ← sub_pos, comparison hu hv]
    have := sub_ne_zero.mpr ne
    positivity
  have h₂ : (a + b) / 2 ≤ √(meanSq a b) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (meanSq_pos ha hb).le,
      ← sub_nonneg, comparison ha hb]
    positivity
  obtain ⟨l, r⟩ := abs_lt.mp (strict_move hu hv ne ha hb h k)
  have lo : |√(meanSq u v) - 1| < √(meanSq a b) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hi : √(meanSq a b) < √(meanSq u v) + 1 := by linarith
  have lo' := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr lo
  have hi' := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hi
  rw [sq_abs] at lo'
  have x := Real.sq_sqrt (meanSq_pos hu hv).le
  have y := Real.sq_sqrt (meanSq_pos ha hb).le
  have bound : |meanSq a b - 1 - meanSq u v| < 2 * √(meanSq u v) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have fin := (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr bound
  rw [sq_abs, mul_pow, x] at fin
  norm_num at fin
  exact fin

end
end Max.Hypotheses.PolyMax.Balance
