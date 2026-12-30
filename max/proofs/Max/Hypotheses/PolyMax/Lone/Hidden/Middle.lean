import Max.Hypotheses.PolyMax.Lone.Hidden.Line

/-! # A point at the mean squared distances

Let ν be a unit vector of a real inner product space and consider the
points w of a hyperplane ⟪ν, w⟫ = b. For two points y and y' of the
space, `Hidden.middle` gives a point whose squared distance from every
such w is the mean of the squared distances of y and y' from w. It is
the midpoint of y and y' moved along ν.

The inverse of the quadratic mean of two positive numbers is at most
the mean of their inverses (`Hidden.inv_mean`), strictly if the numbers
differ (`Hidden.inv_mean_lt`). So at the point of `Hidden.middle` the
inverse distance to a point of the hyperplane is at most the mean of
the inverse distances from y and from y', when neither is that point.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem mean_sq {r s m : ℝ} (mean : m ^ 2 = (r ^ 2 + s ^ 2) / 2) :
    (m * (r + s)) ^ 2 - (2 * r * s) ^ 2 = (r - s) ^ 2 * (r ^ 2 + s ^ 2 + 4 * r * s) / 2 := by
  rw [mul_pow,mean]
  ring

private theorem mean_sub {r s m : ℝ} (hr : 0 < r) (hs : 0 < s) (hm : 0 < m) :
    (1 / r + 1 / s) / 2 - 1 / m = (m * (r + s) - 2 * r * s) / (2 * r * s * m) := by
  field_simp
  ring

/-- The inverse of the quadratic mean of two positive numbers is at most the mean of their
inverses. -/
theorem inv_mean {r s m : ℝ} (hr : 0 < r) (hs : 0 < s) (hm : 0 < m)
    (mean : m ^ 2 = (r ^ 2 + s ^ 2) / 2) : 1 / m ≤ (1 / r + 1 / s) / 2 := by
  have sq : (2 * r * s) ^ 2 ≤ (m * (r + s)) ^ 2 := by
    have h : 0 ≤ (r - s) ^ 2 * (r ^ 2 + s ^ 2 + 4 * r * s) / 2 := by positivity
    linarith [mean_sq mean]
  have key : 2 * r * s ≤ m * (r + s) := (sq_le_sq₀ (by positivity) (by positivity)).mp sq
  have h := div_nonneg (sub_nonneg.mpr key) (by positivity : (0:ℝ) ≤ 2 * r * s * m)
  linarith [mean_sub hr hs hm]

/-- The inverse of the quadratic mean of two different positive numbers is less than the
mean of their inverses. -/
theorem inv_mean_lt {r s m : ℝ} (hr : 0 < r) (hs : 0 < s) (hm : 0 < m)
    (mean : m ^ 2 = (r ^ 2 + s ^ 2) / 2) (ne : r ≠ s) : 1 / m < (1 / r + 1 / s) / 2 := by
  have sq : (2 * r * s) ^ 2 < (m * (r + s)) ^ 2 := by
    have d : r - s ≠ 0 := sub_ne_zero.mpr ne
    have h : 0 < (r - s) ^ 2 * (r ^ 2 + s ^ 2 + 4 * r * s) / 2 := by positivity
    linarith [mean_sq mean]
  have key : 2 * r * s < m * (r + s) := (sq_lt_sq₀ (by positivity) (by positivity)).mp sq
  have h := div_pos (sub_pos.mpr key) (by positivity : (0:ℝ) < 2 * r * s * m)
  linarith [mean_sub hr hs hm]

private theorem median (u v : V) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖u - v‖ ^ 2 / 4 := by
  rw [norm_smul,mul_pow,norm_add_sq_real,norm_sub_sq_real]
  norm_num
  ring

/-- For a unit vector ν and two points y and y', some point has, from every point w with
⟪ν, w⟫ = b, a squared distance equal to the mean of the squared distances of y and of y'
from w. -/
theorem middle {ν : V} (unit : ‖ν‖ = 1) (b : ℝ) (y y' : V) :
    ∃ m : V, ∀ w : V, ⟪ν, w⟫ = b →
      dist m w ^ 2 = (dist y w ^ 2 + dist y' w ^ 2) / 2 := by
  obtain ⟨c,hc⟩ : ∃ c : V, c = (1 / 2 : ℝ) • (y + y') := ⟨_,rfl⟩
  obtain ⟨μ,hμ⟩ : ∃ μ : ℝ, μ = ⟪ν, c⟫ - b := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D : ℝ, D = ‖y - y'‖ ^ 2 / 4 := ⟨_,rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ = √(μ ^ 2 + D) - μ := ⟨_,rfl⟩
  have root : δ ^ 2 + 2 * δ * μ = D := by
    have h := Real.sq_sqrt (show 0 ≤ μ ^ 2 + D by positivity)
    rw [hδ]
    linear_combination h
  refine ⟨c + δ • ν,fun w hw => ?_⟩
  have med : ‖c - w‖ ^ 2 = (‖y - w‖ ^ 2 + ‖y' - w‖ ^ 2) / 2 - D := by
    have e₁ : c - w = (1 / 2 : ℝ) • ((y - w) + (y' - w)) := by
      rw [hc]
      module
    have e₂ : y - y' = (y - w) - (y' - w) := by abel
    rw [hD,e₁,e₂,median]
  have cross : ⟪c - w, ν⟫ = μ := by
    rw [inner_sub_left,real_inner_comm ν c,real_inner_comm ν w,hw,hμ]
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,show c + δ • ν - w = (c - w) + δ • ν by abel,
    norm_add_sq_real,real_inner_smul_right,cross,norm_smul,unit,med,Real.norm_eq_abs,mul_one,
    sq_abs]
  linarith [root]

end

end Max.Hypotheses.PolyMax.Lone.Hidden
