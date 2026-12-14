import Navier.Analysis.ShearRetiming
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Linear curvature on the retiming window

Factor out the positive squared heat coordinate. The remaining quadratic
is controlled by its vertex and a secant, and only two higher powers remain.
-/

namespace Navier.Shear.Nonlinear

open Set Real

set_option autoImplicit false
noncomputable section

private def rowSum (a b c d e t : ℝ) : ℝ :=
  let x := exp (-t)
  a * x^2 + b * x^3 + c * x^4 + d * x^7 + e * x^10

private theorem rowSum_deriv (a b c d e : ℝ) :
    deriv (rowSum a b c d e) = rowSum (-2*a) (-3*b) (-4*c) (-7*d) (-10*e) := by
  funext t
  have h : HasDerivAt (fun s => exp (-s)) (exp (-t) * -1) t := (hasDerivAt_id' t).neg.exp
  have hd := (((((h.fun_pow 2).const_mul a).fun_add ((h.fun_pow 3).const_mul b)).fun_add
    ((h.fun_pow 4).const_mul c)).fun_add ((h.fun_pow 7).const_mul d)).fun_add
      ((h.fun_pow 10).const_mul e)
  unfold rowSum
  dsimp only
  rw [hd.deriv]
  norm_num
  ring

private theorem G_second (t : ℝ) :
    iteratedDeriv 2 G t =
      let x := exp (-t)
      x^2 * (144 - 648*x + 604.8*x^2 - 78.4*x^5 + 80*x^8) := by
  have eq : G = rowSum 36 (-72) 37.8 (-1.6) 0.8 := by
    funext s
    unfold G gainSq rowSum
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, eq, rowSum_deriv, rowSum_deriv]
  unfold rowSum
  ring

private theorem coordinate_range {t : ℝ} (ht : t ∈ Icc (0.62329 : ℝ) 0.67330) :
    exp (-t) ∈ Icc (0.5098 : ℝ) 0.5364 := by
  have l := (abs_le.mp (exp_bound (x := -0.67330) (n := 7) (by norm_num) (by decide))).1
  have r := (abs_le.mp (exp_bound (x := -0.62329) (n := 7) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at l r
  exact ⟨le_trans (by linarith only [l]) (exp_le_exp.mpr (neg_le_neg ht.2)),
    (exp_le_exp.mpr (neg_le_neg ht.1)).trans (by linarith only [r])⟩

private theorem factor_range {x : ℝ} (hx : x ∈ Icc (0.5098 : ℝ) 0.5364) :
    144 - 648*x + 604.8*x^2 - 78.4*x^5 + 80*x^8 ∈ Icc (-32.8 : ℝ) (-31.2) := by
  have pos : 0 ≤ x := by linarith only [hx.1]
  have sec := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  constructor
  · linarith only [sq_nonneg (x - 15/28), pow_le_pow_left₀ pos hx.2 5,
      pow_le_pow_left₀ (by norm_num) hx.1 8]
  · linarith only [sec, hx.1, hx.2, pow_le_pow_left₀ (by norm_num) hx.1 5,
      pow_le_pow_left₀ pos hx.2 8]

/-- Uniform enclosure of the linear response's second time derivative. -/
theorem G_curvature {t : ℝ} (ht : t ∈ Icc (0.62329 : ℝ) 0.67330) :
    iteratedDeriv 2 G t ∈ Icc (-9.5 : ℝ) (-8.1) := by
  have hx := coordinate_range ht
  obtain ⟨lo, hi⟩ := factor_range hx
  rw [G_second]
  dsimp only
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (sq_nonneg _))
    linarith only [pow_le_pow_left₀ (exp_pos _).le hx.2 2]
  · refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
    linarith only [pow_le_pow_left₀ (by norm_num) hx.1 2]

/-- Variation of the linear curvature between two times in the window. -/
theorem G_curvature_change {s t : ℝ} (hs : s ∈ Icc (0.62329 : ℝ) 0.67330)
    (ht : t ∈ Icc (0.62329 : ℝ) 0.67330) :
    |iteratedDeriv 2 G s - iteratedDeriv 2 G t| ≤ 10000 * |s - t| := by
  have eq : iteratedDeriv 2 G = rowSum 144 (-648) 604.8 (-78.4) 80 := by
    funext u
    rw [G_second]
    unfold rowSum
    ring
  rw [eq, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le ?_ ?_ (convex_Icc _ _) ht hs
  · intro u _
    unfold rowSum
    fun_prop
  · intro u hu
    have h (k : ℕ) : exp (-u)^k ≤ 1 :=
      pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith only [hu.1]))
    have h₀ (k : ℕ) : 0 ≤ exp (-u)^k := pow_nonneg (exp_pos _).le _
    rw [rowSum_deriv, Real.norm_eq_abs, abs_le]
    unfold rowSum
    dsimp only
    exact ⟨by linarith only [h 2, h₀ 3, h 4, h₀ 7, h 10],
      by linarith only [h₀ 2, h 3, h₀ 4, h 7, h₀ 10]⟩

/-- A pointwise error bound for the second derivative implies the secant
curvature required by the retiming theorem, including at both endpoints. -/
theorem curvature_of_close {F : ℝ → ℝ}
    (hs : ∀ t ∈ Ioo (0.598 : ℝ) 0.7, ContDiffAt ℝ 2 F t)
    (he : ∀ t ∈ Icc (0.62329 : ℝ) 0.67330,
      |iteratedDeriv 2 F t - iteratedDeriv 2 G t| ≤ 0.001) :
    Retiming.Curvature F 0.62329 0.67330 8 10 := by
  have smooth (t : ℝ) (ht : t ∈ Icc (0.62329 : ℝ) 0.67330) : ContDiffAt ℝ 2 F t :=
    hs t ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have diff (t : ℝ) (ht : t ∈ Icc (0.62329 : ℝ) 0.67330) :
      DifferentiableAt ℝ (deriv F) t :=
    ((smooth t ht).derivWithin (m := 1) (by norm_num)).differentiableAt_one
  refine ⟨fun t ht => (smooth t ht).differentiableAt (by norm_num), ?_⟩
  intro x hx y hy hxy
  have sub := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, eq⟩ := exists_deriv_eq_slope (deriv F) hxy
    (fun t ht => (diff t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => (diff t (sub (Ioo_subset_Icc_self ht))).differentiableWithinAt)
  have hz' := sub (Ioo_subset_Icc_self hz)
  obtain ⟨a, b⟩ := G_curvature hz'
  have err := he z hz'
  rw [iteratedDeriv_succ, iteratedDeriv_one] at err
  have lo : -10 ≤ deriv (deriv F) z := by linarith only [a, (abs_le.mp err).1]
  have hi : deriv (deriv F) z ≤ -8 := by linarith only [b, (abs_le.mp err).2]
  have pos := sub_pos.mpr hxy
  rw [eq_div_iff pos.ne'] at eq
  exact ⟨by linarith only [eq, mul_le_mul_of_nonneg_right hi pos.le],
    by linarith only [eq, mul_le_mul_of_nonneg_right lo pos.le]⟩

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.G_curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.G_curvature

/-- info: 'Navier.Shear.Nonlinear.curvature_of_close' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.curvature_of_close

/-- info: 'Navier.Shear.Nonlinear.G_curvature_change' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.G_curvature_change
