import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Function

/-! # The scalar length is not jointly convex (T7)

For `G(x) = diag(100, 1)/(1 + x₂)` the progress-coordinate length is
`F(s, y, w) = √(v(w)ᵀ G(s - y, y) v(w)) = √((100 (1 - w)² + w²)/(1 + y))`, `v(w) = (1 - w, w)`,
independent of `s`. At `y = w = 0` its iterated second derivatives in `(y, w)` give the Hessian
`[[15/2, 5], [5, 1/10]]`, both mixed orders equal to `5`, with determinant `-97/4`, and the
midpoint of `(1/2, 0)` and `(0, 1/2)` violates convexity on the
admissible square `[0, 1] × [0, 1]`. Necessity of the clamped momentum uses first variations only
and no convexity of `F`. A sufficiency argument cannot use joint convexity of `F` in `(y, w)`;
one route is the quadratic action `vᵀ G(x) v`, a sum of quadratic-over-affine terms and so
jointly convex in `(x, v)` where `1 + x₂ > 0`.
-/

open Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

private theorem num_pos (w : ℝ) : 0 < 100 * (1 - w) ^ 2 + w ^ 2 := by
  nlinarith [sq_nonneg (101 * w - 100)]

private theorem num_hasDerivAt (w : ℝ) :
    HasDerivAt (fun u : ℝ => 100 * (1 - u) ^ 2 + u ^ 2) (-200 * (1 - w) + 2 * w) w := by
  have h := ((((hasDerivAt_id' w).const_sub 1).pow 2).const_mul 100).add
    ((hasDerivAt_id' w).pow 2)
  exact h.congr_deriv (by norm_num; ring)

private theorem root_hasDerivAt (w : ℝ) :
    HasDerivAt (fun u : ℝ => √(100 * (1 - u) ^ 2 + u ^ 2))
      ((-200 * (1 - w) + 2 * w) / (2 * √(100 * (1 - w) ^ 2 + w ^ 2))) w :=
  (num_hasDerivAt w).sqrt (num_pos w).ne'

private theorem sqrt_hundred : √(100 * (1 - 0) ^ 2 + 0 ^ 2 : ℝ) = 10 := by
  rw [show (100 * (1 - 0) ^ 2 + 0 ^ 2 : ℝ) = 10 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private theorem root_second :
    HasDerivAt (fun w : ℝ => (-200 * (1 - w) + 2 * w) / (2 * √(100 * (1 - w) ^ 2 + w ^ 2)))
      (1 / 10) 0 := by
  have hn : HasDerivAt (fun w : ℝ => -200 * (1 - w) + 2 * w) 202 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).const_mul (-200)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul 2)
    exact h.congr_deriv (by norm_num)
  have hd := (root_hasDerivAt 0).const_mul 2
  have hne : 2 * √(100 * (1 - 0) ^ 2 + 0 ^ 2 : ℝ) ≠ 0 := by rw [sqrt_hundred]; norm_num
  refine (hn.div hd hne).congr_deriv ?_
  rw [sqrt_hundred]
  norm_num

private theorem rpow_hasDerivAt {y : ℝ} (hy : 0 < 1 + y) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2) * (1 + y) ^ (-(1 / 2 : ℝ) - 1)) y := by
  have h := ((hasDerivAt_id' y).const_add 1).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy.ne')
  exact h.congr_deriv (by ring)

private theorem rpow_second :
    HasDerivAt (fun y : ℝ => -(1 / 2) * (1 + y) ^ (-(1 / 2 : ℝ) - 1)) (3 / 4) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const
    (p := -(1 / 2 : ℝ) - 1) (Or.inl (by norm_num))).const_mul (-(1 / 2))
  refine h.congr_deriv ?_
  simp only [add_zero, Real.one_rpow]
  norm_num

private theorem length_split {y : ℝ} (hy : 0 < 1 + y) (w : ℝ) :
    √((100 * (1 - w) ^ 2 + w ^ 2) / (1 + y)) =
      √(100 * (1 - w) ^ 2 + w ^ 2) * (1 + y) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_div' _ hy.le, Real.sqrt_eq_rpow (1 + y), Real.rpow_neg hy.le, div_eq_mul_inv]

/-- T7: for `F(y, w) = √((100 (1 - w)² + w²)/(1 + y))` the four iterated second derivatives at
`y = w = 0` are `F_yy = 15/2`, `F_yw = 5` (first `y`, then `w`), `F_wy = 5` (first `w`, then
`y`) and `F_ww = 1/10`, so the Hessian is `[[15/2, 5], [5, 1/10]]` and
`F_yy F_ww - F_yw F_wy = -97/4`. -/
theorem progress_hessian {F : ℝ → ℝ → ℝ}
    (hF : ∀ y w, F y w = √((100 * (1 - w) ^ 2 + w ^ 2) / (1 + y))) :
    deriv (fun y => deriv (fun y' => F y' 0) y) 0 = 15 / 2 ∧
    deriv (fun w => deriv (fun y => F y w) 0) 0 = 5 ∧
    deriv (fun y => deriv (fun w => F y w) 0) 0 = 5 ∧
    deriv (fun w => deriv (fun w' => F 0 w') w) 0 = 1 / 10 ∧
    deriv (fun y => deriv (fun y' => F y' 0) y) 0 *
        deriv (fun w => deriv (fun w' => F 0 w') w) 0 -
      deriv (fun w => deriv (fun y => F y w) 0) 0 *
        deriv (fun y => deriv (fun w => F y w) 0) 0 = -97 / 4 := by
  have near : ∀ y : ℝ, 0 < 1 + y → ∀ w : ℝ,
      (fun y' => F y' w) =ᶠ[𝓝 y] fun y' => √(100 * (1 - w) ^ 2 + w ^ 2) *
        (1 + y') ^ (-(1 / 2 : ℝ)) := by
    intro y hy w
    filter_upwards [Ioi_mem_nhds (show -1 < y by linarith)] with y' hy'
    rw [hF, length_split (by linarith [show -1 < y' from hy'])]
  have dy : ∀ y : ℝ, 0 < 1 + y → ∀ w : ℝ, HasDerivAt (fun y' => F y' w)
      (√(100 * (1 - w) ^ 2 + w ^ 2) * (-(1 / 2) * (1 + y) ^ (-(1 / 2 : ℝ) - 1))) y :=
    fun y hy w => ((rpow_hasDerivAt hy).const_mul _).congr_of_eventuallyEq (near y hy w)
  have yy : deriv (fun y => deriv (fun y' => F y' 0) y) 0 = 15 / 2 := by
    have e : deriv (fun y' => F y' 0) =ᶠ[𝓝 0] fun y =>
        √(100 * (1 - 0) ^ 2 + 0 ^ 2 : ℝ) * (-(1 / 2) * (1 + y) ^ (-(1 / 2 : ℝ) - 1)) := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with y hy
      exact (dy y (by linarith [show -1 < y from hy]) 0).deriv
    rw [e.deriv_eq, (rpow_second.const_mul _).deriv, sqrt_hundred]
    norm_num
  have yw : deriv (fun w => deriv (fun y => F y w) 0) 0 = 5 := by
    have e : (fun w => deriv (fun y => F y w) 0) =
        fun w => √(100 * (1 - w) ^ 2 + w ^ 2) * (-(1 / 2) * (1 + 0) ^ (-(1 / 2 : ℝ) - 1)) :=
      funext fun w => (dy 0 (by norm_num) w).deriv
    rw [e, ((root_hasDerivAt 0).mul_const _).deriv, sqrt_hundred]
    simp only [add_zero, Real.one_rpow]
    norm_num
  have ww : deriv (fun w => deriv (fun w' => F 0 w') w) 0 = 1 / 10 := by
    have e0 : (fun w' => F 0 w') = fun w' => √(100 * (1 - w') ^ 2 + w' ^ 2) := by
      funext w'; rw [hF, add_zero, div_one]
    have e : (fun w => deriv (fun w' => F 0 w') w) =
        fun w => (-200 * (1 - w) + 2 * w) / (2 * √(100 * (1 - w) ^ 2 + w ^ 2)) := by
      funext w; rw [e0]; exact (root_hasDerivAt w).deriv
    rw [e, root_second.deriv]
  have wy : deriv (fun y => deriv (fun w => F y w) 0) 0 = 5 := by
    have e : (fun y => deriv (fun w => F y w) 0) =ᶠ[𝓝 0] fun y =>
        (-200 * (1 - 0) + 2 * 0) / (2 * √(100 * (1 - 0) ^ 2 + 0 ^ 2 : ℝ)) *
          (1 + y) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with y hy
      have hy' : 0 < 1 + y := by linarith [show -1 < y from hy]
      have e0 : (fun w => F y w) =
          fun w => √(100 * (1 - w) ^ 2 + w ^ 2) * (1 + y) ^ (-(1 / 2 : ℝ)) := by
        funext w; rw [hF, length_split hy']
      rw [e0]
      exact ((root_hasDerivAt 0).mul_const _).deriv
    rw [e.deriv_eq, ((rpow_hasDerivAt (by norm_num : (0 : ℝ) < 1 + 0)).const_mul _).deriv,
      sqrt_hundred]
    simp only [add_zero, Real.one_rpow]
    norm_num
  refine ⟨yy, yw, wy, ww, ?_⟩
  rw [yy, yw, wy, ww]
  norm_num

/-- T7: `F` is not convex on the admissible square: the midpoint `(1/4, 1/4)` of `(1/2, 0)` and
`(0, 1/2)` lies above the chord, `√(901/20) > (√(200/3) + √(101/4))/2`. -/
theorem progress_not_convex {F : ℝ → ℝ → ℝ}
    (hF : ∀ y w, F y w = √((100 * (1 - w) ^ 2 + w ^ 2) / (1 + y))) :
    ¬ ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (fun p : ℝ × ℝ => F p.1 p.2) := by
  intro hc
  have h := hc.2 (x := ((1 / 2 : ℝ), (0 : ℝ))) (y := ((0 : ℝ), (1 / 2 : ℝ)))
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * 0 = 1 / 4 by norm_num,
    show (1 / 2 : ℝ) * 0 + 1 / 2 * (1 / 2) = 1 / 4 by norm_num] at h
  set A := √(200 / 3 : ℝ)
  set B := √(101 / 4 : ℝ)
  set C := √(901 / 20 : ℝ)
  have v1 : F (1 / 2) 0 = A := by rw [hF]; congr 1; norm_num
  have v2 : F 0 (1 / 2) = B := by rw [hF]; congr 1; norm_num
  have v3 : F (1 / 4) (1 / 4) = C := by rw [hF]; congr 1; norm_num
  rw [v1, v2, v3] at h
  have hA : A ^ 2 = 200 / 3 := Real.sq_sqrt (by norm_num)
  have hB : B ^ 2 = 101 / 4 := Real.sq_sqrt (by norm_num)
  have hC : C ^ 2 = 901 / 20 := Real.sq_sqrt (by norm_num)
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have C0 : 0 ≤ C := Real.sqrt_nonneg _
  have h1 : 4 * C ^ 2 ≤ (A + B) ^ 2 := by nlinarith
  have h2 : 5297 / 120 ≤ A * B := by nlinarith
  have h3 : (5297 / 120 : ℝ) ^ 2 ≤ (A * B) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  have h4 : (A * B) ^ 2 = 5050 / 3 := by rw [mul_pow, hA, hB]; norm_num
  rw [h4] at h3
  norm_num at h3

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
