import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Residual numerator of the length integrand

Progress coordinates `s = x₁ + x₂`, `y = x₂`, slope `w = y'`, `v = (1 - w, w)`, `u = (-1, 1)`.
With `P = ∏ mᵢ` and `A = P G = [[a, b], [b, c]]` the length density of a graph is
`F = √(vᵀ G v) = √(N/P)`, `N = vᵀ A v`. Put `B = uᵀ A v`, `D_w = ∂_s + w ∂_y` at fixed `w`,
`J = N (P N_y - N P_y) - 2 P N D_w B + B D_w(P N)` and `K₀ = 2 P det A`.

Formulation: real functions. `a, b, c, P` are functions of the state `(s, y)` with Fréchet
derivatives at a point `(s, g s)` where `P > 0` and `N > 0`. Along a slope field `g'` with
`g' s` the derivative of `g` at `s` and `j` the derivative of `g'` at `s`,
`2 (P N)^(3/2) (F_y - d/ds F_w(t, g t, g' t)) = J - K₀ j`, with `F_w` and `F_y` the actual
derivatives of `F` (`residual_identity`). The Euler residual of the graph is the case
`g' = deriv g`, `j = g''(s)` (`graph_residual_identity`); for another field the left side is not
the graph residual. Also `B = N_w/2` (`hasDerivAt_quad`) and
`F_ww = det G / F³` (`density_curvature`). `J` and `K₀` are ring expressions in the values and
first derivatives of `a, b, c, P` (`residualNum`, `curvatureNum`); the degree count reads the
same expressions over polynomials.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

section Algebra

variable {R : Type*} [CommRing R]

/-- `N = vᵀ A v` for `A = [[a, b], [b, c]]`, `v = (1 - w, w)`. -/
def quad (a b c w : R) : R := a * (1 - w) ^ 2 + 2 * b * (1 - w) * w + c * w ^ 2

/-- `B = uᵀ A v`, `u = (-1, 1)`. -/
def cross (a b c w : R) : R := b * (1 - w) + c * w - (a * (1 - w) + b * w)

/-- `J = N (P N_y - N P_y) - 2 P N D_w B + B D_w(P N)` from the values `a, b, c, P`, their
`y`-derivatives `aY, bY, cY, PY` and their transport derivatives `aD, bD, cD, PD` along
`D_w = ∂_s + w ∂_y` at fixed `w`. `N` and `B` are linear in `A`, so `N_y`, `D_w N` and `D_w B`
are `quad` and `cross` of the derivative entries. -/
def residualNum (a b c P aY bY cY PY aD bD cD PD w : R) : R :=
  quad a b c w * (P * quad aY bY cY w - quad a b c w * PY) -
      2 * P * quad a b c w * cross aD bD cD w +
    cross a b c w * (PD * quad a b c w + P * quad aD bD cD w)

/-- `K₀ = 2 P det A`. -/
def curvatureNum (a b c P : R) : R := 2 * P * (a * c - b ^ 2)

/-- `N uᵀAu - B² = det A`: the frame `(v, u)` has determinant one. -/
theorem quad_mul_sub_cross_sq (a b c w : R) :
    quad a b c w * (a - 2 * b + c) - cross a b c w ^ 2 = a * c - b ^ 2 := by
  unfold quad cross
  ring

end Algebra

section Analysis

open Filter Topology

/-- `F(x, w) = √(vᵀ G(x) v) = √(N/P)` at the state `x = (s, y)`, `G = A/P`. -/
noncomputable def density (a b c P : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (w : ℝ) : ℝ :=
  √(quad (a x) (b x) (c x) w / P x)

theorem hasDerivAt_quad_comp {fa fb fc fw : ℝ → ℝ} {a' b' c' w' t : ℝ}
    (ha : HasDerivAt fa a' t) (hb : HasDerivAt fb b' t) (hc : HasDerivAt fc c' t)
    (hw : HasDerivAt fw w' t) :
    HasDerivAt (fun t => quad (fa t) (fb t) (fc t) (fw t))
      (quad a' b' c' (fw t) + 2 * cross (fa t) (fb t) (fc t) (fw t) * w') t := by
  have h1 : HasDerivAt (fun t => 1 - fw t) (-w') t := by simpa using hw.const_sub 1
  have h := ((ha.mul (h1.mul h1)).add (((hb.const_mul 2).mul h1).mul hw)).add
    (hc.mul (hw.mul hw))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [quad, Pi.mul_apply, Pi.add_apply]
    ring
  · simp only [quad, cross, Pi.mul_apply]
    ring

theorem hasDerivAt_cross_comp {fa fb fc fw : ℝ → ℝ} {a' b' c' w' t : ℝ}
    (ha : HasDerivAt fa a' t) (hb : HasDerivAt fb b' t) (hc : HasDerivAt fc c' t)
    (hw : HasDerivAt fw w' t) :
    HasDerivAt (fun t => cross (fa t) (fb t) (fc t) (fw t))
      (cross a' b' c' (fw t) + (fa t - 2 * fb t + fc t) * w') t := by
  have h1 : HasDerivAt (fun t => 1 - fw t) (-w') t := by simpa using hw.const_sub 1
  have h := ((hb.mul h1).add (hc.mul hw)).sub ((ha.mul h1).add (hb.mul hw))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [cross, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  · simp only [cross]
    ring

/-- `B = N_w/2`. -/
theorem hasDerivAt_quad (a b c w : ℝ) :
    HasDerivAt (fun w => quad a b c w) (2 * cross a b c w) w := by
  refine (hasDerivAt_quad_comp (hasDerivAt_const w a) (hasDerivAt_const w b)
    (hasDerivAt_const w c) (hasDerivAt_id w)).congr_deriv ?_
  simp [quad]

theorem sqrt_div_eq {N P : ℝ} (hP : 0 < P) (hN : 0 ≤ N) : √(N / P) = √(P * N) / P := by
  have h : √(N / P) * P = √(P * N) := by
    have e : P * N = N / P * P ^ 2 := by
      field_simp
    rw [e, Real.sqrt_mul (div_nonneg hN hP.le), Real.sqrt_sq hP.le]
  rw [← h]
  field_simp

/-- `F_w = B/√(P N)`. -/
theorem hasDerivAt_density_slope {a b c P : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {w : ℝ}
    (hP : 0 < P x) (hN : 0 < quad (a x) (b x) (c x) w) :
    HasDerivAt (density a b c P x)
      (cross (a x) (b x) (c x) w / √(P x * quad (a x) (b x) (c x) w)) w := by
  refine (((hasDerivAt_quad (a x) (b x) (c x) w).div_const (P x)).sqrt
    (div_pos hN hP).ne').congr_deriv ?_
  rw [sqrt_div_eq hP hN.le]
  have hS : 0 < √(P x * quad (a x) (b x) (c x) w) := Real.sqrt_pos.2 (mul_pos hP hN)
  field_simp

theorem quad_pos {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c) (w : ℝ) :
    0 < quad a b c w := by
  have key : a * quad a b c w = (a * (1 - w) + b * w) ^ 2 + (a * c - b ^ 2) * w ^ 2 := by
    unfold quad
    ring
  rcases eq_or_ne w 0 with rfl | hw
  · simpa [quad] using ha
  · have hpos : 0 < a * quad a b c w := by
      rw [key]
      have : 0 < (a * c - b ^ 2) * w ^ 2 := mul_pos (by linarith) (by positivity)
      positivity
    exact pos_of_mul_pos_right hpos ha.le

/-- `F_ww = det G / F³` for a positive definite `G = [[a, b], [b, c]]` at a fixed state. -/
theorem density_curvature {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c) (w : ℝ) :
    deriv (deriv fun w => √(quad a b c w)) w = (a * c - b ^ 2) / √(quad a b c w) ^ 3 := by
  have hd : deriv (fun w => √(quad a b c w)) = fun w => cross a b c w / √(quad a b c w) := by
    funext w
    have hF : 0 < √(quad a b c w) := Real.sqrt_pos.2 (quad_pos ha hdet w)
    rw [((hasDerivAt_quad a b c w).sqrt (quad_pos ha hdet w).ne').deriv]
    field_simp
  rw [hd]
  have hq := quad_pos ha hdet w
  have hF : 0 < √(quad a b c w) := Real.sqrt_pos.2 hq
  have h1 := hasDerivAt_cross_comp (hasDerivAt_const w a) (hasDerivAt_const w b)
    (hasDerivAt_const w c) (hasDerivAt_id w)
  have h2 := (hasDerivAt_quad a b c w).sqrt hq.ne'
  have h3 : HasDerivAt (fun w => cross a b c w / √(quad a b c w))
      (((cross 0 0 0 w + (a - 2 * b + c) * 1) * √(quad a b c w) -
        cross a b c w * (2 * cross a b c w / (2 * √(quad a b c w)))) /
          √(quad a b c w) ^ 2) w := h1.div h2 hF.ne'
  rw [h3.deriv]
  have hsq : √(quad a b c w) ^ 2 = quad a b c w := Real.sq_sqrt hq.le
  have e := quad_mul_sub_cross_sq a b c w
  have h0 : cross (0 : ℝ) 0 0 w = 0 := by simp [cross]
  rw [h0]
  set F := √(quad a b c w)
  have hF0 : F ≠ 0 := hF.ne'
  calc ((0 + (a - 2 * b + c) * 1) * F - cross a b c w * (2 * cross a b c w / (2 * F))) / F ^ 2
      = ((a - 2 * b + c) * F ^ 2 - cross a b c w ^ 2) / F ^ 3 := by
        field_simp
        ring
    _ = (a * c - b ^ 2) / F ^ 3 := by
        rw [hsq, ← e]
        ring

/-- The residual identity `2 (P N)^(3/2) (F_y - d/ds F_w) = J - K₀ j` along `t ↦ (t, g t)` with
a slope field `g'` such that `g' s` is the derivative of `g` at `s` and `j` that of `g'`, at a
point where `P` and `N` are positive. `F_y` is the derivative of `y ↦ F((s, y), g' s)` and
`d/ds F_w` the derivative of `t ↦ F_w((t, g t), g' t)`. `J` uses the derivatives `∂_y = a' (0, 1)`
and `D_w = a' (1, w)` of the entries. With `g' = deriv g` this is the graph residual
(`graph_residual_identity`). -/
theorem residual_identity {a b c P : ℝ × ℝ → ℝ} {a' b' c' P' : ℝ × ℝ →L[ℝ] ℝ}
    {g g' : ℝ → ℝ} {s j : ℝ}
    (ha : HasFDerivAt a a' (s, g s)) (hb : HasFDerivAt b b' (s, g s))
    (hc : HasFDerivAt c c' (s, g s)) (hP : HasFDerivAt P P' (s, g s))
    (hg : HasDerivAt g (g' s) s) (hg' : HasDerivAt g' j s)
    (hP0 : 0 < P (s, g s)) (hN0 : 0 < quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)) :
    2 * √(P (s, g s) * quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)) ^ 3 *
        (deriv (fun y => density a b c P (s, y) (g' s)) (g s) -
          deriv (fun t => deriv (density a b c P (t, g t)) (g' t)) s) =
      residualNum (a (s, g s)) (b (s, g s)) (c (s, g s)) (P (s, g s))
          (a' (0, 1)) (b' (0, 1)) (c' (0, 1)) (P' (0, 1))
          (a' (1, g' s)) (b' (1, g' s)) (c' (1, g' s)) (P' (1, g' s)) (g' s) -
        curvatureNum (a (s, g s)) (b (s, g s)) (c (s, g s)) (P (s, g s)) * j := by
  -- `F_y` along the vertical line through the point.
  have hy : HasDerivAt (fun y : ℝ => ((s, y) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) (g s) :=
    (hasDerivAt_const (g s) s).prodMk (hasDerivAt_id (g s))
  have hNy := hasDerivAt_quad_comp (ha.comp_hasDerivAt (g s) hy) (hb.comp_hasDerivAt (g s) hy)
    (hc.comp_hasDerivAt (g s) hy) (hasDerivAt_const (g s) (g' s))
  have hPy := hP.comp_hasDerivAt (g s) hy
  have hFy : HasDerivAt (fun y => density a b c P (s, y) (g' s))
      (((quad (a' (0, 1)) (b' (0, 1)) (c' (0, 1)) (g' s) +
          2 * cross (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s) * 0) * P (s, g s) -
          quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s) * P' (0, 1)) / P (s, g s) ^ 2 /
        (2 * √(quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s) / P (s, g s)))) (g s) :=
    (hNy.div hPy hP0.ne').sqrt (div_pos hN0 hP0).ne'
  -- `F_w` along the graph.
  have hγ : HasDerivAt (fun t : ℝ => ((t, g t) : ℝ × ℝ)) ((1, g' s) : ℝ × ℝ) s :=
    (hasDerivAt_id s).prodMk hg
  have hat := ha.comp_hasDerivAt s hγ
  have hbt := hb.comp_hasDerivAt s hγ
  have hct := hc.comp_hasDerivAt s hγ
  have hPt := hP.comp_hasDerivAt s hγ
  have hNt := hasDerivAt_quad_comp hat hbt hct hg'
  have hBt := hasDerivAt_cross_comp hat hbt hct hg'
  have hSpos : 0 < √(P (s, g s) * quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)) :=
    Real.sqrt_pos.2 (mul_pos hP0 hN0)
  have hFw : HasDerivAt (fun t => cross (a (t, g t)) (b (t, g t)) (c (t, g t)) (g' t) /
        √(P (t, g t) * quad (a (t, g t)) (b (t, g t)) (c (t, g t)) (g' t)))
      (((cross (a' (1, g' s)) (b' (1, g' s)) (c' (1, g' s)) (g' s) +
            (a (s, g s) - 2 * b (s, g s) + c (s, g s)) * j) *
          √(P (s, g s) * quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)) -
        cross (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s) *
          ((P' (1, g' s) * quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s) +
              P (s, g s) * (quad (a' (1, g' s)) (b' (1, g' s)) (c' (1, g' s)) (g' s) +
                2 * cross (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s) * j)) /
            (2 * √(P (s, g s) * quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s))))) /
        √(P (s, g s) * quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)) ^ 2) s :=
    hBt.div ((hPt.mul hNt).sqrt (mul_pos hP0 hN0).ne') hSpos.ne'
  have hev : (fun t => deriv (density a b c P (t, g t)) (g' t)) =ᶠ[𝓝 s]
      fun t => cross (a (t, g t)) (b (t, g t)) (c (t, g t)) (g' t) /
        √(P (t, g t) * quad (a (t, g t)) (b (t, g t)) (c (t, g t)) (g' t)) := by
    have e1 : ∀ᶠ t in 𝓝 s, (0 : ℝ) < P (t, g t) :=
      continuousAt_const.eventually_lt hPt.continuousAt hP0
    have e2 : ∀ᶠ t in 𝓝 s, (0 : ℝ) < quad (a (t, g t)) (b (t, g t)) (c (t, g t)) (g' t) :=
      continuousAt_const.eventually_lt hNt.continuousAt hN0
    filter_upwards [e1, e2] with t h1 h2
    exact (hasDerivAt_density_slope h1 h2).deriv
  rw [hFy.deriv, hev.deriv_eq, hFw.deriv, sqrt_div_eq hP0 hN0.le]
  -- Algebra with `S = √(P N)`, `S² = P N`, `√(N/P) = S/P`.
  have e := quad_mul_sub_cross_sq (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)
  unfold residualNum curvatureNum
  set P0 := P (s, g s)
  set N := quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)
  set B := cross (a (s, g s)) (b (s, g s)) (c (s, g s)) (g' s)
  set S := √(P0 * N)
  have hS2 : S ^ 2 = P0 * N := Real.sq_sqrt (mul_pos hP0 hN0).le
  have hS0 : S ≠ 0 := hSpos.ne'
  have hP00 : P0 ≠ 0 := hP0.ne'
  have t1 : ∀ X : ℝ, 2 * S ^ 3 * (X / P0 ^ 2 / (2 * (S / P0))) = N * X := by
    intro X
    have h : 2 * S ^ 3 * (X / P0 ^ 2 / (2 * (S / P0))) = S ^ 2 * X / P0 := by
      field_simp
    rw [h, hS2]
    field_simp
  have t2 : ∀ Y Z : ℝ,
      2 * S ^ 3 * ((Y * S - B * (Z / (2 * S))) / S ^ 2) = 2 * (P0 * N) * Y - B * Z := by
    intro Y Z
    rw [← hS2]
    field_simp
  rw [mul_sub, t1, t2]
  linear_combination (-2 * P0 * j) * e

/-- **N1.** The Euler residual of a graph `y = g(s)`, `g` differentiable at `s` and `deriv g`
differentiable at `s`, at a point where `P > 0` and `N > 0`:
`2 (P N)^(3/2) (F_y - d/ds F_w) = J - K₀ g''(s)` with slope `deriv g`. -/
theorem graph_residual_identity {a b c P : ℝ × ℝ → ℝ} {a' b' c' P' : ℝ × ℝ →L[ℝ] ℝ}
    {g : ℝ → ℝ} {s : ℝ}
    (ha : HasFDerivAt a a' (s, g s)) (hb : HasFDerivAt b b' (s, g s))
    (hc : HasFDerivAt c c' (s, g s)) (hP : HasFDerivAt P P' (s, g s))
    (hg : DifferentiableAt ℝ g s) (hg' : DifferentiableAt ℝ (deriv g) s)
    (hP0 : 0 < P (s, g s))
    (hN0 : 0 < quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (deriv g s)) :
    2 * √(P (s, g s) * quad (a (s, g s)) (b (s, g s)) (c (s, g s)) (deriv g s)) ^ 3 *
        (deriv (fun y => density a b c P (s, y) (deriv g s)) (g s) -
          deriv (fun t => deriv (density a b c P (t, g t)) (deriv g t)) s) =
      residualNum (a (s, g s)) (b (s, g s)) (c (s, g s)) (P (s, g s))
          (a' (0, 1)) (b' (0, 1)) (c' (0, 1)) (P' (0, 1))
          (a' (1, deriv g s)) (b' (1, deriv g s)) (c' (1, deriv g s)) (P' (1, deriv g s))
          (deriv g s) -
        curvatureNum (a (s, g s)) (b (s, g s)) (c (s, g s)) (P (s, g s)) * deriv (deriv g) s :=
  residual_identity ha hb hc hP hg.hasDerivAt hg'.hasDerivAt hP0 hN0

end Analysis

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
