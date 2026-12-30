import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Basic

/-! # The three limits used on a rectangle

The first component sees the moment of degree `k`. The second sees
a different moment `r` on the outer horizontal face. Its higher-order
limit on the central face involves `L`, strictly above both degrees.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

/-- The orders, coefficients and two auxiliary scales depend only on
the initial local gradient. They are independent of all weights and
corrections. -/
structure Profile (k K : ℕ) where
  L : ℕ
  r : ℕ
  s : ℕ
  a : ℝ
  b : ℝ
  c : ℝ
  scale : ℝ → ℝ
  height : ℝ → ℝ
  k_lt : k < L
  L_le : L ≤ K+1
  r_lt : r < L
  r_ne : r ≠ k
  s_pos : 0 < s
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  c_ne : L ≤ K → c ≠ 0
  scale_pos : ∀ t, 0 < t → 0 < scale t
  height_pos : ∀ t, 0 < t → 0 < height t
  scale_lim : Tendsto scale (𝓝[>] 0) (𝓝 0)
  height_lim : Tendsto height (𝓝[>] 0) (𝓝 0)

variable {k K : ℕ}

/-- Joint convergence in the scale and the chart coordinates allows
the limiting face signs to be used on compact intervals. -/
structure Limits (F B : ℝ × ℝ → ℝ) (P : Profile k K) : Prop where
  first : ∀ (w : Fin (K+1) → ℝ) (m : ℝ) (C : ℝ × ℝ → ℝ), ContinuousAt C 0 →
    ∀ X Y : ℝ, Tendsto (fun z : ℝ × ℝ × ℝ =>
      perturbed F C w m z.1 (z.1 * z.2.1,P.scale z.1 * z.2.2) / z.1^k)
      (𝓝[>] 0 ×ˢ 𝓝 (X,Y)) (𝓝 (P.a * moment w k X))
  second : ∀ (w : Fin (K+1) → ℝ) (m : ℝ) (C : ℝ × ℝ → ℝ), ContinuousAt C 0 →
    ∀ X Y : ℝ, Tendsto (fun z : ℝ × ℝ × ℝ =>
      perturbed B C w m z.1 (z.1 * z.2.1,P.scale z.1 * z.2.2) / P.height z.1)
      (𝓝[>] 0 ×ˢ 𝓝 (X,Y)) (𝓝 (P.b * moment w P.r X * Y^P.s))
  center : ∀ (w : Fin (K+1) → ℝ) (m : ℝ) (C : ℝ × ℝ → ℝ), ContinuousAt C 0 →
    ∀ X : ℝ, Tendsto (fun z : ℝ × ℝ =>
      perturbed B C w m z.1 (z.1 * z.2,0) / z.1^P.L)
      (𝓝[>] 0 ×ˢ 𝓝 X) (𝓝 (P.c * moment w P.L X + if P.L = K+1 then m * C 0 else 0))

end
end Max.Hypotheses.PolyMax.Germ
