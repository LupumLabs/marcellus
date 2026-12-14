import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope

/-! # Release from a stopped coordinate

Coefficients `a, b, c` of `x₁`, differentiable at a release point `x₀` where the momentum meets
the threshold, `s = B(x₀)` with `B = b/√a`. The root `R` of `F_u = s` vanishes at `x₀`.
Differentiating `(b + cR)² = s² (a + 2bR + cR²)`, which holds near `x₀`, gives
`R'(x₀) = (b a' - 2 a b')/(2(ac - b²)) = -B'(x₀)/F_uu(x₀, 0)`.
-/

open Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope

noncomputable section

theorem threshold_hasDerivAt {a b : ℝ → ℝ} {a' b' x : ℝ} (ha : HasDerivAt a a' x)
    (hb : HasDerivAt b b' x) (pos : 0 < a x) :
    HasDerivAt (fun y => threshold (a y) (b y))
      ((2 * a x * b' - b x * a') / (2 * a x * Real.sqrt (a x))) x := by
  have p := Real.sqrt_pos.2 pos
  have sa := Real.sq_sqrt pos.le
  refine (hb.div (ha.sqrt pos.ne') p.ne').congr_deriv ?_
  field_simp
  rw [sa]
  ring

theorem curvature_zero {a b c : ℝ} (pos : 0 < a) :
    curvature a b c 0 = (a * c - b ^ 2) / (a * Real.sqrt a) := by
  have sa := Real.sq_sqrt pos.le
  rw [curvature, length_zero, show Real.sqrt a ^ 3 = Real.sqrt a ^ 2 * Real.sqrt a by ring, sa]

theorem root_differentiableAt {a b c : ℝ → ℝ} {s x : ℝ} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) (ell : Elliptic (a x) (b x) (c x))
    (hs : s ^ 2 < c x) : DifferentiableAt ℝ (fun y => root (a y) (b y) (c y) s) x := by
  have hc0 := ell.c_pos
  have hD : a x * c x - b x ^ 2 ≠ 0 := by linarith [ell.det]
  have hσ : c x - s ^ 2 ≠ 0 := by linarith
  have hσ' : Real.sqrt (c x - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have h₁ := hb.neg.div hc hc0.ne'
  have h₂ := ((ha.mul hc).sub (hb.pow 2)).sqrt hD
  have h₃ := (hc.sub_const (s ^ 2)).sqrt hσ
  have h₄ := (h₂.const_mul s).div (hc.mul h₃) (mul_ne_zero hc0.ne' hσ')
  exact h₁.add h₄

/-- At a release point the root leaves zero with slope `(b a' - 2 a b')/(2(ac - b²))`. -/
theorem root_hasDerivAt_release {a b c : ℝ → ℝ} {a' b' c' s x : ℝ} (ha : HasDerivAt a a' x)
    (hb : HasDerivAt b b' x) (hc : HasDerivAt c c' x) (ell : Elliptic (a x) (b x) (c x))
    (hs : s ^ 2 < c x) (hb0 : b x ≠ 0) (release : s = threshold (a x) (b x)) :
    root (a x) (b x) (c x) s = 0 ∧
      HasDerivAt (fun y => root (a y) (b y) (c y) s)
        ((b x * a' - 2 * a x * b') / (2 * (a x * c x - b x ^ 2))) x := by
  set R := fun y => root (a y) (b y) (c y) s with hRdef
  have hR0 : R x = 0 := (ell.root_eq_zero_iff hs).2 release
  refine ⟨hR0, ?_⟩
  have hd := (root_differentiableAt ha.differentiableAt hb.differentiableAt hc.differentiableAt
    ell hs).hasDerivAt
  set R' := deriv R x
  -- The defining identity holds near `x`.
  have near : ∀ᶠ y in 𝓝 x, Elliptic (a y) (b y) (c y) ∧ s ^ 2 < c y := by
    have e₁ := continuousAt_const.eventually_lt ha.continuousAt ell.pos
    have e₂ := ((hb.continuousAt.pow 2).eventually_lt (ha.continuousAt.mul hc.continuousAt)
      ell.det)
    have e₃ := continuousAt_const.eventually_lt hc.continuousAt hs
    filter_upwards [e₁, e₂, e₃] with y h₁ h₂ h₃
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  have zero : (fun y => (b y + c y * R y) ^ 2 -
      s ^ 2 * (a y + 2 * b y * R y + c y * R y ^ 2)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [near] with y ⟨hy, hsy⟩
    have m := hy.momentum_root hsy
    have l := hy.length_pos (root (a y) (b y) (c y) s)
    have sq := hy.length_sq (root (a y) (b y) (c y) s)
    unfold momentum at m
    rw [div_eq_iff l.ne'] at m
    simp only [hRdef]
    rw [m, mul_pow, sq]
    unfold quad
    ring
  have hH := ((hb.add (hc.mul hd)).pow 2).sub
    (((ha.add ((hb.const_mul 2).mul hd)).add (hc.mul (hd.pow 2))).const_mul (s ^ 2))
  have E₀ := hH.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq zero)
  have hR0' : root (a x) (b x) (c x) s = 0 := hR0
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hR0', Nat.cast_ofNat] at E₀
  have E : 2 * b x * (b' + c x * R') - s ^ 2 * (a' + 2 * b x * R') = 0 := by
    linear_combination E₀
  have pa := ell.pos
  have S : s ^ 2 * a x = b x ^ 2 := by
    rw [release, threshold, div_pow, Real.sq_sqrt pa.le]
    field_simp
  have hD : a x * c x - b x ^ 2 ≠ 0 := by linarith [ell.det]
  have key : b x * (R' * (2 * (a x * c x - b x ^ 2)) - (b x * a' - 2 * a x * b')) = 0 := by
    linear_combination a x * E + (a' + 2 * b x * R') * S
  have key' := (mul_eq_zero.1 key).resolve_left hb0
  have val : (b x * a' - 2 * a x * b') / (2 * (a x * c x - b x ^ 2)) = R' := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hD)]
    linarith
  rw [val]
  exact hd

/-- The release slope is `-B'(x₀)/F_uu(x₀, 0)`. -/
theorem release_slope_eq {a b c a' b' : ℝ} (pos : 0 < a) :
    (b * a' - 2 * a * b') / (2 * (a * c - b ^ 2)) =
      -((2 * a * b' - b * a') / (2 * a * Real.sqrt a)) / curvature a b c 0 := by
  rw [curvature_zero pos]
  have p := Real.sqrt_pos.2 pos
  rcases eq_or_ne (a * c - b ^ 2) 0 with h | h
  · rw [h]
    simp
  · field_simp
    ring

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope
