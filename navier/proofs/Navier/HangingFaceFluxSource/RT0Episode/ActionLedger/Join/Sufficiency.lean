import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Momentum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-! # When the clamped momentum certifies minimality (J6)

* `graphMinimal_of_clampedMomentum`: let `y` be admissible in `W` on `[a, b]` with a clamped
  momentum `q`, and `(y, w) ↦ F (s, y) w` differentiable at `(y s, y' s)` and convex
  on `{x | (s, x) ∈ W} ×ˢ [0, 1]` for `s ∈ (a, b)`. Then `y` is graph-minimal. For a competitor
  `Y` the tangent inequality and the clamp rule give, almost everywhere,
  `F(Y, Y') - F(y, y') ≥ F_y (Y - y) + F_w (Y' - y') ≥ q' (Y - y) + q (Y' - y')`, the
  derivative of `q̃ (Y - y)` with `q̃` a Lipschitz extension of `q`; that product is absolutely
  continuous and vanishes at both ends. On the graph class the step Stability leaves open
  (identifying the integrated first variation with the derivative of the action) is not
  needed: the tangent inequality is integrated against the momentum directly.
* `stationary_not_minimal`: joint convexity cannot be weakened to convexity in the slope. For
  `F (x, w) = (w - 1/2)² - 20 (x₂ - x₁/2)²`, convex in `w`, the line `y = s/2` on `[0, 1]` has
  the clamped momentum `q = 0` and is not graph-minimal in the plane: the competitor
  `s/2 + s(1 - s)/4` has action `-1/48 < 0`.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open JunctionCount (slopeDeriv stateDeriv ClampedMomentum)

/-- The derivative of `(y, w) ↦ f y w` along `(d, d')` from its partial derivatives. -/
theorem fderiv_pair_apply {f : ℝ → ℝ → ℝ} {y w : ℝ}
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (y, w)) (d d' : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (y, w) (d, d') =
      d * deriv (fun y' => f y' w) y + d' * deriv (f y) w := by
  have l1 : HasDerivAt (fun t : ℝ => ((t, w) : ℝ × ℝ)) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y w)
  have l2 : HasDerivAt (fun t : ℝ => ((y, t) : ℝ × ℝ)) (0, 1) w :=
    (hasDerivAt_const w y).prodMk (hasDerivAt_id w)
  have h1 : HasDerivAt (fun y' => f y' w) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (y, w) (1, 0))
      y := by have := h.hasFDerivAt.comp_hasDerivAt y l1; exact this
  have h2 : HasDerivAt (f y) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (y, w) (0, 1)) w := by
    have := h.hasFDerivAt.comp_hasDerivAt w l2; exact this
  have e : ((d, d') : ℝ × ℝ) = d • ((1 : ℝ), (0 : ℝ)) + d' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1.deriv, h2.deriv]

/-- Tangent inequality of a convex function on a convex set at a point of differentiability. -/
theorem tangent_le_of_convexOn {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hf : ConvexOn ℝ D f)
    {p₀ p₁ : ℝ × ℝ} (h₀ : p₀ ∈ D) (h₁ : p₁ ∈ D) (hd : DifferentiableAt ℝ f p₀) :
    f p₀ + fderiv ℝ f p₀ (p₁ - p₀) ≤ f p₁ := by
  set Δ := p₁ - p₀
  set φ : ℝ → ℝ := fun θ => f (p₀ + θ • Δ)
  have seg : ∀ θ ∈ Icc (0 : ℝ) 1, p₀ + θ • Δ ∈ D := by
    intro θ hθ
    have := hf.1 h₀ h₁ (by linarith [hθ.2] : (0 : ℝ) ≤ 1 - θ) hθ.1 (by ring)
    convert this using 1
    ext <;> simp [Δ] <;> ring
  have conv : ConvexOn ℝ (Icc 0 1) φ := by
    refine ⟨convex_Icc 0 1, fun θ₁ h₁ θ₂ h₂ a b ha hb hab => ?_⟩
    have e : p₀ + (a • θ₁ + b • θ₂) • Δ = a • (p₀ + θ₁ • Δ) + b • (p₀ + θ₂ • Δ) := by
      ext
      · simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]
        linear_combination (-p₀.1) * hab
      · simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]
        linear_combination (-p₀.2) * hab
    simp only [φ]
    rw [e]
    exact hf.2 (seg θ₁ h₁) (seg θ₂ h₂) ha hb hab
  have hl : HasDerivAt (fun θ : ℝ => p₀ + θ • Δ) Δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add p₀
  have hd' : HasFDerivAt f (fderiv ℝ f p₀) (p₀ + (0 : ℝ) • Δ) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have hφ : HasDerivWithinAt φ (fderiv ℝ f p₀ Δ) (Icc 0 1) 0 :=
    (hd'.comp_hasDerivAt (0 : ℝ) hl).hasDerivWithinAt
  have := Threshold.convex_tangent_le conv ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hφ
  simp only [φ, zero_smul, add_zero, one_smul, sub_zero, mul_one, Δ, add_sub_cancel] at this
  exact this

/-- **J6.** A clamped momentum certifies minimality under joint convexity. Hypotheses:
`y` admissible in `W` on `[a, b]`, `ClampedMomentum F a b y`, and for `s ∈ (a, b)`
the map `(y, w) ↦ F (s, y) w` differentiable at `(y s, deriv y s)` and convex on
`{x | (s, x) ∈ W} ×ˢ Icc 0 1`. -/
theorem graphMinimal_of_clampedMomentum {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {a b : ℝ}
    {y : ℝ → ℝ} (hadm : GraphAdmissible F W a b y) (hq : ClampedMomentum F a b y)
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => F (s, p.1) p.2) (y s, deriv y s))
    (hconv : ∀ s ∈ Ioo a b, ConvexOn ℝ ({x | (s, x) ∈ W} ×ˢ Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ => F (s, p.1) p.2)) :
    GraphMinimal F W a b y := by
  refine ⟨hadm, fun Y hY hYa hYb => ?_⟩
  have hab : a ≤ b := hadm.ordered
  obtain ⟨hreg, q, ⟨Kq, hKq⟩, hqd, hcl⟩ := hq
  obtain ⟨g, hg, hgq⟩ := hKq.extend_real
  obtain ⟨KY, hKY⟩ := hY.lipschitz
  obtain ⟨Ky, hKy⟩ := hadm.lipschitz
  have uI : uIcc a b = Icc a b := uIcc_of_le hab
  have acY : AbsolutelyContinuousOnInterval Y a b := by
    rw [← uI] at hKY; exact hKY.absolutelyContinuousOnInterval
  have acy : AbsolutelyContinuousOnInterval y a b := by
    rw [← uI] at hKy; exact hKy.absolutelyContinuousOnInterval
  have acg : AbsolutelyContinuousOnInterval g a b :=
    (hg.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  set P : ℝ → ℝ := fun s => g s * (Y s - y s) with hP
  have acP : AbsolutelyContinuousOnInterval P a b := acg.fun_mul (acY.fun_sub acy)
  have ftc := acP.integral_deriv_eq_sub
  have Pa : P a = 0 := by simp only [P, hYa, sub_self, mul_zero]
  have Pb : P b = 0 := by simp only [P, hYb, sub_self, mul_zero]
  rw [Pa, Pb, sub_zero] at ftc
  -- Pointwise comparison at almost every point.
  have point : ∀ᵐ s ∂volume.restrict (Icc a b),
      deriv P s ≤ F (s, Y s) (deriv Y s) - F (s, y s) (deriv y s) := by
    have sY := hY.slope
    rw [ae_restrict_iff' measurableSet_Ioo] at sY hqd
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [sY, hqd, acY.ae_differentiableAt, (volume : Measure ℝ).ae_ne a,
      (volume : Measure ℝ).ae_ne b] with s h1 h2 h3 h4 h5 hs
    have hs' : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 (Ne.symm h4), lt_of_le_of_ne hs.2 h5⟩
    obtain ⟨-, hqs⟩ := h2 hs'
    have hYd : HasDerivAt Y (deriv Y s) s := (h3 (by rw [uI]; exact hs)).hasDerivAt
    have hyd : HasDerivAt y (deriv y s) s := (hreg s hs').1.hasDerivAt
    have hgs : HasDerivAt g (stateDeriv F (s, y s) (deriv y s)) s := by
      refine hqs.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht
      exact (hgq ht).symm
    have hPd : HasDerivAt P (stateDeriv F (s, y s) (deriv y s) * (Y s - y s) +
        g s * (deriv Y s - deriv y s)) s := hgs.mul (hYd.sub hyd)
    rw [hPd.deriv, ← hgq hs']
    -- Tangent inequality.
    have m₀ : (y s, deriv y s) ∈ {x | (s, x) ∈ W} ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hadm.mem s hs, (hreg s hs').2.1⟩
    have m₁ : (Y s, deriv Y s) ∈ {x | (s, x) ∈ W} ×ˢ Icc (0 : ℝ) 1 := ⟨hY.mem s hs, h1 hs'⟩
    have tan := tangent_le_of_convexOn (hconv s hs') m₀ m₁ (hdiff s hs')
    simp only [Prod.mk_sub_mk] at tan
    rw [fderiv_pair_apply (f := fun y w => F (s, y) w) (hdiff s hs')] at tan
    have e1 : deriv (fun y' => F (s, y') (deriv y s)) (y s) = stateDeriv F (s, y s) (deriv y s) :=
      rfl
    have e2 : deriv (F (s, y s)) (deriv y s) = slopeDeriv F (s, y s) (deriv y s) := rfl
    rw [e1, e2] at tan
    -- The clamp rule.
    have clamp : q s * (deriv Y s - deriv y s) ≤
        slopeDeriv F (s, y s) (deriv y s) * (deriv Y s - deriv y s) := by
      obtain ⟨-, -, cm, c0, c1⟩ := hcl s hs'
      have w01 := (hreg s hs').2.1
      have Y01 := h1 hs'
      rcases w01.1.lt_or_eq with hp | he
      · rcases w01.2.lt_or_eq with hl | he1
        · rw [cm hp hl]
        · have := c1 he1
          rw [he1]
          nlinarith [Y01.2]
      · have := c0 he.symm
        rw [← he]
        nlinarith [Y01.1]
    linarith
  have ineq := intervalIntegral.integral_mono_ae_restrict hab acP.intervalIntegrable_deriv
    (hY.finite.sub hadm.finite) point
  rw [ftc, intervalIntegral.integral_sub hY.finite hadm.finite] at ineq
  simp only [graphAction]
  linarith

/-! ## A stationary route that is not a minimizer -/

/-- `F (x, w) = (w - 1/2)² - 20 (x₂ - x₁/2)²`: convex in `w`, concave in the ordinate. -/
noncomputable def oscillator (x : ℝ × ℝ) (w : ℝ) : ℝ := (w - 1 / 2) ^ 2 - 20 * (x.2 - x.1 / 2) ^ 2

/-- The bowed competitor `s/2 + s (1 - s)/4`. -/
noncomputable def bowed (s : ℝ) : ℝ := s / 2 + s * (1 - s) / 4

theorem oscillator_slope (x : ℝ × ℝ) (w : ℝ) :
    HasDerivAt (oscillator x) (2 * (w - 1 / 2)) w := by
  have h := (((hasDerivAt_id' w).sub_const (1 / 2)).pow 2).sub_const (20 * (x.2 - x.1 / 2) ^ 2)
  refine h.congr_deriv ?_
  norm_num

theorem oscillator_state (s y w : ℝ) :
    HasDerivAt (fun y' => oscillator (s, y') w) (-(20 * (2 * (y - s / 2)))) y := by
  have h1 : HasDerivAt (fun y' : ℝ => y' - s / 2) 1 y := (hasDerivAt_id' y).sub_const _
  have h2 : HasDerivAt (fun y' : ℝ => (w - 1 / 2) ^ 2 - 20 * ((y' - s / 2) * (y' - s / 2)))
      (0 - 20 * (1 * (y - s / 2) + (y - s / 2) * 1)) y :=
    (hasDerivAt_const y _).sub ((h1.mul h1).const_mul 20)
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [oscillator]
  ring

theorem bowed_hasDerivAt (s : ℝ) : HasDerivAt bowed (3 / 4 - s / 2) s := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub 1
  have h2 : HasDerivAt (fun u : ℝ => u / 2 + u * (1 - u) / 4)
      (1 / 2 + (1 * (1 - s) + s * (-1)) / 4) s :=
    ((hasDerivAt_id' s).div_const 2).add (((hasDerivAt_id' s).mul h1).div_const 4)
  exact h2.congr_deriv (by ring)

theorem halfLine_admissible : GraphAdmissible oscillator univ 0 1 halfLine := by
  have dy : ∀ s, deriv halfLine s = 1 / 2 := fun s => (halfLine_hasDerivAt s).deriv
  refine ⟨⟨Real.toNNReal (1 / 2), ?_⟩, ae_of_all _ fun s => by rw [dy]; norm_num,
    fun _ _ => trivial, ?_, zero_le_one⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by norm_num)]
    simp only [halfLine]
    rw [show s / 2 - t / 2 = 1 / 2 * (s - t) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · simp only [dy, oscillator, halfLine]
    exact (by fun_prop : Continuous fun s : ℝ => (1 / 2 - 1 / 2 : ℝ) ^ 2 - 20 * (s / 2 - s / 2) ^ 2)
      |>.intervalIntegrable _ _

theorem bowed_admissible : GraphAdmissible oscillator univ 0 1 bowed := by
  have dY : ∀ s, deriv bowed s = 3 / 4 - s / 2 := fun s => (bowed_hasDerivAt s).deriv
  refine ⟨⟨1, ?_⟩, ?_, fun _ _ => trivial, ?_, zero_le_one⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have e : bowed s - bowed t = (s - t) * (3 / 4 - (s + t) / 4) := by simp only [bowed]; ring
    rw [e, abs_mul]
    have : |3 / 4 - (s + t) / 4| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    nlinarith [abs_nonneg (s - t)]
  · rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun s hs => by
      rw [dY]; constructor <;> linarith [hs.1, hs.2]
  · simp only [dY, oscillator, bowed]
    exact (by fun_prop : Continuous fun s : ℝ =>
      (3 / 4 - s / 2 - 1 / 2) ^ 2 - 20 * (s / 2 + s * (1 - s) / 4 - s / 2) ^ 2)
      |>.intervalIntegrable _ _

theorem halfLine_action : graphAction oscillator 0 1 halfLine = 0 := by
  simp only [graphAction, (halfLine_hasDerivAt _).deriv, oscillator, halfLine]
  norm_num

theorem bowed_action : graphAction oscillator 0 1 bowed = -1 / 48 := by
  set P : ℝ → ℝ := fun s => s / 16 - s ^ 2 / 8 - s ^ 3 / 3 + 5 / 8 * s ^ 4 - s ^ 5 / 4
  have hP : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt P
      (oscillator (s, bowed s) (deriv bowed s)) s := by
    intro s _
    rw [(bowed_hasDerivAt s).deriv]
    have h := (((((hasDerivAt_id' s).div_const 16).sub ((hasDerivAt_pow 2 s).div_const 8)).sub
      ((hasDerivAt_pow 3 s).div_const 3)).add ((hasDerivAt_pow 4 s).const_mul (5 / 8))).sub
      ((hasDerivAt_pow 5 s).div_const 4)
    refine h.congr_deriv ?_
    simp only [oscillator, bowed]
    norm_num
    ring
  rw [graphAction, intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    bowed_admissible.finite]
  norm_num [P]

/-- **J6, refutation without joint convexity.** For `F (x, w) = (w - 1/2)² - 20 (x₂ - x₁/2)²`,
`C¹` and convex in the slope, the line `y = s/2` has a clamped momentum on `(0, 1)` but is not
graph-minimal in the plane: `s/2 + s (1 - s)/4` is an admissible competitor with the same ends
and action `-1/48`, below the action `0` of the line. -/
theorem stationary_not_minimal :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => oscillator (p.1, p.2.1) p.2.2) ∧
    (∀ x, ConvexOn ℝ univ (oscillator x)) ∧ ClampedMomentum oscillator 0 1 halfLine ∧
    GraphAdmissible oscillator univ 0 1 bowed ∧ bowed 0 = halfLine 0 ∧ bowed 1 = halfLine 1 ∧
    graphAction oscillator 0 1 halfLine = 0 ∧ graphAction oscillator 0 1 bowed = -1 / 48 ∧
    ¬ GraphMinimal oscillator univ 0 1 halfLine := by
  have dy : ∀ s, deriv halfLine s = 1 / 2 := fun s => (halfLine_hasDerivAt s).deriv
  refine ⟨by unfold oscillator; fun_prop, fun x => ⟨convex_univ, fun u _ v _ α β hα hβ hαβ => ?_⟩,
    ⟨fun s _ => ⟨(halfLine_hasDerivAt s).differentiableAt, by rw [dy]; norm_num,
      (oscillator_slope _ _).differentiableAt, (oscillator_slope _ _).differentiableAt,
      (oscillator_slope _ _).differentiableAt⟩, fun _ => 0, ⟨0, ?_⟩, ?_, fun s _ => ?_⟩,
    bowed_admissible, by simp [bowed, halfLine], by simp [bowed, halfLine], halfLine_action,
    bowed_action, fun h => ?_⟩
  · simp only [oscillator, smul_eq_mul]
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    nlinarith [mul_nonneg hα hβ, sq_nonneg (u - v)]
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  · refine ae_of_all _ fun s => ⟨(oscillator_state _ _ _).differentiableAt, ?_⟩
    have e : stateDeriv oscillator (s, halfLine s) (deriv halfLine s) = 0 := by
      rw [stateDeriv, (oscillator_state _ _ _).deriv]
      simp [halfLine]
    rw [e]
    exact hasDerivAt_const s 0
  · have e : ∀ w, slopeDeriv oscillator (s, halfLine s) w = 2 * (w - 1 / 2) := fun w =>
      (oscillator_slope _ w).deriv
    simp only [e, dy]
    norm_num
  · have := h.minimal bowed bowed_admissible (by simp [bowed, halfLine])
      (by simp [bowed, halfLine])
    rw [halfLine_action, bowed_action] at this
    norm_num at this

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
