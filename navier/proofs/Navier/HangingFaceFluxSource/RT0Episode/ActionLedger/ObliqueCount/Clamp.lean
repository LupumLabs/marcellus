import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope

/-! # Two-sided slope calibration

Progress `z`, slope `w = dy/dz ∈ [0, 1]`, length density `F(w) = √(a + 2bw + cw²)` for an
elliptic form. The landed one-sided theory (`StopCalibration.Slope`) supplies the tangent
inequality, the strict monotonicity of the momentum `F_w` and the root of `F_w = p` for
`p² < c`. Here both ends clamp. `F_w` maps `ℝ` into `(-√c, √c)`, so the root of the momentum
clamped into `[L, H]`, `L = F_w(0)`, `H = F_w(1)`, is the unique minimizer of `F - pw` on
`[0, 1]`: `0` for `p ≤ L`, `1` for `p ≥ H`, the interior root of `F_w = p` otherwise. It is
monotone in `p` and continuous in the coefficients and the momentum together. The gap `H - L`
is at most any bound on `F_ww` over `[0, 1]`; with `b ≥ 0` it is at most `c/√a`.
-/

open Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

open StopCalibration.Slope

noncomputable section

/-- The upper threshold `H = F_w(1)`. The lower one is the landed `threshold a b = F_w(0)`. -/
def upper (a b c : ℝ) : ℝ := momentum a b c 1

/-- The momentum clamped into `[L, H]`. -/
def clampMomentum (a b c p : ℝ) : ℝ := max (threshold a b) (min (upper a b c) p)

/-- The clamped slope: the root of `F_w` at the clamped momentum. -/
def clampSlope (a b c p : ℝ) : ℝ := root a b c (clampMomentum a b c p)

/-- `min_{0 ≤ w ≤ 1} (F(w) - pw)`, attained at `clampSlope`. -/
def clampCost (a b c p : ℝ) : ℝ := length a b c (clampSlope a b c p) - p * clampSlope a b c p

/-- The regime of a calibrated route at one progress value. -/
inductive Regime
  | lower
  | free
  | upper
  deriving DecidableEq

/-- The regime of a slope in `[0, 1]`: lower stop at `0`, upper stop at `1`, free between. -/
def Regime.ofSlope (w : ℝ) : Regime :=
  if w ≤ 0 then .lower else if 1 ≤ w then .upper else .free

/-- The regime read off the thresholds `L ≤ H` at the momentum `p`. -/
def Regime.ofThresholds (L H p : ℝ) : Regime :=
  if p ≤ L then .lower else if H ≤ p then .upper else .free

variable {a b c : ℝ}

theorem upper_eq : upper a b c = (b + c) / Real.sqrt (a + 2 * b + c) := by
  simp [upper, momentum, length, quad]

theorem threshold_eq : threshold a b = b / Real.sqrt a := rfl

theorem momentum_sq_lt (h : Elliptic a b c) (w : ℝ) : momentum a b c w ^ 2 < c := by
  have hc := h.c_pos
  have pF := h.length_pos w
  have sq := h.length_sq w
  have e : c * quad a b c w = (b + c * w) ^ 2 + (a * c - b ^ 2) := by
    unfold quad
    ring
  rw [momentum, div_pow, div_lt_iff₀ (by positivity), sq]
  nlinarith [h.det]

theorem root_momentum (h : Elliptic a b c) (w : ℝ) : root a b c (momentum a b c w) = w :=
  h.momentum_strictMono.injective (h.momentum_root (momentum_sq_lt h w))

theorem threshold_lt_upper (h : Elliptic a b c) : threshold a b < upper a b c := by
  rw [← momentum_zero]
  exact h.momentum_strictMono zero_lt_one

theorem threshold_le_clampMomentum (p : ℝ) : threshold a b ≤ clampMomentum a b c p :=
  le_max_left _ _

theorem clampMomentum_le_upper (h : Elliptic a b c) (p : ℝ) :
    clampMomentum a b c p ≤ upper a b c :=
  max_le (threshold_lt_upper h).le (min_le_left _ _)

theorem clampMomentum_sq_lt (h : Elliptic a b c) (p : ℝ) : clampMomentum a b c p ^ 2 < c := by
  have hL : threshold a b ^ 2 < c := by
    rw [← momentum_zero]
    exact momentum_sq_lt h 0
  have hH : upper a b c ^ 2 < c := momentum_sq_lt h 1
  have h₁ := threshold_le_clampMomentum (c := c) (a := a) (b := b) p
  have h₂ := clampMomentum_le_upper h p
  rcases le_total 0 (clampMomentum a b c p) with hq | hq
  · nlinarith
  · nlinarith

theorem momentum_clampSlope (h : Elliptic a b c) (p : ℝ) :
    momentum a b c (clampSlope a b c p) = clampMomentum a b c p :=
  h.momentum_root (clampMomentum_sq_lt h p)

theorem clampMomentum_of_le (h : Elliptic a b c) {p : ℝ} (hp : p ≤ threshold a b) :
    clampMomentum a b c p = threshold a b := by
  rw [clampMomentum, min_eq_right (hp.trans (threshold_lt_upper h).le), max_eq_left hp]

theorem clampMomentum_of_ge (h : Elliptic a b c) {p : ℝ} (hp : upper a b c ≤ p) :
    clampMomentum a b c p = upper a b c := by
  rw [clampMomentum, min_eq_left hp, max_eq_right (threshold_lt_upper h).le]

theorem clampMomentum_of_mem {p : ℝ} (h₁ : threshold a b ≤ p) (h₂ : p ≤ upper a b c) :
    clampMomentum a b c p = p := by
  rw [clampMomentum, min_eq_right h₂, max_eq_right h₁]

/-- The clamped slope lies in `[0, 1]`. -/
theorem clampSlope_mem (h : Elliptic a b c) (p : ℝ) : clampSlope a b c p ∈ Icc (0 : ℝ) 1 := by
  have m := momentum_clampSlope h p
  constructor
  · rw [← h.momentum_strictMono.le_iff_le, m, momentum_zero]
    exact threshold_le_clampMomentum p
  · rw [← h.momentum_strictMono.le_iff_le, m]
    exact clampMomentum_le_upper h p

theorem clampSlope_eq_zero_iff (h : Elliptic a b c) {p : ℝ} :
    clampSlope a b c p = 0 ↔ p ≤ threshold a b := by
  rw [← h.momentum_strictMono.injective.eq_iff, momentum_clampSlope h, momentum_zero]
  constructor
  · intro e
    have hm : min (upper a b c) p ≤ threshold a b := e ▸ le_max_right _ _
    rcases min_le_iff.1 hm with h' | h'
    · exact absurd h' (not_le.2 (threshold_lt_upper h))
    · exact h'
  · exact clampMomentum_of_le h

theorem clampSlope_eq_one_iff (h : Elliptic a b c) {p : ℝ} :
    clampSlope a b c p = 1 ↔ upper a b c ≤ p := by
  rw [← h.momentum_strictMono.injective.eq_iff, momentum_clampSlope h]
  constructor
  · intro e
    by_contra hp
    push Not at hp
    have lt : clampMomentum a b c p < upper a b c := by
      rw [clampMomentum, min_eq_right hp.le]
      exact max_lt (threshold_lt_upper h) hp
    exact lt.ne e
  · exact clampMomentum_of_ge h

theorem clampSlope_of_le (h : Elliptic a b c) {p : ℝ} (hp : p ≤ threshold a b) :
    clampSlope a b c p = 0 :=
  (clampSlope_eq_zero_iff h).2 hp

theorem clampSlope_of_ge (h : Elliptic a b c) {p : ℝ} (hp : upper a b c ≤ p) :
    clampSlope a b c p = 1 :=
  (clampSlope_eq_one_iff h).2 hp

/-- Strictly between the thresholds the clamped slope is interior and solves `F_w = p`. -/
theorem clampSlope_interior (h : Elliptic a b c) {p : ℝ} (h₁ : threshold a b < p)
    (h₂ : p < upper a b c) :
    clampSlope a b c p ∈ Ioo (0 : ℝ) 1 ∧ momentum a b c (clampSlope a b c p) = p := by
  have m : momentum a b c (clampSlope a b c p) = p := by
    rw [momentum_clampSlope h, clampMomentum_of_mem h₁.le h₂.le]
  have mem := clampSlope_mem h p
  refine ⟨⟨lt_of_le_of_ne mem.1 fun e => ?_, lt_of_le_of_ne mem.2 fun e => ?_⟩, m⟩
  · exact (not_le.2 h₁) ((clampSlope_eq_zero_iff h).1 e.symm)
  · exact (not_le.2 h₂) ((clampSlope_eq_one_iff h).1 e)

theorem clampSlope_mem_Ioo_iff (h : Elliptic a b c) {p : ℝ} :
    clampSlope a b c p ∈ Ioo (0 : ℝ) 1 ↔ threshold a b < p ∧ p < upper a b c := by
  constructor
  · intro hw
    refine ⟨not_le.1 fun hp => ?_, not_le.1 fun hp => ?_⟩
    · exact hw.1.ne' (clampSlope_of_le h hp)
    · exact hw.2.ne (clampSlope_of_ge h hp)
  · exact fun hp => (clampSlope_interior h hp.1 hp.2).1

theorem regime_clampSlope (h : Elliptic a b c) (p : ℝ) :
    Regime.ofSlope (clampSlope a b c p) =
      Regime.ofThresholds (threshold a b) (upper a b c) p := by
  unfold Regime.ofThresholds
  split_ifs with h₁ h₂
  · rw [clampSlope_of_le h h₁, Regime.ofSlope, if_pos le_rfl]
  · rw [clampSlope_of_ge h h₂, Regime.ofSlope, if_neg (by norm_num), if_pos le_rfl]
  · obtain ⟨⟨w0, w1⟩, -⟩ := clampSlope_interior h (not_le.1 h₁) (not_le.1 h₂)
    rw [Regime.ofSlope, if_neg (not_le.2 w0), if_neg (not_le.2 w1)]

/-! ## The support inequality -/

/-- Support inequality: `F(w) ≥ φ_p + pw` on `[0, 1]`, strict off the clamped slope. -/
theorem support_lt (h : Elliptic a b c) {p w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hne : w ≠ clampSlope a b c p) : clampCost a b c p + p * w < length a b c w := by
  set u := clampSlope a b c p with hu
  have t := h.tangent_lt hne
  rw [momentum_clampSlope h] at t
  have key : 0 ≤ (w - u) * (clampMomentum a b c p - p) := by
    rcases le_or_gt p (threshold a b) with h₁ | h₁
    · rw [hu, clampSlope_of_le h h₁, clampMomentum_of_le h h₁]
      exact mul_nonneg (by linarith [hw.1]) (by linarith)
    rcases le_or_gt (upper a b c) p with h₂ | h₂
    · rw [hu, clampSlope_of_ge h h₂, clampMomentum_of_ge h h₂]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hw.2]) (by linarith)
    · rw [clampMomentum_of_mem h₁.le h₂.le, sub_self, mul_zero]
  unfold clampCost
  rw [← hu]
  nlinarith [key]

theorem support_le (h : Elliptic a b c) {p w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    clampCost a b c p + p * w ≤ length a b c w := by
  rcases eq_or_ne w (clampSlope a b c p) with e | e
  · rw [e, clampCost]
    ring_nf
    rfl
  · exact (support_lt h hw e).le

/-- `clampCost` is the least value of `F - pw` on `[0, 1]`. -/
theorem clampCost_isLeast (h : Elliptic a b c) (p : ℝ) :
    IsLeast ((fun w => length a b c w - p * w) '' Icc 0 1) (clampCost a b c p) :=
  ⟨⟨clampSlope a b c p, clampSlope_mem h p, rfl⟩, by
    rintro _ ⟨w, hw, rfl⟩
    have := support_le (p := p) h hw
    simp only
    linarith⟩

/-- The minimizer of `F - pw` on `[0, 1]` is unique. -/
theorem clampSlope_unique (h : Elliptic a b c) {p w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ v ∈ Icc (0 : ℝ) 1, length a b c w - p * w ≤ length a b c v - p * v) :
    w = clampSlope a b c p := by
  by_contra hne
  have lt := support_lt h hw hne
  have le := hmin _ (clampSlope_mem h p)
  unfold clampCost at lt
  linarith

/-! ## Monotonicity and continuity -/

theorem root_strictMonoOn (h : Elliptic a b c) : StrictMonoOn (root a b c) {s | s ^ 2 < c} := by
  intro s hs t ht hst
  by_contra hle
  push Not at hle
  have := h.momentum_strictMono.monotone hle
  rw [h.momentum_root hs, h.momentum_root ht] at this
  linarith

/-- The clamped slope is monotone in the momentum. -/
theorem clampSlope_monotone (h : Elliptic a b c) : Monotone (clampSlope a b c) := by
  intro p q hpq
  exact (root_strictMonoOn h).monotoneOn (clampMomentum_sq_lt h p) (clampMomentum_sq_lt h q)
    (max_le_max le_rfl (min_le_min le_rfl hpq))

theorem threshold_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} {a b : X → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (pos : ∀ x ∈ s, 0 < a x) :
    ContinuousOn (fun x => threshold (a x) (b x)) s :=
  hb.div (Real.continuous_sqrt.comp_continuousOn ha) fun x hx =>
    (Real.sqrt_pos.2 (pos x hx)).ne'

theorem upper_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} {a b c : X → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (h : ∀ x ∈ s, Elliptic (a x) (b x) (c x)) :
    ContinuousOn (fun x => upper (a x) (b x) (c x)) s := by
  show ContinuousOn (fun x => (b x + c x * 1) / Real.sqrt (a x + 2 * b x * 1 + c x * 1 ^ 2)) s
  exact (hb.add (hc.mul continuousOn_const)).div (Real.continuous_sqrt.comp_continuousOn
    ((ha.add ((continuousOn_const.mul hb).mul continuousOn_const)).add
      (hc.mul continuousOn_const))) fun x hx => ((h x hx).length_pos 1).ne'

/-- Joint continuity of the clamped slope in the coefficients and the momentum. -/
theorem clampSlope_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} {a b c p : X → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (hp : ContinuousOn p s) (h : ∀ x ∈ s, Elliptic (a x) (b x) (c x)) :
    ContinuousOn (fun x => clampSlope (a x) (b x) (c x) (p x)) s := by
  have hq : ContinuousOn (fun x => clampMomentum (a x) (b x) (c x) (p x)) s :=
    ContinuousOn.sup (threshold_continuousOn ha hb fun x hx => (h x hx).pos)
      (ContinuousOn.inf (upper_continuousOn ha hb hc h) hp)
  have c0 (x : X) (hx : x ∈ s) : c x ≠ 0 := (h x hx).c_pos.ne'
  have σ0 (x : X) (hx : x ∈ s) :
      Real.sqrt (c x - clampMomentum (a x) (b x) (c x) (p x) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith [clampMomentum_sq_lt (h x hx) (p x)])).ne'
  show ContinuousOn (fun x => -b x / c x + clampMomentum (a x) (b x) (c x) (p x) *
    Real.sqrt (a x * c x - b x ^ 2) /
      (c x * Real.sqrt (c x - clampMomentum (a x) (b x) (c x) (p x) ^ 2))) s
  exact (hb.neg.div hc c0).add ((hq.mul (Real.continuous_sqrt.comp_continuousOn
    ((ha.mul hc).sub (hb.pow 2)))).div (hc.mul (Real.continuous_sqrt.comp_continuousOn
      (hc.sub (hq.pow 2)))) fun x hx => mul_ne_zero (c0 x hx) (σ0 x hx))

/-- The clamped slope is continuous in the momentum. -/
theorem clampSlope_continuous (h : Elliptic a b c) : Continuous (clampSlope a b c) := by
  rw [← continuousOn_univ]
  exact clampSlope_continuousOn (a := fun _ : ℝ => a) (b := fun _ => b) (c := fun _ => c)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_id fun _ _ => h

/-- X1, pointwise. For an elliptic form and any momentum `p`, with `F(w) = √(a + 2bw + cw²)`,
`L = F_w(0)` and `H = F_w(1)`: `L < H`; the clamped slope is the unique minimizer of `F - pw`
on `[0, 1]` (strict support inequality); it is `0` for `p ≤ L`, `1` for `p ≥ H`, the interior
root of `F_w = p` between; and it is monotone and continuous in `p`. -/
theorem two_sided_calibration {a b c : ℝ} (pos : 0 < a) (det : b ^ 2 < a * c) (p : ℝ) :
    b / Real.sqrt a < (b + c) / Real.sqrt (a + 2 * b + c) ∧
      clampSlope a b c p ∈ Icc (0 : ℝ) 1 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, v ≠ clampSlope a b c p →
        Real.sqrt (a + 2 * b * clampSlope a b c p + c * clampSlope a b c p ^ 2) -
            p * clampSlope a b c p < Real.sqrt (a + 2 * b * v + c * v ^ 2) - p * v) ∧
      (p ≤ b / Real.sqrt a → clampSlope a b c p = 0) ∧
      ((b + c) / Real.sqrt (a + 2 * b + c) ≤ p → clampSlope a b c p = 1) ∧
      (b / Real.sqrt a < p → p < (b + c) / Real.sqrt (a + 2 * b + c) →
        clampSlope a b c p ∈ Ioo (0 : ℝ) 1 ∧
          (b + c * clampSlope a b c p) /
            Real.sqrt (a + 2 * b * clampSlope a b c p + c * clampSlope a b c p ^ 2) = p) ∧
      Monotone (clampSlope a b c) ∧ Continuous (clampSlope a b c) := by
  have h : Elliptic a b c := ⟨pos, det⟩
  rw [← threshold_eq, ← upper_eq]
  refine ⟨threshold_lt_upper h, clampSlope_mem h p, fun v hv hne => ?_, clampSlope_of_le h,
    clampSlope_of_ge h, fun h₁ h₂ => clampSlope_interior h h₁ h₂, clampSlope_monotone h,
    clampSlope_continuous h⟩
  have := support_lt h hv hne
  unfold clampCost at this
  change length a b c _ - _ < length a b c v - _
  linarith

/-! ## Comparisons with a quotient by a square root -/

theorem lt_div_sqrt_iff {X Y c : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hc : 0 ≤ c) :
    c < Y / Real.sqrt X ↔ c ^ 2 * X < Y ^ 2 := by
  have hs := Real.sqrt_pos.2 hX
  rw [lt_div_iff₀ hs, ← pow_lt_pow_iff_left₀ (by positivity) hY two_ne_zero, mul_pow,
    Real.sq_sqrt hX.le]

theorem div_sqrt_lt_iff {X Y c : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hc : 0 ≤ c) :
    Y / Real.sqrt X < c ↔ Y ^ 2 < c ^ 2 * X := by
  have hs := Real.sqrt_pos.2 hX
  rw [div_lt_iff₀ hs, ← pow_lt_pow_iff_left₀ hY (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt hX.le]

/-! ## The gap between the thresholds (X7) -/

/-- `F_ww ≤ c/F`: `c F² = (b + cw)² + (ac - b²)`. -/
theorem curvature_le (h : Elliptic a b c) (w : ℝ) :
    curvature a b c w ≤ c / length a b c w := by
  have pF := h.length_pos w
  have sq := h.length_sq w
  have e : c * quad a b c w = (b + c * w) ^ 2 + (a * c - b ^ 2) := by
    unfold quad
    ring
  unfold curvature
  rw [div_le_div_iff₀ (by positivity) pF]
  have cube : length a b c w ^ 3 = length a b c w * quad a b c w := by
    rw [← sq]
    ring
  rw [cube]
  nlinarith [mul_nonneg pF.le (sq_nonneg (b + c * w))]

/-- X7: `H - L` is at most any bound on `F_ww` over `[0, 1]` (mean value theorem). -/
theorem upper_sub_threshold_le (h : Elliptic a b c) {M : ℝ}
    (hM : ∀ w ∈ Icc (0 : ℝ) 1, curvature a b c w ≤ M) : upper a b c - threshold a b ≤ M := by
  have cont : Continuous (momentum a b c) :=
    continuous_iff_continuousAt.2 fun x => (h.momentum_hasDerivAt x).continuousAt
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (momentum a b c) (curvature a b c)
    zero_lt_one cont.continuousOn fun x _ => h.momentum_hasDerivAt x
  have bound := hM ξ (Ioo_subset_Icc_self hξ)
  rw [e, sub_zero, div_one, momentum_zero] at bound
  exact bound

/-- X7 with `b ≥ 0`: `F ≥ √a` on `[0, 1]`, so `0 < H - L ≤ c/√a`. -/
theorem upper_sub_threshold_le_of_nonneg (h : Elliptic a b c) (hb : 0 ≤ b) :
    0 < upper a b c - threshold a b ∧ upper a b c - threshold a b ≤ c / Real.sqrt a := by
  refine ⟨sub_pos.2 (threshold_lt_upper h), upper_sub_threshold_le h fun w hw => ?_⟩
  refine (curvature_le h w).trans ?_
  refine div_le_div_of_nonneg_left h.c_pos.le (Real.sqrt_pos.2 h.pos) ?_
  refine Real.sqrt_le_sqrt ?_
  unfold quad
  nlinarith [hw.1, h.c_pos, mul_nonneg hb hw.1]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
