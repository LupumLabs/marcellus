import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Continuation
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope

/-! # The sign convention on an exact family: straight chords of a constant metric

For a constant metric `G = [[p, q], [q, r]]`, `p > 0`, `q² < pr`, the length density in progress
coordinates is `F(w) = √(v(w)ᵀ G v(w))`, `v(w) = (1 - w, w)`; it is `Slope.length` of the form
`p + 2(q - p)w + (p - 2q + r)w²`, whose determinant is `pr - q²`. So `F_ww = (pr - q²)/F³ > 0`
and the report's residual `R_g = F_y - F_ws - F_wy g' - F_ww g''` is `-F_ww(g') g''`: it is
positive exactly where `g'' < 0`.

Minimizing chords of a constant metric are straight segments: the segment has least length
among `C¹` graphs with its ends (`segment_le`), and a graph no longer than it is it
(`segment_unique`), by the strict tangent inequality of `F`. The chord family
`z_d = segment - g` meets every hypothesis of `comparison` on an arc with `g'' < 0`, and the
conclusion reads: the chord lies strictly below the arc, starts with a slope below `g'(a)` and
ends with a slope above `g'(d)`. This is the report's `R_g > 0` case, so its sign convention is
consistent (`chord_below_of_residual_pos`).
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Set Filter Topology
open StopCalibration.Slope (length momentum curvature Elliptic)

/-- The report's Euler residual of the arc `s ↦ (s, g s)` with slope `g'` and second derivative
`g''`, for an integrand `F s y w`, partial derivatives by `deriv`:
`R_g = F_y - F_ws - F_wy g' - F_ww g''`, all evaluated at `(s, g s, g' s)`. -/
noncomputable def residual (F : ℝ → ℝ → ℝ → ℝ) (g g' g'' : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (fun η => F s η (g' s)) (g s)
    - deriv (fun σ => deriv (fun ω => F σ (g s) ω) (g' s)) s
    - deriv (fun η => deriv (fun ω => F s η ω) (g' s)) (g s) * g' s
    - deriv (fun ω' => deriv (fun ω => F s (g s) ω) ω') (g' s) * g'' s

/-- `F_w` of the form density. -/
theorem length_hasDerivAt {a b c : ℝ} (h : Elliptic a b c) (u : ℝ) :
    HasDerivAt (length a b c) (momentum a b c u) u := by
  have hq : HasDerivAt (StopCalibration.Slope.quad a b c) (2 * b + 2 * c * u) u := by
    have := ((hasDerivAt_id' u).const_mul (2 * b)).const_add a |>.add
      ((hasDerivAt_pow 2 u).const_mul c)
    refine this.congr_deriv ?_
    simp
    ring
  refine (hq.sqrt (h.quad_pos u).ne').congr_deriv ?_
  have pF := h.length_pos u
  unfold momentum length
  field_simp

/-- The progress density of `[[p, q], [q, r]]` is the form density of
`p + 2(q - p)w + (p - 2q + r)w²`. -/
theorem progress_length (p q r w : ℝ) :
    Real.sqrt (p * (1 - w) ^ 2 + 2 * q * (1 - w) * w + r * w ^ 2) =
      length p (q - p) (p - 2 * q + r) w := by
  unfold length StopCalibration.Slope.quad
  ring_nf

theorem progress_elliptic {p q r : ℝ} (hp : 0 < p) (hq : q ^ 2 < p * r) :
    Elliptic p (q - p) (p - 2 * q + r) :=
  ⟨hp, by nlinarith⟩

/-- For a constant metric the residual is `-F_ww(g') g''` with `F_ww = (pr - q²)/F³`. -/
theorem residual_const {p q r : ℝ} (hp : 0 < p) (hq : q ^ 2 < p * r) (g g' g'' : ℝ → ℝ)
    (s : ℝ) :
    residual (fun _ _ w => Real.sqrt (p * (1 - w) ^ 2 + 2 * q * (1 - w) * w + r * w ^ 2))
        g g' g'' s =
      -((p * r - q ^ 2) /
          Real.sqrt (p * (1 - g' s) ^ 2 + 2 * q * (1 - g' s) * g' s + r * g' s ^ 2) ^ 3 *
        g'' s) := by
  have h := progress_elliptic hp hq
  simp only [progress_length]
  have hd : deriv (length p (q - p) (p - 2 * q + r)) = momentum p (q - p) (p - 2 * q + r) :=
    funext fun u => (length_hasDerivAt h u).deriv
  have hdd : deriv (momentum p (q - p) (p - 2 * q + r)) (g' s) =
      curvature p (q - p) (p - 2 * q + r) (g' s) := (h.momentum_hasDerivAt (g' s)).deriv
  simp only [residual, deriv_const', hd, hdd, curvature]
  ring_nf

/-- The residual of a constant metric is positive at `s` exactly when `g''(s) < 0`. -/
theorem residual_const_pos_iff {p q r : ℝ} (hp : 0 < p) (hq : q ^ 2 < p * r) (g g' g'' : ℝ → ℝ)
    (s : ℝ) :
    0 < residual (fun _ _ w => Real.sqrt (p * (1 - w) ^ 2 + 2 * q * (1 - w) * w + r * w ^ 2))
        g g' g'' s ↔ g'' s < 0 := by
  rw [residual_const hp hq, neg_pos]
  have hF := (progress_elliptic hp hq).length_pos (g' s)
  rw [← progress_length] at hF
  have hc : 0 < (p * r - q ^ 2) /
      Real.sqrt (p * (1 - g' s) ^ 2 + 2 * q * (1 - g' s) * g' s + r * g' s ^ 2) ^ 3 := by
    have : 0 < p * r - q ^ 2 := by linarith
    positivity
  constructor
  · intro h; by_contra hn; nlinarith [mul_nonneg hc.le (not_lt.1 hn)]
  · intro h; nlinarith [mul_neg_of_pos_of_neg hc h]

/-! ## Straight segments minimize a constant metric -/

/-- Among `C¹` graphs on `[a, d]` with the ends of a straight segment of slope `c`, the segment
has least length: `(d - a) F(c) ≤ ∫ F(y')`. -/
theorem segment_le {A B C : ℝ} (h : Elliptic A B C) {a d : ℝ} (had : a ≤ d) {y y' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc a d, HasDerivAt y (y' s) s) (hy' : ContinuousOn y' (Icc a d)) :
    (d - a) * length A B C ((y d - y a) / (d - a)) ≤ ∫ s in a..d, length A B C (y' s) := by
  rcases eq_or_lt_of_le had with rfl | had'
  · simp
  set c := (y d - y a) / (d - a)
  have hF : Continuous (length A B C) :=
    continuous_iff_continuousAt.2 fun u => (length_hasDerivAt h u).continuousAt
  have hint' : IntervalIntegrable y' MeasureTheory.volume a d :=
    (hy'.intervalIntegrable_of_Icc had)
  have hintF : IntervalIntegrable (fun s => length A B C (y' s)) MeasureTheory.volume a d :=
    (hF.comp_continuousOn hy').intervalIntegrable_of_Icc had
  have hftc : ∫ s in a..d, y' s = y d - y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hy s (by rwa [uIcc_of_le had] at hs)) hint'
  have hlin : IntervalIntegrable (fun s => length A B C c + (y' s - c) * momentum A B C c)
      MeasureTheory.volume a d :=
    IntervalIntegrable.add intervalIntegrable_const
      ((hint'.sub intervalIntegrable_const).mul_const _)
  have hmono := intervalIntegral.integral_mono_on had hlin hintF
    (fun s _ => h.tangent_le (y' s) c)
  have hval : ∫ s in a..d, (length A B C c + (y' s - c) * momentum A B C c) =
      (d - a) * length A B C c := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hint'.sub intervalIntegrable_const).mul_const _), intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hint'
      intervalIntegrable_const, intervalIntegral.integral_const, hftc, smul_eq_mul,
      smul_eq_mul]
    have : (y d - y a) - (d - a) * c = 0 := by
      simp only [c]; field_simp; ring
    rw [this]
    ring
  linarith

/-- A `C¹` graph whose length does not exceed the straight segment's is that segment: equality
in the tangent inequality forces `y' = c` on `[a, d]`. So `C¹` minimizing chords of a constant
metric are straight segments. -/
theorem segment_unique {A B C : ℝ} (h : Elliptic A B C) {a d : ℝ} (had : a < d) {y y' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc a d, HasDerivAt y (y' s) s) (hy' : ContinuousOn y' (Icc a d))
    (hmin : ∫ s in a..d, length A B C (y' s) ≤ (d - a) * length A B C ((y d - y a) / (d - a))) :
    ∀ s ∈ Icc a d, y s = y a + (y d - y a) / (d - a) * (s - a) := by
  set c := (y d - y a) / (d - a)
  set m := momentum A B C c
  have hF : Continuous (length A B C) :=
    continuous_iff_continuousAt.2 fun u => (length_hasDerivAt h u).continuousAt
  have hint' : IntervalIntegrable y' MeasureTheory.volume a d :=
    hy'.intervalIntegrable_of_Icc had.le
  have hintF : IntervalIntegrable (fun s => length A B C (y' s)) MeasureTheory.volume a d :=
    (hF.comp_continuousOn hy').intervalIntegrable_of_Icc had.le
  have hftc : ∫ s in a..d, y' s = y d - y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hy s (by rwa [uIcc_of_le had.le] at hs)) hint'
  have hlin : IntervalIntegrable (fun s => length A B C c + (y' s - c) * m)
      MeasureTheory.volume a d :=
    IntervalIntegrable.add intervalIntegrable_const
      ((hint'.sub intervalIntegrable_const).mul_const _)
  have hval : ∫ s in a..d, (length A B C c + (y' s - c) * m) = (d - a) * length A B C c := by
    have hne : d - a ≠ 0 := sub_ne_zero.2 had.ne'
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hint'.sub intervalIntegrable_const).mul_const _), intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hint'
      intervalIntegrable_const, intervalIntegral.integral_const, hftc, smul_eq_mul,
      smul_eq_mul]
    have : (y d - y a) - (d - a) * c = 0 := by
      simp only [c]; field_simp; ring
    rw [this]
    ring
  -- The tangent defect integrates to at most zero, so it vanishes, so `y' = c`.
  have hslope : ∀ s ∈ Icc a d, y' s = c := by
    by_contra hne
    push Not at hne
    obtain ⟨s₀, hs₀, hne⟩ := hne
    have hpos := intervalIntegral.integral_pos (f := fun s => length A B C (y' s) -
        (length A B C c + (y' s - c) * m)) had
      ((hF.comp_continuousOn hy').sub (continuousOn_const.add
        ((hy'.sub continuousOn_const).mul continuousOn_const)))
      (fun s _ => sub_nonneg.2 (h.tangent_le (y' s) c))
      ⟨s₀, hs₀, sub_pos.2 (h.tangent_lt hne)⟩
    rw [intervalIntegral.integral_sub hintF hlin, hval] at hpos
    linarith
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h1 | h1
  · rw [← h1]; ring
  have hint's : IntervalIntegrable y' MeasureTheory.volume a s :=
    (hy'.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc h1.le
  have e1 : ∫ t in a..s, y' t = y s - y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hy t (by rw [uIcc_of_le h1.le] at ht; exact ⟨ht.1, ht.2.trans hs.2⟩))
      hint's
  have e2 : ∫ t in a..s, y' t = ∫ _ in a..s, c :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le h1.le] at ht
      exact hslope t ⟨ht.1, ht.2.trans hs.2⟩
  rw [e2, intervalIntegral.integral_const, smul_eq_mul] at e1
  linarith

/-! ## The chord family of an arc with `g'' < 0` -/

/-- On `[l, r]`, a function whose slope is strictly increasing and vanishes at `s` is larger at
every other point than at `s`. -/
theorem lt_of_slope_strictMono {l r s : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc l r, HasDerivAt φ (φ' x) x) (hmono : StrictMonoOn φ' (Icc l r))
    (hs : s ∈ Icc l r) (h0 : φ' s = 0) {u : ℝ} (hu : u ∈ Icc l r) (hus : u ≠ s) :
    φ s < φ u := by
  have hc : ContinuousOn φ (Icc l r) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hus with h | h
  · have sub : Icc u s ⊆ Icc l r := Icc_subset_Icc hu.1 hs.2
    have hanti : StrictAntiOn φ (Icc u s) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := φ') (convex_Icc u s) (hc.mono sub)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx ⊢
        exact (hφ x (sub (Ioo_subset_Icc_self hx))).hasDerivWithinAt
      · rw [interior_Icc] at hx
        rw [← h0]
        exact hmono (sub (Ioo_subset_Icc_self hx)) hs hx.2
    exact hanti (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
  · have sub : Icc s u ⊆ Icc l r := Icc_subset_Icc hs.1 hu.2
    have hmono' : StrictMonoOn φ (Icc s u) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := φ') (convex_Icc s u) (hc.mono sub)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx ⊢
        exact (hφ x (sub (Ioo_subset_Icc_self hx))).hasDerivWithinAt
      · rw [interior_Icc] at hx
        rw [← h0]
        exact hmono hs (sub (Ioo_subset_Icc_self hx)) hx.1
    exact hmono' (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h

/-- A function vanishing at both ends of `[l, r]` with strictly increasing slope is negative
inside and transverse at both ends. -/
theorem good_of_slope_strictMono {l r : ℝ} (hlr : l < r) {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc l r, HasDerivAt φ (φ' x) x) (hmono : StrictMonoOn φ' (Icc l r))
    (hl : φ l = 0) (hr : φ r = 0) :
    (∀ s ∈ Ioo l r, φ s < 0) ∧ φ' l < 0 ∧ 0 < φ' r := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlr
    (fun x hx => (hφ x hx).continuousAt.continuousWithinAt)
    (fun x hx => hφ x (Ioo_subset_Icc_self hx))
  rw [hl, hr, sub_zero, zero_div] at hslope
  have hcI := Ioo_subset_Icc_self hc
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · have hcl := lt_of_slope_strictMono hφ hmono hcI hslope (left_mem_Icc.2 hlr.le) hc.1.ne
    have hcr := lt_of_slope_strictMono hφ hmono hcI hslope (right_mem_Icc.2 hlr.le) hc.2.ne'
    rcases le_or_gt s c with h | h
    · rcases eq_or_lt_of_le h with h | h
      · rw [h]; linarith
      -- On `[l, c]` the slope is negative, so `φ` falls from `φ l = 0`.
      have hanti : StrictAntiOn φ (Icc l c) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (f' := φ') (convex_Icc l c)
          (fun x hx => (hφ x ⟨hx.1, hx.2.trans hc.2.le⟩).continuousAt.continuousWithinAt)
          (fun x hx => ?_) (fun x hx => ?_)
        · rw [interior_Icc] at hx ⊢
          exact (hφ x ⟨hx.1.le, hx.2.le.trans hc.2.le⟩).hasDerivWithinAt
        · rw [interior_Icc] at hx
          rw [← hslope]
          exact hmono ⟨hx.1.le, hx.2.le.trans hc.2.le⟩ hcI hx.2
      have := hanti (left_mem_Icc.2 hc.1.le) ⟨hs.1.le, h.le⟩ hs.1
      linarith
    · have hmono' : StrictMonoOn φ (Icc c r) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (f' := φ') (convex_Icc c r)
          (fun x hx => (hφ x ⟨hc.1.le.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx => ?_) (fun x hx => ?_)
        · rw [interior_Icc] at hx ⊢
          exact (hφ x ⟨hc.1.le.trans hx.1.le, hx.2.le⟩).hasDerivWithinAt
        · rw [interior_Icc] at hx
          rw [← hslope]
          exact hmono hcI ⟨hc.1.le.trans hx.1.le, hx.2.le⟩ hx.1
      have := hmono' ⟨h.le, hs.2.le⟩ (right_mem_Icc.2 hc.2.le) hs.2
      linarith
  · rw [← hslope]; exact hmono (left_mem_Icc.2 hlr.le) hcI hc.1
  · rw [← hslope]; exact hmono hcI (right_mem_Icc.2 hlr.le) hc.2

variable {a b : ℝ} {g g' g'' : ℝ → ℝ}

/-- `g'` falls on `[a, b]` where `g'' < 0`. -/
theorem slope_strictAntiOn (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s)
    (hconc : ∀ s ∈ Icc a b, g'' s < 0) : StrictAntiOn g' (Icc a b) :=
  strictAntiOn_of_hasDerivWithinAt_neg (f' := g'') (convex_Icc a b)
    (fun x hx => (hg' x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx ⊢
      exact (hg' x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; exact hconc x (Ioo_subset_Icc_self hx))

/-- The straight chords from `(a, g a)` minus the arc. -/
noncomputable def chordFamily (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s) : Family a b where
  z d s := g a + (g d - g a) / (d - a) * (s - a) - g s
  z' d s := (g d - g a) / (d - a) - g' s
  hasDeriv d hd s hs := by
    have h1 : HasDerivAt (fun s => g a + (g d - g a) / (d - a) * (s - a)) ((g d - g a) / (d - a))
        s := by
      simpa using (((hasDerivAt_id' s).sub_const a).const_mul ((g d - g a) / (d - a))).const_add
        (g a)
    exact (h1.sub (hg s ⟨hs.1, hs.2.trans hd.2⟩)).hasDerivWithinAt
  left d _ := by simp
  right d hd := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hd.1.ne')]
    ring
  cont := by
    have hgc : ContinuousOn g (Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Ioc a b ×ˢ Icc 0 1) :=
      hgc.comp continuousOn_fst fun p hp => Ioc_subset_Icc_self hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => g (a + p.2 * (p.1 - a))) (Ioc a b ×ˢ Icc 0 1) :=
      hgc.comp (by fun_prop) fun p hp => ⟨by nlinarith [hp.1.1, hp.2.1],
        by nlinarith [hp.1.1, hp.1.2, hp.2.2]⟩
    have h3 : ContinuousOn (fun p : ℝ × ℝ => g a + (g p.1 - g a) * p.2 - g (a + p.2 * (p.1 - a)))
        (Ioc a b ×ˢ Icc 0 1) :=
      (continuousOn_const.add ((h1.sub continuousOn_const).mul continuousOn_snd)).sub h2
    refine h3.congr fun p hp => ?_
    have : p.1 - a ≠ 0 := sub_ne_zero.2 hp.1.1.ne'
    simp only
    field_simp
    ring
  cont' := by
    have hgc : ContinuousOn g (Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
    have hgc' : ContinuousOn g' (Icc a b) :=
      fun s hs => (hg' s hs).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Ioc a b ×ˢ Icc 0 1) :=
      hgc.comp continuousOn_fst fun p hp => Ioc_subset_Icc_self hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => g' (a + p.2 * (p.1 - a))) (Ioc a b ×ˢ Icc 0 1) :=
      hgc'.comp (by fun_prop) fun p hp => ⟨by nlinarith [hp.1.1, hp.2.1],
        by nlinarith [hp.1.1, hp.1.2, hp.2.2]⟩
    exact ((h1.sub continuousOn_const).div (continuousOn_fst.sub continuousOn_const)
      fun p hp => sub_ne_zero.2 hp.1.1.ne').sub h2

/-- The slope of chord minus arc rises strictly where `g'' < 0`. -/
theorem chord_slope_strictMono (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s) (hconc : ∀ s ∈ Icc a b, g'' s < 0)
    {d : ℝ} (hd : d ∈ Ioc a b) : StrictMonoOn ((chordFamily hg hg').z' d) (Icc a d) :=
  fun u hu v hv huv => by
    have := slope_strictAntiOn hg' hconc ⟨hu.1, hu.2.trans hd.2⟩ ⟨hv.1, hv.2.trans hd.2⟩ huv
    simp only [chordFamily]
    linarith

theorem chord_hasDerivAt (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s) {d : ℝ} (hd : d ∈ Ioc a b) :
    ∀ x ∈ Icc a d, HasDerivAt ((chordFamily hg hg').z d) ((chordFamily hg hg').z' d x) x := by
  intro x hx
  have h1 : HasDerivAt (fun s => g a + (g d - g a) / (d - a) * (s - a)) ((g d - g a) / (d - a))
      x := by
    simpa using (((hasDerivAt_id' x).sub_const a).const_mul ((g d - g a) / (d - a))).const_add
      (g a)
  exact h1.sub (hg x ⟨hx.1, hx.2.trans hd.2⟩)

/-- The chord family meets the hypotheses of `comparison` (all chords are convex here, so the
start is any member), and its conclusion: the chord lies strictly below an arc with `g'' < 0`,
with a smaller slope than the arc at `a` and a larger one at `d`. -/
theorem chord_below_concave (hab : a < b) (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s) (hconc : ∀ s ∈ Icc a b, g'' s < 0)
    {d : ℝ} (hd : d ∈ Ioc a b) :
    (∀ s ∈ Ioo a d, g a + (g d - g a) / (d - a) * (s - a) < g s) ∧
      (g d - g a) / (d - a) < g' a ∧ g' d < (g d - g a) / (d - a) := by
  set F := chordFamily hg hg'
  have tangency : ∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, F.z d s = 0 → F.z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc a d, u ≠ s → |u - s| < ε → 0 < F.z d u :=
    fun d hd s hs h0 h0' => ⟨1, one_pos, fun u hu hus _ => by
      have := lt_of_slope_strictMono (chord_hasDerivAt hg hg' hd)
        (chord_slope_strictMono hg hg' hconc hd) hs h0' hu hus
      rwa [h0] at this⟩
  have good : ∀ d ∈ Ioc a b,
      (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d := fun d hd =>
    good_of_slope_strictMono hd.1 (chord_hasDerivAt hg hg' hd)
      (chord_slope_strictMono hg hg' hconc hd) (F.left d hd) (F.right d hd)
  obtain ⟨hin, hl, hr⟩ := F.comparison tangency ⟨b, ⟨hab, le_rfl⟩, good b ⟨hab, le_rfl⟩⟩ d hd
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · have := hin s hs
    simp only [F, chordFamily] at this
    linarith
  · simp only [F, chordFamily] at hl
    linarith
  · simp only [F, chordFamily] at hr
    linarith

/-- End to end: for a constant positive definite metric, an arc with positive residual on
`[a, b]` (in the report's sign) lies strictly above each of its chords from `a`, which start
below and end above its slope. -/
theorem chord_below_of_residual_pos {p q r : ℝ} (hp : 0 < p) (hq : q ^ 2 < p * r) (hab : a < b)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s)
    (hR : ∀ s ∈ Icc a b,
      0 < residual (fun _ _ w => Real.sqrt (p * (1 - w) ^ 2 + 2 * q * (1 - w) * w + r * w ^ 2))
        g g' g'' s)
    {d : ℝ} (hd : d ∈ Ioc a b) :
    (∀ s ∈ Ioo a d, g a + (g d - g a) / (d - a) * (s - a) < g s) ∧
      (g d - g a) / (d - a) < g' a ∧ g' d < (g d - g a) / (d - a) :=
  chord_below_concave hab hg hg' (fun s hs => (residual_const_pos_iff hp hq g g' g'' s).1 (hR s hs))
    hd

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
