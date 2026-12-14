import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Scalar
import Navier.Semantics.MeanOscillation

/-! # The clamped momentum of a graph minimizer (J2, J3)

`clampedMomentum_of_graphMinimal` concludes `JunctionCount.ClampedMomentum F a b y` for `a < b`
and a graph minimizer in an open state set, differentiable on `(a, b)` with continuous slope
there, whose route `(s, y s, deriv y s)` stays in a compact subset of an open set where
`(s, y, w) ↦ F (s, y) w` is `C¹`, with `F (s, y s)` differentiable at `0` and `1` and convex on
`[0, 1]` for `s ∈ (a, b)`. The proof is
J1, `Threshold.clamped_momentum` and a primitive of `F_y`; the slope lies in `[0, 1]` at every
point of `(a, b)` because it does so almost everywhere and is continuous.

Convexity enters only through the two converse clauses of `ClampedMomentum`
(`q < F_w(·, 0) → y' = 0`, `F_w(·, 1) < q → y' = 1`), where it gives
`F_w(·, 0) ≤ F_w(·, y') ≤ F_w(·, 1)`. It cannot be dropped (J3,
`converse_needs_convexity`): for `F (x, w) = w (w - 1/2)²`, not convex on `[0, 1]`, the line
`y = s/2` minimizes on `[0, 1]` among all competitors in the plane, and no `q` satisfies
`ClampedMomentum`, since the free clause forces `q = F_w(·, 1/2) = 0 < 1/4 = F_w(·, 0)`.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open JunctionCount (slopeDeriv stateDeriv ClampedMomentum)

/-- A continuous function on `(a, b)` with values in `[0, 1]` almost everywhere takes them
everywhere. -/
theorem mem_Icc_of_ae {a b : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo a b))
    (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), w s ∈ Icc (0 : ℝ) 1) :
    ∀ s ∈ Ioo a b, w s ∈ Icc (0 : ℝ) 1 := by
  intro s hs
  set c := (a + s) / 2
  set d := (s + b) / 2
  have hc : a < c := by simp only [c]; linarith [hs.1]
  have hd : d < b := by simp only [d]; linarith [hs.2]
  have hcs : c < s := by simp only [c]; linarith [hs.1]
  have hsd : s < d := by simp only [d]; linarith [hs.2]
  have sub : Icc c d ⊆ Ioo a b := Icc_subset_Ioo hc hd
  set D := {t | w t ∈ Icc (0 : ℝ) 1} ∩ Icc c d
  have hD : ∀ᵐ t ∂volume.restrict (Icc c d), t ∈ D := by
    have h1 := ae_restrict_of_ae_restrict_of_subset sub hae
    filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact ⟨ht, ht'⟩
  have hcl := Semantics.MeanOscillation.subset_closure_of_ae (hcs.trans hsd) hD
    ⟨hcs.le, hsd.le⟩
  have hcont : ContinuousWithinAt w D s :=
    ((hw.mono sub) s ⟨hcs.le, hsd.le⟩).mono inter_subset_right
  have := hcont.mem_closure_image hcl
  exact closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact ht.1) isClosed_Icc this

/-- A primitive of a function continuous on `(a, b)`. -/
theorem exists_primitive {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b)) :
    ∃ Φ : ℝ → ℝ, ∀ s ∈ Ioo a b, HasDerivAt Φ (f s) s := by
  set c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  refine ⟨fun s => ∫ u in c..s, f u, fun s hs => ?_⟩
  have sub : uIcc c s ⊆ Ioo a b := by
    rcases le_total c s with h | h
    · rw [uIcc_of_le h]; exact Icc_subset_Ioo hc.1 hs.2
    · rw [uIcc_of_ge h]; exact Icc_subset_Ioo hs.1 hc.2
  exact intervalIntegral.integral_hasDerivAt_right ((hf.mono sub).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf s hs)
    (hf.continuousAt (Ioo_mem_nhds hs.1 hs.2))

/-- For `φ` convex on `[0, 1]` and differentiable at `0`, `w ∈ [0, 1]` and `1`:
`φ'(0) ≤ φ'(w) ≤ φ'(1)`. -/
theorem deriv_mono_of_convex {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Icc 0 1) φ) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (h0 : DifferentiableAt ℝ φ 0) (hw' : DifferentiableAt ℝ φ w)
    (h1 : DifferentiableAt ℝ φ 1) : deriv φ 0 ≤ deriv φ w ∧ deriv φ w ≤ deriv φ 1 := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rcases hw.1.lt_or_eq with h | h
    · exact (hconv.deriv_le_slope m0 hw h h0).trans (hconv.slope_le_deriv m0 hw h hw')
    · rw [← h]
  · rcases hw.2.lt_or_eq with h | h
    · exact (hconv.deriv_le_slope hw m1 h hw').trans (hconv.slope_le_deriv hw m1 h h1)
    · rw [h]

/-- **J2.** The clamped momentum of a graph minimizer. Hypotheses: `W` open, `U` open with
`(s, y, w) ↦ F (s, y) w` of class `C¹` on `U`, `a < b`, `y` graph-minimal in `W` on `[a, b]`,
differentiable on `(a, b)` with `deriv y` continuous there, `(s, y s, deriv y s)` in a compact
`K ⊆ U` for `s ∈ (a, b)`, `F (s, y s)` differentiable at `0` and `1` and convex on `[0, 1]` for
`s ∈ (a, b)`. -/
theorem clampedMomentum_of_graphMinimal {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) U) {a b : ℝ} (hab : a < b)
    {y : ℝ → ℝ} (hmin : GraphMinimal F W a b y) (hy : ∀ s ∈ Ioo a b, DifferentiableAt ℝ y s)
    (hw : ContinuousOn (deriv y) (Ioo a b)) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hroute : ∀ s ∈ Ioo a b, (s, y s, deriv y s) ∈ K)
    (hend : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (F (s, y s)) 0 ∧ DifferentiableAt ℝ (F (s, y s)) 1)
    (hconv : ∀ s ∈ Ioo a b, ConvexOn ℝ (Icc 0 1) (F (s, y s))) :
    ClampedMomentum F a b y := by
  set Fu : ℝ × ℝ × ℝ → ℝ := fun p => F (p.1, p.2.1) p.2.2 with hFu
  have slope01 := mem_Icc_of_ae hw hmin.admissible.slope
  have diffU : ∀ s ∈ Ioo a b, DifferentiableAt ℝ Fu (s, y s, deriv y s) := fun s hs =>
    ((hF.differentiableOn one_ne_zero) _ (hKU (hroute s hs))).differentiableAt
      (hU.mem_nhds (hKU (hroute s hs)))
  set Fw : ℝ → ℝ := fun s => slopeDeriv F (s, y s) (deriv y s) with hFwdef
  set Fy : ℝ → ℝ := fun s => stateDeriv F (s, y s) (deriv y s) with hFydef
  have eFw : ∀ s ∈ Ioo a b, fderiv ℝ Fu (s, y s, deriv y s) (0, 0, 1) = Fw s := fun s hs =>
    fderiv_slope_eq (diffU s hs)
  have eFy : ∀ s ∈ Ioo a b, fderiv ℝ Fu (s, y s, deriv y s) (0, 1, 0) = Fy s := fun s hs =>
    fderiv_state_eq (diffU s hs)
  have hyc : ContinuousOn y (Ioo a b) := fun s hs => (hy s hs).continuousAt.continuousWithinAt
  have γc : ContinuousOn (fun s => ((s, y s, deriv y s) : ℝ × ℝ × ℝ)) (Ioo a b) :=
    continuousOn_id.prodMk (hyc.prodMk hw)
  have fdc : ContinuousOn (fun s => fderiv ℝ Fu (s, y s, deriv y s)) (Ioo a b) :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp γc fun s hs => hKU (hroute s hs)
  have hFw : ContinuousOn Fw (Ioo a b) := (fdc.clm_apply continuousOn_const).congr
    fun s hs => (eFw s hs).symm
  have hFy : ContinuousOn Fy (Ioo a b) := (fdc.clm_apply continuousOn_const).congr
    fun s hs => (eFy s hs).symm
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  have bound : ∀ s ∈ Ioo a b, ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ 1 →
      |fderiv ℝ Fu (s, y s, deriv y s) v| ≤ D := by
    intro s hs v hv
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD _ (hroute s hs))
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ Fu (s, y s, deriv y s) v‖ ≤ ‖fderiv ℝ Fu (s, y s, deriv y s)‖ * ‖v‖ :=
          (fderiv ℝ Fu _).le_opNorm v
      _ ≤ D * 1 := mul_le_mul (hD _ (hroute s hs)) hv (norm_nonneg _) hD0
      _ = D := mul_one D
  have n001 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have n010 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have hFwC : ∀ s ∈ Ioo a b, |Fw s| ≤ D := fun s hs => by
    rw [← eFw s hs]; exact bound s hs _ n001
  have hFyB : ∀ s ∈ Ioo a b, |Fy s| ≤ D := fun s hs => by
    rw [← eFy s hs]; exact bound s hs _ n010
  obtain ⟨Φ, hΦ⟩ := exists_primitive hab hFy
  have transfer := transfer_of_graphMinimal hW hU hF hmin hy hw
    (fun s hs => hKU (hroute s hs)) hΦ
  obtain ⟨q, -, hq', h0, hm, h1, hlip, -⟩ := Threshold.clamped_momentum hab hw
    (fun s hs => slope01 s hs) hFw hFwC hFyB hΦ transfer
  have hD0 : 0 ≤ D :=
    (abs_nonneg _).trans (hFyB ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have dslope : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (F (s, y s)) (deriv y s) := fun s hs =>
    (hasDerivAt_slope_of_uncurry (diffU s hs)).differentiableAt
  refine ⟨fun s hs => ⟨hy s hs, slope01 s hs, (hend s hs).1, (hend s hs).2, dslope s hs⟩,
    q, ⟨Real.toNNReal D, ?_⟩, ?_, fun s hs => ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hD0]
    exact hlip s hs t ht
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs =>
      ⟨(hasDerivAt_state_of_uncurry (diffU s hs)).differentiableAt, hq' s hs⟩)
  · obtain ⟨mono0, mono1⟩ := deriv_mono_of_convex (hconv s hs) (slope01 s hs) (hend s hs).1
      (dslope s hs) (hend s hs).2
    have w01 := slope01 s hs
    refine ⟨fun hlt => ?_, fun hlt => ?_, fun hp hl => (hm s hs hp hl).symm,
      fun h => ?_, fun h => ?_⟩
    · by_contra hne
      have hp : 0 < deriv y s := lt_of_le_of_ne w01.1 (Ne.symm hne)
      rcases w01.2.lt_or_eq with hl | he
      · have := hm s hs hp hl
        exact absurd (this ▸ mono0 : slopeDeriv F (s, y s) 0 ≤ q s) (not_le.2 hlt)
      · have := h1 s hs he
        exact absurd (mono0.trans this) (not_le.2 hlt)
    · by_contra hne
      have hl : deriv y s < 1 := lt_of_le_of_ne w01.2 hne
      rcases w01.1.lt_or_eq with hp | he
      · have := hm s hs hp hl
        exact absurd (this ▸ mono1 : q s ≤ slopeDeriv F (s, y s) 1) (not_le.2 hlt)
      · have := h0 s hs he.symm
        exact absurd (this.trans mono1) (not_le.2 hlt)
    · have := h0 s hs h
      simp only [Fw, h] at this
      exact this
    · have := h1 s hs h
      simp only [Fw, h] at this
      exact this

/-! ## J3: the converse clauses need convexity in the slope -/

/-- `F (x, w) = w (w - 1/2)²`, not convex in `w` on `[0, 1]`. -/
noncomputable def cubicSlope (_x : ℝ × ℝ) (w : ℝ) : ℝ := w * (w - 1 / 2) ^ 2

/-- The line `y = s/2`. -/
noncomputable def halfLine (s : ℝ) : ℝ := s / 2

theorem cubicSlope_hasDerivAt (x : ℝ × ℝ) (w : ℝ) :
    HasDerivAt (cubicSlope x) (3 * w ^ 2 - 2 * w + 1 / 4) w := by
  have h1 : HasDerivAt (fun u : ℝ => u - 1 / 2) 1 w := (hasDerivAt_id' w).sub_const _
  have h := (hasDerivAt_id' w).mul (h1.mul h1)
  refine (h.congr_deriv (by simp only [Pi.mul_apply]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => ?_)
  simp only [cubicSlope, Pi.mul_apply]
  ring

theorem halfLine_hasDerivAt (s : ℝ) : HasDerivAt halfLine (1 / 2) s := by
  show HasDerivAt (fun x => x / 2) (1 / 2) s
  exact (hasDerivAt_id' s).div_const 2

/-- **J3.** A graph minimizer with a `C¹` integrand that is not convex in the slope and has no
clamped momentum: for `F (x, w) = w (w - 1/2)²` and `y = s/2` on `[0, 1]`, `y` is graph-minimal
in the whole plane, `F x` is not convex on `[0, 1]` for any `x`, and `ClampedMomentum F 0 1 y`
fails. -/
theorem converse_needs_convexity :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => cubicSlope (p.1, p.2.1) p.2.2) ∧
    GraphMinimal cubicSlope univ 0 1 halfLine ∧ (∀ s, deriv halfLine s = 1 / 2) ∧
    (∀ x, ¬ ConvexOn ℝ (Icc 0 1) (cubicSlope x)) ∧ ¬ ClampedMomentum cubicSlope 0 1 halfLine := by
  have dy : ∀ s, deriv halfLine s = 1 / 2 := fun s => (halfLine_hasDerivAt s).deriv
  refine ⟨by unfold cubicSlope; fun_prop, ⟨⟨⟨Real.toNNReal (1 / 2), ?_⟩, ?_, fun _ _ => trivial,
    ?_, zero_le_one⟩, fun Y hY _ _ => ?_⟩, dy, fun x hc => ?_, fun h => ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by norm_num)]
    simp only [halfLine]
    rw [show s / 2 - t / 2 = 1 / 2 * (s - t) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · exact ae_of_all _ fun s => by rw [dy]; norm_num
  · simp only [dy, cubicSlope]
    exact intervalIntegrable_const
  · simp only [graphAction, dy, cubicSlope]
    norm_num
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hY.slope] with s hs
    exact mul_nonneg hs.1 (sq_nonneg _)
  · have := hc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [cubicSlope, smul_eq_mul] at this
    norm_num at this
  · obtain ⟨-, q, -, -, hcl⟩ := h
    have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨c0, -, cm, -, -⟩ := hcl (1 / 2) hs
    rw [dy] at c0 cm
    have e1 : slopeDeriv cubicSlope (1 / 2, halfLine (1 / 2)) (1 / 2) = 0 := by
      rw [slopeDeriv, (cubicSlope_hasDerivAt _ _).deriv]; norm_num
    have e0 : slopeDeriv cubicSlope (1 / 2, halfLine (1 / 2)) 0 = 1 / 4 := by
      rw [slopeDeriv, (cubicSlope_hasDerivAt _ _).deriv]; norm_num
    have hq := cm (by norm_num) (by norm_num)
    rw [e1] at hq
    have := c0 (by rw [e0, ← hq]; norm_num)
    norm_num at this

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
