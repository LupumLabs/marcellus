import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Continuation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Short chords

The start of the continuation in the form the analysis supplies. Along a minimizing graph `y` on
`[a, d]` whose slope is `W`-Lipschitz in progress, the slope stays within `W (d - a)/2` of the
secant, which is its mean (`slope_sub_secant_le`); so if the graph meets the arc `g` at both
ends, `|y' - g'(a)| ≤ W (d - a)/2 + |secant of g - g'(a)|` (`slope_sub_arc_le`). When one `W`
serves all short chords (or `W_d (d - a) → 0`) and `g` is differentiable at `a`, their slopes
converge uniformly to `g'(a)`; if short chords satisfy the Euler equation `y'' = H(s, y, y')`
with `H` and `g''` continuous, `R_g(a) > 0` and `F_ww > 0` at `(a, g(a), g'(a))`, this makes
`z_d'' = H - g'' > 0` on them, as `H - g'' = R_g/F_ww` at the limiting contact.
`Family.comparison_short` takes strictly increasing slopes on the members with `d` near `a` as a
hypothesis: such members are good (`Family.good_of_strictMonoOn`), which starts the
continuation. The proof of `W` itself is not here.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Set

/-- One side of the secant bound: the slope exceeds the secant by at most `W (d - a)/2`. -/
theorem slope_sub_secant_le_aux {a d W : ℝ} (had : a < d) {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a d, HasDerivWithinAt y (y' t) (Icc a d) t)
    (hW : ∀ s ∈ Icc a d, ∀ t ∈ Icc a d, |y' s - y' t| ≤ W * |s - t|) {s : ℝ}
    (hs : s ∈ Icc a d) : y' s - (y d - y a) / (d - a) ≤ W * (d - a) / 2 := by
  set c := (y d - y a) / (d - a)
  set M := y' s - c
  have hda := sub_pos.2 had
  have hc : ContinuousOn y (Icc a d) := fun t ht => (hy t ht).continuousWithinAt
  have hW0 : 0 ≤ W := by
    have := hW a (left_mem_Icc.2 had.le) d (right_mem_Icc.2 had.le)
    rw [abs_of_neg (sub_neg.2 had)] at this
    nlinarith [abs_nonneg (y' a - y' d)]
  have hlow : ∀ t ∈ Icc a d, c + M - W * |t - s| ≤ y' t := fun t ht => by
    have h1 := hW s hs t ht
    rw [abs_sub_comm s t] at h1
    have h2 := le_abs_self (y' s - y' t)
    simp only [M]
    linarith
  -- On `[a, s]`: `ψ(s) ≥ M (s - a) - W (s - a)²/2`.
  have left : M * (s - a) - W * (s - a) ^ 2 / 2 ≤ y s - y a - c * (s - a) := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; simp
    have hmono : MonotoneOn (fun t => y t - y a - c * (t - a) - M * (t - a) - W * ((s - t) ^ 2 / 2))
        (Icc a s) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t => y' t - c - M + W * (s - t)) (convex_Icc a s)
        (((hc.mono (Icc_subset_Icc le_rfl hs.2)).sub continuousOn_const).sub (by fun_prop)
          |>.sub (by fun_prop) |>.sub (by fun_prop)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht ⊢
        have hyt : HasDerivAt y (y' t) t := (hy t ⟨ht.1.le, ht.2.le.trans hs.2⟩).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))
        have := ((((hyt.sub_const (y a)).sub (((hasDerivAt_id' t).sub_const a).const_mul c)).sub
          (((hasDerivAt_id' t).sub_const a).const_mul M)).sub
          ((((hasDerivAt_id' t).const_sub s).pow 2).div_const 2 |>.const_mul W))
        refine (this.congr_deriv ?_).hasDerivWithinAt
        push_cast
        ring
      · rw [interior_Icc] at ht
        have := hlow t ⟨ht.1.le, ht.2.le.trans hs.2⟩
        rw [abs_of_neg (sub_neg.2 ht.2)] at this
        linarith
    have := hmono (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h.le
    simp only [sub_self, mul_zero] at this
    nlinarith [this]
  -- On `[s, d]`: `ψ(d) - ψ(s) ≥ M (d - s) - W (d - s)²/2`.
  have right : M * (d - s) - W * (d - s) ^ 2 / 2 ≤ y d - y s - c * (d - s) := by
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; simp
    have hmono : MonotoneOn (fun t => y t - y s - c * (t - s) - M * (t - s) + W * ((t - s) ^ 2 / 2))
        (Icc s d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t => y' t - c - M + W * (t - s)) (convex_Icc s d)
        (((hc.mono (Icc_subset_Icc hs.1 le_rfl)).sub continuousOn_const).sub (by fun_prop)
          |>.sub (by fun_prop) |>.add (by fun_prop)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht ⊢
        have hyt : HasDerivAt y (y' t) t := (hy t ⟨hs.1.trans ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds (hs.1.trans_lt ht.1) ht.2)
        have := ((((hyt.sub_const (y s)).sub (((hasDerivAt_id' t).sub_const s).const_mul c)).sub
          (((hasDerivAt_id' t).sub_const s).const_mul M)).add
          ((((hasDerivAt_id' t).sub_const s).pow 2).div_const 2 |>.const_mul W))
        refine (this.congr_deriv ?_).hasDerivWithinAt
        push_cast
        ring
      · rw [interior_Icc] at ht
        have := hlow t ⟨hs.1.trans ht.1.le, ht.2.le⟩
        rw [abs_of_pos (sub_pos.2 ht.1)] at this
        linarith
    have := hmono (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h.le
    simp only [sub_self, mul_zero] at this
    nlinarith [this]
  -- Sum: `0 = ψ(d) ≥ M (d - a) - W ((s - a)² + (d - s)²)/2`.
  have hsum : y d - y a - c * (d - a) = 0 := by
    simp only [c]; field_simp; ring
  have hsq : (s - a) ^ 2 + (d - s) ^ 2 ≤ (d - a) ^ 2 := by nlinarith [hs.1, hs.2]
  have key : M * (d - a) ≤ W * (d - a) ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq hW0]
  have : M ≤ W * (d - a) / 2 := by
    rw [show W * (d - a) ^ 2 / 2 = W * (d - a) / 2 * (d - a) by ring] at key
    exact le_of_mul_le_mul_right key hda
  exact this

/-- A `W`-Lipschitz slope stays within `W (d - a)/2` of the secant, its mean. -/
theorem slope_sub_secant_le {a d W : ℝ} (had : a < d) {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a d, HasDerivWithinAt y (y' t) (Icc a d) t)
    (hW : ∀ s ∈ Icc a d, ∀ t ∈ Icc a d, |y' s - y' t| ≤ W * |s - t|) {s : ℝ}
    (hs : s ∈ Icc a d) : |y' s - (y d - y a) / (d - a)| ≤ W * (d - a) / 2 := by
  have h1 := slope_sub_secant_le_aux had hy hW hs
  have h2 := slope_sub_secant_le_aux (y := fun t => -y t) (y' := fun t => -y' t) had
    (fun t ht => (hy t ht).neg) (fun s hs t ht => by
      rw [show -y' s - -y' t = -(y' s - y' t) by ring, abs_neg]; exact hW s hs t ht) hs
  rw [abs_le]
  constructor
  · have : -y' s - (-y d - -y a) / (d - a) = -(y' s - (y d - y a) / (d - a)) := by ring
    simp only [this] at h2
    linarith
  · exact h1

/-- A graph meeting the arc `g` at both ends has slopes within
`W (d - a)/2 + |(g d - g a)/(d - a) - g'(a)|` of `g'(a)`. -/
theorem slope_sub_arc_le {a d W ga : ℝ} (had : a < d) {y y' g : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a d, HasDerivWithinAt y (y' t) (Icc a d) t)
    (hW : ∀ s ∈ Icc a d, ∀ t ∈ Icc a d, |y' s - y' t| ≤ W * |s - t|)
    (ha : y a = g a) (hd : y d = g d) {s : ℝ} (hs : s ∈ Icc a d) :
    |y' s - ga| ≤ W * (d - a) / 2 + |(g d - g a) / (d - a) - ga| := by
  have := slope_sub_secant_le had hy hW hs
  rw [ha, hd] at this
  calc |y' s - ga| = |(y' s - (g d - g a) / (d - a)) + ((g d - g a) / (d - a) - ga)| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

namespace Family

variable {a b : ℝ} (F : Family a b)

/-- A member with strictly increasing slope is good. -/
theorem good_of_strictMonoOn {d : ℝ} (hd : d ∈ Ioc a b) (hmono : StrictMonoOn (F.z' d) (Icc a d)) :
    (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d := by
  have had : a < d := hd.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (F.z d) (F.z' d) had (F.continuousOn hd)
    (fun x hx => (F.hasDeriv d hd x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))
  rw [F.left d hd, F.right d hd, sub_zero, zero_div] at hslope
  have hcI := Ioo_subset_Icc_self hc
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rcases le_or_gt s c with h | h
    · have hanti := F.strictAntiOn hd le_rfl hc.2.le fun x hx => by
        rw [← hslope]; exact hmono ⟨hx.1.le, hx.2.le.trans hc.2.le⟩ hcI hx.2
      have := hanti (left_mem_Icc.2 hc.1.le) ⟨hs.1.le, h⟩ hs.1
      rwa [F.left d hd] at this
    · have hmono' := F.strictMonoOn hd hc.1.le le_rfl fun x hx => by
        rw [← hslope]; exact hmono hcI ⟨hc.1.le.trans hx.1.le, hx.2.le⟩ hx.1
      have := hmono' ⟨h.le, hs.2.le⟩ (right_mem_Icc.2 hc.2.le) hs.2
      rwa [F.right d hd] at this
  · rw [← hslope]; exact hmono (left_mem_Icc.2 had.le) hcI hc.1
  · rw [← hslope]; exact hmono hcI (right_mem_Icc.2 had.le) hc.2

/-- The comparison with the start in the form the analysis supplies: under the tangency rule,
if the members with `d` near `a` have strictly increasing slope, every member is good. -/
theorem comparison_short
    (tangency : ∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, F.z d s = 0 → F.z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc a d, u ≠ s → |u - s| < ε → 0 < F.z d u)
    (short : ∃ δ > 0, ∀ d ∈ Ioc a b, d < a + δ → StrictMonoOn (F.z' d) (Icc a d))
    (hab : a < b) :
    ∀ d ∈ Ioc a b, (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d := by
  obtain ⟨δ, hδ, h⟩ := short
  set d₀ := min b (a + δ / 2)
  have hd₀ : d₀ ∈ Ioc a b := ⟨lt_min hab (by linarith), min_le_left _ _⟩
  exact F.comparison tangency ⟨d₀, hd₀, F.good_of_strictMonoOn hd₀
    (h d₀ hd₀ (lt_of_le_of_lt (min_le_right _ _) (by linarith)))⟩

end Family

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
