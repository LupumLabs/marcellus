import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Evaluation

/-! Smooth tensor windows and the weighted-square tests they induce. -/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

open TargetGap (Child box lo hi unitSquare)
open FrozenTrace (Square)

noncomputable section

private theorem truncated_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ (n+2)) ((n+2 : ℕ) * max x 0 ^ (n+1) : ℝ) x := by
  have poly (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ (n+2)) ((n+2 : ℕ) * y ^ (n+1) : ℝ) y := by
    simpa using hasDerivAt_pow (n+2) y
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · simp only [max_eq_right hx.le, zero_pow (Nat.succ_ne_zero _), mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self, zero_pow (Nat.succ_ne_zero _), mul_zero]
    have hl : HasDerivWithinAt (fun t : ℝ => max t 0 ^ (n+2)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun t ht => by simp [max_eq_right (show t ≤ 0 from ht)]) (by simp)
    have hp : HasDerivAt (fun t : ℝ => t ^ (n+2)) 0 0 := by simpa using poly 0
    have hr : HasDerivWithinAt (fun t : ℝ => max t 0 ^ (n+2)) 0 (Ici 0) 0 :=
      hp.hasDerivWithinAt.congr_of_mem (fun t ht => by simp [max_eq_left (show 0 ≤ t from ht)]) (by simp)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_left hx.le]
    apply (poly x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_left hy.le]

private theorem truncated_cubic_smooth : ContDiff ℝ 2 (fun t : ℝ => max t 0 ^ 3) := by
  have hs : ContDiff ℝ 1 (fun t : ℝ => max t 0 ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (truncated_deriv 0 t).differentiableAt, ?_⟩
    simp_rw [funext (fun t => (truncated_deriv 0 t).deriv)]
    fun_prop
  change ContDiff ℝ (1+1) _
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t => (truncated_deriv 1 t).differentiableAt, by norm_num, ?_⟩
  rw [funext (fun t => (truncated_deriv 1 t).deriv)]
  exact contDiff_const.mul hs

/-- The zero extension is C² and the interior formula has rational coefficients for rational endpoints. -/
def window (a b t : ℝ) : ℝ := max (t-a) 0 ^ 3 * max (b-t) 0 ^ 3

theorem window_smooth (a b : ℝ) : ContDiff ℝ 2 (window a b) :=
  (truncated_cubic_smooth.comp (contDiff_id.sub contDiff_const)).mul
    (truncated_cubic_smooth.comp (contDiff_const.sub contDiff_id))

theorem window_nonneg (a b t : ℝ) : 0 ≤ window a b t :=
  mul_nonneg (pow_nonneg (le_max_right _ _) _) (pow_nonneg (le_max_right _ _) _)

theorem window_on {a b t : ℝ} (h : t ∈ Icc a b) :
    window a b t = (t-a)^3 * (b-t)^3 := by
  rw [window, max_eq_left (sub_nonneg.mpr h.1), max_eq_left (sub_nonneg.mpr h.2)]

theorem window_pos {a b t : ℝ} (h : t ∈ Ioo a b) : 0 < window a b t := by
  rw [window_on (Ioo_subset_Icc_self h)]
  exact mul_pos (pow_pos (sub_pos.mpr h.1) _) (pow_pos (sub_pos.mpr h.2) _)

theorem window_zero {a b t : ℝ} (h : t ∉ Ioo a b) : window a b t = 0 := by
  rcases not_and_or.mp h with hl|hr
  · simp [window, max_eq_right (sub_nonpos.mpr (le_of_not_gt hl))]
  · simp [window, max_eq_right (sub_nonpos.mpr (le_of_not_gt hr))]

abbrev halfWindow (i : Fin 2) := window (lo i) (hi i)

theorem halfWindow_middle (i : Fin 2) : halfWindow i (1/2) = 0 := by
  apply window_zero
  fin_cases i <;> norm_num [lo, hi]

theorem halfWindow_other {i j : Fin 2} (h : i ≠ j) {t : ℝ} (ht : t ∈ Icc (lo j) (hi j)) :
    halfWindow i t = 0 := by
  apply window_zero
  fin_cases i <;> fin_cases j <;> norm_num [lo, hi] at * <;> grind

theorem half_inside {i : Fin 2} {t : ℝ} (h : t ∈ Ioo (lo i) (hi i)) : t ∈ Ioo 0 1 := by
  fin_cases i <;> norm_num [lo, hi] at * <;> grind

def cellWeight (c : Child) (z : ℂ) : ℝ := halfWindow c.1 z.re * halfWindow c.2 z.im

theorem cellWeight_smooth (c : Child) : ContDiff ℝ 2 (cellWeight c) :=
  ((window_smooth _ _).comp Complex.reCLM.contDiff).mul
    ((window_smooth _ _).comp Complex.imCLM.contDiff)

theorem cellWeight_nonneg (c : Child) (z : ℂ) : 0 ≤ cellWeight c z :=
  mul_nonneg (window_nonneg ..) (window_nonneg ..)

theorem cellWeight_pos (c : Child) {z : ℂ} (hz : z ∈ (box c).interior) : 0 < cellWeight c z :=
  mul_pos (window_pos hz.1) (window_pos hz.2)

theorem mem_unitSquare (z : ℂ) : z ∈ unitSquare.interior ↔ z.re ∈ Ioo 0 1 ∧ z.im ∈ Ioo 0 1 := by
  change (_ ∈ Ioo 0 (0+1) ∧ _ ∈ Ioo 0 (0+1)) ↔ _
  simp

theorem cellWeight_out (c : Child) {z : ℂ} (hz : z ∉ unitSquare.interior) : cellWeight c z = 0 := by
  by_cases hx : z.re ∈ Ioo (lo c.1) (hi c.1)
  · have hy : z.im ∉ Ioo (lo c.2) (hi c.2) := fun h => hz ((mem_unitSquare _).mpr ⟨half_inside hx, half_inside h⟩)
    simp [cellWeight, window_zero hy]
  · simp [cellWeight, window_zero hx]

theorem cellWeight_other {c d : Child} (h : c ≠ d) (z : ℂ) (hz : z ∈ (box d).cell) :
    cellWeight c z = 0 := by
  by_cases hx : c.1 = d.1
  · have hy : c.2 ≠ d.2 := fun he => h (Prod.ext hx he)
    simp [cellWeight, halfWindow_other hy (Ioc_subset_Icc_self hz.2)]
  · simp [cellWeight, halfWindow_other hx (Ioc_subset_Icc_self hz.1)]

theorem cell_weighted_zero (c : Child) (q : ℂ → ℝ) (hq : Continuous q)
    (h : (∫ z in (box c).cell, cellWeight c z * q z * q z) = 0) :
    ∀ z ∈ (box c).interior, q z = 0 := by
  let f := fun z => cellWeight c z * q z * q z
  have hf : Continuous f := ((cellWeight_smooth c).continuous.mul hq).mul hq
  have hn (z) : 0 ≤ f z := by
    change 0 ≤ cellWeight c z * q z * q z
    rw [mul_assoc]; exact mul_nonneg (cellWeight_nonneg c z) (mul_self_nonneg _)
  have hi : IntegrableOn f (box c).interior :=
    (integrableOn_congr_set_ae (box c).cell_ae_interior).mp ((box c).integrable_cell hf.continuousOn)
  have he : (∫ z in (box c).interior, f z) = 0 :=
    (setIntegral_congr_set (f := f) (box c).cell_ae_interior).symm.trans h
  have ha := (integral_eq_zero_iff_of_nonneg hn hi).mp he
  have hp := Measure.eqOn_open_of_ae_eq ha (isOpen_Ioo.reProdIm isOpen_Ioo)
    hf.continuousOn continuous_zero.continuousOn
  intro z hz
  have := hp hz
  change cellWeight c z * q z * q z = 0 at this
  rcases mul_eq_zero.mp this with he|he
  · exact (mul_eq_zero.mp he).resolve_left (cellWeight_pos c hz).ne'
  · exact he

theorem edge_weighted_zero (i : Fin 2) (q : ℝ → ℝ) (hq : Continuous q) {a : ℝ} (ha : 0 < a)
    (h : (∫ t in lo i..hi i, a * halfWindow i t * q t * q t) = 0) :
    ∀ t ∈ Ioo (lo i) (hi i), q t = 0 := by
  let f := fun t => a * halfWindow i t * q t * q t
  have hf : Continuous f := ((continuous_const.mul (window_smooth _ _).continuous).mul hq).mul hq
  have hn (t) : 0 ≤ f t := by
    change 0 ≤ a * halfWindow i t * q t * q t
    rw [mul_assoc]; exact mul_nonneg (mul_nonneg ha.le (window_nonneg ..)) (mul_self_nonneg _)
  have ord : lo i ≤ hi i := by unfold hi; linarith
  have hint := hf.intervalIntegrable (lo i) (hi i) (μ := volume)
  have he := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ord
    (Filter.Eventually.of_forall hn) hint).mp h
  have hp := Measure.eqOn_Ioc_of_ae_eq volume he hf.continuousOn continuous_zero.continuousOn
  intro t ht
  have hh := hp (Ioo_subset_Ioc_self ht)
  change a * halfWindow i t * q t * q t = 0 at hh
  have hp' : 0 < a * halfWindow i t := mul_pos ha (window_pos ht)
  rcases mul_eq_zero.mp hh with he|he
  · exact (mul_eq_zero.mp he).resolve_left hp'.ne'
  · exact he

end
end Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
