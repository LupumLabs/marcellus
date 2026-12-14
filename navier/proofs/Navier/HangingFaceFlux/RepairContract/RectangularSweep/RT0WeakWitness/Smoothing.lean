import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Smoothing

/-! C¹ approximation of continuous one-dimensional profiles with a single knot.
This ports the knot-`1/2` blend of `PhysicalRT0.TwoPiece` to an arbitrary knot `κ`. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness

noncomputable section

/-- `f` with the chosen derivative `fd` is the pointwise limit of C¹ functions whose
derivatives converge pointwise to `fd`. Values and derivatives are bounded on `[lo, hi]`. -/
def Approx (lo hi : ℝ) (f fd : ℝ → ℝ) : Prop :=
  ∃ F : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 1 (F n)) ∧
    (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
    (∀ x, Tendsto (fun n => deriv (F n) x) atTop (𝓝 (fd x))) ∧
    ∃ K, ∀ n, ∀ x ∈ Icc lo hi, |F n x| ≤ K ∧ |deriv (F n) x| ≤ K

theorem Approx.add {lo hi : ℝ} {f fd g gd : ℝ → ℝ} (hf : Approx lo hi f fd)
    (hg : Approx lo hi g gd) :
    Approx lo hi (fun x => f x + g x) (fun x => fd x + gd x) := by
  obtain ⟨F, hF, hFf, hFd, K, hK⟩ := hf
  obtain ⟨G, hG, hGg, hGd, L, hL⟩ := hg
  have hd (n : ℕ) (x : ℝ) : deriv (fun y => F n y + G n y) x = deriv (F n) x + deriv (G n) x :=
    deriv_add ((hF n).differentiable one_ne_zero x) ((hG n).differentiable one_ne_zero x)
  refine ⟨fun n y => F n y + G n y, fun n => (hF n).add (hG n), fun x => (hFf x).add (hGg x),
    fun x => ?_, K + L, fun n x hx => ?_⟩
  · simpa only [hd] using (hFd x).add (hGd x)
  · rw [hd]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hK n x hx).1 (hL n x hx).1),
      (abs_add_le _ _).trans (add_le_add (hK n x hx).2 (hL n x hx).2)⟩

namespace Knot

variable (p q : ℝ → ℝ) (κ : ℝ)

private def weight (n : ℕ) (t : ℝ) : ℝ := min 1 (max 0 ((n : ℝ) * (t - κ)))

private theorem weight_bounds (n : ℕ) (t : ℝ) : 0 ≤ weight κ n t ∧ weight κ n t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Continuous blend of the two classical derivatives with transition width `1/n`. -/
private def slope (n : ℕ) (t : ℝ) : ℝ :=
  (1 - weight κ n t) * deriv p t + weight κ n t * deriv q t

private def approx (n : ℕ) (x : ℝ) : ℝ := p κ + ∫ t in κ..x, slope p q κ n t

variable {p q}

private theorem slope_cont (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) (n : ℕ) :
    Continuous (slope p q κ n) := by
  have h1 : Continuous (deriv p) := (contDiff_one_iff_deriv.mp hp).2
  have h2 : Continuous (deriv q) := (contDiff_one_iff_deriv.mp hq).2
  unfold slope weight
  fun_prop

private theorem approx_hasDerivAt (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) (n : ℕ) (x : ℝ) :
    HasDerivAt (approx p q κ n) (slope p q κ n x) x :=
  ((slope_cont κ hp hq n).integral_hasStrictDerivAt _ _).hasDerivAt.const_add _

private theorem approx_smooth (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) (n : ℕ) :
    ContDiff ℝ 1 (approx p q κ n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (approx_hasDerivAt κ hp hq n x).differentiableAt, ?_⟩
  simpa only [funext (fun x => (approx_hasDerivAt κ hp hq n x).deriv)] using slope_cont κ hp hq n

private theorem left_slope (n : ℕ) {t : ℝ} (ht : t ≤ κ) : slope p q κ n t = deriv p t := by
  have h : (n : ℝ) * (t - κ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ht)
  unfold slope weight
  rw [max_eq_left h, min_eq_right zero_le_one]
  ring

private theorem right_slope {t : ℝ} (ht : κ < t) :
    (fun n => slope p q κ n t) =ᶠ[atTop] fun _ => deriv q t := by
  have hp := sub_pos.2 ht
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (t - κ))]
    with n hn
  have h := (div_le_iff₀ hp).1 hn
  unfold slope weight
  rw [min_eq_left (h.trans (le_max_right _ _))]
  ring

private theorem slope_tendsto (t : ℝ) :
    Tendsto (fun n => slope p q κ n t) atTop
      (𝓝 (if t ≤ κ then deriv p t else deriv q t)) := by
  split_ifs with ht
  · exact tendsto_const_nhds.congr' (.of_forall fun n => (left_slope κ n ht).symm)
  · exact tendsto_const_nhds.congr' (right_slope κ (lt_of_not_ge ht)).symm

private theorem approx_tendsto (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) (hmid : p κ = q κ)
    (x : ℝ) :
    Tendsto (fun n => approx p q κ n x) atTop (𝓝 (if x ≤ κ then p x else q x)) := by
  have hdp : Continuous (deriv p) := (contDiff_one_iff_deriv.mp hp).2
  have hdq : Continuous (deriv q) := (contDiff_one_iff_deriv.mp hq).2
  have ftc (r : ℝ → ℝ) (hr : ContDiff ℝ 1 r) (hd : Continuous (deriv r)) :
      (∫ t in κ..x, deriv r t) = r x - r κ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hr.differentiable one_ne_zero) t).hasDerivAt) (hd.intervalIntegrable _ _)
  split_ifs with hx
  · have hc (n : ℕ) : approx p q κ n x = p x := by
      unfold approx
      rw [intervalIntegral.integral_congr (g := deriv p) fun t ht => ?_, ftc p hp hdp]
      · ring
      · rw [uIcc_of_ge hx] at ht
        exact left_slope κ n ht.2
    simp only [hc]
    exact tendsto_const_nhds
  · have hlt : κ < x := lt_of_not_ge hx
    let M := fun t => ‖deriv p t‖ + ‖deriv q t‖
    have hM : Continuous M := hdp.norm.add hdq.norm
    have hInt : Tendsto (fun n => ∫ t in κ..x, slope p q κ n t) atTop
        (𝓝 (∫ t in κ..x, deriv q t)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence M
        (.of_forall fun n => (slope_cont κ hp hq n).aestronglyMeasurable)
      · refine .of_forall fun n => .of_forall fun t _ => ?_
        obtain ⟨h0, h1⟩ := weight_bounds κ n t
        unfold slope
        calc
          _ ≤ _ := norm_add_le _ _
          _ ≤ M t := by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg h0,
              Real.norm_of_nonneg (sub_nonneg.2 h1)]
            exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
              (mul_le_of_le_one_left (norm_nonneg _) h1)
      · exact hM.intervalIntegrable _ _
      · refine .of_forall fun t ht => ?_
        rw [uIoc_of_le hlt.le] at ht
        exact tendsto_const_nhds.congr' (right_slope κ ht.1).symm
    have ht := (tendsto_const_nhds (x := p κ)).add hInt
    rw [ftc q hq hdq, hmid, show q κ + (q x - q κ) = q x by ring] at ht
    simpa only [approx, hmid] using ht

private theorem bounds (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) {lo hi : ℝ}
    (hκ : κ ∈ Icc lo hi) :
    ∃ K, ∀ n, ∀ x ∈ Icc lo hi, |approx p q κ n x| ≤ K ∧ |slope p q κ n x| ≤ K := by
  have hdp : Continuous (deriv p) := (contDiff_one_iff_deriv.mp hp).2
  have hdq : Continuous (deriv q) := (contDiff_one_iff_deriv.mp hq).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    ((hdp.norm.add hdq.norm).continuousOn)
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ Icc lo hi) : |slope p q κ n t| ≤ B := by
    obtain ⟨h0, h1⟩ := weight_bounds κ n t
    have h := hB t ht
    change ‖‖deriv p t‖ + ‖deriv q t‖‖ ≤ B at h
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
    unfold slope
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ ‖deriv p t‖ + ‖deriv q t‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
          (mul_le_of_le_one_left (abs_nonneg _) h1)
      _ ≤ B := h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hb 0 κ hκ)
  have hlen : 0 ≤ hi - lo := sub_nonneg.2 (hκ.1.trans hκ.2)
  refine ⟨|p κ| + B * (hi - lo) + B, fun n x hx => ⟨?_, ?_⟩⟩
  · have hI := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := κ) (b := x)
      (f := slope p q κ n)
      (fun t ht => hb n t (uIcc_subset_Icc hκ hx (uIoc_subset_uIcc ht)))
    have hd : |x - κ| ≤ hi - lo :=
      abs_sub_le_iff.2 ⟨by linarith [hx.2, hκ.1], by linarith [hx.1, hκ.2]⟩
    unfold approx
    calc
      _ ≤ |p κ| + |∫ t in κ..x, slope p q κ n t| := abs_add_le _ _
      _ ≤ |p κ| + B * (hi - lo) := by
        rw [← Real.norm_eq_abs (∫ t in κ..x, _)]
        exact add_le_add le_rfl (hI.trans (mul_le_mul_of_nonneg_left hd hB0))
      _ ≤ _ := le_add_of_nonneg_right hB0
  · exact (hb n x hx).trans (by nlinarith [abs_nonneg (p κ)])

end Knot

/-- Two C¹ pieces agreeing at the knot `κ ∈ [lo, hi]` glue to an approximable profile whose
derivative is the left classical derivative up to `κ` and the right one after it. -/
theorem approx_twoPiece {p q : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) {κ lo hi : ℝ}
    (hκ : κ ∈ Icc lo hi) (hmid : p κ = q κ) :
    Approx lo hi (fun x => if x ≤ κ then p x else q x)
      (fun x => if x ≤ κ then deriv p x else deriv q x) := by
  obtain ⟨K, hK⟩ := Knot.bounds κ hp hq hκ
  have hd (n : ℕ) (x : ℝ) : deriv (Knot.approx p q κ n) x = Knot.slope p q κ n x :=
    (Knot.approx_hasDerivAt κ hp hq n x).deriv
  refine ⟨Knot.approx p q κ, Knot.approx_smooth κ hp hq, Knot.approx_tendsto κ hp hq hmid,
    fun x => ?_, K, fun n x hx => ?_⟩
  · simpa only [hd] using Knot.slope_tendsto (p := p) (q := q) κ x
  · rw [hd]
    exact hK n x hx

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
