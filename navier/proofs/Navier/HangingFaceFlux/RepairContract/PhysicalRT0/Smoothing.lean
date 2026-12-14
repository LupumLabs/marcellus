import Navier.HangingFaceFlux.RepairContract.TargetGap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! C¹ approximation of a continuous two-piece scalar with one interior knot.
Blend the two classical derivatives and integrate from their common nodal value. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (lo hi)

noncomputable section

structure TwoPiece where
  val : Fin 2 → ℝ → ℝ
  smooth : ∀ c, ContDiff ℝ 1 (val c)
  middle : val 0 (1/2) = val 1 (1/2)

namespace TwoPiece

private def weight (n : ℕ) (t : ℝ) : ℝ := min 1 (max 0 ((n:ℝ)*(t-1/2)))
private theorem weight_bounds (n : ℕ) (t : ℝ) : 0 ≤ weight n t ∧ weight n t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Continuous derivative interpolant with transition width decreasing to zero. -/
def slope (f : TwoPiece) (n : ℕ) (t : ℝ) : ℝ :=
  (1-weight n t) * deriv (f.val 0) t + weight n t * deriv (f.val 1) t

theorem slope_cont (f : TwoPiece) (n : ℕ) : Continuous (slope f n) := by
  have h (c) : Continuous (deriv (f.val c)) := (contDiff_one_iff_deriv.mp (f.smooth c)).2
  unfold slope weight
  fun_prop

def approx (f : TwoPiece) (n : ℕ) (x : ℝ) : ℝ := f.val 0 (1/2) + ∫ t in (1/2:ℝ)..x, slope f n t

theorem approx_hasDerivAt (f : TwoPiece) (n : ℕ) (x : ℝ) : HasDerivAt (f.approx n) (f.slope n x) x := by
  exact ((f.slope_cont n).integral_hasStrictDerivAt _ _).hasDerivAt.const_add _

theorem approx_smooth (f : TwoPiece) (n : ℕ) : ContDiff ℝ 1 (f.approx n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (f.approx_hasDerivAt n x).differentiableAt, ?_⟩
  simpa only [funext (fun x => (f.approx_hasDerivAt n x).deriv)] using f.slope_cont n

private theorem slope_le (f : TwoPiece) (n : ℕ) (t : ℝ) :
    ‖f.slope n t‖ ≤ ‖deriv (f.val 0) t‖ + ‖deriv (f.val 1) t‖ := by
  obtain ⟨h0,h1⟩ := weight_bounds n t
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
        (mul_le_of_le_one_left (norm_nonneg _) h1)

private theorem left_slope (f : TwoPiece) (n : ℕ) {t : ℝ} (ht : t ≤ 1/2) :
    f.slope n t = deriv (f.val 0) t := by
  have h : (n:ℝ)*(t-1/2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ht)
  unfold slope weight
  rw [max_eq_left h, min_eq_right zero_le_one]
  ring

private theorem right_slope (f : TwoPiece) {t : ℝ} (ht : 1/2 < t) :
    (fun n => f.slope n t) =ᶠ[atTop] fun _ => deriv (f.val 1) t := by
  have hp := sub_pos.2 ht
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/(t-1/2))] with n hn
  have h := (div_le_iff₀ hp).1 hn
  unfold slope weight
  rw [min_eq_left (h.trans (le_max_right _ _))]
  ring

theorem slope_tendsto (f : TwoPiece) (c : Fin 2) {t : ℝ} (ht : t ∈ Ioc (lo c) (hi c)) :
    Tendsto (fun n => f.slope n t) atTop (𝓝 (deriv (f.val c) t)) := by
  fin_cases c
  · exact tendsto_const_nhds.congr' (.of_forall fun n => (f.left_slope n (by simpa [hi, lo] using ht.2)).symm)
  · exact tendsto_const_nhds.congr' (f.right_slope (by simpa [lo] using ht.1)).symm

theorem approx_tendsto (f : TwoPiece) (c : Fin 2) {x : ℝ} (hx : x ∈ Ioc (lo c) (hi c)) :
    Tendsto (fun n => f.approx n x) atTop (𝓝 (f.val c x)) := by
  let M := fun t => ‖deriv (f.val 0) t‖ + ‖deriv (f.val 1) t‖
  have hd (k) : Continuous (deriv (f.val k)) := (contDiff_one_iff_deriv.mp (f.smooth k)).2
  have hm : Continuous M := (hd 0).norm.add (hd 1).norm
  have hInt : Tendsto (fun n => ∫ t in (1/2:ℝ)..x, f.slope n t) atTop
      (𝓝 (∫ t in (1/2:ℝ)..x, deriv (f.val c) t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence M
      (.of_forall fun n => (f.slope_cont n).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun t _ => f.slope_le n t) (hm.intervalIntegrable _ _)
    apply Eventually.of_forall
    intro t ht
    apply f.slope_tendsto c
    fin_cases c
    · norm_num [lo, hi] at hx ⊢
      rw [uIoc_of_ge hx.2] at ht
      exact ⟨hx.1.trans ht.1, ht.2⟩
    · norm_num [lo, hi] at hx ⊢
      rw [uIoc_of_le hx.1.le] at ht
      exact ⟨ht.1, ht.2.trans hx.2⟩
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (1/2:ℝ)) (b := x) (fun t _ => ((f.smooth c).differentiable one_ne_zero t).hasDerivAt)
    ((hd c).intervalIntegrable _ _)
  have hmid : f.val 0 (1/2) = f.val c (1/2) := by fin_cases c <;> first | rfl | exact f.middle
  have ht := (tendsto_const_nhds (x := f.val 0 (1/2))).add hInt
  rw [hf, hmid, show f.val c (1/2) + (f.val c x - f.val c (1/2)) = f.val c x by ring] at ht
  simpa only [approx, hmid] using ht

/-- One compact-interval bound controls both the smoothing sequence and its derivatives. -/
theorem bounds (f : TwoPiece) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n (x : ℝ), x ∈ Icc 0 1 →
    ‖f.approx n x‖ ≤ K ∧ ‖f.slope n x‖ ≤ K := by
  have hd (k) : Continuous (deriv (f.val k)) := (contDiff_one_iff_deriv.mp (f.smooth k)).2
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((hd 0).norm.add (hd 1).norm).continuousOn)
  let B := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1) : ‖f.slope n t‖ ≤ B := by
    apply (f.slope_le n t).trans
    have h := hK t ht
    change ‖‖deriv (f.val 0) t‖ + ‖deriv (f.val 1) t‖‖ ≤ K at h
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  refine ⟨‖f.val 0 (1/2)‖ + B, add_nonneg (norm_nonneg _) hB, fun n x hx => ?_⟩
  refine ⟨(norm_add_le _ _).trans (add_le_add le_rfl ?_), (hb n x hx).trans (by linarith [norm_nonneg (f.val 0 (1/2))])⟩
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := (1/2:ℝ)) (b := x)
    (fun t ht => hb n t (uIcc_subset_Icc (by constructor <;> norm_num) hx (uIoc_subset_uIcc ht)))
  exact hI.trans (mul_le_of_le_one_right hB (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))

end TwoPiece
end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
