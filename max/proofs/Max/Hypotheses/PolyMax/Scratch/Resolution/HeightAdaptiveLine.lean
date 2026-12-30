import Max.Hypotheses.PolyMax.Angular.Tail
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDecay

/-! # Identifying the real component coefficients

The library remainder gives convergence at a local radius. Uniqueness
of the real Taylor coefficients identifies the angular moments with
actual directional derivatives at every scale. The coarse constants
in the auxiliary convergence proof do not enter the estimates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveLine

open Electrostatics Complex Angular SplitScale Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x b : Space} {t s : ℝ}

def coeff (p : Fin n → Space) (q : Fin n → ℝ) (x b : Space) (t : ℝ)
    (F : Frame) (k : ℕ) := ((data p q x b t).radial F k).re

def line (p : Fin n → Space) (q : Fin n → ℝ) (x b : Space) (F : Frame) (s : ℝ) :=
  ⟪b,field p q (x+s • F.u)⟫

theorem scale (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (b : Space)
    (s t : ℝ) (F : Frame) (k : ℕ) :
    coeff p q x b (s*t) F k = s^k * coeff p q x b t F k := by
  have eq : (data p q x b (s*t)).radial F k = (s:ℂ)^k * (data p q x b t).radial F k := by
    rw [Data.radial,Data.radial,← mean_mul]
    refine Real.circleAverage_congr_sphere fun ζ h => ?_
    let z := F.null ζ (sphere_norm h)
    change (data p q x b (s*t)).moment k z.coord = (s:ℂ)^k*(data p q x b t).moment k z.coord
    rw [moment_eq off,moment_eq off,Angular.rescale]
  rw [coeff,coeff,eq,← ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem expand (tp : 0 < t) (far : ∀ i, 8*t ≤ dist x (p i)) (small : |s| ≤ 1)
    (q : Fin n → ℝ) (b : Space) (F : Frame) :
    HasSum (fun j => s^j * coeff p q x b t F j) (line p q x b F (s*t)) := by
  let D := data p q x b t
  let m := 2*Fintype.card (Fin n)
  obtain ⟨B,bp,bound⟩ := D.exists_bounds m
  have off (i : Fin n) : x ≠ p i := dist_pos.mp (by linarith [far i])
  have est (j : ℕ) : ‖D.radial F j‖ ≤ 16^m * B * (1/4)^j := by
    rw [Data.radial]
    apply norm_mean_le
    intro ζ h
    let z := F.null ζ h
    change ‖D.moment j z.coord‖ ≤ _
    rw [show D = _ from rfl,moment_eq off]
    apply (z.component_recurrence F.nu tp far q b).decay bp _ j
    intro l hl
    rw [← moment_eq off]
    exact bound z F.nu l hl
  let f := fun j : ℕ => (s:ℂ)^j * D.radial F j
  have sm : Summable f := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1)).mul_left (16^m * B)) ?_
    intro j
    rw [show f j = _ from rfl,norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) small)).trans
      (est j)
  have h : HasSum f (line p q x b F (s*t):ℂ) := by
    apply sm.hasSum_iff_tendsto_nat.mpr
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1)).const_mul (2*16^m*B)
    rw [mul_zero] at lim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) lim
    rw [norm_sub_rev]
    exact Angular.remainder tp far rfl bp bound small (by norm_num) F j
  simpa only [f,D,coeff,← ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using
    Complex.hasSum_re h

variable [NeZero n]

theorem analytic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (b : Space) (F : Frame) :
    HasFPowerSeriesAt (line p q x b F)
      (FormalMultilinearSeries.ofScalars ℝ (coeff p q x b 1 F)) 0 := by
  let r := gap p x / 8
  have rp : 0 < r := div_pos (gap_pos off) (by norm_num)
  have far (i : Fin n) : 8*r ≤ dist x (p i) := by unfold r; linarith only [nearest p x i]
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) rp] with s hs
  have small : |s/r| ≤ 1 := by
    rw [abs_div,abs_of_pos rp,div_le_one rp]
    simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le
  have h := expand rp far small q b F
  rw [div_mul_cancel₀ _ rp.ne'] at h
  rw [zero_add]
  apply h.congr_fun
  intro j
  symm
  change _ = s^j * ((FormalMultilinearSeries.ofScalars ℝ (coeff p q x b 1 F)) j
    (fun _ => (1:ℝ)))
  rw [FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one,
    show coeff p q x b r F j = _ from
      (by simpa only [mul_one] using scale off q b r 1 F j :
        coeff p q x b r F j = r^j * coeff p q x b 1 F j),
    ← mul_assoc,← mul_pow,div_mul_cancel₀ _ rp.ne']

theorem derivative (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (b : Space)
    (t : ℝ) (F : Frame) (k : ℕ) :
    coeff p q x b t F k = t^k / (k.factorial:ℝ) * iteratedDeriv k (line p q x b F) 0 := by
  obtain ⟨r,h⟩ := analytic off q b F
  rw [iteratedDeriv_eq_iteratedFDeriv,← h.factorial_smul 1 k,
    FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one,nsmul_eq_mul]
  have f := scale off q b t 1 F k
  rw [mul_one] at f
  rw [f]
  have nz : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveLine
