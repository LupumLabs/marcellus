import Navier.Analysis.ShearMixedBound
import Navier.Analysis.ShearCurvature

/-!
# Explicit uniform remainders for the optimized reading

The mixed derivative majorant is deliberately coarse. Curvature uses
a second-order coefficient bound and the fourth-order remainder.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

open Jet
open scoped ContDiff

variable {T ε : ℝ}

private theorem block_weight (i j : ℕ) :
    W (List.replicate j true ++ List.replicate i false) =
      (10^10:ℝ)^j * (10^6:ℝ)^i := by
  have rep (b : Bool) (n : ℕ) :
      W (List.replicate n b) = (if b then (10^10:ℝ) else 10^6)^n := by
    induction n with
    | zero => simp [W]
    | succ n ih => rw [List.replicate_succ, W, ih, pow_succ' _ n]
  simp [W_append, rep]

theorem mixed_bound (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (he : |ε| < 0.00000129) (i j : ℕ) (hn : i + j ∈ Icc 1 6) :
    |iteratedDeriv j (fun e => iteratedDeriv i (fun t => normalized (t,e)) T) ε| ≤
      564 * ((10^10:ℝ)^j * (10^6:ℝ)^i) := by
  have sm := (smooth_optimum checks).contDiffAt
    (open_window.mem_nhds (show (T,ε) ∈ window from ⟨ht,abs_lt.mp he⟩))
  rw [← Real.norm_eq_abs, ← D_time_amp i j sm, ← block_weight]
  rw [mem_Icc] at hn
  exact mixed_value checks ht he _ (by simp; omega) (by simp; omega)

theorem correction_bound (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (i : ℕ) (hi : i ≤ 2) :
    |iteratedDeriv i correction T| ≤ 282 * 10^20 * (10^6:ℝ)^i := by
  rw [correction, iteratedDeriv_shearCoeff (smooth_optimum checks) i ht,
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := mixed_bound checks ht (ε := 0) (by norm_num) i 2 ⟨by omega, by omega⟩
  generalize (10^6:ℝ)^i = m at h ⊢
  norm_num at h ⊢
  linarith only [h]

/-- Valid on the entire open rectangle, with one extra factor of 10⁶
per time derivative. -/
theorem taylor_bound (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (he : |ε| < 0.00000129) (i : ℕ) (hi : i ≤ 2) :
    |iteratedDeriv i (fun s => normalized (s,ε)) T - iteratedDeriv i G T -
      ε^2 * iteratedDeriv i correction T| ≤ 24 * 10^40 * (10^6:ℝ)^i * ε^4 := by
  have h := uniform_taylor_of_bound (smooth_optimum checks)
    (fun t _ e _ => normalized_even t e) he i ht (ε := ε) le_rfl
    (fun e h => mixed_bound checks ht ((abs_le.mpr h).trans_lt he) i 4 ⟨by omega, by omega⟩)
  simp only [normalized_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have pos : 0 ≤ (10^6:ℝ)^i := by positivity
  generalize (10^6:ℝ)^i = m at pos ⊢
  norm_num
  linarith only [pos]

theorem small_change (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (he : |ε| ≤ 1 / 10^19) (i : ℕ) (hi : i ≤ 2) :
    |iteratedDeriv i (fun s => normalized (s,ε)) T - iteratedDeriv i G T| ≤
      300 * 10^20 * (10^6:ℝ)^i * ε^2 := by
  have h := taylor_bound checks ht (he.trans_lt (by norm_num)) i hi
  have a : ε^2 ≤ (1 / 10^19:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  have e := mul_le_mul_of_nonneg_left a
    (show 0 ≤ (10^6:ℝ)^i * ε^2 by positivity)
  rw [abs_le] at h ⊢
  have c := abs_le.mp (correction_bound checks ht i hi)
  have pos : 0 ≤ (10^6:ℝ)^i * ε^2 := by positivity
  generalize (10^6:ℝ)^i = m at h c e pos ⊢
  norm_num at h c e ⊢
  constructor <;> linarith only [h.1,h.2,e,
    mul_le_mul_of_nonneg_left c.1 (sq_nonneg ε), mul_le_mul_of_nonneg_left c.2 (sq_nonneg ε),
    pos]

theorem time_smooth {t : ℝ} (checks : ValidMargins) (he : |ε| < 0.00000129)
    (ht : t ∈ Ioo (0.598:ℝ) 0.7) : ContDiffAt ℝ 2 (fun s => normalized (s,ε)) t := by
  have h : (t,ε) ∈ window := ⟨ht,abs_lt.mp he⟩
  have sm := (smooth_optimum checks).contDiffAt (open_window.mem_nhds h)
  exact (sm.comp t (contDiffAt_id.prodMk contDiffAt_const)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)

theorem curvature (checks : ValidMargins) (he : |ε| ≤ 1 / 10^19) :
    Retiming.Curvature (fun t => normalized (t,ε)) 0.62329 0.67330 8 10 := by
  apply curvature_of_close
  · exact fun _ ht => time_smooth checks (he.trans_lt (by norm_num)) ht
  intro t ht
  have ha : t ∈ Ioo (0.598:ℝ) 0.7 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have a : ε^2 ≤ (1 / 10^19:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  exact (small_change checks ha he 2 le_rfl).trans (by linarith only [a])

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.mixed_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.mixed_bound

/-- info: 'Navier.Shear.Nonlinear.Fourier.correction_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.correction_bound

/-- info: 'Navier.Shear.Nonlinear.Fourier.taylor_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.taylor_bound

/-- info: 'Navier.Shear.Nonlinear.Fourier.curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.curvature
