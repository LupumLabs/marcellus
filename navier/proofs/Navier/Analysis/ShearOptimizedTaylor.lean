import Navier.Analysis.ShearWindowPeak
import Navier.Analysis.ShearPeakRemainder

/-!
# Location and benefit of retiming the selected Fourier optimum

Keep the displacement budget adjustable. A sharp estimate on the
slope coefficient improves both errors without repeating the argument.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T p ε : ℝ}

theorem anchor_slope (checks : ValidMargins) (peak : LinearPeak T) (he : |ε| < 0.00000129) :
    |deriv (fun t => normalized (t,ε)) T - ε^2 * deriv correction T| ≤
      24 * 10^46 * (ε^2)^2 := by
  have ht : T ∈ Ioo (0.598:ℝ) 0.7 := ⟨by linarith [peak.time.1], by linarith [peak.time.2]⟩
  have est := taylor_bound checks ht he 1 (by decide)
  rw [iteratedDeriv_one,iteratedDeriv_one,iteratedDeriv_one,peak.stationary,sub_zero] at est
  exact est.trans_eq (by ring)

theorem WindowPeak.physical (win : WindowPeak T ε p) (he : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc (0.598:ℝ) 0.7) (hne : t ≠ p) :
    optimum t ε < optimum p ε := by
  rw [← normalized_physical _ he, ← normalized_physical _ he]
  exact mul_lt_mul_of_pos_left (win.strict t ht hne) (sq_pos_of_pos he)

theorem WindowPeak.expansion (win : WindowPeak T ε p) (checks : ValidMargins)
    (peak : LinearPeak T) (he : ε ∈ Ioc (0:ℝ) (1 / 10^19)) {B : ℝ}
    (hb : 0 ≤ B) (hdisp : |p-T| ≤ B * ε^2) :
    let k := deriv correction T
    let g := iteratedDeriv 2 G T
    let a := (24 * 10^46 + 4 * 10^34 * B) / 8
    |p-T + ε^2*k/g| ≤ a * ε^4 ∧
    |optimum p ε - optimum T ε + ε^6*k^2/(2*g)| ≤
      (24 * 10^46 * B + 2 * 10^34 * B^2 + 5*a^2*ε^2) * ε^8 := by
  intro k g a
  have hT : T ∈ Icc (0.62329:ℝ) 0.67330 :=
    ⟨by linarith [peak.time.1],by linarith [peak.time.2]⟩
  have amp : |ε| ≤ 1 / 10^19 := (abs_of_pos he.1).le.trans he.2
  have small := amp.trans_lt (by norm_num : (1:ℝ)/10^19 < 0.00000129)
  have hg : g ∈ Icc (-10) (-8) := Icc_subset_Icc (by norm_num) (by norm_num) (G_curvature hT)
  have change (s) (hs : s ∈ uIcc T p) :
      ContDiffAt ℝ 2 (fun t => normalized (t,ε)) s ∧
      |iteratedDeriv 2 (fun t => normalized (t,ε)) s - g| ≤ 4 * 10^34 * ε^2 := by
    have pin := Ioo_subset_Icc_self win.inside
    have mem : s ∈ Icc (0.62329:ℝ) 0.67330 := by
      rw [mem_uIcc] at hs
      rcases hs with h|h
      · exact ⟨hT.1.trans h.1,h.2.trans pin.2⟩
      · exact ⟨pin.1.trans h.1,h.2.trans hT.2⟩
    have near : |s-T| ≤ |p-T| := by
      rw [mem_uIcc] at hs
      rw [abs_le]
      rcases hs with h|h <;> constructor <;>
        linarith only [h.1,h.2,neg_le_abs (p-T),le_abs_self (p-T),abs_nonneg (p-T)]
    have ht : s ∈ Ioo (0.598:ℝ) 0.7 := ⟨by linarith [mem.1],by linarith [mem.2]⟩
    refine ⟨time_smooth checks small ht, (abs_sub_le _ (iteratedDeriv 2 G s) _).trans ?_⟩
    refine (add_le_add (small_change checks ht amp 2 le_rfl) (G_curvature_change mem hT)).trans ?_
    have d := near.trans win.distance
    norm_num at d ⊢
    linarith only [d,sq_nonneg ε]
  have h := Retiming.peak_remainder (sq_nonneg ε) (by norm_num) hb (by norm_num)
    win.stationary (anchor_slope checks peak small) hg hdisp change
  rw [← normalized_physical _ he.1, ← normalized_physical _ he.1]
  constructor
  · exact h.1.trans_eq (by unfold a; ring)
  · rw [← mul_sub, show ε^6 = (ε^2)^3 by ring]
    exact h.2.trans_eq (by unfold a; ring)

/-- This conclusion needs the true operator slope at the anchor only.
No polynomial identification is assumed at other times. -/
theorem WindowPeak.earlier (win : WindowPeak T ε p) (checks : ValidMargins)
    (peak : LinearPeak T) (he : ε ∈ Ioc (0:ℝ) (1 / 10^25))
    (signal : -deriv correction T ∈ Icc 0.74845239 0.74845241) :
    T-p ∈ Icc (0.0746 * ε^2) (0.094 * ε^2) := by
  have hT : T ∈ Icc (0.62329:ℝ) 0.67330 :=
    ⟨by linarith [peak.time.1],by linarith [peak.time.2]⟩
  have amp : |ε| ≤ 1 / 10^25 := (abs_of_pos he.1).le.trans he.2
  have c := curvature checks (amp.trans (by norm_num : (1:ℝ)/10^25 ≤ 1/10^19))
  have er := anchor_slope checks peak (amp.trans_lt (by norm_num : (1:ℝ)/10^25 < 0.00000129))
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1.le he.2 2) (sq_nonneg ε)
  have lo := mul_le_mul_of_nonneg_left signal.1 (sq_nonneg ε)
  have hi := mul_le_mul_of_nonneg_left signal.2 (sq_nonneg ε)
  have hs : -deriv (fun t => normalized (t,ε)) T ∈ Icc (0.746 * ε^2) (0.751 * ε^2) := by
    rw [abs_le] at er
    norm_num at cap er
    constructor <;> linarith only [er.1,er.2,cap,lo,hi,sq_nonneg ε]
  have pin := Ioo_subset_Icc_self win.inside
  have lt : p < T := by
    by_contra! h
    rcases h.eq_or_lt with rfl|gt
    · linarith only [win.stationary,hs.1,sq_pos_of_pos he.1]
    linarith only [win.stationary,hs.1,(c.drop _ hT _ pin gt).1,gt,sq_pos_of_pos he.1]
  obtain ⟨a,b⟩ := c.drop _ pin _ hT lt
  constructor <;> linarith only [a,b,win.stationary,hs.1,hs.2,sq_nonneg ε]

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.anchor_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.anchor_slope

/-- info: 'Navier.Shear.Nonlinear.Fourier.WindowPeak.physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.WindowPeak.physical

/-- info: 'Navier.Shear.Nonlinear.Fourier.WindowPeak.expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.WindowPeak.expansion

/-- info: 'Navier.Shear.Nonlinear.Fourier.WindowPeak.earlier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.WindowPeak.earlier
