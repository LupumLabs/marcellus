import Navier.Analysis.ShearColumnAuxiliaryShift
import Navier.Analysis.ShearColumnDiagonalPrice
import Navier.Analysis.ShearColumnReductionDrift

/-!
# A spend-dependent spectral cover and a single drift evaluation

First select along one trajectory at the original means. Apply the
diagonal test there, then reexpress that same price in the translated
frame. No claim of stationarity after changing frames is needed.
-/

namespace Navier.Shear.Nonlinear.Column.Reduction

open AuxiliaryShift Set

set_option autoImplicit false
noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {r : ℝ → Response H} {x : ℝ → Spectrum ι} {T : ℝ}

/-- Recover the observation from the mean-free, translated launch.
The passive prize is invariant under translation of its trace. -/
structure Frame (c : Response H) (T : ℝ) where
  trace : Trace T c.roll
  horizontal : ℝ
  vertical : ℝ
  spend : c.spend = c.roll^2 + (horizontal^2 + vertical^2)/2
  reading : c.forced = forced trace (fun s => (s-0.13)*vertical)

variable {c : Response H}

def estimate (f : Frame c T) (d : ℝ) :=
  price f.trace (‖c.passive‖^2 / 0.768) 0 d + slope f.trace d ^ 2 / 0.0344

omit [InnerProductSpace ℝ H] in
theorem Frame.bound (f : Frame c T) (peak : LinearPeak T) (budget : c.spend ≤ 14.45)
    (d : ℝ) : LaunchTail.price c + 0.096*f.horizontal^2 ≤ estimate f d := by
  have h := core f.trace peak (c.budget.trans budget) (‖c.passive‖^2 / 0.768)
    f.horizontal d f.vertical
  unfold LaunchTail.price LaunchTail.value estimate
  rw [f.reading,f.spend]
  unfold price at *
  linarith only [h]

theorem cutoff {z : Spectrum ι} {S : ℝ} (restricted : z.Restricted S)
    (budget : S ≤ 14.45) : Real.sqrt (z.tail 119) ≤ 0.0994 := by
  have pos : 0 ≤ z.inside 119 := tsum_nonneg fun i => by
    split <;> simp [z.moment_nonneg]
  have h := (z.cut restricted 119).trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [Real.sqrt_le_iff]
  norm_num at h
  exact ⟨by norm_num, by linarith only [h,pos,budget]⟩

theorem near_cutoff {z : Spectrum ι} {S : ℝ} (restricted : z.Restricted S)
    (budget : S ≤ 3.4) : Real.sqrt (z.tail 92) ≤ 0.10 := by
  have pos : 0 ≤ z.inside 92 := tsum_nonneg fun i => by
    split <;> simp [z.moment_nonneg]
  have h := (z.cut restricted 92).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.sqrt_le_iff]
  norm_num at h
  exact ⟨by norm_num, by linarith only [h,pos,budget]⟩

/-- The cover may choose a different trial drift at each representative.
The spectrum always belongs to the selected launch and its best scalar. -/
theorem supports (p : Orbit r x T) (peak : LinearPeak T)
    (diagonal : ∀ s ∈ Ico (0:ℝ) 4, DiagonalPath (r s) T)
    (frame : ∀ s ∈ Ico (0:ℝ) 4, Frame (r s) T)
    (cover : ∀ s, ∀ hs : s ∈ Ico (0:ℝ) 4, 0.723 < (r s).roll →
      (r s).spend < 14.45 → (x s).Restricted (r s).spend →
      Real.sqrt ((x s).tail 119) ≤ 0.0994 → ∃ d, estimate (frame s hs) d ≤ 1.68) :
    (r 0).Supports 1.68 0.192 := by
  apply AuxiliaryShift.supports p ⟨peak.time.1.le,peak.time.2.le⟩
  intro s hs _ _ restricted _
  apply ((diagonal s hs).core_iff peak).mpr
  intro roll budget
  obtain ⟨d,hd⟩ := cover s hs roll budget restricted (cutoff restricted budget.le)
  have h := (frame s hs).bound peak budget.le d
  apply ((r s).supports_iff (by norm_num : (0:ℝ) < 0.192)).mp
  apply LaunchTail.price_iff_supports.mp
  linarith only [h,hd,sq_nonneg (frame s hs).horizontal]

end
end Navier.Shear.Nonlinear.Column.Reduction

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.Frame.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.Frame.bound

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.cutoff

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.near_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.near_cutoff

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.supports
