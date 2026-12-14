import Navier.Analysis.OrbitTransfer
import Navier.CyclicTail.Capture.Curvature
import Navier.CyclicTail.PeakCenter

/-!
# From full-space measurements to the global peak

The captured checker supplies the strict upper curvature test. The opposite
inequality and the center slope come from the same oriented branch.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Filter Topology Navier.Analysis MeasuredOrbit ReducedCurvature Aeneas.Std
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u z : Lattice} {r : ℝ}

private theorem measured_upper {t : ℝ} {v : ℝ → Lattice}
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt candidateGram v candidateGainSq s)
    (b : Bounds candidateGram (v t) z (candidateGainSq t) t) :
    deriv (deriv (fun s => Real.log (candidateGainSq s) / 2)) t < -0.49 := by
  refine peak_curvature_sound _ curvature_budget_example (u := 0.00001) (by norm_num)
    h (candidateGram_family.diff₂ t) (lt_of_lt_of_le (by norm_num) b.value.1) ?_ z ?_ ?_ ?_ ?_
  · intro y hy
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (b.gap y hy)
    norm_num [UScalar.ofNatCore_val_eq]
  · exact b.fixed.2.trans (by norm_num [UScalar.ofNatCore_val_eq])
  · norm_num [UScalar.ofNatCore_val_eq]
    linarith only [b.value.2]
  · exact b.energy.trans (by norm_num [UScalar.ofNatCore_val_eq])
  · exact b.solve.trans (by norm_num [UScalar.ofNatCore_val_eq])

/-- Neither branch regularity nor the curvature of the gain is an input. -/
theorem measured_cell (m : Measurements candidateGram u z) :
    PeakCell.Certificate (fun t => Real.log (candidateGainSq t) / 2)
      0.27608 0.27610 center 0.00000344 0.49 ∧
    ∀ t ∈ cell, -1 ≤ deriv (deriv (fun s => Real.log (candidateGainSq s) / 2)) t := by
  obtain ⟨v, hv⟩ := candidate_branch m
  have high (t : ℝ) (ht : t ∈ cell) : 0.9661 < candidateGainSq t := by
    have upper := (candidateGram_edge t).1 u
    rw [m.unit, one_pow, mul_one] at upper
    exact (m.neighborhood candidateGram_family ht).self_of_nhds.2.2.2.trans_le upper
  have data (t : ℝ) (ht : t ∈ cell) := m.bounds candidateGram_family ht
    (hv t ht).1 (hv t ht).2 (high t ht)
  have pos (t : ℝ) (ht : t ∈ cell) : 0 < candidateGainSq t := lt_trans (by norm_num) (high t ht)
  have hc : center ∈ cell := by norm_num [center, cell]
  refine ⟨PeakCell.peak_cell_certificate ?_ ?_ ?_ (m.center_slope candidateGram_family
    (hv center hc).1 (hv center hc).2 (high center hc)), fun t ht =>
      (data t ht).lower (hv t ht).1 (candidateGram_family.diff₂ t)⟩
  · exact fun t ht => (((eigenvalue_deriv (hv t ht).1).log (pos t ht).ne').div_const 2).differentiableAt
  · exact fun t ht => (log_second (hv t ht).1 (candidateGram_family.diff₂ t)
      (pos t ht)).differentiableAt
  · exact fun t ht => (measured_upper (hv t ht).1 (data t ht)).le

/-- The outer exclusions and the measured orbit all refer to the same
projected flow. The numerical premises still require full-lattice bounds. -/
theorem PeakNodes.continuation_of_measurements (h : PeakNodes) (nodes : RivalNodes)
    (outer : OuterHeights) (m : Measurements candidateGram u z)
    (rate : r ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014) :
    (∃! t, RatePeakTime r t) ∧ DifferentiableAt ℝ logRatePeak r ∧
      deriv logRatePeak r ∈ Set.Ioo (0.27608 : ℝ) 0.27610 ∧
      RatePeakTime r (deriv logRatePeak r) ∧
      HasDerivAt (deriv logRatePeak)
        (-deriv (deriv (fun s => Real.log (candidateGainSq s) / 2)) (deriv logRatePeak r))⁻¹ r ∧
      deriv (deriv logRatePeak) r ∈ Set.Icc 1 (100 / 49) := by
  obtain ⟨localPeak, floor⟩ := measured_cell m
  exact h.continuation_of_heights nodes outer localPeak floor rate

/-- The lattice supplies all three derivative estimates. The only local
numerical inputs are a center count and actions on two fixed vectors. -/
theorem PeakNodes.continuation_of_center (h : PeakNodes) (nodes : RivalNodes)
    (outer : OuterHeights) (input : deletedFixed u) (correction : deletedFixed z)
    (actions : CenterActions flowGram u z) (count : CenterCount)
    (rate : r ∈ Set.Ioo (0.0499986 : ℝ) 0.0500014) :
    (∃! t, RatePeakTime r t) ∧ DifferentiableAt ℝ logRatePeak r ∧
      deriv logRatePeak r ∈ Set.Ioo (0.27608 : ℝ) 0.27610 ∧
      RatePeakTime r (deriv logRatePeak r) ∧
      HasDerivAt (deriv logRatePeak)
        (-deriv (deriv (fun s => Real.log (candidateGainSq s) / 2)) (deriv logRatePeak r))⁻¹ r ∧
      deriv (deriv logRatePeak) r ∈ Set.Icc 1 (100 / 49) := by
  exact h.continuation_of_measurements nodes outer
    (measurements_of_deleted input correction actions count) rate

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.measured_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.measured_cell

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_measurements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_measurements

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_center
