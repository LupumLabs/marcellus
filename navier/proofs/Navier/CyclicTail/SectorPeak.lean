import Navier.Analysis.PeakCell
import Navier.CyclicTail.PeakRate

/-!
# From one sector to the full transient peak

The candidate is measured in squared gain. Inclusion is needed only on
the closed inner cell. On the outer window the other sectors need only
stay below the witness, even if the candidate loses away from the peak.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Set Navier.Analysis.PeakCell

set_option autoImplicit false

/-- The coarse grid excludes the exterior. The two remaining exclusions
are the rival sectors and the candidate away from the curvature cell. -/
theorem PeakNodes.unique_of_sector (h : PeakNodes) {μ : ℝ → ℝ}
    (cell : Certificate (fun t => Real.log (μ t) / 2) 0.27608 0.27610 0.27609 0.00000344 0.49)
    (high : peakLower ^ 2 < μ 0.27609)
    (positive : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, 0 < μ t)
    (included : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, μ t ≤ ‖weightedFlow t‖ ^ 2)
    (rivals : ∀ t ∈ Ioo (47 / 200 : ℝ) (13 / 40),
      μ 0.27609 ≤ ‖weightedFlow t‖ ^ 2 → ‖weightedFlow t‖ ^ 2 ≤ μ t)
    (outside : ∀ t ∈ Ioo (47 / 200 : ℝ) (13 / 40), t ∉ Icc (0.27608 : ℝ) 0.27610 →
      ∃ u ∈ Icc (0.27608 : ℝ) 0.27610, μ t < μ u) :
    (∃! t, RatePeakTime (1 / 20) t) ∧ DifferentiableAt ℝ logRatePeak (1 / 20) := by
  obtain ⟨_, _, _, bound⟩ := h.attained
  have dominated (t : ℝ) (ht : t ∈ Icc (0.27608 : ℝ) 0.27610) : μ t ≤ peak ^ 2 :=
    (included t ht).trans (pow_le_pow_left₀ (norm_nonneg _) (bound t
      (le_trans (by norm_num) ht.1)) 2)
  have center := dominated _ (Ioo_subset_Icc_self cell.center)
  have low : peakLower < peak :=
    lt_of_pow_lt_pow_left₀ 2 (le_trans (norm_nonneg _) (bound 0 le_rfl)) (high.trans_le center)
  obtain ⟨s, hs, _, _, strict⟩ := cell.winner (peak_cell_margin (δ := 0) (by norm_num))
  have only (t : ℝ) (ht : RatePeakTime (1 / 20) t) : t = s := by
    have eq := ht.twentieth
    rw [ht.value, rateScore, sub_self, zero_mul, zero_add, Real.exp_log (weightedFlow_pos _)] at eq
    have loc := (h.localize low t 20 ht.1 (by norm_num) eq).2
    have wins := rivals t loc
    rw [eq] at wins
    have win := wins center
    have mem : t ∈ Icc (0.27608 : ℝ) 0.27610 := by
      by_contra missed
      obtain ⟨u, hu, better⟩ := outside t loc missed
      exact better.not_ge ((dominated u hu).trans win)
    by_contra ne
    have loss := strict t mem ne
    simp only [tilt, zero_mul, add_zero, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)] at loss
    have top := (dominated s (Ioo_subset_Icc_self hs)).trans win
    exact loss.not_ge (Real.log_le_log (positive s (Ioo_subset_Icc_self hs)) top)
  have term := rate_terminal h.terminal (show (1 / 20 : ℝ) < 3 / 50 by norm_num)
  have pos : (0 : ℝ) < 7 / 10 := by norm_num
  obtain ⟨t, _, ht⟩ := ratePeakTime_exists pos term
  have unique : ∃! t, RatePeakTime (1 / 20) t :=
    ⟨t, ht, fun u hu => (only u hu).trans (only t ht).symm⟩
  exact ⟨unique, (ratePeak_differentiable_iff pos term).mpr unique⟩

end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector
