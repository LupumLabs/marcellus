import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum

/-! Conditional readout of the finite-time peak gain.

The premises are a lower bound at `46/5` seconds and pointwise upper bounds on
four time intervals. The intended gain ranges over all input directions at each
time. Compact attainment uses continuity on the peak interval. -/

namespace Navier.Stokes3Analytic.TransientGain

open Set

noncomputable section

/-- The published lower witness and the four upper time slabs for pointwise energy gain. -/
structure PublishedPeakLedger (g : ℝ → ℝ) : Prop where
  witness : 1.8310763 ≤ g (46 / 5)
  early : ∀ t ∈ Icc 0 7, g t ≤ 1.830479
  peak : ∀ t ∈ Icc 7 40, g t ≤ 1.834884
  middle : ∀ t ∈ Icc 40 700, g t ≤ 1.826024
  late : ∀ t ∈ Ici 700, g t ≤ 1.829644

def windowSup (g : ℝ → ℝ) (T : ℝ) : ℝ := sSup (g '' Icc 0 T)
def allTimeSup (g : ℝ → ℝ) : ℝ := sSup (g '' Ici 0)

private theorem witness_in_window {T : ℝ} (hT : 40 ≤ T) : (46 / 5 : ℝ) ∈ Icc 0 T :=
  ⟨by norm_num, (by norm_num : (46 / 5 : ℝ) ≤ 40).trans hT⟩

variable {g : ℝ → ℝ} (ledger : PublishedPeakLedger g)

include ledger

theorem PublishedPeakLedger.pointwise_upper {t : ℝ} (ht : 0 ≤ t) : g t ≤ 1.834884 := by
  rcases le_or_gt t 7 with h₇ | h₇
  · exact (ledger.early t ⟨ht, h₇⟩).trans (by norm_num)
  rcases le_or_gt t 40 with h₄₀ | h₄₀
  · exact ledger.peak t ⟨h₇.le, h₄₀⟩
  rcases le_or_gt t 700 with h₇₀₀ | h₇₀₀
  · exact (ledger.middle t ⟨h₄₀.le, h₇₀₀⟩).trans (by norm_num)
  · exact (ledger.late t h₇₀₀.le).trans (by norm_num)

theorem PublishedPeakLedger.outside_lt_witness {t : ℝ}
    (ht : 0 ≤ t) (houtside : t ∉ Ioo 7 40) : g t < g (46 / 5) := by
  rcases le_or_gt t 7 with h₇ | h₇
  · exact ((ledger.early t ⟨ht, h₇⟩).trans_lt (by norm_num)).trans_le ledger.witness
  have h₄₀ : 40 ≤ t := le_of_not_gt fun h => houtside ⟨h₇, h⟩
  rcases le_or_gt t 700 with h₇₀₀ | h₇₀₀
  · exact ((ledger.middle t ⟨h₄₀, h₇₀₀⟩).trans_lt (by norm_num)).trans_le ledger.witness
  · exact ((ledger.late t h₇₀₀.le).trans_lt (by norm_num)).trans_le ledger.witness

private theorem PublishedPeakLedger.all_bdd : BddAbove (g '' Ici 0) := by
  refine ⟨1.834884, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ledger.pointwise_upper ht

theorem PublishedPeakLedger.windowSup_eq_allTime {T : ℝ} (hT : 40 ≤ T) :
    windowSup g T = allTimeSup g := by
  have hsubset : g '' Icc 0 T ⊆ g '' Ici 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem g ht.1
  have hw : g (46 / 5) ∈ g '' Icc 0 T := mem_image_of_mem g (witness_in_window hT)
  change sSup (g '' Icc 0 T) = sSup (g '' Ici 0)
  apply le_antisymm
  · exact csSup_le ⟨_, hw⟩ (fun _ hx => le_csSup ledger.all_bdd (hsubset hx))
  · refine csSup_le ⟨_, hsubset hw⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hwBdd := ledger.all_bdd.mono hsubset
    rcases le_or_gt t T with htT | htT
    · exact le_csSup hwBdd (mem_image_of_mem g ⟨ht, htT⟩)
    · have houtside : t ∉ Ioo (7 : ℝ) 40 := fun h => (h.2.le.trans hT).not_gt htT
      exact (ledger.outside_lt_witness ht houtside).le.trans (le_csSup hwBdd hw)

theorem PublishedPeakLedger.allTime_bounds :
    1.8310763 ≤ allTimeSup g ∧ allTimeSup g ≤ 1.834884 := by
  have hw : g (46 / 5) ∈ g '' Ici 0 := mem_image_of_mem g (by norm_num)
  refine ⟨ledger.witness.trans (le_csSup ledger.all_bdd hw), csSup_le ⟨_, hw⟩ ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ledger.pointwise_upper ht

/-- The interval bounds and lower witness give the same enclosed supremum on both
requested windows and across all nonnegative times. -/
theorem conditionalPeak_readout :
    windowSup g 100 = windowSup g 50000 ∧ windowSup g 50000 = allTimeSup g ∧
      1.8310763 ≤ allTimeSup g ∧ allTimeSup g ≤ 1.834884 := by
  have h100 := ledger.windowSup_eq_allTime (T := 100) (by norm_num)
  have h50000 := ledger.windowSup_eq_allTime (T := 50000) (by norm_num)
  exact ⟨h100.trans h50000.symm, h50000, ledger.allTime_bounds⟩

theorem PublishedPeakLedger.maximizer_mem_peak {t : ℝ} (ht : 0 ≤ t)
    (hmax : g t = allTimeSup g) : t ∈ Ioo 7 40 := by
  have hw : g (46 / 5) ∈ g '' Ici 0 := mem_image_of_mem g (by norm_num)
  by_contra houtside
  exact (ledger.outside_lt_witness ht houtside).not_ge
    (hmax.symm ▸ le_csSup ledger.all_bdd hw)

theorem conditionalPeak_attained (hcontinuous : ContinuousOn g (Icc 7 40)) :
    ∃ t ∈ Ioo 7 40, g t = allTimeSup g := by
  have hw : (46 / 5 : ℝ) ∈ Icc 7 40 := ⟨by norm_num, by norm_num⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hw⟩ hcontinuous
  have ht₀ : t ∈ Ici (0 : ℝ) := (by norm_num : (0 : ℝ) ≤ 7).trans ht.1
  have hw_le : g (46 / 5) ≤ g t := isMaxOn_iff.mp hmax _ hw
  have hglobal : g t = allTimeSup g := by
    refine le_antisymm (le_csSup ledger.all_bdd (mem_image_of_mem g ht₀)) ?_
    refine csSup_le ⟨g t, mem_image_of_mem g ht₀⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    by_cases hpeak : s ∈ Ioo (7 : ℝ) 40
    · exact isMaxOn_iff.mp hmax _ ⟨hpeak.1.le, hpeak.2.le⟩
    · exact (ledger.outside_lt_witness hs hpeak).le.trans hw_le
  exact ⟨t, ledger.maximizer_mem_peak ht₀ hglobal, hglobal⟩

end

end Navier.Stokes3Analytic.TransientGain
