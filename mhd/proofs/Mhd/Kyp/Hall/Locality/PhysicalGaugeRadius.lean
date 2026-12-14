import Mhd.Kyp.Hall.Locality.PhysicalGauge
import Mhd.Kyp.Hall.Locality.PhysicalAdjoint

/-! Failure witnesses in the four polynomial variables. -/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint

open Sampled

variable {m R : ℕ}

/-- A score at threshold already rules out every positive rate. -/
theorem radius_iff_gauge (hm : 3 ≤ m) :
    (R < weakRadius m ∧ R < strictRadius m) ↔
      ∃ h : Complement m R, h.totalGauge ≤ 1 ∧ 2/3 ≤ h.score := by
  obtain ⟨s,⟨⟨h,hg,hs⟩,hmax⟩,_,hf,_⟩ := Margin.gauge_optimum (by omega : 2 ≤ m) R
  constructor
  · intro hr
    refine ⟨h,hg,(le_of_not_gt ?_).trans hs.ge⟩
    intro ht
    exact hr.1.not_ge (Nat.sInf_le (s := {r | (localWeakRates m r).Nonempty})
      ((weak_iff hm).mpr (hf.mpr ht)))
  rintro ⟨g,hg,ht⟩
  apply radius_lower hm
  intro hw
  exact (hf.mp ((weak_iff hm).mp hw)).not_ge (ht.trans (hmax ⟨g,hg,rfl⟩))

/-- Closed infeasibility needs a score strictly above threshold. -/
theorem not_closed_iff_gauge (hm : 2 ≤ m) :
    ¬ClosedFits m R ↔ ∃ h : Complement m R, h.totalGauge ≤ 1 ∧ 2/3 < h.score := by
  obtain ⟨s,⟨⟨h,hg,hs⟩,hmax⟩,_,_,hf⟩ := Margin.gauge_optimum hm R
  rw [hf,not_le]
  refine ⟨fun ht => ⟨h,hg,ht.trans_eq hs.symm⟩,?_⟩
  rintro ⟨g,hg,ht⟩
  exact ht.trans_le (hmax ⟨g,hg,rfl⟩)

end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
