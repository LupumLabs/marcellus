import Mhd.Kyp.Hall.Locality.PhysicalBudget

/-!
# The squared price of a physical radius

Minimizing the peak over fundable designs attains the endpoint.
Requiring strictly positive uncharged blocks gives the same infimum.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Filter Topology Sampled

variable {m R : ℕ}

private theorem budget_lower (hm : 3 ≤ m) (hn : (localWeakRates m R).Nonempty)
    (D : Design R) (h : D.Fundable m) :
    budget (sInf (localWeakRates m R)) ≤ D.peak m hm := by
  let l := sInf (localWeakRates m R)
  have hl : 0 < l := (local_weak_attained hm hn).1
  by_contra! hu
  have hc : Continuous budget := by unfold budget; fun_prop
  have ha : ∀ᶠ q in 𝓝 l, 0 < q ∧ D.peak m hm < budget q :=
    (lt_mem_nhds hl).and (hc.continuousAt.eventually (lt_mem_nhds hu))
  obtain ⟨q,hq,ho,hp⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ q in 𝓝[<] l, q ∈ Set.Iio l).and (ha.filter_mono nhdsWithin_le_nhds)).exists
  have hw : q ∈ localWeakRates m R := (weak_rate_iff hm ho).mpr
    ⟨D,(D.covers_iff_peak hm (budget_pos ho)).mpr ⟨h,hp.le⟩⟩
  exact (show q < l from hq).not_ge (csInf_le ⟨0,fun _ h => h.1.le⟩ hw)

theorem peak_minimum (hm : 3 ≤ m) (hn : (localWeakRates m R).Nonempty) :
    IsLeast {t | ∃ D : Design R, D.Fundable m ∧ D.peak m hm = t}
      (budget (sInf (localWeakRates m R))) := by
  have hw := local_weak_attained hm hn
  obtain ⟨D,hD⟩ := (weak_rate_iff hm hw.1).mp hw
  obtain ⟨hf,hu⟩ := (D.covers_iff_peak hm (budget_pos hw.1)).mp hD
  refine ⟨⟨D,hf,hu.antisymm (budget_lower hm hn D hf)⟩,?_⟩
  rintro _ ⟨E,hE,rfl⟩
  exact budget_lower hm hn E hE

theorem peak_infimum (hm : 3 ≤ m) (hn : (localWeakRates m R).Nonempty) :
    IsGLB {t | ∃ D : Design R, (∀ i, D.Passes (gap (m := m) i)) ∧ D.peak m hm = t}
      (budget (sInf (localWeakRates m R))) := by
  have hn' := (strict_iff hm).mpr ((weak_iff hm).mp hn)
  constructor
  · rintro _ ⟨D,hD,rfl⟩
    apply budget_lower hm hn
    rw [Design.fundable_iff]
    obtain ⟨t,ht,hu⟩ := exists_gt (max 0 (D.peak m hm)) |>.imp fun _ h => max_lt_iff.mp h
    have hb := (D.beats_iff_peak hm ht).mpr ⟨hD,hu⟩
    intro i
    exact ⟨t,ht,(hb i).1.covered ht,(hb i).2.covered ht⟩
  intro b hb
  let l := sInf (localWeakRates m R)
  have hl : 0 < l := (local_weak_attained hm hn).1
  by_contra! hu
  have hc : Continuous budget := by unfold budget; fun_prop
  have ha : ∀ᶠ q in 𝓝 l, budget q < b := hc.continuousAt.eventually (gt_mem_nhds hu)
  obtain ⟨q,hq,hp⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ q in 𝓝[>] l, q ∈ Set.Ioi l).and (ha.filter_mono nhdsWithin_le_nhds)).exists
  have ho := hl.trans (show l < q from hq)
  have hw : q ∈ localStrictRates m R := by rwa [local_strict_interval hm hn']
  obtain ⟨D,hD⟩ := (strict_rate_iff hm ho).mp hw
  obtain ⟨hf,hu⟩ := (D.beats_iff_peak hm (budget_pos ho)).mp hD
  exact (hu.trans hp).not_ge (hb ⟨D,hf,rfl⟩)

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
