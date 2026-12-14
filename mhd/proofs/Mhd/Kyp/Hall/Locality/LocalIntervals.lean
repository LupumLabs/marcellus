import Mhd.Kyp.Hall.Locality.LocalMix
import Mhd.Kyp.Hall.Locality.LocalOpen

/-!
# The positive rate sets at fixed physical radius

The weak set has a minimum whenever it is nonempty. A single strict
witness at the same radius suffices to identify the whole strict set.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Filter Topology

variable {m R : ℕ} {l : ℝ}

theorem local_weak_interval (hm : 3 ≤ m) (hn : (localWeakRates m R).Nonempty) :
    localWeakRates m R = Set.Ici (sInf (localWeakRates m R)) := by
  ext l
  exact ⟨fun h => csInf_le ⟨0,fun _ ha => ha.1.le⟩ h,
    fun h => local_weak_mono (local_weak_attained hm hn) h⟩

theorem local_strict_above (hl : l ∈ localStrictRates m R) :
    sInf (localWeakRates m R) < l := by
  obtain ⟨hp,inst,B,hr,hb,h⟩ := hl
  obtain ⟨L,hL,hp',h'⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ L in 𝓝[<] l, L ∈ Set.Iio l).and
      (((lt_mem_nhds hp).and h.open_rate).filter_mono nhdsWithin_le_nhds)).exists
  have hw : L ∈ localWeakRates m R := ⟨hp',inst,B,hr,hb.symmetric,h'.weak⟩
  exact lt_of_le_of_lt (csInf_le ⟨0,fun _ ha => ha.1.le⟩ hw) hL

theorem local_strict_interval (hm : 3 ≤ m) (hn : (localStrictRates m R).Nonempty) :
    localStrictRates m R = Set.Ioi (sInf (localWeakRates m R)) := by
  ext l
  exact ⟨local_strict_above,fun h =>
    local_strict_of_weak (local_weak_attained hm (hn.mono (local_subset m R))) hn h⟩

theorem local_same_infimum (hm : 3 ≤ m) (hn : (localStrictRates m R).Nonempty) :
    sInf (localStrictRates m R) = sInf (localWeakRates m R) := by
  rw [local_strict_interval hm hn,csInf_Ioi]

end
end Mhd.Kyp.Hall.Model.Cycle
