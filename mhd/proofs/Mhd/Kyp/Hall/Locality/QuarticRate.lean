import Mhd.Kyp.Hall.Locality.ContactLift
import Mhd.Kyp.Hall.Locality.EnvelopeMinimum

/-!
# Exact algebraic test for the physical cycle

A double root with two branch guards gives the normalized squared
threshold. Weak and strict rates can also be tested by the sign of a
single quartic on the whole real line.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Real

variable {s t g l L : ℝ} {m : ℕ}

theorem scale_lt (hs : 0 < s) (hl : 0 < l) (h : l < L) : scale s l < scale s L := by
  unfold scale
  gcongr

theorem contact_rate (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (h : ∀ t, s*t < 1 → 0 ≤ quartic s t (scale s l)) :
    ∃ L t, 0 < L ∧ L ≤ l ∧ IsContact s t (scale s L) := by
  obtain ⟨t,g,hc,hg⟩ := contact_below hs hu (scale_pos hs hl).le h
  have hc' : Continuous (scale s) := by unfold scale; fun_prop
  have h₀ : scale s 0 < g := by simpa [scale] using hc.pos
  obtain ⟨L,⟨hL,hle⟩,he⟩ := intermediate_value_Icc hl.le hc'.continuousOn ⟨h₀.le,hg⟩
  exact ⟨L,t,hL.lt_of_ne (fun e => h₀.ne (e.symm ▸ he)),hle,he.symm ▸ hc⟩

theorem IsContact.feasible (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (hc : IsContact s t (scale s l)) : ∃ u p w v, FirstMode.Feasible s l u p w v :=
  contact_lift hs hl rfl hc.budget hc.branch (sub_pos.mpr (hc.domain hs hu))
    hc.zero hc.stationary

theorem at_floor (hm : 3 ≤ m) :
    let r := sin (π/m)
    ∃ t, IsContact r t (scale r (sInf (weakRates m))) := by
  have h : sInf (weakRates m) ∈ weakRates m :=
    (Set.ext_iff.mp (weak_interval hm) _).mpr (Set.mem_Ici.mpr le_rfl)
  obtain ⟨L,t,hL,hle,hc⟩ := contact_rate (gap_pos hm) (sin_le_one _) (inf_pos hm)
    (fun _ ht => necessary hm h ht)
  have hw := (weak_iff_scalars hm hL).mpr (hc.feasible (gap_pos hm) (sin_le_one _) hL)
  rw [weak_interval hm,Set.mem_Ici] at hw
  exact ⟨t,hle.antisymm hw ▸ hc⟩

/-- The two algebraic equations with branch guards determine both the
physical threshold and its unique active harmonic. -/
theorem threshold_iff (hm : 3 ≤ m) (hl : 0 < l) :
    l = sInf (weakRates m) ↔ ∃! t, IsContact (sin (π/m)) t (scale (sin (π/m)) l) := by
  have hs := gap_pos hm
  obtain ⟨t,hc⟩ := at_floor hm
  constructor
  · rintro rfl
    exact ⟨t,hc,fun z hz => (hz.unique hs (sin_le_one _) hc).1⟩
  rintro ⟨z,hz,_⟩
  have he := (hz.unique hs (sin_le_one _) hc).2
  exact le_antisymm (le_of_not_gt fun h => (scale_lt hs (inf_pos hm) h).ne' he)
    (le_of_not_gt fun h => (scale_lt hs hl h).ne he)

theorem weak_iff_quartic (hm : 3 ≤ m) (hl : 0 < l) :
    l ∈ weakRates m ↔ ∀ t, 0 ≤ quartic (sin (π/m)) t (scale (sin (π/m)) l) := by
  have hs := gap_pos hm
  obtain ⟨t,hc⟩ := at_floor hm
  rw [weak_interval hm,Set.mem_Ici]
  constructor
  · intro h
    rcases h.eq_or_lt with e|hlt
    · rw [← e]
      exact hc.nonneg hs
    exact fun z => (hc.above hs (sin_le_one _) (scale_lt hs (inf_pos hm) hlt) z).le
  intro h
  obtain ⟨L,z,hL,hle,hz⟩ := contact_rate hs (sin_le_one _) hl (fun x _ => h x)
  have hw := (weak_iff_scalars hm hL).mpr (hz.feasible hs (sin_le_one _) hL)
  rw [weak_interval hm,Set.mem_Ici] at hw
  exact hw.trans hle

theorem strict_iff_quartic (hm : 3 ≤ m) (hl : 0 < l) :
    l ∈ strictRates m ↔ ∀ t, 0 < quartic (sin (π/m)) t (scale (sin (π/m)) l) := by
  obtain ⟨t,hc⟩ := at_floor hm
  rw [strict_interval hm,Set.mem_Ioi]
  refine ⟨fun h => hc.above (gap_pos hm) (sin_le_one _) (scale_lt (gap_pos hm) (inf_pos hm) h),?_⟩
  intro h
  have hw := (weak_iff_quartic hm hl).mpr fun z => (h z).le
  rw [weak_interval hm,Set.mem_Ici] at hw
  exact hw.lt_of_ne fun e => (h t).ne' (e ▸ hc.zero)

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
