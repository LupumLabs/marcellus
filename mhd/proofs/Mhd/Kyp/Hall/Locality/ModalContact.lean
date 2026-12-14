import Mhd.Kyp.Hall.Locality.ContactInterval
import Mhd.Kyp.Hall.Locality.QuarticRate

/-!
# The threshold and optimal storage at every spatial frequency

No discrete cycle is needed. The modal trial supplies a finite upper
budget throughout the interval. At the selected rate the four-entry
witnesses form a nondegenerate closed segment.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open FirstMode Filter Topology

variable {s t g l L : ℝ}

theorem modal_necessary (hs : 0 < s) (hl : 0 < l) (h : WeakBlock s l)
    (ht : s*t < 1) : 0 ≤ quartic s t (scale s l) := by
  obtain ⟨U,hsym,hw⟩ := h
  have f := feasible_iff.mpr (Recovery.project hsym hw)
  let d := Contact.unit s l
  have hd : d ≠ 0 := (Contact.unit_pos hs hl).ne'
  have hv := (Contact.unscale hs hl rfl (U 0 1/d) (U 0 2/d) (U 1 3/d) (U 2 3/d)).mp
  simp only [show Contact.unit s l = d from rfl,mul_div_cancel₀ _ hd] at hv
  have hg := scale_pos hs hl
  exact (quartic_iff hs ht hg.le).1.mpr (Contact.cost_nonneg hg ht (hv f))

theorem modal_contact (hs : 0 < s) (hu : s ≤ 1) :
    ∃ L t, 0 < L ∧ IsContact s t (scale s L) := by
  obtain ⟨hl,h⟩ := jet_trial hs
  obtain ⟨_,hU⟩ := h s le_rfl hu
  obtain ⟨L,t,hL,_,hc⟩ := contact_rate hs hu hl (fun _ => modal_necessary hs hl hU.weak)
  exact ⟨L,t,hL,hc⟩

theorem IsContact.modal_iff (hc : IsContact s t (scale s L))
    (hs : 0 < s) (hu : s ≤ 1) (hL : 0 < L) (hl : 0 < l) :
    WeakBlock s l ↔ L ≤ l := by
  constructor
  · intro h
    obtain ⟨a,z,ha,hle,hz⟩ := contact_rate hs hu hl (fun _ => modal_necessary hs hl h)
    have e := (hc.unique hs hu hz).2
    exact le_trans (le_of_not_gt fun h => (scale_lt hs ha h).ne' e) hle
  obtain ⟨u,p,w,v,hf⟩ := hc.feasible hs hu hL
  have hw := feasible_iff.mp hf
  have hsym := Recovery.block_symmetric u p w v
  intro hle
  rcases hle.eq_or_lt with he|hlt
  · exact he ▸ (show WeakBlock s L from ⟨_,hsym,hw⟩)
  obtain ⟨_,h⟩ := recover_mode hs hu hL hlt hsym hw
  exact h.weak

theorem IsContact.strict_modal_iff (hc : IsContact s t (scale s L))
    (hs : 0 < s) (hu : s ≤ 1) (hL : 0 < L) (hl : 0 < l) :
    (∃ U, ModeTrial s l U) ↔ L < l := by
  constructor
  · rintro ⟨U,h⟩
    obtain ⟨a,ha,hp,h'⟩ := ((eventually_mem_nhdsWithin :
      ∀ᶠ a in 𝓝[<] l, a ∈ Set.Iio l).and
        (((lt_mem_nhds hl).and (mode_open h.strict)).filter_mono nhdsWithin_le_nhds)).exists
    have htrial : ModeTrial s a U := ⟨h.symmetric,h.bounds,h'⟩
    exact lt_of_le_of_lt ((hc.modal_iff hs hu hL hp).mp htrial.weak) ha
  intro h
  obtain ⟨_,hsym,hw⟩ := (hc.modal_iff hs hu hL hL).mpr le_rfl
  exact recover_mode hs hu hL h hsym hw

/-- Exactly an interval of fourth entries. Each selects one optimal triple. -/
theorem IsContact.optimal_segment (hc : IsContact s t (scale s L))
    (hs : 0 < s) (hu : s ≤ 1) (hL : 0 < L) :
    ∃ a b : ℝ, a < b ∧ ∀ v, (∃ u p w, Feasible s L u p w v) ↔ v ∈ Set.Icc a b := by
  obtain ⟨ha,hb,h⟩ := contact_interval hs hL rfl hc.budget hc.branch
    (sub_pos.mpr (hc.domain hs hu)) hc.zero hc.stationary
  refine ⟨_,_,ha.trans hb,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨u,p,w,hf⟩
    exact ((h u p w v).mp hf).1
  · intro hv
    exact ⟨_,_,_,(h _ _ _ v).mpr ⟨hv,rfl,rfl,rfl⟩⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
