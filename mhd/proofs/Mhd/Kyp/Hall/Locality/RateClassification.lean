import Mhd.Kyp.Hall.Locality.Fundamental
import Mhd.Kyp.Hall.Locality.ModeClosure

/-!
# The finite-cycle threshold

Weak performance attains the minimum even with homogeneous admissible
storage. Strict performance has the same infimum and excludes the endpoint.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Real Mhd.HallCycle Filter Topology

variable {m : ℕ} {l : ℝ}

theorem inf_pos (hm : 3 ≤ m) : 0 < sInf (weakRates m) :=
  lt_trans (by have := gap_pos hm; positivity) (inf_budget hm)

private theorem first_above (hm : 3 ≤ m) (hl : sInf (weakRates m) < l) :
    ∃ U, ModeTrial (sin (π/m)) l U := by
  obtain ⟨a,ha,hlt⟩ := exists_lt_of_csInf_lt (weak_nonempty hm) hl
  exact above_first hm ha.1 (weak_mode_of_dark hm ha) hlt

theorem weak_attained (hm : 3 ≤ m) [NeZero (2*m)] :
    ∃ B : Storage m, Admissible B ∧ Weak 0 (sInf (weakRates m)) B :=
  homogeneous_of_first hm (inf_pos hm) (mode_closure fun _ h => first_above hm h)

theorem weak_interval (hm : 3 ≤ m) : weakRates m = Set.Ici (sInf (weakRates m)) := by
  ext l
  constructor
  · intro h
    exact csInf_le ⟨0,fun _ ha => ha.1.le⟩ h
  · intro h
    have hl := (inf_pos hm).trans_le (show sInf (weakRates m) ≤ l from h)
    apply (weak_iff_first hm hl).mpr
    exact mode_closure fun L hL => first_above hm (lt_of_le_of_lt h hL)

private theorem strict_first_floor (hm : 3 ≤ m) (hl : 0 < l)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hs : U.IsSymm)
    (h : ∀ x, x ≠ 0 → 0 < modePerformance (sin (π/m)) l U x) :
    sInf (weakRates m) < l := by
  obtain ⟨L,hL,hp,h'⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ L in 𝓝[<] l, L ∈ Set.Iio l).and
      (((lt_mem_nhds hl).and (mode_open h)).filter_mono nhdsWithin_le_nhds)).exists
  refine lt_of_le_of_lt (first_floor hm hp ⟨U,hs,fun x => ?_⟩) hL
  by_cases hx : x = 0
  · simp [hx,modePerformance]
  exact (h' x hx).le

/-- The endpoint is impossible even with free contrast and no storage window. -/
theorem Strict.above_floor [NeZero (2*m)] (hm : 3 ≤ m) (hl : 0 < l)
    {c : ℝ} {B : Storage m} (hsym : LiveSymm B) (h : Strict c l B) :
    sInf (weakRates m) < l := by
  obtain ⟨f,hf,he,hd⟩ := dark_wave hm
  obtain ⟨U,hs,hu⟩ := DarkCompression.compress (l := l) (gap_pos hm) hsym hf he (hd c)
  apply strict_first_floor hm hl hs
  intro x hx
  obtain ⟨y,hy,hn,hp⟩ := hu x
  exact (h y hy (hn hx)).trans_le hp

theorem strict_interval (hm : 3 ≤ m) : strictRates m = Set.Ioi (sInf (weakRates m)) := by
  ext l
  constructor
  · rintro ⟨hl,inst,B,hb,h⟩
    exact h.above_floor hm hl hb.symmetric
  · intro h
    exact strict_of_first hm ((inf_pos hm).trans h) ((inf_budget hm).trans h).le (first_above hm h)

theorem strict_iff_first (hm : 3 ≤ m) (hl : 0 < l) :
    l ∈ strictRates m ↔ ∃ U, ModeTrial (sin (π/m)) l U := by
  rw [strict_interval hm]
  exact ⟨first_above hm,fun ⟨_,h⟩ => strict_first_floor hm hl h.symmetric h.strict⟩

theorem same_infimum (hm : 3 ≤ m) : sInf (strictRates m) = sInf (weakRates m) := by
  rw [strict_interval hm,csInf_Ioi]

end
end Mhd.Kyp.Hall.Model.Cycle
