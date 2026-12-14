import Mhd.Kyp.Hall.Locality.EnvelopeBranch

/-!
# A unique double root for the harmonic threshold

The least nonnegative budget passing every harmonic test exists at or below
any passing budget. Its global minimum is zero. Only a compact interval
of frequencies can contain the minimizing critical point.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Filter Topology Real

variable {s t g z G : ℝ}

structure IsContact (s t g : ℝ) : Prop where
  budget : 4/(4+s^2) < g
  branch : -s/2+s/(7*g) < t
  zero : quartic s t g = 0
  stationary : slope s t g = 0

theorem IsContact.pos (h : IsContact s t g) : 0 < g := lt_trans (by positivity) h.budget

theorem IsContact.nonneg (h : IsContact s t g) (hs : 0 < s) (z : ℝ) : 0 ≤ quartic s z g := by
  by_cases he : z = t
  · rw [he,h.zero]
  rw [← h.zero]
  exact (minimum_gap hs h.budget h.branch h.stationary he).le

theorem IsContact.domain (h : IsContact s t g) (hs : 0 < s) (hu : s ≤ 1) : s*t < 1 := by
  obtain ⟨x,hx,hd,he⟩ := critical hs hu h.budget
  have : x = t := by
    by_contra hn
    exact (minimum_gap hs h.budget hx he (Ne.symm hn)).not_ge (h.zero.symm ▸ h.nonneg hs x)
  rwa [← this]

theorem IsContact.above (h : IsContact s t g) (hs : 0 < s) (hu : s ≤ 1)
    (hg : g < G) (z : ℝ) : 0 < quartic s z G := by
  obtain ⟨x,hx,hd,he⟩ := critical hs hu (h.budget.trans hg)
  have hp := (quartic_iff hs hd h.pos.le).1.mp (h.nonneg hs x)
  have hm := (quartic_iff hs hd (h.pos.trans hg).le).2.mpr fun y =>
    cost_strict hs hd hg (hp y)
  by_cases hz : z = x
  · rwa [hz]
  exact hm.trans (minimum_gap hs (h.budget.trans hg) hx he hz)

theorem IsContact.unique (h : IsContact s t g) (hs : 0 < s) (hu : s ≤ 1)
    (h' : IsContact s z G) : t = z ∧ g = G := by
  rcases lt_trichotomy g G with hlt|rfl|hgt
  · exact ((h.above hs hu hlt z).ne' h'.zero).elim
  · refine ⟨?_,rfl⟩
    by_contra hn
    exact (minimum_gap hs h'.budget h'.branch h'.stationary hn).ne (h'.zero.trans h.zero.symm)
  exact ((h'.above hs hu hgt t).ne' h.zero).elim

private theorem positive_nearby (hs : 0 < s) (hu : s ≤ 1) (hg : 4/(4+s^2) < g)
    (h : ∀ t, 0 < quartic s t g) : ∀ᶠ G in 𝓝 g, ∀ t, 0 < quartic s t G := by
  have hb : ∀ᶠ G in 𝓝 g, ∀ t ∈ Set.Icc (-s/2) (1/s), 0 < quartic s t G := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hc : Continuous fun p : ℝ × ℝ => quartic s p.2 p.1 := by unfold quartic; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (h t))
  filter_upwards [lt_mem_nhds hg,hb] with G hG htest
  obtain ⟨x,hx,hd,he⟩ := critical hs hu hG
  have hp : 0 < G := lt_trans (by positivity) hG
  have h₁ : -s/2 ≤ x := le_trans (le_add_of_nonneg_right (by positivity)) hx.le
  have h₂ : x ≤ 1/s := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hd.le)
  have hm := htest x ⟨h₁,h₂⟩
  intro z
  by_cases hz : z = x
  · rwa [hz]
  exact hm.trans (minimum_gap hs hG hx he hz)

/-- Every passing budget bounds a contact from above. This direction only needs the
harmonic obstruction and does not assume sufficiency of the quartic. -/
theorem contact_below (hs : 0 < s) (hu : s ≤ 1) (hg : 0 ≤ g)
    (h : ∀ t, s*t < 1 → 0 ≤ quartic s t g) : ∃ z G, IsContact s z G ∧ G ≤ g := by
  let K := Set.Icc 0 g ∩ ⋂ t : ℝ, {G | s*t < 1 → 0 ≤ quartic s t G}
  have hc : IsCompact K := by
    apply isCompact_Icc.inter_right
    apply isClosed_iInter
    intro t
    by_cases ht : s*t < 1
    · simp only [ht,true_implies]
      exact isClosed_le continuous_const (by unfold quartic; fun_prop)
    simp [ht]
  have hn : g ∈ K := ⟨⟨hg,le_rfl⟩,Set.mem_iInter.mpr h⟩
  obtain ⟨G,⟨⟨hG,hle⟩,hall⟩,hmin⟩ := hc.exists_isMinOn ⟨_,hn⟩ continuous_id.continuousOn
  have pass : ∀ t, s*t < 1 → 0 ≤ quartic s t G := Set.mem_iInter.mp hall
  have hb := budget_guard hs hu hG pass
  obtain ⟨z,hz,hd,he⟩ := critical hs hu hb
  refine ⟨z,G,⟨hb,hz,?_,he⟩,hle⟩
  by_contra hne
  have hp : ∀ t, 0 < quartic s t G := by
    intro t
    have hz' := (pass z hd).lt_of_ne (Ne.symm hne)
    by_cases e : t = z
    · rwa [e]
    exact hz'.trans (minimum_gap hs hb hz he e)
  have hpos : 0 < G := lt_trans (by positivity) hb
  obtain ⟨a,ha,ha',hnear⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ a in 𝓝[<] G, a ∈ Set.Iio G).and
      (((lt_mem_nhds hpos).and (positive_nearby hs hu hb hp)).filter_mono nhdsWithin_le_nhds)).exists
  have hmem : a ∈ K := ⟨⟨ha'.le,le_trans (le_of_lt ha) hle⟩,
    Set.mem_iInter.mpr fun t _ => (hnear t).le⟩
  exact (show a < G from ha).not_ge (show G ≤ a from hmin hmem)

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
