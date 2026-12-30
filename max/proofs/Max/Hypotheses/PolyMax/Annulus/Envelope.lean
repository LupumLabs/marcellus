import Max.Hypotheses.PolyMax.Annulus.Supports

/-! # A finite maximum with varying eligibility -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The default value competes even if no candidate is eligible. -/
def envelope (base : ℝ) (allow : ι → Prop) (score : ι → ℝ) : ℝ :=
  max base (Finset.univ.sup' Finset.univ_nonempty fun i => if allow i then score i else base)

namespace envelope

variable {b : ℝ} {a : ι → Prop} {u : ι → ℝ} {i : ι}

theorem base (b : ℝ) (a : ι → Prop) (u : ι → ℝ) : b ≤ envelope b a u :=
  le_max_left ..

theorem candidate (b : ℝ) (u : ι → ℝ) (hi : a i) : u i ≤ envelope b a u := by
  refine le_trans ?_ (le_max_right ..)
  simpa only [if_pos hi] using
    Finset.le_sup' (fun j => if a j then u j else b) (Finset.mem_univ i)

theorem winner (h : b < envelope b a u) : ∃ i, a i ∧ envelope b a u = u i := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => if a i then u i else b)
  unfold envelope at h ⊢
  rw [eq] at h ⊢
  by_cases hi : a i
  · rw [if_pos hi] at h ⊢
    exact ⟨i,hi,max_eq_right (le_of_not_ge fun ge => h.not_ge (max_le le_rfl ge))⟩
  simp [hi] at h

theorem le {c : ℝ} (hb : b ≤ c) (hu : ∀ i, a i → u i ≤ c) : envelope b a u ≤ c := by
  refine max_le hb (Finset.sup'_le _ _ ?_)
  intro i _
  split
  · exact hu i ‹_›
  exact hb

variable {floor : ℂ → ℝ} {allow : ℂ → ι → Prop} {score : ℂ → ι → ℝ} {w : ℂ}

private theorem fixed (b : SupportedAt floor w) (u : ∀ i, SupportedAt (fun z => score z i) w)
    (a : ι → Prop) : SupportedAt (fun z => envelope (floor z) a (score z)) w := by
  refine b.max (SupportedAt.sup' (f := fun i z => if a i then score z i else floor z)
    Finset.univ_nonempty ?_)
  intro i _
  by_cases hi : a i
  · simpa only [if_pos hi] using u i
  simpa only [if_neg hi] using b

/-- Ineligible candidates stay out locally. An eligible winner only has
to persist when it beats the default strictly. -/
theorem supported (b : SupportedAt floor w) (u : ∀ i, SupportedAt (fun z => score z i) w)
    (closed : ∀ i, ¬ allow w i → ∀ᶠ z in 𝓝 w, ¬ allow z i)
    (keep : ∀ i, allow w i → floor w < score w i →
      envelope (floor w) (allow w) (score w) = score w i → ∀ᶠ z in 𝓝 w, allow z i) :
    SupportedAt (fun z => envelope (floor z) (allow z) (score z)) w := by
  let V (z : ℂ) := envelope (floor z) (allow z) (score z)
  have low : ∃ f, SupportedAt f w ∧ f w = V w ∧ ∀ᶠ z in 𝓝 w, f z ≤ V z := by
    rcases (base (floor w) (allow w) (score w)).eq_or_lt with eq|lt
    · exact ⟨floor,b,eq,Eventually.of_forall fun _ => base ..⟩
    obtain ⟨i,hi,eq⟩ := winner lt
    exact ⟨_,u i,eq.symm,(keep i hi (lt.trans_eq eq) eq).mono fun z hz => candidate _ _ hz⟩
  obtain ⟨f,hf,eq,lower⟩ := low
  have upper : ∀ᶠ z in 𝓝 w, V z ≤ envelope (floor z) (allow w) (score z) := by
    have inc : ∀ᶠ z in 𝓝 w, ∀ i, allow z i → allow w i := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : allow w i
      · exact Eventually.of_forall fun _ _ => hi
      exact (closed i hi).mono fun _ h ha => (h ha).elim
    filter_upwards [inc] with z hz using le (base ..) fun i hi => candidate _ _ (hz i hi)
  obtain ⟨g,hg,ge,touch⟩ := hf.touch
  refine ⟨?_,g,hg,ge.trans eq,Eventually.mp touch (lower.mono fun _ h hz => hz.trans h)⟩
  have limit := hf.continuous.tendsto
  rw [eq] at limit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' limit
    (fixed b u (allow w)).continuous.tendsto lower upper

end envelope

end
end Max.Hypotheses.PolyMax.Annulus
