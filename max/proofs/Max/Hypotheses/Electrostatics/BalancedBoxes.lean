import Max.Hypotheses.Electrostatics.BalancedHeight
import Max.Hypotheses.Electrostatics.LevelBarrier

/-! # Separated sections of the balanced graph

A witness below the window and four edges above it isolate a component
at every height in the window. The argument also covers singular levels.
-/

namespace Max.Hypotheses.Electrostatics.Balanced

set_option autoImplicit false
noncomputable section

/-- Positive in the interior and zero exactly on the four closed edges. -/
def margin (lo hi p : ℝ × ℝ) : ℝ :=
  min (min (p.1 - lo.1) (hi.1 - p.1)) (min (p.2 - lo.2) (hi.2 - p.2))

structure Box (Q : (ℝ × ℝ) × ℝ → ℝ) (lower upper : ℝ) where
  lo : ℝ × ℝ
  hi : ℝ × ℝ
  witness : ℝ × ℝ
  inside : 0 < margin lo hi witness
  contained : ∀ p, 0 ≤ margin lo hi p → p ∈ diamond
  low : restrict Q witness < lower
  high : ∀ p, margin lo hi p = 0 → upper < restrict Q p

variable {Q : (ℝ × ℝ) × ℝ → ℝ} {lower upper : ℝ}

/-- Traverse one horizontal segment. Only continuity along that line is needed. -/
theorem Box.hit (box : Box Q lower upper) (hQ : Continuous Q)
    {s : ℝ} (hs : s ∈ Set.Icc lower upper) :
    ∃ p ∈ diamond, restrict Q p = s ∧ 0 < margin box.lo box.hi p := by
  let p := fun t : ℝ => (t, box.witness.2)
  let I := Set.Icc box.witness.1 box.hi.1
  have hi := box.inside
  simp only [margin, lt_min_iff, sub_pos] at hi
  have closed (t : ℝ) (ht : t ∈ I) : 0 ≤ margin box.lo box.hi (p t) := by
    simp only [margin, p, le_min_iff, sub_nonneg]
    exact ⟨⟨hi.1.1.le.trans ht.1, ht.2⟩, hi.2.1.le, hi.2.2.le⟩
  have edge : margin box.lo box.hi (p box.hi.1) = 0 :=
    le_antisymm ((min_le_left _ _).trans ((min_le_right _ _).trans (sub_self _).le))
      (closed _ ⟨hi.1.2.le, le_rfl⟩)
  have cont : ContinuousOn (restrict Q ∘ p) I :=
    (restrict_continuous hQ).comp (by unfold p; fun_prop) (fun t ht => box.contained _ (closed t ht))
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc hi.1.2.le cont
    (show s ∈ Set.Icc _ _ from ⟨box.low.le.trans hs.1, hs.2.trans (box.high _ edge).le⟩)
  refine ⟨p t, box.contained _ (closed t ht), eq, (closed t ht).lt_of_ne ?_⟩
  exact fun h => (box.high _ h.symm).not_ge (eq.le.trans hs.2)

/-- The same boxes separate components of a single level, a sublevel,
or any set of heights below the barriers meeting the window. -/
theorem box_components {ι : Type*} (boxes : ι → Box Q lower upper) (hQ : Continuous Q)
    (disjoint : ∀ {i j p}, 0 < margin (boxes i).lo (boxes i).hi p →
      0 < margin (boxes j).lo (boxes j).hi p → i = j)
    {S : Set ℝ} (below : S ⊆ Set.Iic upper) (hit : (S ∩ Set.Icc lower upper).Nonempty) :
    Nonempty (ι ↪ ConnectedComponents {p // p ∈ diamond ∧ restrict Q p ∈ S}) := by
  obtain ⟨s, hs, hw⟩ := hit
  apply LevelBarrier.components (fun i => margin (boxes i).lo (boxes i).hi)
  · intro i
    unfold margin
    fun_prop
  · intro i
    obtain ⟨p, hp, he, pos⟩ := (boxes i).hit hQ hw
    exact ⟨p, hp, he.symm ▸ hs, pos⟩
  · exact disjoint
  · exact fun i p _ h e => ((boxes i).high p e).not_ge (below h)

end
end Max.Hypotheses.Electrostatics.Balanced
