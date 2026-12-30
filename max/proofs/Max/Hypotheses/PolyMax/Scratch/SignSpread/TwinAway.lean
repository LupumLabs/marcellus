import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSites

/-! # No poles on the entire closed segment, with room to differentiate

At positive scale the rescaled axial coordinate lies to the right of
the cluster's own axial pole. Its neighborhood is disjoint from those
of the other clusters. The remaining two sites in each cluster have
nonzero second coordinate.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinAway

open TwinLayout TwinSites TwinRows TwinModel TwinChoice Filter Topology Set ReplaySites

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {δ ε r τ u : ℝ} {g : Fin m}

structure Room (g : Fin m) (δ u : ℝ) : Prop where
  scale : 0 < δ
  small : δ < 1/4
  left : 0 < 1+u
  near : Near g (location g δ u)

theorem room (w : Ready m k τ r ε δ) (g : Fin m) (j : Fin k) (hu : u ∈ Icc (-r) r) :
    Room g δ u := ⟨w.scale,w.narrow,(safe w g j hu).left,(safe w g j hu).near⟩

theorem Room.around (a : Room g δ u) : ∀ᶠ v in 𝓝 u, Room g δ v := by
  have c : ContinuousAt (location g δ) u := by unfold location; fun_prop
  have d : ContinuousAt (fun v : ℝ => 1+v) u := by fun_prop
  filter_upwards [c.eventually (Ioo_mem_nhds a.near.1 a.near.2),d.eventually
    (lt_mem_nhds a.left)] with v hv h
  exact ⟨a.scale,a.small,h,hv⟩

theorem shift (g : Fin m) (δ u : ℝ) :
    offset g (location g δ u) δ = δ*(1+u) := by unfold offset location; ring

theorem Room.clear (a : Room g δ u) (h : Fin m) :
    offset h (location g δ u) δ ≠ 0 := by
  intro eq
  have d : location g δ u = center h - δ := by unfold offset at eq; linarith
  have b := a.near
  rw [d] at b
  obtain rfl := separate b (side a.scale a.small h 0)
  exact (mul_pos a.scale a.left).ne' ((shift g δ u).symm.trans eq)

theorem Room.off (a : Room g δ u) (k : ℕ) (i : Fin (count m k)) :
    point (location g δ u) ≠ sites m k δ i := by
  change point _ ≠ site δ ((idx m k).symm i)
  generalize (idx m k).symm i = r
  intro eq
  have x := congrArg (fun v : Space => v 0) eq
  have y := congrArg (fun v : Space => v 1) eq
  have s := near_right a.near
  rcases r with (_|j)|⟨h,l⟩
  · exact s.ne x
  · exact (s.trans (right j)).ne x
  fin_cases l
  · change location g δ u = center h - δ at x
    apply a.clear h
    unfold offset
    linarith
  · exact a.scale.ne y
  exact (neg_lt_zero.mpr a.scale).ne' y

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinAway
