import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Centre

/-! # A continuous spatial arc from each planar maximum

On the entire interval up to the first missing radius, the upper maximum moves
continuously in space. The radius recovers the arc parameter. The only point in
the site plane is the starting maximum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Arc

open Chart Plane Cell Section Birth Growth Exit Filter Topology Set Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x : Param} {r s R : ℝ} {X : Space} {γ : ℝ → Space}

/-- An actual source-free planar maximum of positive ordinate. -/
structure Start (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) : Prop where
  away : snap x ∉ range p
  pos : 0 < x.2
  peak : Local.NondegenerateLocalMax (Contact.physical p q) x

/-- An arc parametrized by the radius, up to the first missing hemisphere. -/
structure Family (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (R : ℝ)
    (γ : ℝ → Space) : Prop where
  first : First p q x R
  base : γ 0 = snap x
  cont : ContinuousOn γ (Ico 0 R)
  peak : ∀ r ∈ Ioo 0 R, Maximum (potential q p) (A x) (B x) (level x r) (γ r)

/-- All spatial maxima reached without a gap in the intervening radii. -/
def trace (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) : Set Space :=
  {X | ∃ r, 0 < r ∧ Run p q x r ∧ Maximum (potential q p) (A x) (B x) (level x r) X}

theorem lower_level (hy : 0 < x.2) (hr : 0 ≤ r) (hs : r < s) :
    level x s < level x r :=
  sub_lt_sub_left (div_lt_div_of_pos_right ((sq_lt_sq₀ hr (hr.trans hs.le)).mpr hs)
    (by positivity)) _

theorem profile (hp : Marks p k l) (h : Start p q x) (f : First p q x R) :
    ∃ w : ℝ → Param, ∀ t ∈ Ioc (level x R) (C x),
      Sweep.Peak p q k l (A x) (B x) t (w t) := by
  have all (t) (ht : t ∈ Ioc (level x R) (C x)) :
      ∃ z, Sweep.Peak p q k l (A x) (B x) t z := by
    rcases ht.2.eq_or_lt with e | lt
    · exact ⟨_, e.symm ▸ initial hp h.away h.pos h.peak⟩
    obtain ⟨d, hd, rfl⟩ := levels h.pos f.pos.le ⟨ht.1.le, lt⟩
    have ne : d ≠ R := by rintro rfl; exact ht.1.ne rfl
    obtain ⟨X, m⟩ := f.before d ⟨hd.1, hd.2.lt_of_ne ne⟩
    exact ⟨coord X, Section.regular p m.1, profile_max hp m⟩
  choose! w hw using all
  exact ⟨w, hw⟩

/-- The square root is continuous even at the collapsed sphere. -/
theorem continuous_lift {w : ℝ → Param} {I : Set ℝ} {a b : ℝ} (hc : ContinuousOn w I)
    (hp : ∀ t ∈ I, 0 < (w t).1 ∧ 0 < (w t).2) :
    ContinuousOn (fun t => lift a b t (w t)) I := by
  intro t ht
  obtain ⟨ha, hb⟩ := hp t ht
  have h₁ := (smooth_sx ha hb).continuousAt.comp_continuousWithinAt (hc t ht)
  have h₂ := (smooth_sw ha hb).continuousAt.comp_continuousWithinAt (hc t ht)
  have h₃ := ((h₂.const_mul a).add (h₁.const_mul b)).add continuousWithinAt_id
  have h₄ := ((h₂.sub (h₁.pow 2)).sub (h₃.pow 2)).sqrt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp_continuousWithinAt
    (f := fun s => (lift a b s (w s)).ofLp) ?_
  apply continuousWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact h₁
  · exact h₃
  · exact h₄

theorem exists_family (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (h : Start p q x) (f : First p q x R) : ∃ γ, Family p q x R γ := by
  obtain ⟨w, hw⟩ := profile hp h f
  have h₀ : C x ∈ Ioc (level x R) (C x) := ⟨lower h.pos f.pos, le_rfl⟩
  have hm : MapsTo (level x) (Ico 0 R) (Ioc (level x R) (C x)) := by
    intro r hr
    have hy := h.pos
    exact ⟨lower_level hy hr.1 hr.2, sub_le_self _ (by positivity)⟩
  refine ⟨fun r => lift (A x) (B x) (level x r) (w (level x r)), f, ?_, ?_, ?_⟩
  · have e := Sweep.unique hp hq (hw _ h₀) (initial hp h.away h.pos h.peak)
    have z : level x 0 = C x := by simp [level]
    simp [z, e, lift, sx_u, Rim.sy_eq, Rim.arg_eq, contact h.pos, snap]
  · have hc := continuous_lift (a := A x) (b := B x)
      (Sweep.continuous_selection hp hq hw) (fun t ht => ⟨(hw t ht).1.1, (hw t ht).1.2.1⟩)
    exact hc.comp' (by unfold level; fun_prop) hm
  intro d hd
  obtain ⟨Y, m⟩ := f.before d hd
  have g : Sweep.Peak p q k l (A x) (B x) (level x d) (coord Y) :=
    ⟨Section.regular p m.1, profile_max hp m⟩
  have e := Sweep.unique hp hq (hw _ (hm (Ioo_subset_Ico_self hd))) g
  rw [e, lift_coord m.1]
  exact m

theorem radius (hy : 0 < x.2) (h : Family p q x R γ) (hr : r ∈ Ico 0 R) :
    dist (γ r) (snap x) = r := by
  rcases hr.1.eq_or_lt with e | g
  · rw [← e, h.base, dist_self]
  exact (show γ r ∈ hemisphere x r by
    rw [← sphere hy hr.1]; exact (h.peak r ⟨g, hr.2⟩).1).2

theorem injective (hy : 0 < x.2) (h : Family p q x R γ) : InjOn γ (Ico 0 R) := by
  intro r hr s hs e
  rw [← radius hy h hr, ← radius hy h hs, e]

theorem image (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (h : Family p q x R γ) : γ '' Ioo 0 R = trace p q x := by
  ext X
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr.1, (run_iff h.first).mpr hr.2, h.peak r hr⟩
  rintro ⟨r, hr, run, m⟩
  have g : r ∈ Ioo 0 R := ⟨hr, (run_iff h.first).mp run⟩
  exact ⟨r, g, Section.unique hp hq (h.peak r g) m.1 m.2.1⟩

theorem connected (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (h : Start p q x) : IsPathConnected (trace p q x) := by
  obtain ⟨R, f, _⟩ := exists_first hp hq h.away h.pos h.peak
  obtain ⟨γ, hg⟩ := exists_family hp hq h f
  rw [← image hp hq hg]
  exact ((convex_Ioo (0 : ℝ) R).isPathConnected (nonempty_Ioo.mpr f.pos)).image'
    (hg.cont.mono Ioo_subset_Ico_self)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Arc
