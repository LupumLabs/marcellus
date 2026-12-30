import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Shell

/-! # The first missing spherical maximum

There is a finite positive radius at which the upper hemisphere first lacks a
nondegenerate maximum. Existence holds at every intermediate positive radius.
Nothing about subsequent radii or the nature of the loss is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Exit

open Chart Plane Cell Section Birth Growth Filter Topology Set Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x : Param} {a b c r s : ℝ} {X : Space}

/-- Availability of a nondegenerate maximum on the open upper hemisphere. -/
def Available (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (r : ℝ) : Prop :=
  ∃ X, Maximum (potential q p) (A x) (B x) (level x r) X

/-- The first positive radius at which availability fails. -/
structure First (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (r : ℝ) : Prop where
  pos : 0 < r
  before : ∀ d ∈ Ioo 0 r, Available p q x d
  missing : ¬Available p q x r

/-- Continuation of a genuine spatial maximum in a parallel sweep. -/
theorem near (hp : Marks p k l) (m : Maximum (potential q p) a b c X) :
    ∀ᶠ t in 𝓝 c, ∃ Y, Maximum (potential q p) a b t Y := by
  have h : Sweep.Peak p q k l a b c (coord X) := ⟨Section.regular p m.1, profile_max hp m⟩
  obtain ⟨w, hw, hd, near⟩ := Sweep.branch h
  have p₀ := coord_pos m.1.1
  rw [← hw] at p₀
  have h₁ := (smooth_sx p₀.1 p₀.2).continuousAt.comp hd.continuousAt
  have h₂ := (smooth_sw p₀.1 p₀.2).continuousAt.comp hd.continuousAt
  have cont : ContinuousAt (fun t => arg a b t (w t)) c :=
    (h₂.sub (h₁.pow 2)).sub (((h₂.const_mul a).add (h₁.const_mul b)).add continuousAt_id |>.pow 2)
  have pos : 0 < arg a b c (w c) := by rw [hw]; exact (coord_mem m.1).2.2
  filter_upwards [near, cont.eventually (lt_mem_nhds pos)] with t ht gt
  exact ⟨_, lift_peak hp ⟨ht.1.1, ht.1.2.1, gt⟩ ht⟩

theorem open_radii (hp : Marks p k l) (q : Fin n → ℝ) (x : Param) :
    IsOpen {r | Available p q x r} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro r ⟨X, m⟩
  have h : ContinuousAt (level x) r := by unfold level; fun_prop
  exact h.eventually (near hp m)

/-- The first missing radius exactly describes the initial uninterrupted interval. -/
theorem run_iff (h : First p q x r) : Run p q x s ↔ s < r := by
  constructor
  · intro run
    exact lt_of_not_ge fun g => h.missing (run r ⟨h.pos, g⟩)
  exact fun g d hd => h.before d ⟨hd.1, hd.2.trans_lt g⟩

theorem unique (hr : First p q x r) (hs : First p q x s) : s = r := by
  exact le_antisymm (le_of_not_gt fun e => hr.missing (hs.before r ⟨hr.pos, e⟩))
    (le_of_not_gt fun e => hs.missing (hr.before s ⟨hs.pos, e⟩))

/-- Every genuine planar nondegenerate maximum in the positive half-plane
has a unique finite first missing radius. -/
theorem exists_first (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x) :
    ∃! r, First p q x r := by
  let I := {r | 0 < r ∧ Run p q x r}
  have near : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ I := by
    filter_upwards [self_mem_nhdsWithin, small_run hp hq hx hy mx] with r hr h using ⟨hr, h⟩
  obtain ⟨d, hd⟩ := near.exists
  have bd : BddAbove I := Shell.bounded hp hq hx hy mx
  have pos : 0 < sSup I := hd.1.trans_le (le_csSup bd hd)
  have prev (s) (hs : s ∈ Ioo 0 (sSup I)) : Available p q x s := by
    obtain ⟨t, ht, h⟩ := exists_lt_of_lt_csSup ⟨d, hd⟩ hs.2
    exact ht.2 s ⟨hs.1, h.le⟩
  have lost : ¬Available p q x (sSup I) := by
    intro m
    obtain ⟨a, b, hab, h⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((open_radii hp q x).mem_nhds m)
    obtain ⟨t, ht, hb⟩ := exists_between hab.2
    refine ht.not_ge (le_csSup bd (show t ∈ I from ⟨pos.trans ht, ?_⟩))
    intro s hs
    rcases lt_or_ge s (sSup I) with lt | ge
    · exact prev s ⟨hs.1, lt⟩
    exact h ⟨hab.1.trans_le ge, hs.2.trans_lt hb⟩
  have hm : First p q x (sSup I) := ⟨pos, prev, lost⟩
  exact ⟨_, hm, fun _ => unique hm⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Exit
