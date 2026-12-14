import Max.Hypotheses.Electrostatics.EllipsoidHeight

/-! # Subdivision on all four edges

Only a certified lower bound can close a leaf. A straddling interval
can instead be split, in which case both closed children must pass.
Failure, including depth exhaustion, gives no component bound.
-/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

set_option autoImplicit false

/-- Check a one-dimensional barrier. The second comparison avoids
subdivision when the upper bound already rules out a strict barrier. -/
def cover (bound : Span → Span) (upper : ℚ) : ℕ → Span → Bool
  | 0, s => decide (upper < (bound s).lo)
  | n + 1, s =>
    let q := bound s
    decide (upper < q.lo) || (decide (upper < q.hi) &&
      cover bound upper n ⟨s.lo, s.mid⟩ && cover bound upper n ⟨s.mid, s.hi⟩)

theorem cover_sound {bound : Span → Span} {upper : ℚ} {depth : ℕ} {s : Span}
    (ok : cover bound upper depth s) {t : ℝ} (ht : s.Covers t) :
    ∃ leaf : Span, leaf.Covers t ∧ upper < (bound leaf).lo := by
  induction depth generalizing s with
  | zero => exact ⟨s, ht, of_decide_eq_true ok⟩
  | succ n ih =>
    rw [cover, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    rcases ok with h | ⟨⟨_, hl⟩, hr⟩
    · exact ⟨s, ht, of_decide_eq_true h⟩
    rcases le_total t (s.mid : ℝ) with h | h
    · exact ih hl ⟨ht.1, h⟩
    · exact ih hr ⟨h, ht.2⟩

/-- Outside the graph domain return the threshold itself so the strict
comparison fails. -/
def Form.cell (f : Form) (steps : ℕ) (upper : ℚ) (a b : Span) : Span :=
  if inside a b then f.bounds steps a b else Span.point upper

theorem Form.cell_sound {f : Form} {steps : ℕ} {upper : ℚ} {a b : Span}
    (h : upper < (f.cell steps upper a b).lo) {x y : ℝ} (ha : a.Covers x) (hb : b.Covers y) :
    (upper : ℝ) < restrict f.Q (x, y) := by
  unfold cell at h
  split at h
  next hd => exact lt_of_lt_of_le (by exact_mod_cast h) (f.bounds_covers steps hd ha hb).1
  next => exact (lt_irrefl upper h).elim

def Rect.separated (r t : Rect) : Bool :=
  decide (r.a.hi < t.a.lo ∨ t.a.hi < r.a.lo ∨ r.b.hi < t.b.lo ∨ t.b.hi < r.b.lo)

def Form.check (f : Form) (steps depth : ℕ) (lower upper : ℚ) (r : Rect) : Bool :=
  let edge := f.cell steps upper
  inside r.a r.b &&
    decide (r.a.lo < r.wa ∧ r.wa < r.a.hi ∧ r.b.lo < r.wb ∧ r.wb < r.b.hi) &&
    decide ((f.cell steps lower (.point r.wa) (.point r.wb)).hi < lower) &&
    cover (edge (.point r.a.lo)) upper depth r.b &&
    cover (edge (.point r.a.hi)) upper depth r.b &&
    cover (fun a => edge a (.point r.b.lo)) upper depth r.a &&
    cover (fun a => edge a (.point r.b.hi)) upper depth r.a

def Form.checkAll (f : Form) (steps depth : ℕ) (lower upper : ℚ) (rs : List Rect) : Bool :=
  f.positive && decide (lower < upper ∧ 0 < rs.length ∧ rs.Pairwise fun r t => r.separated t) &&
    rs.all (f.check steps depth lower upper)

noncomputable def Rect.lo (r : Rect) : ℝ × ℝ := (r.a.lo, r.b.lo)
noncomputable def Rect.hi (r : Rect) : ℝ × ℝ := (r.a.hi, r.b.hi)

variable {f : Form} {steps depth : ℕ} {lower upper : ℚ} {r : Rect} {rs : List Rect}

private theorem wall {p : ℝ × ℝ} (he : margin r.lo r.hi p = 0) :
    p.1 = (r.a.lo : ℝ) ∨ p.1 = (r.a.hi : ℝ) ∨
      p.2 = (r.b.lo : ℝ) ∨ p.2 = (r.b.hi : ℝ) := by
  simp only [margin, Rect.lo, Rect.hi, min_eq_iff, sub_eq_zero] at he
  rcases he with ⟨(⟨h, _⟩ | ⟨h, _⟩), _⟩ | ⟨(⟨h, _⟩ | ⟨h, _⟩), _⟩
  · exact .inl h
  · exact .inr (.inl h.symm)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h.symm))

noncomputable def Form.box (ok : f.check steps depth lower upper r) :
    Box f.Q lower upper where
  lo := r.lo
  hi := r.hi
  witness := (r.wa, r.wb)
  inside := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [margin, Rect.lo, Rect.hi, lt_min_iff, sub_pos, Rat.cast_lt]
    obtain ⟨a, b, c, d⟩ := ok.1.1.1.1.1.2
    exact ⟨⟨a, b⟩, c, d⟩
  contained := by
    simp only [check, Bool.and_eq_true] at ok
    intro p hp
    simp only [margin, Rect.lo, Rect.hi, le_min_iff, sub_nonneg] at hp
    exact mem_diamond ok.1.1.1.1.1.1 hp.1 hp.2
  low := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have h := ok.1.1.1.1.2
    unfold cell at h
    split at h
    next hd =>
      exact lt_of_le_of_lt (f.bounds_covers steps hd (Span.covers_point _) (Span.covers_point _)).2
        (by exact_mod_cast h)
    next => exact (lt_irrefl lower h).elim
  high := by
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨_, al⟩, ah⟩, bl⟩, bh⟩ := ok
    rintro ⟨x, y⟩ he
    have hp := he.ge
    simp only [margin, Rect.lo, Rect.hi, le_min_iff, sub_nonneg] at hp
    have hx : r.a.Covers x := hp.1
    have hy : r.b.Covers y := hp.2
    rcases wall he with h | h | h | h
    · obtain ⟨_, ht, hl⟩ := cover_sound al hy
      exact Form.cell_sound hl ⟨h.ge, h.le⟩ ht
    · obtain ⟨_, ht, hl⟩ := cover_sound ah hy
      exact Form.cell_sound hl ⟨h.ge, h.le⟩ ht
    · obtain ⟨_, ht, hl⟩ := cover_sound bl hx
      exact Form.cell_sound hl ht ⟨h.ge, h.le⟩
    · obtain ⟨_, ht, hl⟩ := cover_sound bh hx
      exact Form.cell_sound hl ht ⟨h.ge, h.le⟩

private theorem apart {r t : Rect} {p : ℝ × ℝ} (h : r.separated t)
    (hr : 0 < margin r.lo r.hi p) (ht : 0 < margin t.lo t.hi p) : False := by
  simp only [margin, Rect.lo, Rect.hi, lt_min_iff, sub_pos] at hr ht
  rw [Rect.separated, decide_eq_true_eq] at h
  rcases h with h | h | h | h
  · exact (Rat.cast_lt.mpr h).not_ge (ht.1.1.trans hr.1.2).le
  · exact (Rat.cast_lt.mpr h).not_ge (hr.1.1.trans ht.1.2).le
  · exact (Rat.cast_lt.mpr h).not_ge (ht.2.1.trans hr.2.2).le
  · exact (Rat.cast_lt.mpr h).not_ge (hr.2.1.trans ht.2.2).le

theorem Form.components (ok : f.checkAll steps depth lower upper rs)
    {s : ℝ} (hs : s ∈ Set.Icc (lower : ℝ) upper) :
    Nonempty (Fin rs.length ↪
      ConnectedComponents {p // p ∈ diamond ∧ restrict f.Q p = s}) := by
  simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have sep := List.pairwise_iff_get.mp ok.1.2.2.2
  let boxes := fun i : Fin rs.length => Form.box (ok.2 _ (rs.get_mem i))
  refine box_components boxes f.continuous ?_ (S := {s}) (Set.singleton_subset_iff.mpr hs.2)
    ⟨s, rfl, hs⟩
  intro i j p hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact (apart (sep i j h) hi hj).elim
  · exact h
  · exact (apart (sep j i h) hj hi).elim

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
