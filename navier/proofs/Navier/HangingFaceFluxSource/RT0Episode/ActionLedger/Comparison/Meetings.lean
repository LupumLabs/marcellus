import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Continuation

/-! # Meetings of a route with a signed arc

An arc `g` on `[a, b]` carries, for every left end `p ∈ [a, b)`, a family of route-minus-arc
differences on `(p, b]` with the tangency rule and a good member. A route `y` restricts to the
family member between any two of its meetings with the arc: `y - g = z_{p,d}` on `[p, d]`.

* `meeting_below`, `meeting_slopes`: between two meetings the route is strictly below; where
  route and arc have one-sided derivatives at the meetings, the route starts with a smaller
  right slope and ends with a larger left slope.
* `meetings_le_two`: no three meetings.
* `mark`: two meetings at which route and arc are differentiable, with route slopes weakly on
  the same side of the arc slopes, coincide; this is the one-mark-per-branch step of the
  junction count.
* The `_neg` forms: the same for the mirrored sign.
* `meeting_subsingleton_of_lt`, `meeting_subsingleton_of_gt`: an arc whose slope is everywhere
  below (above) the route's slope range meets it at most once; no family is needed.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Set

variable {a b : ℝ} {y g : ℝ → ℝ}

/-- The comparison conclusion for every chord between two meetings. -/
theorem meeting_good (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → 0 < (fam p).z d u)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, (fam p).z d s < 0) ∧ (fam p).z' d p < 0 ∧ 0 < (fam p).z' d d)
    {p d : ℝ} (hp : a ≤ p) (hpd : p < d) (hd : d ≤ b) :
    (∀ s ∈ Ioo p d, (fam p).z d s < 0) ∧ (fam p).z' d p < 0 ∧ 0 < (fam p).z' d d :=
  (fam p).comparison (tangency p ⟨hp, hpd.trans_le hd⟩) (start p ⟨hp, hpd.trans_le hd⟩) d
    ⟨hpd, hd⟩

/-- Between two meetings the route lies strictly below the arc. -/
theorem meeting_below (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → 0 < (fam p).z d u)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, (fam p).z d s < 0) ∧ (fam p).z' d p < 0 ∧ 0 < (fam p).z' d d)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s)
    {p d : ℝ} (hp : a ≤ p) (hpd : p < d) (hd : d ≤ b) (hyp : y p = g p) (hyd : y d = g d) :
    ∀ s ∈ Ioo p d, y s < g s := fun s hs => by
  have h := (meeting_good fam tangency start hp hpd hd).1 s hs
  rw [← route p d hp hpd hd hyp hyd s (Ioo_subset_Icc_self hs)] at h
  linarith

/-- At two meetings `p < d` where route and arc have one-sided derivatives, the route leaves `p`
with a smaller right slope and reaches `d` with a larger left slope than the arc. -/
theorem meeting_slopes (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → 0 < (fam p).z d u)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, (fam p).z d s < 0) ∧ (fam p).z' d p < 0 ∧ 0 < (fam p).z' d d)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s)
    {p d yp gp yd gd : ℝ} (hp : a ≤ p) (hpd : p < d) (hd : d ≤ b) (hyp : y p = g p)
    (hyd : y d = g d) (dyp : HasDerivWithinAt y yp (Ici p) p)
    (dgp : HasDerivWithinAt g gp (Ici p) p) (dyd : HasDerivWithinAt y yd (Iic d) d)
    (dgd : HasDerivWithinAt g gd (Iic d) d) :
    yp < gp ∧ gd < yd := by
  obtain ⟨-, hl, hr⟩ := meeting_good fam tangency start hp hpd hd
  have hb : ∀ s ∈ Icc p d, (fam p).z d s = y s - g s := fun s hs =>
    (route p d hp hpd hd hyp hyd s hs).symm
  have hu := uniqueDiffOn_Icc hpd
  have hzd := (fam p).hasDeriv d ⟨hpd, hd⟩
  have e1 : (fam p).z' d p = yp - gp :=
    (hu p (left_mem_Icc.2 hpd.le)).eq_deriv _ (hzd p (left_mem_Icc.2 hpd.le))
      (((dyp.sub dgp).mono Icc_subset_Ici_self).congr hb (hb p (left_mem_Icc.2 hpd.le)))
  have e2 : (fam p).z' d d = yd - gd :=
    (hu d (right_mem_Icc.2 hpd.le)).eq_deriv _ (hzd d (right_mem_Icc.2 hpd.le))
      (((dyd.sub dgd).mono Icc_subset_Iic_self).congr hb (hb d (right_mem_Icc.2 hpd.le)))
  constructor <;> linarith

/-- A route meets the arc at most twice. -/
theorem meetings_le_two (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → 0 < (fam p).z d u)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, (fam p).z d s < 0) ∧ (fam p).z' d p < 0 ∧ 0 < (fam p).z' d d)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s) :
    ¬ ∃ p q r, a ≤ p ∧ p < q ∧ q < r ∧ r ≤ b ∧ y p = g p ∧ y q = g q ∧ y r = g r := by
  rintro ⟨p, q, r, hp, hpq, hqr, hr, hyp, hyq, hyr⟩
  have := meeting_below fam tangency start route hp (hpq.trans hqr) hr hyp hyr q ⟨hpq, hqr⟩
  linarith

/-- The mark lemma: two meetings at which route and arc are differentiable and the route slopes
are weakly on the same side of the arc slopes (both at most, or both at least) coincide. -/
theorem mark (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → 0 < (fam p).z d u)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, (fam p).z d s < 0) ∧ (fam p).z' d p < 0 ∧ 0 < (fam p).z' d d)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s)
    {p q yp gp yq gq : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hyp : y p = g p)
    (hyq : y q = g q) (dyp : HasDerivAt y yp p) (dgp : HasDerivAt g gp p)
    (dyq : HasDerivAt y yq q) (dgq : HasDerivAt g gq q)
    (side : (yp ≤ gp ∧ yq ≤ gq) ∨ (gp ≤ yp ∧ gq ≤ yq)) : p = q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2⟩ := meeting_slopes fam tangency start route hp.1 h hq.2 hyp hyq
      dyp.hasDerivWithinAt dgp.hasDerivWithinAt dyq.hasDerivWithinAt dgq.hasDerivWithinAt
    rcases side with ⟨-, h3⟩ | ⟨h3, -⟩ <;> linarith
  · obtain ⟨h1, h2⟩ := meeting_slopes fam tangency start route hq.1 h hp.2 hyq hyp
      dyq.hasDerivWithinAt dgq.hasDerivWithinAt dyp.hasDerivWithinAt dgp.hasDerivWithinAt
    rcases side with ⟨h3, -⟩ | ⟨-, h3⟩ <;> linarith

/-! ## The mirrored sign -/

/-- The family of negated differences, along the negated route and arc. -/
theorem neg_hyps (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → (fam p).z d u < 0)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, 0 < (fam p).z d s) ∧ 0 < (fam p).z' d p ∧ (fam p).z' d d < 0)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s) :
    (∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).neg.z d s = 0 →
      (fam p).neg.z' d s = 0 →
        ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → 0 < (fam p).neg.z d u) ∧
    (∀ p ∈ Ico a b, ∃ d ∈ Ioc p b, (∀ s ∈ Ioo p d, (fam p).neg.z d s < 0) ∧
      (fam p).neg.z' d p < 0 ∧ 0 < (fam p).neg.z' d d) ∧
    (∀ p d, a ≤ p → p < d → d ≤ b → -y p = -g p → -y d = -g d →
      ∀ s ∈ Icc p d, -y s - -g s = (fam p).neg.z d s) := by
  refine ⟨fun p hp d hd s hs h0 h0' => ?_, fun p hp => ?_, fun p d hp hpd hd hyp hyd s hs => ?_⟩
  · obtain ⟨ε, hε, h⟩ := tangency p hp d hd s hs (neg_eq_zero.1 h0) (neg_eq_zero.1 h0')
    exact ⟨ε, hε, fun u hu hus hlt => neg_pos.2 (h u hu hus hlt)⟩
  · obtain ⟨d, hd, hin, hl, hr⟩ := start p hp
    exact ⟨d, hd, fun s hs => neg_neg_of_pos (hin s hs), neg_neg_of_pos hl, neg_pos.2 hr⟩
  · have := route p d hp hpd hd (neg_inj.1 hyp) (neg_inj.1 hyd) s hs
    change -y s - -g s = -(fam p).z d s
    linarith

/-- Mirrored: a route meets an arc of the other sign at most twice. -/
theorem meetings_le_two_neg (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → (fam p).z d u < 0)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, 0 < (fam p).z d s) ∧ 0 < (fam p).z' d p ∧ (fam p).z' d d < 0)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s) :
    ¬ ∃ p q r, a ≤ p ∧ p < q ∧ q < r ∧ r ≤ b ∧ y p = g p ∧ y q = g q ∧ y r = g r := by
  obtain ⟨t, s, r⟩ := neg_hyps fam tangency start route
  rintro ⟨p, q, r', hp, hpq, hqr, hr, hyp, hyq, hyr⟩
  exact meetings_le_two (y := fun s => -y s) (g := fun s => -g s) (fun p => (fam p).neg) t s r
    ⟨p, q, r', hp, hpq, hqr, hr, by simp [hyp], by simp [hyq], by simp [hyr]⟩

/-- Mirrored mark lemma. -/
theorem mark_neg (fam : (p : ℝ) → Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → (fam p).z d u < 0)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, 0 < (fam p).z d s) ∧ 0 < (fam p).z' d p ∧ (fam p).z' d d < 0)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s)
    {p q yp gp yq gq : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hyp : y p = g p)
    (hyq : y q = g q) (dyp : HasDerivAt y yp p) (dgp : HasDerivAt g gp p)
    (dyq : HasDerivAt y yq q) (dgq : HasDerivAt g gq q)
    (side : (yp ≤ gp ∧ yq ≤ gq) ∨ (gp ≤ yp ∧ gq ≤ yq)) : p = q := by
  obtain ⟨t, s, r⟩ := neg_hyps fam tangency start route
  refine mark (y := fun s => -y s) (g := fun s => -g s) (fun p => (fam p).neg) t s r hp hq
    (by simp [hyp]) (by simp [hyq]) dyp.neg dgp.neg dyq.neg dgq.neg ?_
  rcases side with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨neg_le_neg h1, neg_le_neg h2⟩
  · exact Or.inl ⟨neg_le_neg h1, neg_le_neg h2⟩

/-! ## Arcs with slopes outside the route's slope range -/

/-- If the arc slope is everywhere below the least route slope `lo`, the difference is strictly
monotone and the route meets the arc at most once. -/
theorem meeting_subsingleton_of_lt {lo : ℝ} {g' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → lo * (t - s) ≤ y t - y s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hlt : ∀ s ∈ Icc a b, g' s < lo) :
    {s ∈ Icc a b | y s = g s}.Subsingleton := by
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → y s = g s → y t = g t → False := by
    intro s hs t ht hst hys hyt
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g g' hst
      (fun x hx => (hg x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hg x (hsub (Ioo_subset_Icc_self hx)))
    have h1 := hlt c (hsub (Ioo_subset_Icc_self hc))
    have h2 := hy s hs t ht hst.le
    rw [hgc, div_lt_iff₀ (sub_pos.2 hst)] at h1
    linarith
  intro s hs t ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key s hs.1 t ht.1 h hs.2 ht.2
  · exact key t ht.1 s hs.1 h ht.2 hs.2

/-- If the arc slope is everywhere above the greatest route slope `hi`, the route meets the arc
at most once. -/
theorem meeting_subsingleton_of_gt {hi : ℝ} {g' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → y t - y s ≤ hi * (t - s))
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hgt : ∀ s ∈ Icc a b, hi < g' s) :
    {s ∈ Icc a b | y s = g s}.Subsingleton := by
  have h := meeting_subsingleton_of_lt (y := fun s => -y s) (g := fun s => -g s) (lo := -hi)
    (g' := fun s => -g' s) (fun s hs t ht hst => by nlinarith [hy s hs t ht hst])
    (fun s hs => (hg s hs).neg) (fun s hs => neg_lt_neg (hgt s hs))
  intro s hs t ht
  exact h ⟨hs.1, by simp [hs.2]⟩ ⟨ht.1, by simp [ht.2]⟩

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
