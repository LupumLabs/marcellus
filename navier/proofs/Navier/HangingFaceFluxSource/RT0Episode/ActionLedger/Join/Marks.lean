import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Meetings

/-! # One mark per ratio line (J8)

`OneMark y g a b k`: two meetings of the route `y` with the arc `g` in `[a, b]` at which `y` has
derivative `k` coincide. `mark_injOn` gives the `hinj` hypothesis of
`JunctionCount.two_cell_eleven_of_momentum` from a point of each inner stop component on the arc
of its mark, where `y` has the mark's direction as derivative, and `OneMark` along that arc:
two components with the same mark would give two meetings of one arc with the same derivative,
and components that share a point are equal.

Sources of `OneMark`, for an arc differentiable on `[a, b]`:
* `oneMark_of_slope_lt`: arc slope below `0` on `[a, b]` and `y` nondecreasing there;
  `oneMark_of_slope_gt`: arc slope above `1` and `y t - y s ≤ t - s` for `s ≤ t` there. No
  comparison hypothesis is used (`Comparison.meeting_subsingleton_of_lt`, `_of_gt`).
* `oneMark_of_comparison`, `oneMark_of_comparison_neg`: arc slope in `[0, 1]`, `k ∈ {0, 1}`, and
  the four hypotheses of `Comparison.mark` (`mark_neg`): the family continuous in `C¹`, the
  tangency rule, a good member, route agreement.

Route agreement is discharged (`route_of_unique`): if `y` is graph-minimal on `[a, b]`, every
member of the family is the arc subtracted from a graph minimizer between two points of the
arc, and graph minimizers with equal end values agree, then `y - g` is the member between two
meetings. The step is `GraphMinimal.restrict`: a graph minimizer minimizes on every subinterval
(splice the competitor into `y`). Uniqueness of graph minimizers stays a hypothesis; the landed
uniqueness (`SlabRegularity.timed_unique`, `unique_of_midpoint`) is for timed paths.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open JunctionCount (innerStops stopSet components cc_eq_of_mem)

/-! ## Graph minimizers minimize on subintervals -/

/-- A real Lipschitz bound on two adjacent closed intervals holds on their union. -/
theorem lip_glue {f : ℝ → ℝ} {K a m b : ℝ}
    (h₁ : ∀ s ∈ Icc a m, ∀ t ∈ Icc a m, |f s - f t| ≤ K * |s - t|)
    (h₂ : ∀ s ∈ Icc m b, ∀ t ∈ Icc m b, |f s - f t| ≤ K * |s - t|) (ham : a ≤ m)
    (hmb : m ≤ b) : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f s - f t| ≤ K * |s - t| := by
  have K0 : 0 ≤ K ∨ ∀ s ∈ Icc a m, ∀ t ∈ Icc a m, s = t := by
    by_cases h : a < m
    · left
      have := h₁ a ⟨le_rfl, ham⟩ m ⟨ham, le_rfl⟩
      have hp : 0 < |a - m| := abs_pos.2 (sub_ne_zero.2 h.ne)
      by_contra hK
      have : K * |a - m| < 0 := mul_neg_of_neg_of_pos (not_le.1 hK) hp
      linarith [abs_nonneg (f a - f m)]
    · right
      intro s hs t ht
      have e : a = m := le_antisymm ham (not_lt.1 h)
      linarith [hs.1, hs.2, ht.1, ht.2]
  have cross : ∀ s ∈ Icc a m, ∀ t ∈ Icc m b, |f s - f t| ≤ K * |s - t| := by
    intro s hs t ht
    have e1 := h₁ s hs m ⟨ham, le_rfl⟩
    have e2 := h₂ m ⟨le_rfl, hmb⟩ t ht
    have hsum : |s - m| + |m - t| = |s - t| := by
      rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith [ht.1]),
        abs_of_nonpos (by linarith [hs.2, ht.1])]
      ring
    rcases K0 with K0 | hdeg
    · calc |f s - f t| ≤ |f s - f m| + |f m - f t| := abs_sub_le _ _ _
        _ ≤ K * |s - m| + K * |m - t| := add_le_add e1 e2
        _ = K * |s - t| := by rw [← mul_add, hsum]
    · have : s = m := hdeg s hs m ⟨ham, le_rfl⟩
      subst this
      exact e2
  intro s hs t ht
  rcases le_total s m with hsm | hsm <;> rcases le_total t m with htm | htm
  · exact h₁ s ⟨hs.1, hsm⟩ t ⟨ht.1, htm⟩
  · exact cross s ⟨hs.1, hsm⟩ t ⟨htm, ht.2⟩
  · rw [abs_sub_comm, abs_sub_comm s]; exact cross t ⟨ht.1, htm⟩ s ⟨hsm, hs.2⟩
  · exact h₂ s ⟨hsm, hs.2⟩ t ⟨htm, ht.2⟩

variable {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {a b : ℝ} {y : ℝ → ℝ}

/-- A graph minimizer on `[a, b]` is a graph minimizer on every `[p, d] ⊆ [a, b]`. -/
theorem GraphMinimal.restrict (hmin : GraphMinimal F W a b y) {p d : ℝ} (hap : a ≤ p)
    (hpd : p ≤ d) (hdb : d ≤ b) : GraphMinimal F W p d y := by
  have adm := hmin.admissible
  have sub : Icc p d ⊆ Icc a b := Icc_subset_Icc hap hdb
  have subo : Ioo p d ⊆ Ioo a b := Ioo_subset_Ioo hap hdb
  have finSub : ∀ x x', a ≤ x → x ≤ x' → x' ≤ b →
      IntervalIntegrable (fun s => F (s, y s) (deriv y s)) volume x x' := by
    intro x x' hx hxx hx'
    refine adm.finite.mono_set ?_
    rw [uIcc_of_le hxx, uIcc_of_le (hx.trans (hxx.trans hx'))]
    exact Icc_subset_Icc hx hx'
  obtain ⟨Ky, hKy⟩ := adm.lipschitz
  refine ⟨⟨⟨Ky, hKy.mono sub⟩, ae_restrict_of_ae_restrict_of_subset subo adm.slope,
    fun s hs => adm.mem s (sub hs), finSub p d hap hpd hdb, hpd⟩, fun Y hY hYp hYd => ?_⟩
  set Z : ℝ → ℝ := fun s => if s ∈ Icc p d then Y s else y s with hZ
  have Zmid : ∀ s ∈ Icc p d, Z s = Y s := fun s hs => if_pos hs
  have Zout : ∀ s ∉ Icc p d, Z s = y s := fun s hs => if_neg hs
  have Zleft : ∀ s ∈ Icc a p, Z s = y s := by
    intro s hs
    by_cases h : s ∈ Icc p d
    · rw [Zmid s h, le_antisymm hs.2 h.1, hYp]
    · exact Zout s h
  have Zright : ∀ s ∈ Icc d b, Z s = y s := by
    intro s hs
    by_cases h : s ∈ Icc p d
    · rw [Zmid s h, le_antisymm h.2 hs.1, hYd]
    · exact Zout s h
  have dmid : ∀ s ∈ Ioo p d, deriv Z s = deriv Y s := fun s hs =>
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using Zmid t (Ioo_subset_Icc_self ht))
  have dout : ∀ s, s < p ∨ d < s → deriv Z s = deriv y s := by
    intro s hs
    refine Filter.EventuallyEq.deriv_eq ?_
    rcases hs with h | h
    · filter_upwards [Iio_mem_nhds h] with t ht using Zout t fun h' => absurd h'.1 (not_le.2 ht)
    · filter_upwards [Ioi_mem_nhds h] with t ht using Zout t fun h' => absurd h'.2 (not_le.2 ht)
  obtain ⟨KY, hKY⟩ := hY.lipschitz
  have lipY : ∀ s ∈ Icc p d, ∀ t ∈ Icc p d, |Y s - Y t| ≤ (max Ky KY : ℝ) * |s - t| :=
    fun s hs t ht => by
      have := hKY.dist_le_mul s hs t ht
      rw [Real.dist_eq, Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right (Ky : ℝ) KY) (abs_nonneg _))
  have lipy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |y s - y t| ≤ (max Ky KY : ℝ) * |s - t| :=
    fun s hs t ht => by
      have := hKy.dist_le_mul s hs t ht
      rw [Real.dist_eq, Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left (Ky : ℝ) KY) (abs_nonneg _))
  have lipZ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |Z s - Z t| ≤ (max Ky KY : ℝ) * |s - t| := by
    refine lip_glue (m := p) ?_ (lip_glue (m := d) ?_ ?_ hpd hdb) hap (hpd.trans hdb)
    · intro s hs t ht
      rw [Zleft s hs, Zleft t ht]
      exact lipy s ⟨hs.1, hs.2.trans (hpd.trans hdb)⟩ t ⟨ht.1, ht.2.trans (hpd.trans hdb)⟩
    · intro s hs t ht
      rw [Zmid s hs, Zmid t ht]
      exact lipY s hs t ht
    · intro s hs t ht
      rw [Zright s hs, Zright t ht]
      exact lipy s ⟨hap.trans (hpd.trans hs.1), hs.2⟩ t ⟨hap.trans (hpd.trans ht.1), ht.2⟩
  have eqL : EqOn (fun s => F (s, Z s) (deriv Z s)) (fun s => F (s, y s) (deriv y s))
      (Ioo a p) := fun s hs => by
    simp only [Zleft s (Ioo_subset_Icc_self hs), dout s (Or.inl hs.2)]
  have eqM : EqOn (fun s => F (s, Z s) (deriv Z s)) (fun s => F (s, Y s) (deriv Y s))
      (Ioo p d) := fun s hs => by
    simp only [Zmid s (Ioo_subset_Icc_self hs), dmid s hs]
  have eqR : EqOn (fun s => F (s, Z s) (deriv Z s)) (fun s => F (s, y s) (deriv y s))
      (Ioo d b) := fun s hs => by
    simp only [Zright s (Ioo_subset_Icc_self hs), dout s (Or.inr hs.1)]
  have iL : IntervalIntegrable (fun s => F (s, Z s) (deriv Z s)) volume a p :=
    (finSub a p le_rfl hap (hpd.trans hdb)).congr_uIoo fun s hs => by
      rw [uIoo_of_le hap] at hs; exact (eqL hs).symm
  have iM : IntervalIntegrable (fun s => F (s, Z s) (deriv Z s)) volume p d :=
    hY.finite.congr_uIoo fun s hs => by rw [uIoo_of_le hpd] at hs; exact (eqM hs).symm
  have iR : IntervalIntegrable (fun s => F (s, Z s) (deriv Z s)) volume d b :=
    (finSub d b (hap.trans hpd) hdb le_rfl).congr_uIoo fun s hs => by
      rw [uIoo_of_le hdb] at hs; exact (eqR hs).symm
  have admZ : GraphAdmissible F W a b Z := by
    refine ⟨⟨Real.toNNReal (max Ky KY), LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩,
      ?_, fun s hs => ?_, (iL.trans iM).trans iR, adm.ordered⟩
    · have h0 : (0 : ℝ) ≤ max (Ky : ℝ) KY := le_max_of_le_left Ky.2
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h0]
      exact lipZ s hs t ht
    · have h1 := adm.slope
      have h2 := hY.slope
      rw [ae_restrict_iff' measurableSet_Ioo] at h1 h2 ⊢
      filter_upwards [h1, h2, (volume : Measure ℝ).ae_ne p, (volume : Measure ℝ).ae_ne d]
        with s s1 s2 s3 s4 hs
      rcases lt_or_gt_of_ne s3 with h | h
      · rw [dout s (Or.inl h)]; exact s1 hs
      · rcases lt_or_gt_of_ne s4 with h' | h'
        · rw [dmid s ⟨h, h'⟩]; exact s2 ⟨h, h'⟩
        · rw [dout s (Or.inr h')]; exact s1 hs
    · by_cases h : s ∈ Icc p d
      · rw [Zmid s h]; exact hY.mem s h
      · rw [Zout s h]; exact adm.mem s hs
  have cmp := hmin.minimal Z admZ (Zleft a ⟨le_rfl, hap⟩) (Zright b ⟨hdb, le_rfl⟩)
  have e1 : graphAction F a b y = (∫ s in a..p, F (s, y s) (deriv y s)) +
      (∫ s in p..d, F (s, y s) (deriv y s)) + ∫ s in d..b, F (s, y s) (deriv y s) :=
    integral_split hap hpd hdb adm.finite
  have e2 : graphAction F a b Z = (∫ s in a..p, F (s, y s) (deriv y s)) +
      (∫ s in p..d, F (s, Y s) (deriv Y s)) + ∫ s in d..b, F (s, y s) (deriv y s) := by
    have := integral_split hap hpd hdb admZ.finite
    have cL : ∫ s in a..p, F (s, Z s) (deriv Z s) = ∫ s in a..p, F (s, y s) (deriv y s) :=
      intervalIntegral.integral_congr_uIoo (by rw [uIoo_of_le hap]; exact eqL)
    have cM : ∫ s in p..d, F (s, Z s) (deriv Z s) = ∫ s in p..d, F (s, Y s) (deriv Y s) :=
      intervalIntegral.integral_congr_uIoo (by rw [uIoo_of_le hpd]; exact eqM)
    have cR : ∫ s in d..b, F (s, Z s) (deriv Z s) = ∫ s in d..b, F (s, y s) (deriv y s) :=
      intervalIntegral.integral_congr_uIoo (by rw [uIoo_of_le hdb]; exact eqR)
    rw [cL, cM, cR] at this
    exact this
  rw [e1, e2] at cmp
  simp only [graphAction]
  linarith

/-! ## One mark per arc -/

/-- Two meetings of `y` with `g` in `[a, b]` where `y` has slope `k` coincide. -/
def OneMark (y g : ℝ → ℝ) (a b k : ℝ) : Prop :=
  ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, y p = g p → y q = g q → HasDerivAt y k p → HasDerivAt y k q →
    p = q

/-- An arc with slope below `0` on `[a, b]` meets a nondecreasing route at most once. -/
theorem oneMark_of_slope_lt {g g' : ℝ → ℝ} {k : ℝ}
    (hy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → 0 ≤ y t - y s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hlt : ∀ s ∈ Icc a b, g' s < 0) :
    OneMark y g a b k := fun p hp q hq hyp hyq _ _ =>
  Comparison.meeting_subsingleton_of_lt (lo := 0)
    (fun s hs t ht hst => by rw [zero_mul]; exact hy s hs t ht hst) hg hlt ⟨hp, hyp⟩ ⟨hq, hyq⟩

/-- An arc with slope above `1` on `[a, b]` meets a route with increments at most the progress
increments at most once. -/
theorem oneMark_of_slope_gt {g g' : ℝ → ℝ} {k : ℝ}
    (hy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → y t - y s ≤ t - s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hgt : ∀ s ∈ Icc a b, 1 < g' s) :
    OneMark y g a b k := fun p hp q hq hyp hyq _ _ =>
  Comparison.meeting_subsingleton_of_gt (hi := 1)
    (fun s hs t ht hst => by rw [one_mul]; exact hy s hs t ht hst) hg hgt ⟨hp, hyp⟩ ⟨hq, hyq⟩

/-- An arc with slope in `[0, 1]` and the hypotheses of `Comparison.mark` has one mark of each
stop slope. -/
theorem oneMark_of_comparison {g g' : ℝ → ℝ} {k : ℝ} (fam : (p : ℝ) → Comparison.Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → 0 < (fam p).z d u)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, (fam p).z d s < 0) ∧ (fam p).z' d p < 0 ∧ 0 < (fam p).z' d d)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hg01 : ∀ s ∈ Icc a b, 0 ≤ g' s ∧ g' s ≤ 1)
    (hk : k = 0 ∨ k = 1) : OneMark y g a b k := by
  intro p hp q hq hyp hyq dyp dyq
  refine Comparison.mark fam tangency start route hp hq hyp hyq dyp (hg p hp) dyq (hg q hq) ?_
  rcases hk with rfl | rfl
  · exact Or.inl ⟨(hg01 p hp).1, (hg01 q hq).1⟩
  · exact Or.inr ⟨(hg01 p hp).2, (hg01 q hq).2⟩

/-- The mirrored sign: `Comparison.mark_neg`. -/
theorem oneMark_of_comparison_neg {g g' : ℝ → ℝ} {k : ℝ}
    (fam : (p : ℝ) → Comparison.Family p b)
    (tangency : ∀ p ∈ Ico a b, ∀ d ∈ Ioc p b, ∀ s ∈ Icc p d, (fam p).z d s = 0 →
      (fam p).z' d s = 0 → ∃ ε > 0, ∀ u ∈ Icc p d, u ≠ s → |u - s| < ε → (fam p).z d u < 0)
    (start : ∀ p ∈ Ico a b, ∃ d ∈ Ioc p b,
      (∀ s ∈ Ioo p d, 0 < (fam p).z d s) ∧ 0 < (fam p).z' d p ∧ (fam p).z' d d < 0)
    (route : ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hg01 : ∀ s ∈ Icc a b, 0 ≤ g' s ∧ g' s ≤ 1)
    (hk : k = 0 ∨ k = 1) : OneMark y g a b k := by
  intro p hp q hq hyp hyq dyp dyq
  refine Comparison.mark_neg fam tangency start route hp hq hyp hyq dyp (hg p hp) dyq (hg q hq) ?_
  rcases hk with rfl | rfl
  · exact Or.inl ⟨(hg01 p hp).1, (hg01 q hq).1⟩
  · exact Or.inr ⟨(hg01 p hp).2, (hg01 q hq).2⟩

/-- **J8, route agreement from minimality.** Let `y` be graph-minimal on `[a, b]` in `W`. Let
each member `z d` of `fam p` be `Y p d - g` on `[p, d]`, `Y p d` graph-minimal on `[p, d]` in
`W` with ends on the arc, and let graph minimizers on `[p, d]` with equal end values agree on
`[p, d]` (for `a ≤ p < d ≤ b`). Then route agreement, the `route` hypothesis of
`Comparison.mark`, holds. -/
theorem route_of_unique (hmin : GraphMinimal F W a b y) {g : ℝ → ℝ}
    (fam : (p : ℝ) → Comparison.Family p b) (Y : ℝ → ℝ → ℝ → ℝ)
    (hY : ∀ p d, a ≤ p → p < d → d ≤ b →
      GraphMinimal F W p d (Y p d) ∧ Y p d p = g p ∧ Y p d d = g d)
    (hfam : ∀ p d, a ≤ p → p < d → d ≤ b → ∀ s ∈ Icc p d, (fam p).z d s = Y p d s - g s)
    (unique : ∀ p d, a ≤ p → p < d → d ≤ b → ∀ Y₁ Y₂, GraphMinimal F W p d Y₁ →
      GraphMinimal F W p d Y₂ → Y₁ p = Y₂ p → Y₁ d = Y₂ d → ∀ s ∈ Icc p d, Y₁ s = Y₂ s) :
    ∀ p d, a ≤ p → p < d → d ≤ b → y p = g p → y d = g d →
      ∀ s ∈ Icc p d, y s - g s = (fam p).z d s := by
  intro p d hp hpd hd hyp hyd s hs
  obtain ⟨hYm, hYp, hYd⟩ := hY p d hp hpd hd
  have e := unique p d hp hpd hd y (Y p d) (hmin.restrict hp hpd.le hd) hYm
    (by rw [hyp, hYp]) (by rw [hyd, hYd]) s hs
  rw [hfam p d hp hpd hd s hs, e]

/-- **J8.** `hinj` from one mark per arc. Each inner stop component `K` has a point `pt K ∈ K`
where `y` has slope `(mark K).1` (as a real number) and meets the arc `g (mark K)`, and that arc
has one mark of that slope on `[a, b]`. Then `mark` is injective on inner stop components. -/
theorem mark_injOn {mark : Set ℝ → Fin 2 × ℝ} {pt : Set ℝ → ℝ} {g : Fin 2 × ℝ → ℝ → ℝ}
    (hpt : ∀ K ∈ innerStops a b (deriv y), pt K ∈ K)
    (hd : ∀ K ∈ innerStops a b (deriv y), HasDerivAt y (((mark K).1 : ℕ) : ℝ) (pt K))
    (hon : ∀ K ∈ innerStops a b (deriv y), y (pt K) = g (mark K) (pt K))
    (hone : ∀ K ∈ innerStops a b (deriv y),
      OneMark y (g (mark K)) a b (((mark K).1 : ℕ) : ℝ)) :
    InjOn mark (innerStops a b (deriv y)) := by
  intro K₁ h₁ K₂ h₂ heq
  have mem : ∀ K ∈ innerStops a b (deriv y), pt K ∈ Icc a b := fun K hK => by
    have hp := hpt K hK
    obtain ⟨⟨t, -, rfl⟩, -⟩ := hK
    exact Ioo_subset_Icc_self ((connectedComponentIn_subset _ _ hp).1)
  have e := hone K₁ h₁ (pt K₁) (mem K₁ h₁) (pt K₂) (mem K₂ h₂) (hon K₁ h₁)
    (by rw [heq]; exact hon K₂ h₂) (hd K₁ h₁) (by rw [heq]; exact hd K₂ h₂)
  have p₁ := hpt _ h₁
  have p₂ := hpt _ h₂
  rw [e] at p₁
  obtain ⟨⟨t₁, -, rfl⟩, -⟩ := h₁
  obtain ⟨⟨t₂, -, rfl⟩, -⟩ := h₂
  exact cc_eq_of_mem p₁ p₂

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
