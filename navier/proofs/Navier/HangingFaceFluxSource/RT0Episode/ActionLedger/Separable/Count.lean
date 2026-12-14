import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Contact

/-! # Pieces of a slab minimizer between two graphs

Let `Ω` be the region `lo(u) ≤ v ≤ hi(u)`, `u ∈ [α, β]`, with `lo < hi` inside, and let finite sets
`Ph ∋ α, β` and `Pl ∋ α, β` cut `[α, β]` so that on each open piece of `Ph` the function `hi` is
strictly concave or `C²` with `hi'' ≥ 0`, and on each open piece of `Pl` the function `lo` is
strictly convex or `C²` with `lo'' ≤ 0`. Take a slab minimizer `w` with `w(t₀) ≠ w(t₁)`. Its
visits at interior times to each boundary cell form an interval: a point `(c, hi c)`, `c ∈ Ph`, or
`(c, lo c)`, `c ∈ Pl`, by monotonicity, a wall `u = α` or `u = β` likewise, an open piece where `Ω`
is locally convex not at all (`Minimal.pinned`), any other open piece by `Minimal.follow`. Cutting
`[t₀, t₁]` at the ends of these intervals leaves pieces that either lie in one cell or stay in the
interior of `Ω` at interior times; the first follow `hi` or `lo` over one gap, are affine on a wall
or are stopped, the second are affine (`Minimal.affine_of_interior`), so an isolated boundary
contact is a cut. With at most `2|Ph| + 2|Pl| + 2` cells there are at most `4|Ph| + 4|Pl| + 4`
cuts.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord rate AC)

noncomputable section

/-- The region between the graphs of `lo` and `hi` over `[α, β]`. -/
def between (α β : ℝ) (lo hi : ℝ → ℝ) : Set Coord :=
  {p | p.1 ∈ Icc α β ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}

section Local

variable {α β : ℝ} {lo hi : ℝ → ℝ}

/-- Strictly between the graphs, a ball lies in the region. -/
theorem between_ball (clo : ContinuousOn lo (Icc α β)) (chi : ContinuousOn hi (Icc α β))
    {p : Coord} (hu : p.1 ∈ Ioo α β) (hlo : lo p.1 < p.2) (hhi : p.2 < hi p.1) :
    ∃ ε > 0, Metric.ball p ε ⊆ between α β lo hi := by
  have ca : ContinuousAt lo p.1 := clo.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have cb : ContinuousAt hi p.1 := chi.continuousAt (Icc_mem_nhds hu.1 hu.2)
  set γ := min (p.2 - lo p.1) (hi p.1 - p.2) / 2
  have γpos : 0 < γ := by positivity
  obtain ⟨η₁, h₁, e₁⟩ := Metric.continuousAt_iff.1 ca γ γpos
  obtain ⟨η₂, h₂, e₂⟩ := Metric.continuousAt_iff.1 cb γ γpos
  refine ⟨min (min η₁ η₂) (min γ (min (p.1 - α) (β - p.1))),
    lt_min (lt_min h₁ h₂) (lt_min γpos (lt_min (by linarith [hu.1]) (by linarith [hu.2]))),
    fun q hq => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  obtain ⟨q₁, q₂⟩ := hq
  have d₁ : dist q.1 p.1 < η₁ := q₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d₂ : dist q.1 p.1 < η₂ := q₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have dγ : dist q.2 p.2 < γ := q₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have dα : dist q.1 p.1 < p.1 - α := q₁.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have dβ : dist q.1 p.1 < β - p.1 := q₁.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have l := e₁ d₁
  have h' := e₂ d₂
  rw [Real.dist_eq, abs_lt] at l h' dγ dα dβ
  have g₁ : γ ≤ (p.2 - lo p.1) / 2 := by
    simp only [γ]; linarith [min_le_left (p.2 - lo p.1) (hi p.1 - p.2)]
  have g₂ : γ ≤ (hi p.1 - p.2) / 2 := by
    simp only [γ]; linarith [min_le_right (p.2 - lo p.1) (hi p.1 - p.2)]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Near a point of a strictly concave upper piece the region is the convex hypograph. -/
theorem upper_concave_local (clo : ContinuousOn lo (Icc α β))
    (gap : ∀ u ∈ Ioo α β, lo u < hi u) {c d : ℝ} (hcd : Icc c d ⊆ Icc α β)
    (conc : StrictConcaveOn ℝ (Ioo c d) hi) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo c d) :
    ∃ C : Set Coord, Convex ℝ C ∧ C ⊆ between α β lo hi ∧ ∃ ε > 0,
      ∀ q ∈ between α β lo hi, dist q (u₀, hi u₀) < ε → q ∈ C := by
  have huα : u₀ ∈ Ioo α β := ⟨lt_of_le_of_lt (hcd ⟨le_rfl, (hu₀.1.trans hu₀.2).le⟩).1 hu₀.1,
    lt_of_lt_of_le hu₀.2 (hcd ⟨(hu₀.1.trans hu₀.2).le, le_rfl⟩).2⟩
  have ca : ContinuousAt lo u₀ := clo.continuousAt (Icc_mem_nhds huα.1 huα.2)
  set γ := (hi u₀ - lo u₀) / 2
  have γpos : 0 < γ := by have := gap u₀ huα; simp only [γ]; linarith
  obtain ⟨η, hη, e⟩ := Metric.continuousAt_iff.1 ca γ γpos
  set ε := min η (min γ (min (u₀ - c) (d - u₀)))
  have εpos : 0 < ε := lt_min hη (lt_min γpos (lt_min (by linarith [hu₀.1])
    (by linarith [hu₀.2])))
  set C := Metric.ball ((u₀, hi u₀) : Coord) ε ∩ {q : Coord | q.1 ∈ Ioo c d ∧ q.2 ≤ hi q.1}
  have ball_u (q : Coord) (hq : dist q (u₀, hi u₀) < ε) : q.1 ∈ Ioo c d ∧ lo q.1 < q.2 := by
    rw [Prod.dist_eq, max_lt_iff] at hq
    obtain ⟨q₁, q₂⟩ := hq
    have dη : dist q.1 u₀ < η := q₁.trans_le (min_le_left _ _)
    have dγ : dist q.2 (hi u₀) < γ := q₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have dc : dist q.1 u₀ < u₀ - c := q₁.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have dd : dist q.1 u₀ < d - u₀ := q₁.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have l := e dη
    rw [Real.dist_eq, abs_lt] at l dγ dc dd
    exact ⟨⟨by linarith, by linarith⟩, by simp only [γ] at *; linarith⟩
  refine ⟨C, (convex_ball _ _).inter conc.concaveOn.convex_hypograph, fun q hq => ?_, ε, εpos,
    fun q hq hd => ⟨hd, (ball_u q hd).1, hq.2.2⟩⟩
  obtain ⟨hb, hJ, hle⟩ := hq
  exact ⟨hcd (Ioo_subset_Icc_self hJ), (ball_u q hb).2.le, hle⟩

/-- No forward line through a point of a strictly concave upper piece stays in the region. -/
theorem upper_concave_noLine {c d : ℝ}
    (conc : StrictConcaveOn ℝ (Ioo c d) hi) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo c d) (V : Coord)
    (h₁ : 0 ≤ V.1) (h₂ : 0 ≤ V.2) (hV : V ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s ∈ Ioo (-δ) δ, ((u₀, hi u₀) : Coord) + s • V ∉ between α β lo hi := by
  by_contra hall
  push Not at hall
  rcases h₁.eq_or_lt with z | z
  · -- Vertical: moving up leaves the hypograph.
    have hV2 : 0 < V.2 := lt_of_le_of_ne h₂ fun e => hV (Prod.ext z.symm e.symm)
    have m := (hall (δ / 2) ⟨by linarith, by linarith⟩).2.2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← z,
      mul_zero, add_zero] at m
    nlinarith
  · -- Slanted: strict concavity at `u₀` against the chord of the line.
    set s₀ := min (δ / 2) (min (u₀ - c) (d - u₀) / (2 * V.1))
    have s₀pos : 0 < s₀ := lt_min (by linarith) (div_pos (lt_min (by linarith [hu₀.1])
      (by linarith [hu₀.2])) (by positivity))
    have hs₀δ : s₀ ≤ δ / 2 := min_le_left _ _
    have hs₀m : s₀ ≤ min (u₀ - c) (d - u₀) / (2 * V.1) := min_le_right _ _
    have s₀le : s₀ * V.1 ≤ min (u₀ - c) (d - u₀) / 2 := by
      calc s₀ * V.1 ≤ min (u₀ - c) (d - u₀) / (2 * V.1) * V.1 :=
            mul_le_mul_of_nonneg_right hs₀m z.le
        _ = min (u₀ - c) (d - u₀) / 2 := by field_simp
    have m₁ := (hall s₀ ⟨by linarith, by linarith⟩).2.2
    have m₂ := (hall (-s₀) ⟨by linarith, by linarith⟩).2.2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at m₁ m₂
    have lc := min_le_left (u₀ - c) (d - u₀)
    have ld := min_le_right (u₀ - c) (d - u₀)
    have p₁ : u₀ + s₀ * V.1 ∈ Ioo c d := ⟨by nlinarith [hu₀.1], by nlinarith [hu₀.2]⟩
    have p₂ : u₀ + -s₀ * V.1 ∈ Ioo c d := ⟨by nlinarith [hu₀.1], by nlinarith [hu₀.2]⟩
    have ne : u₀ + -s₀ * V.1 ≠ u₀ + s₀ * V.1 := by nlinarith
    have key := conc.2 p₂ p₁ ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at key
    rw [show 1 / 2 * (u₀ + -s₀ * V.1) + 1 / 2 * (u₀ + s₀ * V.1) = u₀ by ring] at key
    linarith

/-- Near a point of a strictly convex lower piece the region is the convex epigraph. -/
theorem lower_convex_local (chi : ContinuousOn hi (Icc α β))
    (gap : ∀ u ∈ Ioo α β, lo u < hi u) {c d : ℝ} (hcd : Icc c d ⊆ Icc α β)
    (conv : StrictConvexOn ℝ (Ioo c d) lo) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo c d) :
    ∃ C : Set Coord, Convex ℝ C ∧ C ⊆ between α β lo hi ∧ ∃ ε > 0,
      ∀ q ∈ between α β lo hi, dist q (u₀, lo u₀) < ε → q ∈ C := by
  have huα : u₀ ∈ Ioo α β := ⟨lt_of_le_of_lt (hcd ⟨le_rfl, (hu₀.1.trans hu₀.2).le⟩).1 hu₀.1,
    lt_of_lt_of_le hu₀.2 (hcd ⟨(hu₀.1.trans hu₀.2).le, le_rfl⟩).2⟩
  have ca : ContinuousAt hi u₀ := chi.continuousAt (Icc_mem_nhds huα.1 huα.2)
  set γ := (hi u₀ - lo u₀) / 2
  have γpos : 0 < γ := by have := gap u₀ huα; simp only [γ]; linarith
  obtain ⟨η, hη, e⟩ := Metric.continuousAt_iff.1 ca γ γpos
  set ε := min η (min γ (min (u₀ - c) (d - u₀)))
  have εpos : 0 < ε := lt_min hη (lt_min γpos (lt_min (by linarith [hu₀.1])
    (by linarith [hu₀.2])))
  set C := Metric.ball ((u₀, lo u₀) : Coord) ε ∩ {q : Coord | q.1 ∈ Ioo c d ∧ lo q.1 ≤ q.2}
  have ball_u (q : Coord) (hq : dist q (u₀, lo u₀) < ε) : q.1 ∈ Ioo c d ∧ q.2 < hi q.1 := by
    rw [Prod.dist_eq, max_lt_iff] at hq
    obtain ⟨q₁, q₂⟩ := hq
    have dη : dist q.1 u₀ < η := q₁.trans_le (min_le_left _ _)
    have dγ : dist q.2 (lo u₀) < γ := q₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have dc : dist q.1 u₀ < u₀ - c := q₁.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have dd : dist q.1 u₀ < d - u₀ := q₁.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have l := e dη
    rw [Real.dist_eq, abs_lt] at l dγ dc dd
    exact ⟨⟨by linarith, by linarith⟩, by simp only [γ] at *; linarith⟩
  refine ⟨C, (convex_ball _ _).inter conv.convexOn.convex_epigraph, fun q hq => ?_, ε, εpos,
    fun q hq hd => ⟨hd, (ball_u q hd).1, hq.2.1⟩⟩
  obtain ⟨hb, hJ, hle⟩ := hq
  exact ⟨hcd (Ioo_subset_Icc_self hJ), hle, (ball_u q hb).2.le⟩

/-- No forward line through a point of a strictly convex lower piece stays in the region. -/
theorem lower_convex_noLine {c d : ℝ}
    (conv : StrictConvexOn ℝ (Ioo c d) lo) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo c d) (V : Coord)
    (h₁ : 0 ≤ V.1) (h₂ : 0 ≤ V.2) (hV : V ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s ∈ Ioo (-δ) δ, ((u₀, lo u₀) : Coord) + s • V ∉ between α β lo hi := by
  by_contra hall
  push Not at hall
  rcases h₁.eq_or_lt with z | z
  · have hV2 : 0 < V.2 := lt_of_le_of_ne h₂ fun e => hV (Prod.ext z.symm e.symm)
    have m := (hall (-(δ / 2)) ⟨by linarith, by linarith⟩).2.1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← z,
      mul_zero, add_zero] at m
    nlinarith
  · set s₀ := min (δ / 2) (min (u₀ - c) (d - u₀) / (2 * V.1))
    have s₀pos : 0 < s₀ := lt_min (by linarith) (div_pos (lt_min (by linarith [hu₀.1])
      (by linarith [hu₀.2])) (by positivity))
    have hs₀δ : s₀ ≤ δ / 2 := min_le_left _ _
    have hs₀m : s₀ ≤ min (u₀ - c) (d - u₀) / (2 * V.1) := min_le_right _ _
    have s₀le : s₀ * V.1 ≤ min (u₀ - c) (d - u₀) / 2 := by
      calc s₀ * V.1 ≤ min (u₀ - c) (d - u₀) / (2 * V.1) * V.1 :=
            mul_le_mul_of_nonneg_right hs₀m z.le
        _ = min (u₀ - c) (d - u₀) / 2 := by field_simp
    have m₁ := (hall s₀ ⟨by linarith, by linarith⟩).2.1
    have m₂ := (hall (-s₀) ⟨by linarith, by linarith⟩).2.1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at m₁ m₂
    have lc := min_le_left (u₀ - c) (d - u₀)
    have ld := min_le_right (u₀ - c) (d - u₀)
    have p₁ : u₀ + s₀ * V.1 ∈ Ioo c d := ⟨by nlinarith [hu₀.1], by nlinarith [hu₀.2]⟩
    have p₂ : u₀ + -s₀ * V.1 ∈ Ioo c d := ⟨by nlinarith [hu₀.1], by nlinarith [hu₀.2]⟩
    have ne : u₀ + -s₀ * V.1 ≠ u₀ + s₀ * V.1 := by nlinarith
    have key := conv.2 p₂ p₁ ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at key
    rw [show 1 / 2 * (u₀ + -s₀ * V.1) + 1 / 2 * (u₀ + s₀ * V.1) = u₀ by ring] at key
    linarith

/-! ## Convex sides: the slope sign along a contact -/

/-- Below a `C²` arc with `h'' ≥ 0`, a forward path from `(u₁, h(u₁))` to a later point over
`u₂ > u₁` forces `h' ≥ 0` on `[u₁, u₂]`. -/
theorem upper_up {J : Set ℝ} {h h₁ h₂ : ℝ → ℝ} (A : Arc J h h₁ h₂) (hJ : Convex ℝ J)
    (h₂nn : ∀ z ∈ J, 0 ≤ h₂ z) {u₁ u₂ : ℝ} (hu : u₁ < u₂) (sub : Icc u₁ u₂ ⊆ J)
    (above : ∀ z ∈ Icc u₁ u₂, h u₁ ≤ h z) : ∀ z ∈ Icc u₁ u₂, 0 ≤ h₁ z := by
  have start : 0 ≤ h₁ u₁ := by
    by_contra hneg
    push Not at hneg
    have tend := hasDerivAt_iff_tendsto_slope.1 (A.d₁ u₁ (sub ⟨le_rfl, hu.le⟩))
    have ev : ∀ᶠ z in 𝓝[≠] u₁, slope h u₁ z < 0 := tend (gt_mem_nhds hneg)
    have ev' : ∀ᶠ z in 𝓝[>] u₁, slope h u₁ z < 0 ∧ z ∈ Ioc u₁ u₂ :=
      (ev.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)).and (Ioc_mem_nhdsGT hu)
    obtain ⟨z, hz, hzI⟩ := ev'.exists
    rw [slope_def_field] at hz
    have := above z ⟨hzI.1.le, hzI.2⟩
    have : 0 ≤ (h z - h u₁) / (z - u₁) := div_nonneg (by linarith) (by linarith [hzI.1])
    linarith
  have mono : MonotoneOn h₁ J := monotoneOn_of_deriv_nonneg hJ A.cont₁
    (fun z hz => (A.d₂ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    fun z hz => by rw [(A.d₂ z (interior_subset hz)).deriv]; exact h₂nn z (interior_subset hz)
  exact fun z hz => start.trans (mono (sub ⟨le_rfl, hu.le⟩) (sub hz) hz.1)

/-- Above a `C²` arc with `h'' ≤ 0`, a forward path from a point over `u₁` to `(u₂, h(u₂))`,
`u₁ < u₂`, forces `h' ≥ 0` on `[u₁, u₂]`. -/
theorem lower_up {J : Set ℝ} {h h₁ h₂ : ℝ → ℝ} (A : Arc J h h₁ h₂) (hJ : Convex ℝ J)
    (h₂np : ∀ z ∈ J, h₂ z ≤ 0) {u₁ u₂ : ℝ} (hu : u₁ < u₂) (sub : Icc u₁ u₂ ⊆ J)
    (below : ∀ z ∈ Icc u₁ u₂, h z ≤ h u₂) : ∀ z ∈ Icc u₁ u₂, 0 ≤ h₁ z := by
  have finish : 0 ≤ h₁ u₂ := by
    by_contra hneg
    push Not at hneg
    have tend := hasDerivAt_iff_tendsto_slope.1 (A.d₁ u₂ (sub ⟨hu.le, le_rfl⟩))
    have ev : ∀ᶠ z in 𝓝[≠] u₂, slope h u₂ z < 0 := tend (gt_mem_nhds hneg)
    have ev' : ∀ᶠ z in 𝓝[<] u₂, slope h u₂ z < 0 ∧ z ∈ Ico u₁ u₂ :=
      (ev.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_lt hz)).and (Ico_mem_nhdsLT hu)
    obtain ⟨z, hz, hzI⟩ := ev'.exists
    rw [slope_def_field] at hz
    have := below z ⟨hzI.1, hzI.2.le⟩
    have : 0 ≤ (h z - h u₂) / (z - u₂) :=
      div_nonneg_of_nonpos (by linarith) (by linarith [hzI.2])
    linarith
  have anti : AntitoneOn h₁ J := antitoneOn_of_deriv_nonpos hJ A.cont₁
    (fun z hz => (A.d₂ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    fun z hz => by rw [(A.d₂ z (interior_subset hz)).deriv]; exact h₂np z (interior_subset hz)
  exact fun z hz => finish.trans (anti (sub hz) (sub ⟨hu.le, le_rfl⟩) hz.2)

end Local

/-! ## Cells and cuts -/

/-- Pairs of consecutive points of `P`. -/
def consecutive (P : Finset ℝ) : Finset (ℝ × ℝ) :=
  (P ×ˢ P).filter fun cd => cd.1 < cd.2 ∧ ∀ p ∈ P, p ≤ cd.1 ∨ cd.2 ≤ p

theorem consecutive_card (P : Finset ℝ) : (consecutive P).card ≤ P.card := by
  refine Finset.card_le_card_of_injOn Prod.fst
    (fun cd hcd => (Finset.mem_product.1 (Finset.mem_filter.1 hcd).1).1) ?_
  intro x hx y hy hxy
  obtain ⟨hxP, hxlt, hxc⟩ := Finset.mem_filter.1 hx
  obtain ⟨hyP, hylt, hyc⟩ := Finset.mem_filter.1 hy
  have e : x.1 = y.1 := hxy
  refine Prod.ext e ?_
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · rcases hyc x.2 (Finset.mem_product.1 hxP).2 with h' | h' <;>
      [exact absurd (e ▸ h') (not_le.2 hxlt); exact absurd h' (not_le.2 h)]
  · exact h
  · rcases hxc y.2 (Finset.mem_product.1 hyP).2 with h' | h' <;>
      [exact absurd (e.symm ▸ h') (not_le.2 hylt); exact absurd h' (not_le.2 h)]

/-- Interior times at which `w` lies in `S`. -/
def visits (w : ℝ → Coord) (t₀ t₁ : ℝ) (S : Set Coord) : Set ℝ :=
  {t | t ∈ Ioo t₀ t₁ ∧ w t ∈ S}

/-- The two ends of a set of times. -/
def ends (V : Set ℝ) : Finset ℝ := {sInf V, sSup V}

theorem ends_card (V : Set ℝ) : (ends V).card ≤ 2 := Finset.card_le_two

/-- A set of times that is an interval with ends outside `(s₁, s₂)` contains `(s₁, s₂)` or misses
it. -/
theorem split_interval {V : Set ℝ} (hV : V.OrdConnected) {t₀ t₁ : ℝ} (hsub : V ⊆ Ioo t₀ t₁)
    {s₁ s₂ : ℝ} (hInf : sInf V ∉ Ioo s₁ s₂) (hSup : sSup V ∉ Ioo s₁ s₂) :
    Ioo s₁ s₂ ⊆ V ∨ ∀ t ∈ Ioo s₁ s₂, t ∉ V := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨n₁, n₂⟩ := hne
  rw [Set.not_subset] at n₁
  push Not at n₂
  obtain ⟨t', ht', ht'V⟩ := n₁
  obtain ⟨t, ht, htV⟩ := n₂
  have above : BddAbove V := ⟨t₁, fun x hx => (hsub hx).2.le⟩
  have below : BddBelow V := ⟨t₀, fun x hx => (hsub hx).1.le⟩
  rcases lt_or_gt_of_ne (show t ≠ t' from fun e => ht'V (e ▸ htV)) with h | h
  · -- `V` lies below `t'`, so its supremum is in `[t, t']`.
    have ub : ∀ x ∈ V, x ≤ t' := fun x hx => by
      by_contra hx'
      exact ht'V (hV.out htV hx ⟨h.le, (not_le.1 hx').le⟩)
    exact hSup ⟨ht.1.trans_le (le_csSup above htV), (csSup_le ⟨t, htV⟩ ub).trans_lt ht'.2⟩
  · have lb : ∀ x ∈ V, t' ≤ x := fun x hx => by
      by_contra hx'
      exact ht'V (hV.out hx htV ⟨(not_le.1 hx').le, h.le⟩)
    exact hInf ⟨ht'.1.trans_le (le_csInf ⟨t, htV⟩ lb), (csInf_le below htV).trans_lt ht.2⟩

/-! ## The count -/

theorem cut_piece_sub {α β : ℝ} {P : Finset ℝ} (hsub : ∀ p ∈ P, p ∈ Icc α β) {cd : ℝ × ℝ}
    (h : cd ∈ consecutive P) : Icc cd.1 cd.2 ⊆ Icc α β := by
  obtain ⟨hP, -, -⟩ := Finset.mem_filter.1 h
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hP
  exact Icc_subset_Icc (hsub _ h₁).1 (hsub _ h₂).2

/-- Every point of `(α, β)` off a cut `P ∋ α, β` lies in an open piece. -/
theorem cut_piece_of {α β : ℝ} {P : Finset ℝ} (hl : α ∈ P) (hr : β ∈ P) {u : ℝ}
    (hu : u ∈ Ioo α β) (hP : u ∉ P) : ∃ cd ∈ consecutive P, u ∈ Ioo cd.1 cd.2 := by
  have ne₁ : (P.filter (· < u)).Nonempty := ⟨α, Finset.mem_filter.2 ⟨hl, hu.1⟩⟩
  have ne₂ : (P.filter (u < ·)).Nonempty := ⟨β, Finset.mem_filter.2 ⟨hr, hu.2⟩⟩
  set c := (P.filter (· < u)).max' ne₁
  set d := (P.filter (u < ·)).min' ne₂
  have hc := Finset.mem_filter.1 (Finset.max'_mem _ ne₁)
  have hd := Finset.mem_filter.1 (Finset.min'_mem _ ne₂)
  refine ⟨(c, d), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc.1, hd.1⟩, hc.2.trans hd.2,
    fun p hp => ?_⟩, hc.2, hd.2⟩
  rcases lt_trichotomy p u with h | h | h
  · exact Or.inl (Finset.le_max' _ p (Finset.mem_filter.2 ⟨hp, h⟩))
  · exact absurd (h ▸ hp) hP
  · exact Or.inr (Finset.min'_le _ p (Finset.mem_filter.2 ⟨hp, h⟩))

/-- The region data: finite cuts `Ph ∋ α, β` and `Pl ∋ α, β` of `[α, β]`, into pieces on which `hi`
is strictly concave or `C²` with `hi'' ≥ 0`, respectively `lo` strictly convex or `C²` with
`lo'' ≤ 0`. -/
structure Region (α β : ℝ) (lo hi : ℝ → ℝ) (Ph Pl : Finset ℝ) : Prop where
  lt : α < β
  clo : ContinuousOn lo (Icc α β)
  chi : ContinuousOn hi (Icc α β)
  gap : ∀ u ∈ Ioo α β, lo u < hi u
  hleft : α ∈ Ph
  hright : β ∈ Ph
  hsub : ∀ p ∈ Ph, p ∈ Icc α β
  lleft : α ∈ Pl
  lright : β ∈ Pl
  lsub : ∀ p ∈ Pl, p ∈ Icc α β
  upper : ∀ cd ∈ consecutive Ph, StrictConcaveOn ℝ (Ioo cd.1 cd.2) hi ∨
    ∃ h₁ h₂ : ℝ → ℝ, Arc (Ioo cd.1 cd.2) hi h₁ h₂ ∧ ∀ z ∈ Ioo cd.1 cd.2, 0 ≤ h₂ z
  lower : ∀ cd ∈ consecutive Pl, StrictConvexOn ℝ (Ioo cd.1 cd.2) lo ∨
    ∃ h₁ h₂ : ℝ → ℝ, Arc (Ioo cd.1 cd.2) lo h₁ h₂ ∧ ∀ z ∈ Ioo cd.1 cd.2, h₂ z ≤ 0

/-- The slab count. A slab minimizer in the region between two graphs, cut by `Ph` and `Pl` as in
`Region`, with distinct end states, is cut by at most `4|Ph| + 4|Pl| + 4` interior times into pieces
each of which is affine in the interior, affine on a wall, stopped, or rides `hi` over one gap of
`Ph` or `lo` over one gap of `Pl`. -/
theorem Minimal.pieces {α β : ℝ} {lo hi : ℝ → ℝ} {Ph Pl : Finset ℝ} (R : Region α β lo hi Ph Pl)
    {t₀ t₁ : ℝ} {w : ℝ → Coord} (hw : Minimal (between α β lo hi) t₀ t₁ w)
    (moving : w t₀ ≠ w t₁) :
    ∃ E : Finset ℝ, E.card ≤ 4 * Ph.card + 4 * Pl.card + 4 ∧ (∀ e ∈ E, e ∈ Ioo t₀ t₁) ∧
      ∀ s₁ s₂, (s₁ = t₀ ∨ s₁ ∈ E) → (s₂ = t₁ ∨ s₂ ∈ E) → s₁ < s₂ →
        (∀ e ∈ E, e ∉ Ioo s₁ s₂) →
        ((∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁)) ∧
          ((∀ t ∈ Ioo s₁ s₂, ∃ ε > 0, Metric.ball (w t) ε ⊆ between α β lo hi) ∨
            (∀ t ∈ Ioo s₁ s₂, (w t).1 = α) ∨ (∀ t ∈ Ioo s₁ s₂, (w t).1 = β) ∨
            ∀ t ∈ Icc s₁ s₂, w t = w s₁)) ∨
        (∃ cd ∈ consecutive Ph, (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo cd.1 cd.2) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = hi (w t).1) ∨
        (∃ cd ∈ consecutive Pl, (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo cd.1 cd.2) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = lo (w t).1) := by
  classical
  set Ω := between α β lo hi
  rcases le_or_gt t₁ t₀ with hle | ht
  · refine ⟨∅, by simp, by simp, fun s₁ s₂ h₁ h₂ hs _ => ?_⟩
    simp only [Finset.notMem_empty, or_false] at h₁ h₂
    exact absurd (h₁ ▸ h₂ ▸ hs) (not_lt.2 hle)
  -- The cells.
  set UP : ℝ × ℝ → Set Coord := fun cd => {p | p.1 ∈ Ioo cd.1 cd.2 ∧ p.2 = hi p.1}
  set LO : ℝ × ℝ → Set Coord := fun cd => {p | p.1 ∈ Ioo cd.1 cd.2 ∧ p.2 = lo p.1}
  set PH : ℝ → Set Coord := fun c => {((c, hi c) : Coord)}
  set PL : ℝ → Set Coord := fun c => {((c, lo c) : Coord)}
  set WA : Set Coord := {p | p.1 = α}
  set WB : Set Coord := {p | p.1 = β}
  set V : Set Coord → Set ℝ := visits w t₀ t₁
  set E₀ : Finset ℝ := ((consecutive Ph).biUnion fun cd => ends (V (UP cd))) ∪
    ((consecutive Pl).biUnion fun cd => ends (V (LO cd))) ∪ (Ph.biUnion fun c => ends (V (PH c))) ∪
    (Pl.biUnion fun c => ends (V (PL c))) ∪ (ends (V WA) ∪ ends (V WB))
  set E := E₀.filter (· ∈ Ioo t₀ t₁)
  have adm := hw.1
  have mono {s s' : ℝ} (h₀ : t₀ ≤ s) (hss : s ≤ s') (h₁ : s' ≤ t₁) := adm.mono h₀ hss h₁
  -- Ends of every cell's visits that fall in `(t₀, t₁)` are cuts.
  have inE {S : Set Coord} (hS : ends (V S) ⊆ E₀) {x : ℝ} (hx : x ∈ ends (V S))
      (hxI : x ∈ Ioo t₀ t₁) : x ∈ E := Finset.mem_filter.2 ⟨hS hx, hxI⟩
  have sUP (cd : ℝ × ℝ) (h : cd ∈ consecutive Ph) : ends (V (UP cd)) ⊆ E₀ := fun x hx => by
    simp only [E₀, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨cd, h, hx⟩)))
  have sLO (cd : ℝ × ℝ) (h : cd ∈ consecutive Pl) : ends (V (LO cd)) ⊆ E₀ := fun x hx => by
    simp only [E₀, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨cd, h, hx⟩)))
  have sPH (c : ℝ) (h : c ∈ Ph) : ends (V (PH c)) ⊆ E₀ := fun x hx => by
    simp only [E₀, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inl (Or.inr ⟨c, h, hx⟩))
  have sPL (c : ℝ) (h : c ∈ Pl) : ends (V (PL c)) ⊆ E₀ := fun x hx => by
    simp only [E₀, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inr ⟨c, h, hx⟩)
  have sWA : ends (V WA) ⊆ E₀ := fun x hx => by
    simp only [E₀, Finset.mem_union]
    exact Or.inr (Or.inl hx)
  have sWB : ends (V WB) ⊆ E₀ := fun x hx => by
    simp only [E₀, Finset.mem_union]
    exact Or.inr (Or.inr hx)
  have card : E.card ≤ 4 * Ph.card + 4 * Pl.card + 4 := by
    have bU := (Finset.card_biUnion_le (s := consecutive Ph)
      (t := fun cd => ends (V (UP cd)))).trans ((Finset.sum_le_sum fun cd _ =>
        ends_card (V (UP cd))).trans (by rw [Finset.sum_const, smul_eq_mul]))
    have bL := (Finset.card_biUnion_le (s := consecutive Pl)
      (t := fun cd => ends (V (LO cd)))).trans ((Finset.sum_le_sum fun cd _ =>
        ends_card (V (LO cd))).trans (by rw [Finset.sum_const, smul_eq_mul]))
    have bH := (Finset.card_biUnion_le (s := Ph) (t := fun c => ends (V (PH c)))).trans
      ((Finset.sum_le_sum fun c _ => ends_card (V (PH c))).trans
        (by rw [Finset.sum_const, smul_eq_mul]))
    have bP := (Finset.card_biUnion_le (s := Pl) (t := fun c => ends (V (PL c)))).trans
      ((Finset.sum_le_sum fun c _ => ends_card (V (PL c))).trans
        (by rw [Finset.sum_const, smul_eq_mul]))
    have b₃ : (ends (V WA) ∪ ends (V WB)).card ≤ 4 :=
      (Finset.card_union_le _ _).trans (by linarith [ends_card (V WA), ends_card (V WB)])
    have ch := consecutive_card Ph
    have cl := consecutive_card Pl
    set A := (consecutive Ph).biUnion fun cd => ends (V (UP cd))
    set B := (consecutive Pl).biUnion fun cd => ends (V (LO cd))
    set C := Ph.biUnion fun c => ends (V (PH c))
    set D := Pl.biUnion fun c => ends (V (PL c))
    have u₁ := Finset.card_union_le (A ∪ B ∪ C ∪ D) (ends (V WA) ∪ ends (V WB))
    have u₂ := Finset.card_union_le (A ∪ B ∪ C) D
    have u₃ := Finset.card_union_le (A ∪ B) C
    have u₄ := Finset.card_union_le A B
    exact (Finset.card_filter_le _ _).trans (by nlinarith)
  have hc := adm.continuousOn ht.le
  have inΩ (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : w t ∈ Ω := adm.mem t ht'
  -- Visits to each cell form an interval.
  have oc_pt (q : Coord) : (V {q}).OrdConnected := by
    refine ⟨fun t ht' t' ht'' τ hτ => ⟨⟨ht'.1.1.trans_le hτ.1, hτ.2.trans_lt ht''.1.2⟩, ?_⟩⟩
    have e₁ : w t = q := ht'.2
    have e₂ : w t' = q := ht''.2
    have := adm.const_of_eq ht'.1.1.le ht''.1.2.le (e₁.trans e₂.symm) τ hτ
    show w τ = q
    rw [this, e₁]
  have oc_wall (a : ℝ) : (V {p : Coord | p.1 = a}).OrdConnected := by
    refine ⟨fun t ht' t' ht'' τ hτ => ⟨⟨ht'.1.1.trans_le hτ.1, hτ.2.trans_lt ht''.1.2⟩, ?_⟩⟩
    have e₁ : (w t).1 = a := ht'.2
    have e₂ : (w t').1 = a := ht''.2
    have m₁ := (mono ht'.1.1.le hτ.1 (hτ.2.trans ht''.1.2.le)).1
    have m₂ := (mono (ht'.1.1.le.trans hτ.1) hτ.2 ht''.1.2.le).1
    show (w τ).1 = a
    linarith
  -- Interior visits to a locally convex piece force a constant slab.
  have pinned_up (cd : ℝ × ℝ) (h : cd ∈ consecutive Ph)
      (conc : StrictConcaveOn ℝ (Ioo cd.1 cd.2) hi)
      (t : ℝ) (ht' : t ∈ V (UP cd)) : False := by
    obtain ⟨htI, hu, hv⟩ := ht'
    obtain ⟨C, hC, hCΩ, ε, hε, near⟩ :=
      upper_concave_local R.clo R.gap (cut_piece_sub R.hsub h) conc hu
    have hp : w t = ((w t).1, hi (w t).1) := Prod.ext rfl hv
    obtain ⟨e₀, e₁⟩ := hw.pinned htI hp hC hCΩ hε near
      (upper_concave_noLine (α := α) (β := β) (lo := lo) conc hu)
    exact moving (e₀.trans e₁.symm)
  have pinned_lo (cd : ℝ × ℝ) (h : cd ∈ consecutive Pl)
      (conv : StrictConvexOn ℝ (Ioo cd.1 cd.2) lo)
      (t : ℝ) (ht' : t ∈ V (LO cd)) : False := by
    obtain ⟨htI, hu, hv⟩ := ht'
    obtain ⟨C, hC, hCΩ, ε, hε, near⟩ :=
      lower_convex_local R.chi R.gap (cut_piece_sub R.lsub h) conv hu
    have hp : w t = ((w t).1, lo (w t).1) := Prod.ext rfl hv
    obtain ⟨e₀, e₁⟩ := hw.pinned htI hp hC hCΩ hε near
      (lower_convex_noLine (α := α) (β := β) (hi := hi) conv hu)
    exact moving (e₀.trans e₁.symm)
  have piece_open {P : Finset ℝ} (hsub : ∀ p ∈ P, p ∈ Icc α β) (cd : ℝ × ℝ)
      (h : cd ∈ consecutive P) : Ioo cd.1 cd.2 ⊆ Ioo α β := fun z hz =>
    ⟨lt_of_le_of_lt (cut_piece_sub hsub h ⟨le_rfl, (hz.1.trans hz.2).le⟩).1 hz.1,
      lt_of_lt_of_le hz.2 (cut_piece_sub hsub h ⟨(hz.1.trans hz.2).le, le_rfl⟩).2⟩
  -- Times between two visits to an open piece: `u` stays over the piece.
  have between_piece (cd : ℝ × ℝ) {t t' : ℝ} (ht' : t ∈ Ioo t₀ t₁) (ht'' : t' ∈ Ioo t₀ t₁)
      (htt : t ≤ t') (hu : (w t).1 ∈ Ioo cd.1 cd.2) (hu' : (w t').1 ∈ Ioo cd.1 cd.2) :
      Icc (w t).1 (w t').1 ⊆ Ioo cd.1 cd.2 := fun z hz => ⟨hu.1.trans_le hz.1, hz.2.trans_lt hu'.2⟩
  have range {t t' : ℝ} (ht' : t ∈ Ioo t₀ t₁) (ht'' : t' ∈ Ioo t₀ t₁) (τ : ℝ)
      (hτ : τ ∈ Icc t t') : (w τ).1 ∈ Icc (w t).1 (w t').1 :=
    ⟨(mono ht'.1.le hτ.1 (hτ.2.trans ht''.2.le)).1, (mono (ht'.1.le.trans hτ.1) hτ.2 ht''.2.le).1⟩
  -- Intermediate values of `u`.
  have ivt {t t' : ℝ} (ht' : t ∈ Ioo t₀ t₁) (ht'' : t' ∈ Ioo t₀ t₁) (htt : t ≤ t') (z : ℝ)
      (hz : z ∈ Icc (w t).1 (w t').1) : ∃ τ ∈ Icc t t', (w τ).1 = z :=
    intermediate_value_Icc htt ((continuous_fst.comp_continuousOn hc).mono
      (Icc_subset_Icc ht'.1.le ht''.2.le)) hz
  have oc_up (cd : ℝ × ℝ) (h : cd ∈ consecutive Ph) : (V (UP cd)).OrdConnected := by
    rcases R.upper cd h with conc | ⟨h₁, h₂, A, hnn⟩
    · exact ⟨fun t ht' => absurd ht' fun ht'' => pinned_up cd h conc t ht''⟩
    refine ⟨fun t ht' t' ht'' τ hτ => ?_⟩
    rcases (hτ.1.trans hτ.2).eq_or_lt with heq | hlt
    · have : τ = t := le_antisymm (heq ▸ hτ.2) hτ.1
      exact this ▸ ht'
    have sub' := between_piece cd ht'.1 ht''.1 hlt.le ht'.2.1 ht''.2.1
    have fol := hw.follow A ht'.1.1.le hlt ht''.1.2.le sub'
      (fun z hz => ⟨cut_piece_sub R.hsub h (Ioo_subset_Icc_self (sub' hz)),
        (R.gap z (piece_open R.hsub cd h (sub' hz))).le, le_rfl⟩)
      ht'.2.2 ht''.2.2
      (fun τ' hτ' => mul_nonneg (hnn _ (sub' (range ht'.1 ht''.1 τ' hτ')))
        (sub_nonneg.2 (inΩ τ' ⟨ht'.1.1.le.trans hτ'.1, hτ'.2.trans ht''.1.2.le⟩).2.2))
      (fun hlt' => upper_up A (convex_Ioo _ _) hnn hlt' sub' fun z hz => by
        obtain ⟨τ', hτ', e⟩ := ivt ht'.1 ht''.1 hlt.le z hz
        have m := (mono ht'.1.1.le hτ'.1 (hτ'.2.trans ht''.1.2.le)).2
        have b := (inΩ τ' ⟨ht'.1.1.le.trans hτ'.1, hτ'.2.trans ht''.1.2.le⟩).2.2
        rw [← ht'.2.2, ← e]
        linarith)
    exact ⟨⟨ht'.1.1.trans_le hτ.1, hτ.2.trans_lt ht''.1.2⟩,
      sub' (range ht'.1 ht''.1 τ hτ) |> fun hz => hz, fol τ hτ⟩
  have oc_lo (cd : ℝ × ℝ) (h : cd ∈ consecutive Pl) : (V (LO cd)).OrdConnected := by
    rcases R.lower cd h with conv | ⟨h₁, h₂, A, hnp⟩
    · exact ⟨fun t ht' => absurd ht' fun ht'' => pinned_lo cd h conv t ht''⟩
    refine ⟨fun t ht' t' ht'' τ hτ => ?_⟩
    rcases (hτ.1.trans hτ.2).eq_or_lt with heq | hlt
    · have : τ = t := le_antisymm (heq ▸ hτ.2) hτ.1
      exact this ▸ ht'
    have sub' := between_piece cd ht'.1 ht''.1 hlt.le ht'.2.1 ht''.2.1
    have fol := hw.follow A ht'.1.1.le hlt ht''.1.2.le sub'
      (fun z hz => ⟨cut_piece_sub R.lsub h (Ioo_subset_Icc_self (sub' hz)), le_rfl,
        (R.gap z (piece_open R.lsub cd h (sub' hz))).le⟩)
      ht'.2.2 ht''.2.2
      (fun τ' hτ' => mul_nonneg_of_nonpos_of_nonpos (hnp _ (sub' (range ht'.1 ht''.1 τ' hτ')))
        (sub_nonpos.2 (inΩ τ' ⟨ht'.1.1.le.trans hτ'.1, hτ'.2.trans ht''.1.2.le⟩).2.1))
      (fun hlt' => lower_up A (convex_Ioo _ _) hnp hlt' sub' fun z hz => by
        obtain ⟨τ', hτ', e⟩ := ivt ht'.1 ht''.1 hlt.le z hz
        have m := (mono (ht'.1.1.le.trans hτ'.1) hτ'.2 ht''.1.2.le).2
        have b := (inΩ τ' ⟨ht'.1.1.le.trans hτ'.1, hτ'.2.trans ht''.1.2.le⟩).2.1
        rw [← ht''.2.2, ← e]
        linarith)
    exact ⟨⟨ht'.1.1.trans_le hτ.1, hτ.2.trans_lt ht''.1.2⟩, sub' (range ht'.1 ht''.1 τ hτ),
      fol τ hτ⟩
  have subI (S : Set Coord) : V S ⊆ Ioo t₀ t₁ := fun t ht' => ht'.1
  -- A time in no cell is a time in the interior.
  have cover (t : ℝ) (htI : t ∈ Ioo t₀ t₁) (nA : t ∉ V WA) (nB : t ∉ V WB)
      (nPh : ∀ c ∈ Ph, t ∉ V (PH c)) (nPl : ∀ c ∈ Pl, t ∉ V (PL c))
      (nOh : ∀ cd ∈ consecutive Ph, t ∉ V (UP cd)) (nOl : ∀ cd ∈ consecutive Pl, t ∉ V (LO cd)) :
      ∃ ε > 0, Metric.ball (w t) ε ⊆ Ω := by
    obtain ⟨hu, hlo, hhi⟩ := inΩ t (Ioo_subset_Icc_self htI)
    have uα : (w t).1 ≠ α := fun e => nA ⟨htI, e⟩
    have uβ : (w t).1 ≠ β := fun e => nB ⟨htI, e⟩
    have huI : (w t).1 ∈ Ioo α β := ⟨lt_of_le_of_ne hu.1 (Ne.symm uα), lt_of_le_of_ne hu.2 uβ⟩
    have strict_hi : (w t).2 < hi (w t).1 := by
      refine lt_of_le_of_ne hhi fun e => ?_
      by_cases hP : (w t).1 ∈ Ph
      · exact nPh _ hP ⟨htI, Prod.ext rfl e⟩
      · obtain ⟨cd, hcd, hin⟩ := cut_piece_of R.hleft R.hright huI hP
        exact nOh cd hcd ⟨htI, hin, e⟩
    have strict_lo : lo (w t).1 < (w t).2 := by
      refine lt_of_le_of_ne hlo fun e => ?_
      by_cases hP : (w t).1 ∈ Pl
      · exact nPl _ hP ⟨htI, Prod.ext rfl e.symm⟩
      · obtain ⟨cd, hcd, hin⟩ := cut_piece_of R.lleft R.lright huI hP
        exact nOl cd hcd ⟨htI, hin, e.symm⟩
    exact between_ball R.clo R.chi huI strict_lo strict_hi
  refine ⟨E, card, fun e he => (Finset.mem_filter.1 he).2, fun s₁ s₂ h₁ h₂ hs hE => ?_⟩
  have hs₁ : t₀ ≤ s₁ := by
    rcases h₁ with h | h
    · exact h.ge
    · exact (Finset.mem_filter.1 h).2.1.le
  have hs₂ : s₂ ≤ t₁ := by
    rcases h₂ with h | h
    · exact h.le
    · exact (Finset.mem_filter.1 h).2.2.le
  have sub₁₂ : Ioo s₁ s₂ ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo hs₁ hs₂
  -- Each cell contains `(s₁, s₂)` or misses it.
  have dich {S : Set Coord} (hoc : (V S).OrdConnected) (hS : ends (V S) ⊆ E₀) :
      Ioo s₁ s₂ ⊆ V S ∨ ∀ t ∈ Ioo s₁ s₂, t ∉ V S :=
    split_interval hoc (subI S)
      (fun hx => hE _ (inE hS (by simp [ends]) (sub₁₂ hx)) hx)
      (fun hx => hE _ (inE hS (by simp [ends]) (sub₁₂ hx)) hx)
  have hcs : ContinuousOn w (Icc s₁ s₂) := hc.mono (Icc_subset_Icc hs₁ hs₂)
  have cl : Icc s₁ s₂ ⊆ closure (Ioo s₁ s₂) := by rw [closure_Ioo hs.ne]
  have extend {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc s₁ s₂)) (hg : ContinuousOn g (Icc s₁ s₂))
      (h : ∀ t ∈ Ioo s₁ s₂, f t = g t) : ∀ t ∈ Icc s₁ s₂, f t = g t := fun t ht =>
    Set.EqOn.of_subset_closure h hf hg Ioo_subset_Icc_self cl ht
  have mem_ab (t : ℝ) (ht' : t ∈ Icc s₁ s₂) : (w t).1 ∈ Icc α β :=
    (inΩ t ⟨hs₁.trans ht'.1, ht'.2.trans hs₂⟩).1
  have c₁ : ContinuousOn (fun t => (w t).1) (Icc s₁ s₂) := continuous_fst.comp_continuousOn hcs
  have c₂ : ContinuousOn (fun t => (w t).2) (Icc s₁ s₂) := continuous_snd.comp_continuousOn hcs
  have chiw : ContinuousOn (fun t => hi (w t).1) (Icc s₁ s₂) := R.chi.comp c₁ mem_ab
  have clow : ContinuousOn (fun t => lo (w t).1) (Icc s₁ s₂) := R.clo.comp c₁ mem_ab
  by_cases hU : ∃ cd ∈ consecutive Ph, Ioo s₁ s₂ ⊆ V (UP cd)
  · obtain ⟨cd, hcd, hsub⟩ := hU
    exact Or.inr (Or.inl ⟨cd, hcd, fun t ht' => (hsub ht').2.1,
      extend c₂ chiw fun t ht' => (hsub ht').2.2⟩)
  by_cases hL : ∃ cd ∈ consecutive Pl, Ioo s₁ s₂ ⊆ V (LO cd)
  · obtain ⟨cd, hcd, hsub⟩ := hL
    exact Or.inr (Or.inr ⟨cd, hcd, fun t ht' => (hsub ht').2.1,
      extend c₂ clow fun t ht' => (hsub ht').2.2⟩)
  -- A stop at a point cell is constant, hence affine.
  have stopped (q : Coord) (hq : ∀ t ∈ Ioo s₁ s₂, w t = q) :
      (∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁)) ∧
        ∀ t ∈ Icc s₁ s₂, w t = w s₁ := by
    have e := Set.EqOn.of_subset_closure (f := w) (g := fun _ => q) hq hcs continuousOn_const
      Ioo_subset_Icc_self cl
    refine ⟨fun t ht' => ?_, fun t ht' => ?_⟩
    · rw [e ht', e ⟨le_rfl, hs.le⟩, e ⟨hs.le, le_rfl⟩, sub_self, smul_zero, add_zero]
    · rw [e ht', e ⟨le_rfl, hs.le⟩]
  by_cases hPh : ∃ c ∈ Ph, Ioo s₁ s₂ ⊆ V (PH c)
  · obtain ⟨c, -, hsub⟩ := hPh
    obtain ⟨a₁, a₂⟩ := stopped _ fun t ht' => (hsub ht').2
    exact Or.inl ⟨a₁, Or.inr (Or.inr (Or.inr a₂))⟩
  by_cases hPl : ∃ c ∈ Pl, Ioo s₁ s₂ ⊆ V (PL c)
  · obtain ⟨c, -, hsub⟩ := hPl
    obtain ⟨a₁, a₂⟩ := stopped _ fun t ht' => (hsub ht').2
    exact Or.inl ⟨a₁, Or.inr (Or.inr (Or.inr a₂))⟩
  have affine_of_wall (a : ℝ) (hsub : Ioo s₁ s₂ ⊆ V {p : Coord | p.1 = a}) :
      ∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁) := by
    have e := extend c₁ continuousOn_const fun t ht' => (hsub ht').2
    refine hw.chord hs₁ hs hs₂ fun θ hθ => ?_
    have m₁ := inΩ s₁ ⟨hs₁, hs.le.trans hs₂⟩
    have m₂ := inΩ s₂ ⟨hs₁.trans hs.le, hs₂⟩
    have a₁ : (w s₁).1 = a := e s₁ ⟨le_rfl, hs.le⟩
    have a₂ : (w s₂).1 = a := e s₂ ⟨hs.le, le_rfl⟩
    simp only [Ω, between, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, a₁, a₂, sub_self, mul_zero,
      add_zero] at m₁ m₂ ⊢
    refine ⟨m₁.1, ?_, ?_⟩ <;> nlinarith [hθ.1, hθ.2, m₁.2.1, m₁.2.2, m₂.2.1, m₂.2.2]
  by_cases hW : Ioo s₁ s₂ ⊆ V WA ∨ Ioo s₁ s₂ ⊆ V WB
  · rcases hW with hsub | hsub
    · exact Or.inl ⟨affine_of_wall α hsub, Or.inr (Or.inl fun t ht' => (hsub ht').2)⟩
    · exact Or.inl ⟨affine_of_wall β hsub, Or.inr (Or.inr (Or.inl fun t ht' => (hsub ht').2))⟩
  -- Otherwise every cell misses `(s₁, s₂)` and the minimizer is free there.
  push Not at hU hL hPh hPl hW
  have free (t : ℝ) (ht' : t ∈ Ioo s₁ s₂) : ∃ ε > 0, Metric.ball (w t) ε ⊆ Ω := by
    refine cover t (sub₁₂ ht') ?_ ?_ ?_ ?_ ?_ ?_
    · exact ((dich (oc_wall α) sWA).resolve_left hW.1) t ht'
    · exact ((dich (oc_wall β) sWB).resolve_left hW.2) t ht'
    · exact fun c hcP => ((dich (oc_pt _) (sPH c hcP)).resolve_left (hPh c hcP)) t ht'
    · exact fun c hcP => ((dich (oc_pt _) (sPL c hcP)).resolve_left (hPl c hcP)) t ht'
    · exact fun cd hcd => ((dich (oc_up cd hcd) (sUP cd hcd)).resolve_left (hU cd hcd)) t ht'
    · exact fun cd hcd => ((dich (oc_lo cd hcd) (sLO cd hcd)).resolve_left (hL cd hcd)) t ht'
  exact Or.inl ⟨hw.affine_of_interior hs₁ hs hs₂ free, Or.inl free⟩

/-- Headline (pieces of a slab minimizer). Let `lo` and `hi` be continuous on `[α, β]`, `α < β`,
with `lo < hi` on `(α, β)`, and let finite sets `Ph ∋ α, β` and `Pl ∋ α, β` of points of `[α, β]`
cut it so that on every gap `(c, d)` between consecutive points of `Ph` the function `hi` is
strictly concave or twice differentiable with continuous `hi'' ≥ 0`, and on every gap of `Pl` the
function `lo` is strictly convex or twice differentiable with continuous `lo'' ≤ 0`. Let `w`
minimize `∫ |w'|²` among absolutely continuous paths on `[t₀, t₁]` in the region
`lo(u) ≤ v ≤ hi(u)`, `u ∈ [α, β]`, with forward rates, finite action and the end states of `w`,
`t₀ ≤ t₁`, and let those end states differ. Then at most `4|Ph| + 4|Pl| + 4` interior times cut
`[t₀, t₁]` into pieces of four kinds: affine and in the interior of the region at interior times;
affine on one wall `u = α` or `u = β`; stopped; or riding the graph of `hi` over one gap of `Ph`,
or of `lo` over one gap of `Pl`. An interior affine piece meets the boundary at no interior time,
so an isolated boundary contact is a cut; a wall piece may stay on the boundary throughout. -/
theorem slab_pieces {α β : ℝ} {lo hi : ℝ → ℝ} {Ph Pl : Finset ℝ} (hαβ : α < β)
    (clo : ContinuousOn lo (Icc α β)) (chi : ContinuousOn hi (Icc α β))
    (gap : ∀ u ∈ Ioo α β, lo u < hi u) (hα : α ∈ Ph) (hβ : β ∈ Ph) (hPh : ∀ p ∈ Ph, p ∈ Icc α β)
    (hα' : α ∈ Pl) (hβ' : β ∈ Pl) (hPl : ∀ p ∈ Pl, p ∈ Icc α β)
    (upper : ∀ c ∈ Ph, ∀ d ∈ Ph, c < d → (∀ p ∈ Ph, p ≤ c ∨ d ≤ p) →
      StrictConcaveOn ℝ (Ioo c d) hi ∨ ∃ h₁ h₂ : ℝ → ℝ, (∀ z ∈ Ioo c d,
        HasDerivAt hi (h₁ z) z ∧ HasDerivAt h₁ (h₂ z) z ∧ 0 ≤ h₂ z) ∧ ContinuousOn h₂ (Ioo c d))
    (lower : ∀ c ∈ Pl, ∀ d ∈ Pl, c < d → (∀ p ∈ Pl, p ≤ c ∨ d ≤ p) →
      StrictConvexOn ℝ (Ioo c d) lo ∨ ∃ h₁ h₂ : ℝ → ℝ, (∀ z ∈ Ioo c d,
        HasDerivAt lo (h₁ z) z ∧ HasDerivAt h₁ (h₂ z) z ∧ h₂ z ≤ 0) ∧ ContinuousOn h₂ (Ioo c d))
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {w : ℝ → Coord}
    (adm : AbsolutelyContinuousOnInterval (fun t => (w t).1) t₀ t₁ ∧
      AbsolutelyContinuousOnInterval (fun t => (w t).2) t₀ t₁ ∧
      (∀ t ∈ Icc t₀ t₁, (w t).1 ∈ Icc α β ∧ lo (w t).1 ≤ (w t).2 ∧ (w t).2 ≤ hi (w t).1) ∧
      (∀ᵐ t ∂volume.restrict (Ioc t₀ t₁),
        0 ≤ deriv (fun s => (w s).1) t ∧ 0 ≤ deriv (fun s => (w s).2) t) ∧
      IntegrableOn (fun t => deriv (fun s => (w s).1) t ^ 2 + deriv (fun s => (w s).2) t ^ 2)
        (Ioc t₀ t₁))
    (min : ∀ w' : ℝ → Coord, AbsolutelyContinuousOnInterval (fun t => (w' t).1) t₀ t₁ →
      AbsolutelyContinuousOnInterval (fun t => (w' t).2) t₀ t₁ →
      (∀ t ∈ Icc t₀ t₁, (w' t).1 ∈ Icc α β ∧ lo (w' t).1 ≤ (w' t).2 ∧ (w' t).2 ≤ hi (w' t).1) →
      (∀ᵐ t ∂volume.restrict (Ioc t₀ t₁),
        0 ≤ deriv (fun s => (w' s).1) t ∧ 0 ≤ deriv (fun s => (w' s).2) t) →
      IntegrableOn (fun t => deriv (fun s => (w' s).1) t ^ 2 + deriv (fun s => (w' s).2) t ^ 2)
        (Ioc t₀ t₁) →
      w' t₀ = w t₀ → w' t₁ = w t₁ →
      ∫ t in t₀..t₁, (deriv (fun s => (w s).1) t ^ 2 + deriv (fun s => (w s).2) t ^ 2) ≤
        ∫ t in t₀..t₁, (deriv (fun s => (w' s).1) t ^ 2 + deriv (fun s => (w' s).2) t ^ 2))
    (moving : w t₀ ≠ w t₁) :
    ∃ E : Finset ℝ, E.card ≤ 4 * Ph.card + 4 * Pl.card + 4 ∧ (∀ e ∈ E, e ∈ Ioo t₀ t₁) ∧
      ∀ s₁ s₂, (s₁ = t₀ ∨ s₁ ∈ E) → (s₂ = t₁ ∨ s₂ ∈ E) → s₁ < s₂ →
        (∀ e ∈ E, e ∉ Ioo s₁ s₂) →
        ((∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁)) ∧
          ((∀ t ∈ Ioo s₁ s₂, ∃ ε > 0, Metric.ball (w t) ε ⊆
              {p | p.1 ∈ Icc α β ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}) ∨
            (∀ t ∈ Ioo s₁ s₂, (w t).1 = α) ∨ (∀ t ∈ Ioo s₁ s₂, (w t).1 = β) ∨
            ∀ t ∈ Icc s₁ s₂, w t = w s₁)) ∨
        (∃ c ∈ Ph, ∃ d ∈ Ph, c < d ∧ (∀ p ∈ Ph, p ≤ c ∨ d ≤ p) ∧
          (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo c d) ∧ ∀ t ∈ Icc s₁ s₂, (w t).2 = hi (w t).1) ∨
        (∃ c ∈ Pl, ∃ d ∈ Pl, c < d ∧ (∀ p ∈ Pl, p ≤ c ∨ d ≤ p) ∧
          (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo c d) ∧ ∀ t ∈ Icc s₁ s₂, (w t).2 = lo (w t).1) := by
  have cons {P : Finset ℝ} (cd : ℝ × ℝ) (h : cd ∈ consecutive P) :
      cd.1 ∈ P ∧ cd.2 ∈ P ∧ cd.1 < cd.2 ∧ ∀ p ∈ P, p ≤ cd.1 ∨ cd.2 ≤ p := by
    obtain ⟨hp, hlt, hc⟩ := Finset.mem_filter.1 h
    exact ⟨(Finset.mem_product.1 hp).1, (Finset.mem_product.1 hp).2, hlt, hc⟩
  have R : Region α β lo hi Ph Pl := by
    refine ⟨hαβ, clo, chi, gap, hα, hβ, hPh, hα', hβ', hPl, fun cd h => ?_, fun cd h => ?_⟩
    · obtain ⟨h₁, h₂, hlt, hc⟩ := cons cd h
      rcases upper cd.1 h₁ cd.2 h₂ hlt hc with conc | ⟨f₁, f₂, hd, hcont⟩
      · exact Or.inl conc
      · exact Or.inr ⟨f₁, f₂, ⟨isOpen_Ioo, fun z hz => (hd z hz).1, fun z hz => (hd z hz).2.1,
          hcont⟩, fun z hz => (hd z hz).2.2⟩
    · obtain ⟨h₁, h₂, hlt, hc⟩ := cons cd h
      rcases lower cd.1 h₁ cd.2 h₂ hlt hc with conv | ⟨f₁, f₂, hd, hcont⟩
      · exact Or.inl conv
      · exact Or.inr ⟨f₁, f₂, ⟨isOpen_Ioo, fun z hz => (hd z hz).1, fun z hz => (hd z hz).2.1,
          hcont⟩, fun z hz => (hd z hz).2.2⟩
  obtain ⟨E, hE, hEI, hp⟩ := Minimal.pieces R ⟨⟨⟨adm.1, adm.2.1⟩, adm.2.2.1, adm.2.2.2.1,
    adm.2.2.2.2, ht⟩, fun w' hw' e₀ e₁ =>
      min w' hw'.ac.first hw'.ac.second hw'.mem hw'.forward hw'.finite e₀ e₁⟩ moving
  refine ⟨E, hE, hEI, fun s₁ s₂ h₁ h₂ hs hgap => ?_⟩
  rcases hp s₁ s₂ h₁ h₂ hs hgap with free | ⟨cd, hcd, hin, hon⟩ | ⟨cd, hcd, hin, hon⟩
  · exact Or.inl free
  · obtain ⟨c₁, c₂, hlt, hc⟩ := cons cd hcd
    exact Or.inr (Or.inl ⟨cd.1, c₁, cd.2, c₂, hlt, hc, hin, hon⟩)
  · obtain ⟨c₁, c₂, hlt, hc⟩ := cons cd hcd
    exact Or.inr (Or.inr ⟨cd.1, c₁, cd.2, c₂, hlt, hc, hin, hon⟩)

/-- The timed problem: a minimizer over paths in `Ω₁` up to `τ` and `Ω₂` after it, meeting `Z` at
`τ`, satisfies `slab_pieces` on each slab whose region is cut as in `Region`. -/
theorem timed_pieces {α₁ β₁ α₂ β₂ : ℝ} {lo₁ hi₁ lo₂ hi₂ : ℝ → ℝ} {Ph₁ Pl₁ Ph₂ Pl₂ : Finset ℝ}
    (R₁ : Region α₁ β₁ lo₁ hi₁ Ph₁ Pl₁) (R₂ : Region α₂ β₂ lo₂ hi₂ Ph₂ Pl₂) {Z : Set Coord}
    {t₀ τ t₁ : ℝ} {w : ℝ → Coord}
    (hw : TwoSlab (between α₁ β₁ lo₁ hi₁) (between α₂ β₂ lo₂ hi₂) Z t₀ τ t₁ w)
    (min : ∀ w', TwoSlab (between α₁ β₁ lo₁ hi₁) (between α₂ β₂ lo₂ hi₂) Z t₀ τ t₁ w' →
      w' t₀ = w t₀ → w' t₁ = w t₁ → ∫ t in t₀..t₁, energy w t ≤ ∫ t in t₀..t₁, energy w' t) :
    (w t₀ ≠ w τ → ∃ E : Finset ℝ, E.card ≤ 4 * Ph₁.card + 4 * Pl₁.card + 4 ∧
      (∀ e ∈ E, e ∈ Ioo t₀ τ) ∧
      ∀ s₁ s₂, (s₁ = t₀ ∨ s₁ ∈ E) → (s₂ = τ ∨ s₂ ∈ E) → s₁ < s₂ → (∀ e ∈ E, e ∉ Ioo s₁ s₂) →
        ((∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁)) ∧
          ((∀ t ∈ Ioo s₁ s₂, ∃ ε > 0, Metric.ball (w t) ε ⊆ between α₁ β₁ lo₁ hi₁) ∨
            (∀ t ∈ Ioo s₁ s₂, (w t).1 = α₁) ∨ (∀ t ∈ Ioo s₁ s₂, (w t).1 = β₁) ∨
            ∀ t ∈ Icc s₁ s₂, w t = w s₁)) ∨
        (∃ cd ∈ consecutive Ph₁, (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo cd.1 cd.2) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = hi₁ (w t).1) ∨
        (∃ cd ∈ consecutive Pl₁, (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo cd.1 cd.2) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = lo₁ (w t).1)) ∧
    (w τ ≠ w t₁ → ∃ E : Finset ℝ, E.card ≤ 4 * Ph₂.card + 4 * Pl₂.card + 4 ∧
      (∀ e ∈ E, e ∈ Ioo τ t₁) ∧
      ∀ s₁ s₂, (s₁ = τ ∨ s₁ ∈ E) → (s₂ = t₁ ∨ s₂ ∈ E) → s₁ < s₂ → (∀ e ∈ E, e ∉ Ioo s₁ s₂) →
        ((∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁)) ∧
          ((∀ t ∈ Ioo s₁ s₂, ∃ ε > 0, Metric.ball (w t) ε ⊆ between α₂ β₂ lo₂ hi₂) ∨
            (∀ t ∈ Ioo s₁ s₂, (w t).1 = α₂) ∨ (∀ t ∈ Ioo s₁ s₂, (w t).1 = β₂) ∨
            ∀ t ∈ Icc s₁ s₂, w t = w s₁)) ∨
        (∃ cd ∈ consecutive Ph₂, (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo cd.1 cd.2) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = hi₂ (w t).1) ∨
        (∃ cd ∈ consecutive Pl₂, (∀ t ∈ Ioo s₁ s₂, (w t).1 ∈ Ioo cd.1 cd.2) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = lo₂ (w t).1)) := by
  obtain ⟨m₁, m₂⟩ := TwoSlab.minimal hw min
  exact ⟨fun h => Minimal.pieces R₁ m₁ h, fun h => Minimal.pieces R₂ m₂ h⟩

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Minimal.pieces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minimal.pieces

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.slab_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slab_pieces

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.timed_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms timed_pieces

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
