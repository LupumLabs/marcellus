import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map

/-! A signed derivative margin on a whole spanning interval bounds a closed
scalar band under the original conditional measure. Closed-interval envelopes
retain endpoint atoms, including at width zero. Chart decomposition and original
measure domination are explicit premises, not a disintegration construction. -/

namespace Navier.Semantics.ConditionalFiberStrip

open Set MeasureTheory Filter
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def band (m : ℝ → ℝ) (a b ε : ℝ) : Set ℝ :=
  {x | x ∈ Icc a b ∧ |m x| ≤ ε}

/-- Endpoint continuity and one fixed derivative sign on the entire interior.
An empty or singleton spanning interval is permitted. -/
structure FiberMargin (m : ℝ → ℝ) (a b γ : ℝ) : Prop where
  positive : 0 < γ
  continuous : ContinuousOn m (Icc a b)
  differentiable : ∀ x ∈ Ioo a b, DifferentiableAt ℝ m x
  sign : (∀ x ∈ Ioo a b, γ ≤ deriv m x) ∨
    (∀ x ∈ Ioo a b, deriv m x ≤ -γ)

/-- The envelope bounds closed intervals, including singletons. No vanishing
at zero is asserted, and no density or independence is implied. -/
structure IntervalEnvelope (κ : Measure ℝ) (Q : ℝ → ℝ≥0∞) : Prop where
  monotone : MonotoneOn Q (Ici 0)
  interval : ∀ l u, l ≤ u → κ (Icc l u) ≤ Q (u-l)

theorem FiberMargin.growth {m : ℝ → ℝ} {a b γ : ℝ}
    (h : FiberMargin m a b γ) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) : γ*(y-x) ≤ |m y-m x| := by
  rcases eq_or_lt_of_le hxy with equal | strict
  · simp [equal]
  have closed : Icc x y ⊆ Icc a b := by
    intro z hz
    exact ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  have inside : Ioo x y ⊆ Ioo a b := by
    intro z hz
    exact ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩
  obtain ⟨c,hc,slope⟩ := exists_deriv_eq_slope m strict (h.continuous.mono closed)
    (fun z hz => (h.differentiable z (inside hz)).differentiableWithinAt)
  rcases h.sign with increasing | decreasing
  · have lower : γ ≤ (m y-m x)/(y-x) := slope ▸ increasing c (inside hc)
    have bound := (le_div_iff₀ (sub_pos.mpr strict)).mp lower
    exact bound.trans (le_abs_self _)
  · have upper : (m y-m x)/(y-x) ≤ -γ := slope ▸ decreasing c (inside hc)
    have bound := (div_le_iff₀ (sub_pos.mpr strict)).mp upper
    have absolute := neg_le_abs (m y-m x)
    nlinarith

theorem FiberMargin.band_width {m : ℝ → ℝ} {a b γ ε : ℝ}
    (h : FiberMargin m a b γ) {x y : ℝ} (hx : x ∈ band m a b ε)
    (hy : y ∈ band m a b ε) (hxy : x ≤ y) : y-x ≤ 2*ε/γ := by
  have lower := h.growth hx.1 hy.1 hxy
  have triangle : |m y-m x| ≤ |m y|+|m x| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (m y) 0 (m x)
  have upper := triangle.trans (add_le_add hy.2 hx.2)
  apply (le_div_iff₀ h.positive).mpr
  nlinarith

/-- Empty bands are handled without choosing a supporting point. Otherwise
their infimum and supremum give a closed interval of the asserted length. -/
theorem FiberMargin.band_interval {m : ℝ → ℝ} {a b γ ε : ℝ}
    (h : FiberMargin m a b γ) (hε : 0 ≤ ε) :
    band m a b ε = ∅ ∨ ∃ l u, l ≤ u ∧ band m a b ε ⊆ Icc l u ∧ u-l ≤ 2*ε/γ := by
  classical
  by_cases empty : band m a b ε = ∅
  · exact Or.inl empty
  · right
    have nonempty : (band m a b ε).Nonempty := Set.nonempty_iff_ne_empty.mpr empty
    have below : BddBelow (band m a b ε) := ⟨a,fun x hx => hx.1.1⟩
    have above : BddAbove (band m a b ε) := ⟨b,fun x hx => hx.1.2⟩
    have radius : 0 ≤ 2*ε/γ := div_nonneg (by positivity) h.positive.le
    have pairwise : ∀ x ∈ band m a b ε, ∀ y ∈ band m a b ε, y-x ≤ 2*ε/γ := by
      intro x hx y hy
      by_cases ordered : x ≤ y
      · exact h.band_width hx hy ordered
      · linarith [lt_of_not_ge ordered]
    have lowerUpper : sInf (band m a b ε) ≤ sSup (band m a b ε) := by
      obtain ⟨x,hx⟩ := nonempty
      exact (csInf_le below hx).trans (le_csSup above hx)
    have length : sSup (band m a b ε)-sInf (band m a b ε) ≤ 2*ε/γ := by
      have upper : sSup (band m a b ε) ≤ sInf (band m a b ε)+2*ε/γ := by
        apply csSup_le nonempty
        intro y hy
        have lower : y-2*ε/γ ≤ sInf (band m a b ε) := by
          apply le_csInf nonempty
          intro x hx
          linarith [pairwise x hx y hy]
        linarith
      linarith
    exact ⟨sInf (band m a b ε),sSup (band m a b ε),lowerUpper,
      fun x hx => ⟨csInf_le below hx,le_csSup above hx⟩,length⟩

theorem band_mass_le {m : ℝ → ℝ} {a b γ ε : ℝ} (h : FiberMargin m a b γ)
    (hε : 0 ≤ ε) (κ : Measure ℝ) {Q : ℝ → ℝ≥0∞} (envelope : IntervalEnvelope κ Q) :
    κ (band m a b ε) ≤ Q (2*ε/γ) := by
  rcases h.band_interval hε with empty | ⟨l,u,ordered,cover,length⟩
  · simp [empty]
  · exact (measure_mono cover).trans ((envelope.interval l u ordered).trans
      (envelope.monotone (sub_nonneg.mpr ordered)
        (div_nonneg (by positivity) h.positive.le) length))

theorem band_mass_lt_top {m : ℝ → ℝ} {a b γ ε : ℝ} (h : FiberMargin m a b γ)
    (hε : 0 ≤ ε) (κ : Measure ℝ) {Q : ℝ → ℝ≥0∞} (envelope : IntervalEnvelope κ Q)
    (finite : Q (2*ε/γ) < ∞) : κ (band m a b ε) < ∞ :=
  (band_mass_le h hε κ envelope).trans_lt finite

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- All measures retain their original mass. The supplied section identity
includes the entire spanning interval and actual conditional support. Its
measurability is explicit. No existence theorem for such data is asserted. -/
structure FiberChart (μ : Measure Ω) (Y : Type*) [MeasurableSpace Y] where
  piece : Set Ω
  piece_measurable : MeasurableSet piece
  chart : Y × ℝ → Ω
  chart_measurable : Measurable chart
  lower : Y → ℝ
  upper : Y → ℝ
  conditional : Y → Measure ℝ
  conditional_finite : ∀ y, conditional y univ < ∞
  base : Measure Y
  joint : Measure (Y × ℝ)
  sections_measurable : ∀ A, MeasurableSet A →
    Measurable (fun y => conditional y (Icc (lower y) (upper y) ∩ (Prod.mk y ⁻¹' A)))
  joint_eq : ∀ A, MeasurableSet A → joint A =
    ∫⁻ y, conditional y (Icc (lower y) (upper y) ∩ (Prod.mk y ⁻¹' A)) ∂base
  dominated : μ.restrict piece ≤ Measure.map chart joint

structure FiberEnvelope {μ : Measure Ω} (c : FiberChart μ Y) where
  gamma : Y → ℝ
  Q : Y → ℝ → ℝ≥0∞
  intervals : ∀ᵐ y ∂c.base, IntervalEnvelope (c.conditional y) (Q y)
  budget_measurable : ∀ ε, 0 ≤ ε → Measurable (fun y => Q y (2*ε/gamma y))

def chartBudget {μ : Measure Ω} {c : FiberChart μ Y} (e : FiberEnvelope c) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, e.Q y (2*ε/e.gamma y) ∂c.base

/-- The scalar band implication is on the actual original chart piece.
Domination may over-cover it; no injectivity or independence is needed. -/
theorem chart_mass_le {μ : Measure Ω} (c : FiberChart μ Y) (e : FiberEnvelope c)
    {B : Set Ω} (hB : MeasurableSet B) (m : Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (scalar : ∀ z ∈ B ∩ c.piece, |m z| ≤ ε)
    (margin : ∀ᵐ y ∂c.base, FiberMargin (fun x => m (c.chart (y,x)))
      (c.lower y) (c.upper y) (e.gamma y)) :
    μ (B ∩ c.piece) ≤ chartBudget e ε := by
  have event : MeasurableSet (B ∩ c.piece) := hB.inter c.piece_measurable
  have pulled : MeasurableSet (c.chart ⁻¹' (B ∩ c.piece)) := c.chart_measurable event
  have domination := (Measure.le_iff'.mp c.dominated) (B ∩ c.piece)
  rw [Measure.restrict_apply event,inter_assoc,inter_self,
    Measure.map_apply c.chart_measurable event,c.joint_eq _ pulled] at domination
  apply domination.trans
  apply lintegral_mono_ae
  filter_upwards [margin,e.intervals] with y hy he
  apply (measure_mono (show Icc (c.lower y) (c.upper y) ∩
      (Prod.mk y ⁻¹' (c.chart ⁻¹' (B ∩ c.piece))) ⊆
      band (fun x => m (c.chart (y,x))) (c.lower y) (c.upper y) ε from ?_)).trans
    (band_mass_le hy hε (c.conditional y) he)
  intro x hx
  exact ⟨hx.1,scalar _ hx.2⟩

/-- Statewise finite chart accounting, capped by the whole original mass.
Every covered piece is charged in original units; overlaps remain conservative. -/
theorem finite_cover_mass_le {μ : Measure Ω} {ι : Type*} (indices : Finset ι)
    (charts : ι → FiberChart μ Y) (envelopes : ∀ i, FiberEnvelope (charts i))
    {B : Set Ω} (hB : MeasurableSet B) (m : Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (cover : B ⊆ ⋃ i ∈ indices, (charts i).piece)
    (scalar : ∀ i ∈ indices, ∀ z ∈ B ∩ (charts i).piece, |m z| ≤ ε)
    (margin : ∀ i ∈ indices, ∀ᵐ y ∂(charts i).base,
      FiberMargin (fun x => m ((charts i).chart (y,x)))
        ((charts i).lower y) ((charts i).upper y) ((envelopes i).gamma y)) :
    μ B ≤ min (μ univ) (∑ i ∈ indices, chartBudget (envelopes i) ε) := by
  apply le_min (measure_mono (subset_univ B))
  have included : B ⊆ ⋃ i ∈ indices, B ∩ (charts i).piece := by
    intro z hz
    obtain ⟨i,hi,hpiece⟩ := mem_iUnion₂.mp (cover hz)
    exact mem_iUnion₂.mpr ⟨i,hi,hz,hpiece⟩
  exact (measure_mono included).trans ((measure_biUnion_finset_le indices
    (fun i => B ∩ (charts i).piece)).trans (Finset.sum_le_sum (fun i hi =>
      chart_mass_le (charts i) (envelopes i) hB m hε (scalar i hi) (margin i hi))))

theorem finite_budget_lt_top {μ : Measure Ω} {ι : Type*} (indices : Finset ι)
    (charts : ι → FiberChart μ Y) (envelopes : ∀ i, FiberEnvelope (charts i)) (ε : ℝ)
    (finite : ∀ i ∈ indices, chartBudget (envelopes i) ε < ∞) :
    (∑ i ∈ indices, chartBudget (envelopes i) ε) < ∞ :=
  ENNReal.sum_lt_top.mpr finite

/-- Uniform statewise bounds use the same original measure and the same
charts/envelopes. This is a pointwise quantifier, not a bound on a union of states. -/
theorem uniform_statewise_mass_le {μ : Measure Ω} {ι Θ : Type*} (indices : Finset ι)
    (charts : ι → FiberChart μ Y) (envelopes : ∀ i, FiberEnvelope (charts i))
    (B : Θ → Set Ω) (m : Θ → Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (measurable : ∀ θ, MeasurableSet (B θ))
    (cover : ∀ θ, B θ ⊆ ⋃ i ∈ indices, (charts i).piece)
    (scalar : ∀ θ i, i ∈ indices → ∀ z ∈ B θ ∩ (charts i).piece, |m θ z| ≤ ε)
    (margin : ∀ θ i, i ∈ indices → ∀ᵐ y ∂(charts i).base,
      FiberMargin (fun x => m θ ((charts i).chart (y,x)))
        ((charts i).lower y) ((charts i).upper y) ((envelopes i).gamma y)) :
    ∀ θ, μ (B θ) ≤ min (μ univ) (∑ i ∈ indices, chartBudget (envelopes i) ε) := by
  intro θ
  exact finite_cover_mass_le indices charts envelopes (measurable θ) (m θ) hε
    (cover θ) (scalar θ) (margin θ)

end
end Navier.Semantics.ConditionalFiberStrip

/-- info: 'Navier.Semantics.ConditionalFiberStrip.band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.band
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin
/-- info: 'Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.growth
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.band_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.band_width
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.band_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.band_interval
/-- info: 'Navier.Semantics.ConditionalFiberStrip.band_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.band_mass_le
/-- info: 'Navier.Semantics.ConditionalFiberStrip.band_mass_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.band_mass_lt_top
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope
/-- info: 'Navier.Semantics.ConditionalFiberStrip.chartBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.chartBudget
/-- info: 'Navier.Semantics.ConditionalFiberStrip.chart_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.chart_mass_le
/-- info: 'Navier.Semantics.ConditionalFiberStrip.finite_cover_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.finite_cover_mass_le
/-- info: 'Navier.Semantics.ConditionalFiberStrip.finite_budget_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.finite_budget_lt_top
/-- info: 'Navier.Semantics.ConditionalFiberStrip.uniform_statewise_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.uniform_statewise_mass_le
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.mk
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.rec
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.recOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.casesOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.positive
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.continuous
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.differentiable
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberMargin.sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberMargin.sign
/-- info: 'Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.mk
/-- info: 'Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.rec
/-- info: 'Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.recOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.casesOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.monotone
/-- info: 'Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.IntervalEnvelope.interval
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.mk
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.rec
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.recOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.casesOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.piece
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.piece_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.piece_measurable
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.chart
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.chart_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.chart_measurable
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.lower
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.upper
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.conditional
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.conditional_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.conditional_finite
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.base
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.joint
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.sections_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.sections_measurable
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.joint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.joint_eq
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberChart.dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberChart.dominated
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.mk
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.rec
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.recOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.casesOn
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.gamma
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.Q
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.intervals
/-- info: 'Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.budget_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStrip.FiberEnvelope.budget_measurable
