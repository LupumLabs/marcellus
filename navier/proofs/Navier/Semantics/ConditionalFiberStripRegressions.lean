import Navier.Semantics.ConditionalFiberStrip
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Pure measure regressions. Marginal diffuseness does not identify the
conditional concentration envelope, and statewise bounds do not bound unions. -/

namespace Navier.Semantics.ConditionalFiberStripRegressions

open Set MeasureTheory Filter ConditionalFiberStrip
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def linearMargin (a b c : ℝ) : FiberMargin (fun x => x-c) a b 1 where
  positive := by norm_num
  continuous := (continuous_id.sub continuous_const).continuousOn
  differentiable := fun x _ => ((hasDerivAt_id x).sub_const c).differentiableAt
  sign := Or.inl (fun x _ => by
    have d : deriv (fun z : ℝ => z-c) x = 1 := by
      simpa only [id_eq] using ((hasDerivAt_id x).sub_const c).deriv
    exact d.ge)

private def constantEnvelope (κ : Measure ℝ) : IntervalEnvelope κ (fun _ => κ univ) where
  monotone := fun _ _ _ _ _ => le_rfl
  interval := fun _ _ _ => measure_mono (subset_univ _)

private theorem endpointBand : band (fun x : ℝ => x-1) 0 1 0 = {1} := by
  ext x
  simp only [band,mem_setOf_eq,abs_nonpos_iff,sub_eq_zero,mem_singleton_iff]
  constructor
  · exact fun h => h.2
  · intro h
    subst x
    norm_num

theorem endpoint_atom_at_zero :
    (Measure.dirac (1:ℝ)) (band (fun x => x-1) 0 1 0) = 1 ∧
    (Measure.dirac (1:ℝ)) (band (fun x => x-1) 0 1 0) ≤ (1:ℝ≥0∞) := by
  constructor
  · simp [endpointBand]
  · have bound := band_mass_le (linearMargin 0 1 1) (by norm_num : (0:ℝ) ≤ 0)
      (Measure.dirac (1:ℝ)) (constantEnvelope _)
    simpa using bound

theorem zero_width_fiber_retains_atom :
    (Measure.dirac (1:ℝ)) (band (fun x => x-1) 1 1 0) = 1 := by
  simp [band]

theorem empty_fiber_has_no_mass (κ : Measure ℝ) (m : ℝ → ℝ) (ε : ℝ) :
    κ (band m 1 0 ε) = 0 := by
  have empty : band m 1 0 ε = ∅ := by
    ext x
    simp only [band,mem_setOf_eq,mem_Icc,mem_empty_iff_false,iff_false,not_and]
    intro bounds _
    linarith [bounds.1,bounds.2]
  simp [empty]

/-- The arithmetic expression with gamma zero is zero while the actual band
has positive mass. The strict-positive margin is an essential premise. -/
theorem zero_margin_would_fail :
    volume (band (fun _ : ℝ => 0) 0 1 0) = 1 ∧
    ENNReal.ofReal (2*(0:ℝ)/0) < volume (band (fun _ : ℝ => 0) 0 1 0) := by
  have whole : band (fun _ : ℝ => 0) 0 1 0 = Icc 0 1 := by ext x; simp [band]
  norm_num [whole,Real.volume_Icc]

theorem constant_map_has_no_positive_margin :
    ¬ FiberMargin (fun _ : ℝ => 0) 0 1 1 := by
  intro admitted
  have contradiction := admitted.growth (x:=0) (y:=1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at contradiction

private def diffuseBase : Measure ℝ := volume.restrict (Icc 0 1)
private def diagonalMeasure : Measure (ℝ × ℝ) :=
  Measure.map (fun x : ℝ => (x,x)) diffuseBase

private theorem diffuseBase_total : diffuseBase univ = 1 := by
  norm_num [diffuseBase,Real.volume_Icc]

/-- This is an explicit decomposition of this particular diagonal measure.
It neither constructs nor assumes general disintegration from marginals. -/
theorem diagonal_section_identity (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    diagonalMeasure A =
      ∫⁻ y, (Measure.dirac y) (Icc (0:ℝ) 1 ∩ (Prod.mk y ⁻¹' A)) ∂diffuseBase := by
  classical
  have hm : Measurable (fun x : ℝ => (x,x)) := measurable_id.prodMk measurable_id
  rw [diagonalMeasure,Measure.map_apply hm hA,← lintegral_indicator_one (hm hA)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Measure.dirac_apply]
  by_cases ha : (y,y) ∈ A
  · rw [indicator_of_mem (show y ∈ (fun x : ℝ => (x,x)) ⁻¹' A from ha),
      indicator_of_mem (show y ∈ Icc (0:ℝ) 1 ∩ (Prod.mk y ⁻¹' A) from ⟨hy,ha⟩)]
  · rw [indicator_of_notMem (show y ∉ (fun x : ℝ => (x,x)) ⁻¹' A from ha),
      indicator_of_notMem (show y ∉ Icc (0:ℝ) 1 ∩ (Prod.mk y ⁻¹' A) from fun h => ha h.2)]

theorem correlated_diffuse_marginals :
    Measure.map Prod.fst diagonalMeasure = diffuseBase ∧
    Measure.map Prod.snd diagonalMeasure = diffuseBase ∧
    (∀ y : ℝ, diffuseBase {y} = 0) ∧
    diagonalMeasure {p | p.1-p.2 = 0} = 1 := by
  have hm : Measurable (fun x : ℝ => (x,x)) := measurable_id.prodMk measurable_id
  constructor
  · rw [diagonalMeasure,Measure.map_map measurable_fst hm]
    exact Measure.map_id
  constructor
  · rw [diagonalMeasure,Measure.map_map measurable_snd hm]
    exact Measure.map_id
  constructor
  · intro y
    simp [diffuseBase]
  · have hedge : MeasurableSet {p : ℝ × ℝ | p.1-p.2 = 0} :=
      (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet
    rw [diagonalMeasure,Measure.map_apply hm hedge]
    have all : (fun x : ℝ => (x,x)) ⁻¹' {p | p.1-p.2 = 0} = univ := by ext x; simp
    rw [all]
    exact diffuseBase_total

theorem diagonal_conditionals_obstruct_vanishing (y : ℝ) (Q : ℝ → ℝ≥0∞)
    (envelope : IntervalEnvelope (Measure.dirac y) Q) :
    FiberMargin (fun x => x-y) 0 1 1 ∧ (1:ℝ≥0∞) ≤ Q 0 := by
  constructor
  · exact linearMargin 0 1 y
  · simpa using envelope.interval y y le_rfl

/-- Each state has a null closed zero band, while the union of those same
bands carries all original mass. No common retained set is inferred. -/
theorem statewise_is_not_union :
    (∀ θ : ℝ, diffuseBase (band (fun x => x-θ) 0 1 0) = 0) ∧
    diffuseBase (⋃ θ : ℝ, band (fun x => x-θ) 0 1 0) = 1 := by
  constructor
  · intro θ
    have included : band (fun x : ℝ => x-θ) 0 1 0 ⊆ {θ} := by
      intro x hx
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp hx.2))
    have null : diffuseBase {θ} = 0 := by simp [diffuseBase]
    exact le_antisymm ((measure_mono included).trans_eq null) bot_le
  · have all : (⋃ θ : ℝ, band (fun x => x-θ) 0 1 0) = Icc (0:ℝ) 1 := by
      ext x
      constructor
      · intro hx
        obtain ⟨θ,hθ⟩ := mem_iUnion.mp hx
        exact hθ.1
      · intro hx
        exact mem_iUnion.mpr ⟨x,hx,by simp⟩
    norm_num [all,diffuseBase,Measure.restrict_apply measurableSet_Icc,Real.volume_Icc]

private def identityChart (μ κ : Measure ℝ) (a b : ℝ) (finite : κ univ < ∞)
    (dominated : μ.restrict (Icc a b) ≤ κ.restrict (Icc a b)) : FiberChart μ Unit where
  piece := Icc a b
  piece_measurable := measurableSet_Icc
  chart := Prod.snd
  chart_measurable := measurable_snd
  lower := fun _ => a
  upper := fun _ => b
  conditional := fun _ => κ
  conditional_finite := fun _ => finite
  base := Measure.dirac ()
  joint := Measure.map (fun x : ℝ => ((),x)) (κ.restrict (Icc a b))
  sections_measurable := by
    intro A _
    have constant : (fun y : Unit => κ (Icc a b ∩ (Prod.mk y ⁻¹' A))) =
        fun _ => κ (Icc a b ∩ (Prod.mk () ⁻¹' A)) := by funext y; cases y; rfl
    rw [constant]
    exact measurable_const
  joint_eq := by
    intro A hA
    have hm : Measurable (fun x : ℝ => ((),x)) := by
      simpa only [id_eq] using (measurable_const.prodMk measurable_id :
        Measurable (fun x : ℝ => ((),id x)))
    rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),lintegral_dirac]
    congr 1
    exact inter_comm _ _
  dominated := by
    have hm : Measurable (fun x : ℝ => ((),x)) := by
      simpa only [id_eq] using (measurable_const.prodMk measurable_id :
        Measurable (fun x : ℝ => ((),id x)))
    rw [Measure.map_map measurable_snd hm]
    simpa only [Function.comp_def,Measure.map_id'] using dominated

private def atomTwo : Measure ℝ := (2:ℝ≥0∞) • Measure.dirac 0
private def originalFive : Measure ℝ := atomTwo + (3:ℝ≥0∞) • Measure.dirac 1

private def weightedChart : FiberChart originalFive Unit :=
  identityChart originalFive atomTwo (-1/2) (1/2)
    (by norm_num [atomTwo]) (by
      norm_num [originalFive,atomTwo,Measure.restrict_add,Measure.restrict_smul,restrict_dirac])

private def weightedEnvelope : FiberEnvelope weightedChart where
  gamma := fun _ => 1
  Q := fun _ _ => 2
  intervals := by
    apply ae_of_all
    intro y
    constructor
    · exact fun _ _ _ _ _ => le_rfl
    · intro l u _
      have bound : atomTwo (Icc l u) ≤ atomTwo univ := measure_mono (subset_univ _)
      change atomTwo (Icc l u) ≤ 2
      simpa [atomTwo] using bound
  budget_measurable := fun _ _ => measurable_const

theorem full_original_mass_accounting :
    originalFive univ = 5 ∧ originalFive {0} = 2 ∧
    originalFive {0} ≤ chartBudget weightedEnvelope 0 ∧
    (originalFive {0}).toReal/(originalFive univ).toReal = 2/5 := by
  have cover : ({0}:Set ℝ) ⊆ ⋃ i ∈ ({()}:Finset Unit),
      ((fun _ : Unit => weightedChart) i).piece := by
    intro z hz
    have same : z = 0 := hz
    subst z
    refine mem_iUnion₂.mpr ⟨(),by simp,?_⟩
    norm_num [weightedChart,identityChart]
  have bound := finite_cover_mass_le ({()}:Finset Unit) (fun _ => weightedChart)
    (fun _ => weightedEnvelope) (measurableSet_singleton (0:ℝ)) (fun z : ℝ => z)
    (by norm_num : (0:ℝ) ≤ 0) cover (by
      intro i _ z hz
      have same : z = 0 := hz.1
      subst z
      norm_num) (by
      intro i _
      apply ae_of_all
      intro y
      simpa [weightedChart,weightedEnvelope,identityChart] using linearMargin (-1/2) (1/2) 0)
  have charged : originalFive {0} ≤ chartBudget weightedEnvelope 0 := by
    simpa using bound.trans (min_le_right _ _)
  constructor
  · norm_num [originalFive,atomTwo]
  constructor
  · norm_num [originalFive,atomTwo]
  exact ⟨charged,by norm_num [originalFive,atomTwo]⟩

theorem original_budget_is_two : chartBudget weightedEnvelope 0 = 2 := by
  simp [chartBudget,weightedEnvelope,weightedChart,identityChart]

end
end Navier.Semantics.ConditionalFiberStripRegressions

/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.endpoint_atom_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.endpoint_atom_at_zero
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.zero_width_fiber_retains_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.zero_width_fiber_retains_atom
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.empty_fiber_has_no_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.empty_fiber_has_no_mass
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.zero_margin_would_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.zero_margin_would_fail
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.constant_map_has_no_positive_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.constant_map_has_no_positive_margin
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.diagonal_section_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.diagonal_section_identity
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.correlated_diffuse_marginals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.correlated_diffuse_marginals
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.diagonal_conditionals_obstruct_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.diagonal_conditionals_obstruct_vanishing
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.statewise_is_not_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.statewise_is_not_union
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.full_original_mass_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.full_original_mass_accounting
/-- info: 'Navier.Semantics.ConditionalFiberStripRegressions.original_budget_is_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ConditionalFiberStripRegressions.original_budget_is_two
