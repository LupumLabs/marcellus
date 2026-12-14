import Navier.Semantics.VolterraDiffusion
import Minerva.Order.FirstCrossing

/-! Initial stock margins admit constitutive histories before their first possible floor contact. -/

namespace Navier.Semantics.VolterraDiffusion

open Set MeasureTheory DissolutionKinetics VolterraComparison
open scoped NNReal

noncomputable section

private theorem stock_continuous {T : ℝ} (h : History T) : ContinuousOn h.stock (Icc 0 T) := by
  apply HasDerivWithinAt.continuousOn
  intro t ht
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have primitive : HasDerivWithinAt (fun v => ∫ u in 0..v, h.rate u) (h.rate t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((h.rate_continuous.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable)
      (h.rate_continuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (h.rate_continuous t ht)
  exact primitive.const_sub h.initialStock

private theorem stock_upper {T : ℝ} (h : History T) {t : ℝ} (time : t ∈ Icc 0 T)
    (nonnegative : ∀ u ∈ Icc 0 t, 0 ≤ h.rate u) : h.stock t ≤ h.initialStock := by
  have bound := intervalIntegral.integral_nonneg (μ := volume) time.1 nonnegative
  dsimp [History.stock]
  linarith

private theorem sample_nonnegative {T : ℝ} (h : History T) {t : ℝ} (time : t ∈ Icc 0 T)
    (background : 0 ≤ h.background t)
    (kernel : ∀ u ∈ Icc 0 T, 0 ≤ h.kernel u)
    (nonnegative : ∀ u ∈ Icc 0 t, 0 ≤ h.rate u) : 0 ≤ h.sample t := by
  apply add_nonneg background
  apply intervalIntegral.integral_nonneg time.1
  intro u hu
  exact mul_nonneg (kernel (t - u) ⟨by linarith [hu.2], by linarith [hu.1, time.2]⟩)
    (nonnegative u hu)

/-- A strict depletion budget rules out the first contact with the stock floor. -/
theorem stock_floor_of_short_window (T : ℝ≥0) (p : Law) (r : StockRange) (h : History T)
    (initial : h.initialStock ≤ r.upper)
    (budget : (T : ℝ) * p.rateCap r < h.initialStock - r.floor)
    (background : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ h.background t)
    (kernel : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ h.kernel t)
    (equation : ∀ t ∈ Icc 0 (T : ℝ), h.rate t = p.rate (h.stock t) (h.sample t)) :
    ∀ t ∈ Icc 0 (T : ℝ), (r.floor : ℝ) < h.stock t := by
  have start : (r.floor : ℝ) < h.stock 0 := by
    simp only [History.stock, intervalIntegral.integral_same, sub_zero]
    exact sub_pos.mp ((mul_nonneg T.property (p.rateCap r).coe_nonneg).trans_lt budget)
  intro t ht
  by_contra crossed
  let horizon : ℝ≥0 := ⟨t, ht.1⟩
  have cont : ContinuousOn (fun u : ℝ≥0 => h.stock u) (Icc 0 horizon) :=
    (stock_continuous h).comp continuous_subtype_val.continuousOn
      (fun u hu => ⟨u.property, hu.2.trans ht.2⟩)
  obtain ⟨τ, hτ, contact⟩ := Minerva.Order.exists_firstCrossing
    (φ := fun u : ℝ≥0 => h.stock u) (g := id) cont start (not_lt.mp crossed)
  have end_time : (τ : ℝ) ∈ Icc 0 (T : ℝ) := ⟨τ.property, hτ.2.trans ht.2⟩
  have equal : h.stock τ = (r.floor : ℝ) := contact.eq hτ.1
    (cont.mono (Icc_subset_Icc le_rfl hτ.2))
  have floor : ∀ u ∈ Icc 0 (τ : ℝ), (r.floor : ℝ) ≤ h.stock u := by
    intro u hu
    rcases lt_or_eq_of_le hu.2 with before | at_end
    · exact (contact.2 ⟨u, hu.1⟩ before).le
    · simpa only [at_end] using equal.ge
  have rates : ∀ u ∈ Icc 0 (τ : ℝ), 0 ≤ h.rate u := by
    intro u hu
    rw [equation u ⟨hu.1, hu.2.trans end_time.2⟩]
    exact p.rate_nonnegative (r.floor.property.le.trans (floor u hu))
  have cap : ∀ u ∈ Icc 0 (τ : ℝ), h.rate u ≤ p.rateCap r := by
    intro u hu
    have time : u ∈ Icc 0 (T : ℝ) := ⟨hu.1, hu.2.trans end_time.2⟩
    have prior_rates : ∀ v ∈ Icc 0 u, 0 ≤ h.rate v := fun v hv => rates v ⟨hv.1, hv.2.trans hu.2⟩
    rw [equation u time]
    exact (le_abs_self _).trans (p.rate_bound r
      ⟨floor u hu, (stock_upper h time prior_rates).trans initial⟩
      (sample_nonnegative h time (background u time) kernel prior_rates))
  have integral := intervalIntegral.integral_mono_on (μ := volume) τ.property
    ((h.rate_continuous.mono (uIcc_subset_Icc ⟨le_rfl, T.property⟩ end_time)).intervalIntegrable)
    (continuous_const.intervalIntegrable 0 (τ : ℝ)) cap
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at integral
  have duration := mul_le_mul_of_nonneg_right end_time.2 (p.rateCap r).coe_nonneg
  dsimp only [History.stock] at equal
  have balance : h.initialStock - r.floor = ∫ u in 0..(τ : ℝ), h.rate u := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp equal)
  rw [balance] at budget
  exact (not_lt_of_ge (integral.trans duration)) budget

/-- Admission follows from initial data, the constitutive equation, and positive bath response. -/
def admissible_of_short_window (T : ℝ≥0) (p : Law) (r : StockRange) (h : History T)
    (initial : h.initialStock ≤ r.upper)
    (budget : (T : ℝ) * p.rateCap r < h.initialStock - r.floor)
    (background : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ h.background t)
    (kernel : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ h.kernel t)
    (equation : ∀ t ∈ Icc 0 (T : ℝ), h.rate t = p.rate (h.stock t) (h.sample t)) :
    Admissible p r h := by
  have floor := stock_floor_of_short_window T p r h initial budget background kernel equation
  have rates : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ h.rate t := by
    intro t ht
    rw [equation t ht]
    exact p.rate_nonnegative (r.floor.property.trans (floor t ht)).le
  refine ⟨?_, ?_, equation⟩
  · intro t ht
    exact ⟨(floor t ht).le, (stock_upper h ht
      (fun u hu => rates u ⟨hu.1, hu.2.trans ht.2⟩)).trans initial⟩
  · intro t ht
    exact sample_nonnegative h ht (background t ht) kernel
      (fun u hu => rates u ⟨hu.1, hu.2.trans ht.2⟩)

end
end Navier.Semantics.VolterraDiffusion


/-- info: 'Navier.Semantics.VolterraDiffusion.stock_floor_of_short_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.stock_floor_of_short_window

/-- info: 'Navier.Semantics.VolterraDiffusion.admissible_of_short_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.admissible_of_short_window
