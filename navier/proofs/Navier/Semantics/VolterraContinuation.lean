import Navier.Semantics.VolterraExistence
import Navier.Semantics.VolterraMemory

/-! Local continuation preserves all earlier emissions and the original kinetic equation. -/

namespace Navier.Semantics.VolterraDiffusion

open Set MeasureTheory DissolutionKinetics VolterraComparison
open scoped NNReal Topology

noncomputable section

/-- The kernel must be defined over the full elapsed lag, while gain is local to the new window. -/
structure Continuation {T : ℝ≥0} (law : Law) (stocks : StockRange) (h : History T) (S : ℝ≥0) where
  admitted : Admissible law stocks h
  background_continuous : Continuous h.background
  background_nonnegative : ∀ t ∈ Icc (T : ℝ) (T + S), 0 ≤ h.background t
  rate_continuous : Continuous h.rate
  rate_bound : ∀ t, h.rate t ∈ Icc 0 (law.rateCap stocks : ℝ)
  kernel_integrable : IntervalIntegrable h.kernel volume 0 (T + S)
  kernel_nonnegative : ∀ t ∈ Icc 0 (T + S : ℝ), 0 ≤ h.kernel t
  depletion : (S : ℝ) * law.rateCap stocks < h.stock T - stocks.floor
  kernelMass : ℝ≥0
  kernel_mass : (∫ t in 0..(S : ℝ), |h.kernel t|) ≤ kernelMass
  gain : (law.stockLip stocks : ℝ) * S + law.sampleLip stocks * kernelMass < 1

namespace Continuation

variable {T S : ℝ≥0} {law : Law} {stocks : StockRange} {h : History T}
variable (c : Continuation law stocks h S)

include c in
private theorem retained_continuous : ContinuousOn
    (fun t => h.background (T + t) + memory h.kernel h.rate T t) (Icc 0 (S : ℝ)) := by
  apply (c.background_continuous.comp (continuous_const.add continuous_id)).continuousOn.add
  exact memory_continuous T.coe_nonneg S.coe_nonneg (law.rateCap stocks).coe_nonneg
    c.kernel_integrable c.rate_continuous (fun u => by
      rw [abs_of_nonneg (c.rate_bound u).1]
      exact (c.rate_bound u).2)

def background : C(ℝ, ℝ) :=
  (⟨fun t : Icc 0 (S : ℝ) => h.background (T + t) + memory h.kernel h.rate T t,
    c.retained_continuous.restrict⟩ : C(Icc 0 (S : ℝ), ℝ)).comp
      ⟨projIcc 0 (S : ℝ) S.coe_nonneg, continuous_projIcc⟩

theorem background_apply {t : ℝ} (time : t ∈ Icc 0 (S : ℝ)) :
    c.background t = h.background (T + t) + memory h.kernel h.rate T t := by
  change h.background (T + (projIcc 0 (S : ℝ) S.coe_nonneg t : ℝ)) +
    memory h.kernel h.rate T (projIcc 0 (S : ℝ) S.coe_nonneg t : ℝ) = _
  rw [projIcc_of_mem S.coe_nonneg time]

@[simp] theorem background_zero : c.background 0 = h.sample T := by
  rw [c.background_apply ⟨le_rfl, S.coe_nonneg⟩]
  simp only [History.sample, memory, add_zero]

def problem : Problem S where
  law := law
  stocks := stocks
  initialStock := h.stock T
  initial_upper := (c.admitted.stock T ⟨T.coe_nonneg, le_rfl⟩).2
  depletion := c.depletion
  background := c.background
  background_nonnegative t ht := by
    rw [c.background_apply ht]
    exact add_nonneg (c.background_nonnegative (T + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (memory_nonnegative T.coe_nonneg ht c.kernel_nonnegative (fun u _ => (c.rate_bound u).1))
  kernel := h.kernel
  kernel_integrable := c.kernel_integrable.mono_set (by
    rw [uIcc_of_le S.coe_nonneg, uIcc_of_le (add_nonneg T.coe_nonneg S.coe_nonneg)]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_left T.coe_nonneg))
  kernel_nonnegative t ht := c.kernel_nonnegative t ⟨ht.1, ht.2.trans (le_add_of_nonneg_left T.coe_nonneg)⟩
  kernelMass := c.kernelMass
  kernel_mass := c.kernel_mass
  gain := c.gain

theorem rate_join : c.problem.solution.rate 0 = h.rate T := by
  rw [c.problem.solution_rate_zero]
  change law.rate (h.stock T) (c.background 0) = h.rate T
  rw [c.background_zero]
  exact (c.admitted.equation T ⟨T.coe_nonneg, le_rfl⟩).symm

def rate (t : ℝ) : ℝ := if t ≤ T then h.rate t else c.problem.solution.rate (t - T)

theorem rate_continuous_full : Continuous c.rate := by
  apply c.rate_continuous.if_le
    (c.problem.solution_rate_continuous.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const
  intro t ht
  change t = (T : ℝ) at ht
  simpa only [Function.comp_def, id_eq, ht, sub_self] using c.rate_join.symm

theorem rate_range (t : ℝ) : c.rate t ∈ Icc 0 (law.rateCap stocks : ℝ) := by
  unfold rate
  split
  · exact c.rate_bound t
  · exact c.problem.solution_rate_bound _

theorem rate_before {t : ℝ} (time : t ≤ T) : c.rate t = h.rate t := if_pos time

theorem rate_after {t : ℝ} (time : 0 ≤ t) : c.rate (T + t) = c.problem.solution.rate t := by
  rcases time.eq_or_lt with zero | positive
  · subst t
    simpa only [add_zero, rate, if_pos le_rfl] using c.rate_join.symm
  · rw [rate, if_neg (by linarith)]
    congr 1
    ring

/-- The original initial stock, background and kernel remain the global data. -/
def history : History (T + S : ℝ≥0) where
  initialStock := h.initialStock
  background := h.background
  kernel := h.kernel
  rate := c.rate
  rate_continuous := c.rate_continuous_full.continuousOn
  kernel_integrable _ ht := shifted_kernel_integrable c.kernel_integrable ht

theorem history_stock_before {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    c.history.stock t = h.stock t := by
  change h.initialStock - (∫ u in 0..t, c.rate u) = h.initialStock - (∫ u in 0..t, h.rate u)
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  exact c.rate_before ((uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time hu).2)

theorem history_sample_before {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    c.history.sample t = h.sample t := by
  change h.background t + (∫ u in 0..t, h.kernel (t - u) * c.rate u) =
    h.background t + (∫ u in 0..t, h.kernel (t - u) * h.rate u)
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [c.rate_before ((uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time hu).2)]

private theorem integral_split {t : ℝ} (time : 0 ≤ t) :
    (∫ u in 0..(T + t), c.rate u) = (∫ u in 0..(T : ℝ), h.rate u) +
      ∫ u in 0..t, c.problem.solution.rate u := by
  have split := causal_integral_split T.coe_nonneg time
    (continuous_const.intervalIntegrable 0 (T + t) : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 (T + t))
    c.rate_continuous_full
  simp only [one_mul, memory] at split
  rw [split]
  congr 1
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    exact c.rate_before hu.2
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le time] at hu
    exact c.rate_after hu.1

theorem history_stock_after {t : ℝ} (time : 0 ≤ t) :
    c.history.stock (T + t) = c.problem.solution.stock t := by
  change h.initialStock - (∫ u in 0..(T + t), c.rate u) =
    (h.initialStock - (∫ u in 0..(T : ℝ), h.rate u)) - (∫ u in 0..t, c.problem.solution.rate u)
  rw [c.integral_split time]
  ring

theorem history_sample_after {t : ℝ} (time : t ∈ Icc 0 (S : ℝ)) :
    c.history.sample (T + t) = c.problem.solution.sample t := by
  have integrable : IntervalIntegrable h.kernel volume 0 (T + t) := c.kernel_integrable.mono_set (by
    rw [uIcc_of_le (add_nonneg T.coe_nonneg time.1), uIcc_of_le (add_nonneg T.coe_nonneg S.coe_nonneg)]
    exact Icc_subset_Icc le_rfl (by linarith [time.2]))
  have before : memory h.kernel c.rate T t = memory h.kernel h.rate T t := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    dsimp only
    rw [c.rate_before hu.2]
  have after : (∫ u in 0..t, h.kernel (t - u) * c.rate (T + u)) =
      ∫ u in 0..t, h.kernel (t - u) * c.problem.solution.rate u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le time.1] at hu
    dsimp only
    rw [c.rate_after hu.1]
  change h.background (T + t) + (∫ u in 0..(T + t), h.kernel (T + t - u) * c.rate u) =
    c.background t + (∫ u in 0..t, h.kernel (t - u) * c.problem.solution.rate u)
  rw [causal_integral_split T.coe_nonneg time.1 integrable c.rate_continuous_full,
    before, after, c.background_apply time]
  ring

theorem history_admissible : Admissible law stocks c.history := by
  have properties (t : ℝ) (ht : t ∈ Icc 0 ((T + S : ℝ≥0) : ℝ)) :
      stocks.Contains (c.history.stock t) ∧ 0 ≤ c.history.sample t ∧
        c.history.rate t = law.rate (c.history.stock t) (c.history.sample t) := by
    by_cases before : t ≤ T
    · have time : t ∈ Icc 0 (T : ℝ) := ⟨ht.1, before⟩
      rw [c.history_stock_before time, c.history_sample_before time]
      change _ ∧ _ ∧ c.rate t = _
      rw [c.rate_before before]
      exact ⟨c.admitted.stock t time, c.admitted.concentration t time, c.admitted.equation t time⟩
    · have time : t - T ∈ Icc 0 (S : ℝ) := ⟨by linarith, by
        have upper := ht.2
        simp only [NNReal.coe_add] at upper
        linarith⟩
      have eq : t = (T : ℝ) + (t - T) := by ring
      rw [eq, c.history_stock_after time.1, c.history_sample_after time]
      change _ ∧ _ ∧ c.rate (T + (t - T)) = _
      rw [c.rate_after time.1]
      exact ⟨c.problem.solution_admissible.stock _ time, c.problem.solution_admissible.concentration _ time,
        c.problem.solution_admissible.equation _ time⟩
  exact ⟨fun t ht => (properties t ht).1, fun t ht => (properties t ht).2.1,
    fun t ht => (properties t ht).2.2⟩

end Continuation

/-- A total depletion budget admits the next window without a total-horizon gain condition. -/
def Problem.continuation {T : ℝ≥0} (p : Problem T) (S mass : ℝ≥0)
    (background_nonnegative : ∀ t ∈ Icc (T : ℝ) (T + S), 0 ≤ p.background t)
    (kernel_integrable : IntervalIntegrable p.kernel volume 0 (T + S))
    (kernel_nonnegative : ∀ t ∈ Icc 0 (T + S : ℝ), 0 ≤ p.kernel t)
    (budget : (T + S : ℝ) * p.law.rateCap p.stocks < p.initialStock - p.stocks.floor)
    (kernel_mass : (∫ t in 0..(S : ℝ), |p.kernel t|) ≤ mass)
    (gain : (p.law.stockLip p.stocks : ℝ) * S + p.law.sampleLip p.stocks * mass < 1) :
    Continuation p.law p.stocks p.solution S where
  admitted := p.solution_admissible
  background_continuous := p.background.continuous
  background_nonnegative := background_nonnegative
  rate_continuous := p.solution_rate_continuous
  rate_bound := p.solution_rate_bound
  kernel_integrable := kernel_integrable
  kernel_nonnegative := kernel_nonnegative
  depletion := by
    have bound := intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg
      (p.solution_rate_continuous.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T)
      (fun u _ => (p.solution_rate_bound u).2)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
    change (S : ℝ) * p.law.rateCap p.stocks <
      p.initialStock - (∫ u in 0..(T : ℝ), p.solution.rate u) - p.stocks.floor
    nlinarith
  kernelMass := mass
  kernel_mass := kernel_mass
  gain := gain

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.background

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.background_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.background_apply

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.background_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.background_zero

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.problem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.problem

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.rate_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.rate_join

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.rate

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.rate_continuous_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.rate_continuous_full

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.rate_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.rate_range

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.rate_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.rate_before

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.rate_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.rate_after

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.history

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.history_stock_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.history_stock_before

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.history_sample_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.history_sample_before

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.history_stock_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.history_stock_after

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.history_sample_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.history_sample_after

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.history_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.history_admissible

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.continuation
