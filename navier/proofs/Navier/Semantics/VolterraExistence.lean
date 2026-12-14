import Navier.Semantics.VolterraAdmission
import Navier.Semantics.VolterraContinuity
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-! A bounded continuous-rate fixed point constructs the local constitutive history. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison
open scoped NNReal Topology

noncomputable section

structure Problem (T : ℝ≥0) where
  law : Law
  stocks : StockRange
  initialStock : ℝ
  initial_upper : initialStock ≤ stocks.upper
  depletion : (T : ℝ) * law.rateCap stocks < initialStock - stocks.floor
  background : C(ℝ, ℝ)
  background_nonnegative : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ background t
  kernel : ℝ → ℝ
  kernel_integrable : IntervalIntegrable kernel volume 0 T
  kernel_nonnegative : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ kernel t
  kernelMass : ℝ≥0
  kernel_mass : (∫ t in 0..(T : ℝ), |kernel t|) ≤ kernelMass
  gain : (law.stockLip stocks : ℝ) * T + law.sampleLip stocks * kernelMass < 1

private abbrev Rates (T Q : ℝ≥0) := {q : C(Icc 0 (T : ℝ), ℝ) // ∀ t, q t ∈ Icc 0 (Q : ℝ)}

private instance rates_nonempty (T Q : ℝ≥0) : Nonempty (Rates T Q) :=
  ⟨⟨0, fun _ => ⟨le_rfl, Q.coe_nonneg⟩⟩⟩

private instance rates_complete (T Q : ℝ≥0) : CompleteSpace (Rates T Q) := by
  have closed : IsClosed {q : C(Icc 0 (T : ℝ), ℝ) | ∀ t, q t ∈ Icc 0 (Q : ℝ)} := by
    simp only [setOf_forall]
    exact isClosed_iInter (fun t => isClosed_Icc.preimage (continuous_eval_const t))
  exact closed.isComplete.completeSpace_coe

private def extend {T Q : ℝ≥0} (q : Rates T Q) : C(ℝ, ℝ) :=
  q.val.comp ⟨projIcc 0 (T : ℝ) T.coe_nonneg, continuous_projIcc⟩

private theorem extend_range {T Q : ℝ≥0} (q : Rates T Q) (t : ℝ) :
    extend q t ∈ Icc 0 (Q : ℝ) := q.property _

private theorem extend_bound {T Q : ℝ≥0} (q : Rates T Q) (t : ℝ) : |extend q t| ≤ Q := by
  rw [abs_of_nonneg (extend_range q t).1]
  exact (extend_range q t).2

private theorem extend_difference {T Q : ℝ≥0} (q r : Rates T Q) (t : ℝ) :
    |extend q t - extend r t| ≤ dist q r := by
  change |q.val (projIcc 0 (T : ℝ) T.coe_nonneg t) - r.val (projIcc 0 (T : ℝ) T.coe_nonneg t)| ≤ dist q.val r.val
  simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := q.val) (g := r.val) (projIcc 0 (T : ℝ) T.coe_nonneg t))

private def Problem.history {T : ℝ≥0} (p : Problem T) (q : Rates T (p.law.rateCap p.stocks)) : History T where
  initialStock := p.initialStock
  background := p.background
  kernel := p.kernel
  rate := extend q
  rate_continuous := (extend q).continuous.continuousOn
  kernel_integrable t ht := by
    have local_integrable : IntervalIntegrable p.kernel volume 0 t := p.kernel_integrable.mono_set (by
      exact (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ ht).trans Icc_subset_uIcc)
    simpa only [sub_self, sub_zero] using (local_integrable.comp_sub_left t).symm

private theorem Problem.mass_prefix {T : ℝ≥0} (p : Problem T) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    (∫ u in 0..t, |p.kernel (t - u)|) ≤ p.kernelMass := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun u => |p.kernel u|), sub_self, sub_zero]
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall (fun _ => abs_nonneg _)) p.kernel_integrable.abs).trans p.kernel_mass

private theorem Problem.stock_range {T : ℝ≥0} (p : Problem T) (q : Rates T (p.law.rateCap p.stocks))
    {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) : p.stocks.Contains ((p.history q).stock t) := by
  have lower := intervalIntegral.integral_nonneg (μ := volume) ht.1
    (fun u _ => (extend_range q u).1)
  have upper := intervalIntegral.integral_mono_on (μ := volume) ht.1
    ((extend q).continuous.intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t)
    (fun u _ => (extend_range q u).2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at upper
  have total := upper.trans (mul_le_mul_of_nonneg_right ht.2 (p.law.rateCap p.stocks).coe_nonneg)
  change (p.stocks.floor : ℝ) ≤ p.initialStock - (∫ u in 0..t, extend q u) ∧
    p.initialStock - (∫ u in 0..t, extend q u) ≤ p.stocks.upper
  constructor
  · exact (le_sub_comm.mp (total.trans p.depletion.le))
  · exact (sub_le_self _ lower).trans p.initial_upper

private theorem Problem.sample_nonnegative {T : ℝ≥0} (p : Problem T) (q : Rates T (p.law.rateCap p.stocks))
    {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) : 0 ≤ (p.history q).sample t := by
  apply add_nonneg (p.background_nonnegative t ht)
  apply intervalIntegral.integral_nonneg ht.1
  intro u hu
  exact mul_nonneg (p.kernel_nonnegative (t - u) ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩)
    (extend_range q u).1

private def Problem.next {T : ℝ≥0} (p : Problem T) (q : Rates T (p.law.rateCap p.stocks)) :
    Rates T (p.law.rateCap p.stocks) := by
  let h := p.history q
  have stocks : ContinuousOn h.stock (Icc 0 (T : ℝ)) :=
    (continuous_const.sub (intervalIntegral.continuous_primitive
      (μ := volume) (fun a b => (extend q).continuous.intervalIntegrable a b) 0)).continuousOn
  have sample : ContinuousOn h.sample (Icc 0 (T : ℝ)) :=
    p.background.continuous.continuousOn.add
      (causal_integral_continuous T.coe_nonneg (p.law.rateCap p.stocks).coe_nonneg
        p.kernel_integrable (extend q).continuous (extend_bound q))
  have continuous : ContinuousOn (fun t => p.law.rate (h.stock t) (h.sample t)) (Icc 0 (T : ℝ)) := by
    unfold Law.rate
    exact ((stocks.rpow_const (fun _ _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))).const_mul
      (p.law.coefficient : ℝ)).mul ((continuousOn_const.sub sample).sup continuousOn_const)
  refine ⟨⟨fun t => p.law.rate (h.stock t) (h.sample t), continuous.restrict⟩, ?_⟩
  intro t
  exact ⟨p.law.rate_nonnegative (p.stocks.floor.property.le.trans (p.stock_range q t.property).1),
    (le_abs_self _).trans (p.law.rate_bound p.stocks (p.stock_range q t.property) (p.sample_nonnegative q t.property))⟩

private theorem Problem.contracting {T : ℝ≥0} (p : Problem T) :
    ContractingWith (p.law.stockLip p.stocks * T + p.law.sampleLip p.stocks * p.kernelMass) p.next := by
  refine ⟨by exact_mod_cast p.gain, LipschitzWith.of_dist_le_mul (fun q r => ?_)⟩
  change dist (p.next q).val (p.next r).val ≤ _
  apply (ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)).mpr
  intro t
  have stocks := stock_difference (p.history q) (p.history r) t.property
    (fun u _ => extend_difference q r u)
  have samples := sample_difference (p.history q) (p.history r) t.property
    (fun u _ => extend_difference q r u) (fun u _ => extend_bound r u)
  simp only [Problem.history, sub_self, abs_zero, zero_add] at stocks
  simp only [Problem.history, sub_self, abs_zero, zero_add, intervalIntegral.integral_zero,
    zero_mul, add_zero] at samples
  have stock_bound := stocks.trans (mul_le_mul_of_nonneg_right t.property.2 dist_nonneg)
  have sample_bound := samples.trans (mul_le_mul_of_nonneg_right (p.mass_prefix t.property) dist_nonneg)
  change |p.law.rate ((p.history q).stock t) ((p.history q).sample t) -
    p.law.rate ((p.history r).stock t) ((p.history r).sample t)| ≤ _
  have bound := (p.law.rate_lipschitz p.stocks (p.stock_range q t.property)
    (p.stock_range r t.property) (p.sample_nonnegative r t.property)).trans
    (add_le_add (mul_le_mul_of_nonneg_left stock_bound (p.law.stockLip p.stocks).coe_nonneg)
      (mul_le_mul_of_nonneg_left sample_bound (p.law.sampleLip p.stocks).coe_nonneg))
  convert! bound using 1
  simp only [NNReal.coe_add, NNReal.coe_mul, add_mul, mul_assoc]

private def Problem.fixedRate {T : ℝ≥0} (p : Problem T) : Rates T (p.law.rateCap p.stocks) :=
  p.contracting.fixedPoint p.next

/-- A local solution with its rate clamped outside the requested interval. -/
def Problem.solution {T : ℝ≥0} (p : Problem T) : History T := p.history p.fixedRate

@[simp] theorem Problem.solution_initialStock {T : ℝ≥0} (p : Problem T) :
    p.solution.initialStock = p.initialStock := rfl

@[simp] theorem Problem.solution_background {T : ℝ≥0} (p : Problem T) :
    p.solution.background = p.background := rfl

@[simp] theorem Problem.solution_kernel {T : ℝ≥0} (p : Problem T) :
    p.solution.kernel = p.kernel := rfl

theorem Problem.solution_rate_bound {T : ℝ≥0} (p : Problem T) (t : ℝ) :
    p.solution.rate t ∈ Icc 0 (p.law.rateCap p.stocks : ℝ) := extend_range p.fixedRate t

theorem Problem.solution_rate_continuous {T : ℝ≥0} (p : Problem T) :
    Continuous p.solution.rate := (extend p.fixedRate).continuous

theorem Problem.solution_admissible {T : ℝ≥0} (p : Problem T) :
    Admissible p.law p.stocks p.solution := by
  refine ⟨fun _ ht => p.stock_range p.fixedRate ht, fun _ ht => p.sample_nonnegative p.fixedRate ht, ?_⟩
  intro t ht
  have fixed := congrArg (fun q : Rates T (p.law.rateCap p.stocks) => q.val ⟨t, ht⟩)
    p.contracting.fixedPoint_isFixedPt
  change p.law.rate (p.solution.stock t) (p.solution.sample t) = p.fixedRate.val ⟨t, ht⟩ at fixed
  change p.fixedRate.val (projIcc 0 (T : ℝ) T.coe_nonneg t) = _
  rw [projIcc_of_mem T.coe_nonneg ht]
  exact fixed.symm

theorem Problem.solution_rate_zero {T : ℝ≥0} (p : Problem T) :
    p.solution.rate 0 = p.law.rate p.initialStock (p.background 0) := by
  simpa only [History.stock, History.sample, intervalIntegral.integral_same, sub_zero, add_zero,
    Problem.solution_initialStock, Problem.solution_background] using
      p.solution_admissible.equation 0 ⟨le_rfl, T.coe_nonneg⟩

theorem Problem.solution_unique {T : ℝ≥0} (p : Problem T) (h : History T)
    (admitted : Admissible p.law p.stocks h) (initial : h.initialStock = p.initialStock)
    (background : ∀ t ∈ Icc 0 (T : ℝ), h.background t = p.background t)
    (kernel : h.kernel = p.kernel) :
    ∀ t ∈ Icc 0 (T : ℝ), h.rate t = p.solution.rate t := by
  apply VolterraComparison.identical_data_unique T.coe_nonneg h p.solution
    (p.law.stockLip p.stocks) (p.law.sampleLip p.stocks) p.kernelMass (p.law.rateCap p.stocks)
    initial background kernel ?_ ?_ ?_ p.gain
  · intro t ht
    rw [kernel]
    exact p.mass_prefix ht
  · intro t _
    exact extend_bound p.fixedRate t
  · intro t ht
    rw [admitted.equation t ht, p.solution_admissible.equation t ht]
    exact p.law.rate_lipschitz p.stocks (admitted.stock t ht)
      (p.solution_admissible.stock t ht) (p.solution_admissible.concentration t ht)

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_initialStock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_initialStock

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_background

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_kernel

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_rate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_rate_bound

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_admissible

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_rate_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_rate_zero

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_unique

/-- info: 'Navier.Semantics.VolterraDiffusion.Problem.solution_rate_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Problem.solution_rate_continuous
