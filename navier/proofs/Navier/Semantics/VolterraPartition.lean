import Navier.Semantics.VolterraContinuationDynamics

/-! Finite schedules construct histories without discarding earlier emissions. -/

namespace Navier.Semantics.VolterraDiffusion

open Set MeasureTheory DissolutionKinetics VolterraComparison CoupledAmount HybridModel FieldSampling
open scoped NNReal

noncomputable section

structure Window (law : Law) (stocks : StockRange) where
  duration : ℝ≥0
  kernelMass : ℝ≥0
  gain : (law.stockLip stocks : ℝ) * duration + law.sampleLip stocks * kernelMass < 1

namespace Window

variable {law : Law} {stocks : StockRange}

def endTime (elapsed : ℝ≥0) : List (Window law stocks) → ℝ≥0
  | [] => elapsed
  | w :: rest => endTime (elapsed + w.duration) rest

theorem endTime_eq_sum (elapsed : ℝ≥0) (windows : List (Window law stocks)) :
    endTime elapsed windows = elapsed + (windows.map Window.duration).sum := by
  induction windows generalizing elapsed with
  | nil => simp [endTime]
  | cons w rest ih => simp [endTime, ih, add_assoc]

theorem le_endTime (elapsed : ℝ≥0) (windows : List (Window law stocks)) : elapsed ≤ endTime elapsed windows := by
  rw [endTime_eq_sum]
  exact le_add_of_nonneg_right (by positivity)

end Window

/-- Each link retains the constructed history and its local mass budget. -/
inductive ContinuationChain (law : Law) (stocks : StockRange) :
    {T : ℝ≥0} → History T → List (Window law stocks) → Type
  | nil {T : ℝ≥0} (h : History T) : ContinuationChain law stocks h []
  | cons {T : ℝ≥0} {h : History T} {w : Window law stocks} {rest : List (Window law stocks)}
      (step : Continuation law stocks h w.duration) (mass : step.kernelMass ≤ w.kernelMass)
      (tail : ContinuationChain law stocks step.history rest) : ContinuationChain law stocks h (w :: rest)

namespace ContinuationChain

variable {law : Law} {stocks : StockRange} {T : ℝ≥0} {h : History T} {windows : List (Window law stocks)}

def history : {T : ℝ≥0} → {h : History T} → {windows : List (Window law stocks)} →
    ContinuationChain law stocks h windows → History (Window.endTime T windows)
  | _, _, _, .nil h => h
  | _, _, _, .cons _ _ tail => tail.history

@[simp] theorem initialStock (chain : ContinuationChain law stocks h windows) :
    chain.history.initialStock = h.initialStock := by
  induction chain with
  | nil => rfl
  | cons step mass tail ih => exact ih

@[simp] theorem background (chain : ContinuationChain law stocks h windows) :
    chain.history.background = h.background := by
  induction chain with
  | nil => rfl
  | cons step mass tail ih => exact ih

@[simp] theorem kernel (chain : ContinuationChain law stocks h windows) :
    chain.history.kernel = h.kernel := by
  induction chain with
  | nil => rfl
  | cons step mass tail ih => exact ih

theorem admissible (chain : ContinuationChain law stocks h windows) (admitted : Admissible law stocks h) :
    Admissible law stocks chain.history := by
  induction chain with
  | nil => exact admitted
  | cons step mass tail ih => exact ih step.history_admissible

theorem rate_continuous (chain : ContinuationChain law stocks h windows) (continuous : Continuous h.rate) :
    Continuous chain.history.rate := by
  induction chain with
  | nil => exact continuous
  | cons step mass tail ih => exact ih step.rate_continuous_full

theorem rate_bound (chain : ContinuationChain law stocks h windows)
    (bounded : ∀ t, h.rate t ∈ Icc 0 (law.rateCap stocks : ℝ)) :
    ∀ t, chain.history.rate t ∈ Icc 0 (law.rateCap stocks : ℝ) := by
  induction chain with
  | nil => exact bounded
  | cons step mass tail ih => exact ih step.rate_range

theorem rate_before (chain : ContinuationChain law stocks h windows) {t : ℝ}
    (time : t ∈ Icc 0 (T : ℝ)) : chain.history.rate t = h.rate t := by
  induction chain with
  | nil => rfl
  | cons step mass tail ih =>
    apply (ih ⟨time.1, ?_⟩).trans (step.rate_before time.2)
    simp only [NNReal.coe_add]
    exact time.2.trans (le_add_of_nonneg_right (by positivity))

theorem stock_before (chain : ContinuationChain law stocks h windows) {t : ℝ}
    (time : t ∈ Icc 0 (T : ℝ)) : chain.history.stock t = h.stock t := by
  unfold History.stock
  rw [chain.initialStock]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  exact chain.rate_before (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time hu)

theorem sample_before (chain : ContinuationChain law stocks h windows) {t : ℝ}
    (time : t ∈ Icc 0 (T : ℝ)) : chain.history.sample t = h.sample t := by
  unfold History.sample
  rw [chain.background, chain.kernel]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [chain.rate_before (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time hu)]

theorem state_before {cells : ℕ} (chain : ContinuationChain law stocks h windows)
    (m : Model cells Unit) (initial : Field cells) {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    state m initial h.initialStock chain.history.rate t = state m initial h.initialStock h.rate t := by
  have source : m.sourceField () chain.history.rate t = m.sourceField () h.rate t := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [chain.rate_before (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time hu)]
  funext i
  cases i with
  | inl j => simp only [state, source]
  | inr i =>
    simpa only [state, History.stock, chain.initialStock] using chain.stock_before time

theorem state_derivative {cells : ℕ} (chain : ContinuationChain law stocks h windows)
    (admitted : Admissible law stocks h) (m : Model cells Unit) (initial : Field cells)
    (background : ∀ t, h.background t = m.inverseVolume *
      FieldSampling.sample (fun j => m.weight j ()) (evolve m.transport t initial))
    (kernel : h.kernel = m.responseKernel () ()) (saturation : m.saturation = law.saturation)
    (conductance : ∀ s, m.conductance () s = law.coefficient * s ^ (1 / 3 : ℝ))
    {t : ℝ} (time : t ∈ Icc 0 (Window.endTime T windows : ℝ)) :
    HasDerivWithinAt (state m initial h.initialStock chain.history.rate)
      (m.rhs (state m initial h.initialStock chain.history.rate t))
      (Icc 0 (Window.endTime T windows : ℝ)) t := by
  have derivative := admitted_state_derivative m law stocks chain.history (chain.admissible admitted) initial
    (fun t => by rw [chain.background]; exact background t) (by rw [chain.kernel, kernel]) saturation conductance time
  simpa only [chain.initialStock] using derivative

/-- Counts beyond the schedule length retain the complete chain. -/
def take : {T : ℝ≥0} → {h : History T} → {windows : List (Window law stocks)} →
    ContinuationChain law stocks h windows → (count : ℕ) → ContinuationChain law stocks h (windows.take count)
  | _, h, _, _, 0 => .nil h
  | _, _, _, .nil h, _ + 1 => .nil h
  | _, _, _, .cons step mass tail, count + 1 => .cons step mass (tail.take count)

theorem rate_take (chain : ContinuationChain law stocks h windows) (count : ℕ) {t : ℝ}
    (time : t ∈ Icc 0 (Window.endTime T (windows.take count) : ℝ)) :
    chain.history.rate t = (chain.take count).history.rate t := by
  induction count generalizing T h windows with
  | zero =>
    cases chain with
    | nil => rfl
    | cons step mass tail => exact (ContinuationChain.cons step mass tail).rate_before time
  | succ count ih =>
    cases chain with
    | nil => rfl
    | cons step mass tail => exact ih tail time

theorem stock_take (chain : ContinuationChain law stocks h windows) (count : ℕ) {t : ℝ}
    (time : t ∈ Icc 0 (Window.endTime T (windows.take count) : ℝ)) :
    chain.history.stock t = (chain.take count).history.stock t := by
  unfold History.stock
  rw [chain.initialStock, (chain.take count).initialStock]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  exact chain.rate_take count (uIcc_subset_Icc ⟨le_rfl, (Window.endTime T (windows.take count)).coe_nonneg⟩ time hu)

theorem sample_take (chain : ContinuationChain law stocks h windows) (count : ℕ) {t : ℝ}
    (time : t ∈ Icc 0 (Window.endTime T (windows.take count) : ℝ)) :
    chain.history.sample t = (chain.take count).history.sample t := by
  unfold History.sample
  rw [chain.background, chain.kernel, (chain.take count).background, (chain.take count).kernel]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [chain.rate_take count (uIcc_subset_Icc ⟨le_rfl, (Window.endTime T (windows.take count)).coe_nonneg⟩ time hu)]

theorem state_take {cells : ℕ} (chain : ContinuationChain law stocks h windows) (count : ℕ)
    (m : Model cells Unit) (initial : Field cells) {t : ℝ}
    (time : t ∈ Icc 0 (Window.endTime T (windows.take count) : ℝ)) :
    state m initial h.initialStock chain.history.rate t =
      state m initial h.initialStock (chain.take count).history.rate t := by
  have source : m.sourceField () chain.history.rate t = m.sourceField () (chain.take count).history.rate t := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [chain.rate_take count (uIcc_subset_Icc ⟨le_rfl, (Window.endTime T (windows.take count)).coe_nonneg⟩ time hu)]
  funext i
  cases i with
  | inl j => simp only [state, source]
  | inr i =>
    simpa only [state, History.stock, chain.initialStock, (chain.take count).initialStock] using chain.stock_take count time

/-- The total rate-cap budget supplies each new stock margin. -/
def build (windows : List (Window law stocks)) {T : ℝ≥0} (h : History T)
    (admitted : Admissible law stocks h) (continuous : Continuous h.rate)
    (bounded : ∀ t, h.rate t ∈ Icc 0 (law.rateCap stocks : ℝ))
    (background_continuous : Continuous h.background)
    (background_nonnegative : ∀ t ∈ Icc (T : ℝ) (Window.endTime T windows), 0 ≤ h.background t)
    (kernel_integrable : IntervalIntegrable h.kernel volume 0 (Window.endTime T windows))
    (kernel_nonnegative : ∀ t ∈ Icc 0 (Window.endTime T windows : ℝ), 0 ≤ h.kernel t)
    (budget : (Window.endTime T windows : ℝ) * law.rateCap stocks < h.initialStock - stocks.floor)
    (kernel_mass : ∀ w ∈ windows, (∫ t in 0..(w.duration : ℝ), |h.kernel t|) ≤ w.kernelMass) :
    ContinuationChain law stocks h windows := by
  cases windows with
  | nil => exact .nil h
  | cons w rest =>
    have endpoint : (T + w.duration : ℝ) ≤ Window.endTime T (w :: rest) := by
      exact_mod_cast Window.le_endTime (T + w.duration) rest
    let step : Continuation law stocks h w.duration := {
      admitted := admitted
      background_continuous := background_continuous
      background_nonnegative := fun t ht => background_nonnegative t ⟨ht.1, ht.2.trans endpoint⟩
      rate_continuous := continuous
      rate_bound := bounded
      kernel_integrable := kernel_integrable.mono_set (by
        rw [uIcc_of_le (add_nonneg T.coe_nonneg w.duration.coe_nonneg), uIcc_of_le (Window.endTime T (w :: rest)).coe_nonneg]
        exact Icc_subset_Icc le_rfl endpoint)
      kernel_nonnegative := fun t ht => kernel_nonnegative t ⟨ht.1, ht.2.trans endpoint⟩
      depletion := by
        have bound := intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg
          (continuous.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T)
          (fun u _ => (bounded u).2)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
        have total := (mul_le_mul_of_nonneg_right endpoint (law.rateCap stocks).coe_nonneg).trans_lt budget
        change (w.duration : ℝ) * law.rateCap stocks <
          h.initialStock - (∫ u in 0..(T : ℝ), h.rate u) - stocks.floor
        nlinarith
      kernelMass := w.kernelMass
      kernel_mass := kernel_mass w (List.mem_cons_self ..)
      gain := w.gain }
    exact .cons step le_rfl (build rest step.history step.history_admissible step.rate_continuous_full
      step.rate_range background_continuous
      (fun t ht => background_nonnegative t ⟨by simp only [NNReal.coe_add] at ht; linarith [ht.1, w.duration.coe_nonneg], ht.2⟩)
      kernel_integrable kernel_nonnegative budget (fun v hv => kernel_mass v (List.mem_cons_of_mem w hv)))

end ContinuationChain
end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.Window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.endTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.endTime

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.endTime_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.endTime_eq_sum

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.le_endTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.le_endTime

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.history

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.initialStock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.initialStock

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.background

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.kernel

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.admissible

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_continuous

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_bound

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_before

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.stock_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.stock_before

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.sample_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.sample_before

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.state_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.state_before

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.state_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.state_derivative

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.build

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.take

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_take

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.stock_take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.stock_take

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.sample_take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.sample_take

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.state_take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.state_take
