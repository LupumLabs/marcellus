import Navier.Semantics.SourceDynamics
import Navier.Semantics.VolterraDiffusion

/-! Correspondence between the single-grain ODE and its integral history. -/

namespace Navier.Semantics.VolterraDiffusion

open Set MeasureTheory DissolutionKinetics CoupledAmount HybridModel FieldSampling
open scoped NNReal

noncomputable section

variable {cells : ℕ}

theorem state_zero (m : Model cells Unit) (initial : Field cells) (stock : ℝ) (rate : ℝ → ℝ) :
    state m initial stock rate 0 = Sum.elim initial (fun _ => stock) := by
  funext i
  cases i <;> simp [state, Model.sourceField, evolve_zero]

theorem state_derivative (m : Model cells Unit) (initial : Field cells) (stock : ℝ)
    {T : ℝ} {rate : ℝ → ℝ} (continuous : ContinuousOn rate (Icc 0 T))
    (equation : ∀ t ∈ Icc 0 T, rate t = m.rate (state m initial stock rate t) ())
    {t : ℝ} (time : t ∈ Icc 0 T) :
    HasDerivWithinAt (state m initial stock rate)
      (m.rhs (state m initial stock rate t)) (Icc 0 T) t := by
  have : Fact (t ∈ Icc 0 T) := ⟨time⟩
  have primitive : HasDerivWithinAt (fun v => ∫ u in 0..v, rate u) (rate t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
    ((continuous.mono (uIcc_subset_Icc ⟨le_rfl, time.1.trans time.2⟩ time)).intervalIntegrable)
    (continuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (continuous t time)
  have stock_derivative := primitive.const_sub stock
  have field_derivative := (AffineField.evolve_derivative m.transport initial t).hasDerivWithinAt.add
    (m.sourceField_derivative () continuous time)
  apply hasDerivWithinAt_pi.mpr
  intro index
  cases index with
  | inl j =>
    have component := (ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivWithinAt t field_derivative
    convert! component using 1
    simp only [Model.rhs, state, Fintype.sum_unique, ← equation t time, ← evolve_generator,
      ContinuousLinearMap.proj_apply, generator_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | inr i =>
    cases i
    simpa only [state, Model.rhs, equation t time] using stock_derivative

/-- Matching an admitted history to the response data gives the actual finite-grid ODE. -/
theorem admitted_state_derivative {T : ℝ} (m : Model cells Unit) (p : Law) (r : StockRange)
    (h : VolterraComparison.History T) (admitted : Admissible p r h) (initial : Field cells)
    (background : ∀ t, h.background t = m.inverseVolume *
      FieldSampling.sample (fun j => m.weight j ()) (evolve m.transport t initial))
    (kernel : h.kernel = m.responseKernel () ()) (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    {t : ℝ} (time : t ∈ Icc 0 T) :
    HasDerivWithinAt (state m initial h.initialStock h.rate)
      (m.rhs (state m initial h.initialStock h.rate t)) (Icc 0 T) t := by
  apply state_derivative m initial h.initialStock h.rate_continuous ?_ time
  intro u hu
  rw [admitted.equation u hu, p.coupled_rate m () saturation conductance,
    state_sample m initial h.initialStock T h.rate h.rate_continuous hu]
  congr 1
  simp only [VolterraComparison.History.sample, Model.responseHistory, kernel, background]

theorem trajectory_eq_state (m : Model cells Unit) {T : ℝ}
    (x : ℝ → State cells Unit)
    (continuous : ContinuousOn (fun t => m.rate (x t) ()) (Icc 0 T))
    (equation : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (m.rhs (x t)) (Icc 0 T) t)
    {t : ℝ} (time : t ∈ Icc 0 T) :
    x t = state m (fun j => x 0 (.inl j)) (x 0 (.inr ())) (fun u => m.rate (x u) ()) t := by
  have field_equation : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun v j => x v (.inl j))
      (generator cells m.transport (fun j => x u (.inl j)) +
        m.rate (x u) () • (fun j => m.weight j ())) (Icc 0 T) u := by
    intro u hu
    apply hasDerivWithinAt_pi.mpr
    intro j
    have component := hasDerivWithinAt_pi.mp (equation u hu) (.inl j)
    simpa [Model.rhs, mul_comm] using component
  have field := m.field_eq_response () continuous (fun u j => x u (.inl j)) field_equation time
  have stock_equation : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun v => x v (.inr ()))
      (-m.rate (x u) ()) (Icc 0 T) u := fun u hu =>
    hasDerivWithinAt_pi.mp (equation u hu) (.inr ())
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le time.1
    ((HasDerivWithinAt.continuousOn stock_equation).mono (Icc_subset_Icc le_rfl time.2))
    (fun u hu => (stock_equation u ⟨hu.1.le, hu.2.le.trans time.2⟩).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le time.2)))
    ((continuous.neg.mono (uIcc_subset_Icc ⟨le_rfl, time.1.trans time.2⟩ time)).intervalIntegrable)
  rw [intervalIntegral.integral_neg] at integral
  funext index
  cases index with
  | inl j => exact congrFun field j
  | inr i => cases i; dsimp [state]; linarith

theorem rate_continuous (m : Model cells Unit) (p : Law)
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    {T : ℝ} {x : ℝ → State cells Unit} (continuous : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (fun t => m.rate (x t) ()) (Icc 0 T) := by
  have stocks : Continuous (fun y : State cells Unit => y (.inr ())) := continuous_apply _
  have sample : Continuous (fun y : State cells Unit => m.sample y ()) := by
    unfold Model.sample
    fun_prop
  have bound := ((stocks.rpow_const (p := (1 / 3 : ℝ)) (fun _ => Or.inr (by norm_num))).const_mul
    (p.coefficient : ℝ)).mul
    (((continuous_const (y := (p.saturation : ℝ))).sub sample).max (continuous_const (y := (0 : ℝ))))
  simpa only [Model.rate, conductance, saturation, Function.comp_def, Pi.mul_apply] using bound.comp_continuousOn continuous

/-- Admission follows from the ODE, matching kinetics and the stock range along that trajectory. -/
def admissible_of_solution (m : Model cells Unit) (p : Law) (r : StockRange)
    {T : ℝ} (x : ℝ → State cells Unit)
    (equation : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (m.rhs (x t)) (Icc 0 T) t)
    (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (stocks : ∀ t ∈ Icc 0 T, r.Contains (x t (.inr ()))) :
    Admissible p r (m.responseHistory () (fun j => x 0 (.inl j)) (x 0 (.inr ())) T
      (fun t => m.rate (x t) ())
      (rate_continuous m p saturation conductance (HasDerivWithinAt.continuousOn equation))) := by
  let continuous := rate_continuous m p saturation conductance (HasDerivWithinAt.continuousOn equation)
  apply admissible m p r _ _ _ _ continuous field_nonnegative saturation conductance
  · intro t ht
    rw [← trajectory_eq_state m x continuous equation ht]
    exact stocks t ht
  · intro t ht
    rw [← trajectory_eq_state m x continuous equation ht]
/-- Uniqueness consumes a bound on the actual kernel's time integral. -/
theorem solutions_equal_of_kernel_mass (m : Model cells Unit) (p : Law) (r : StockRange)
    (T kernelMass : ℝ≥0) (x y : ℝ → State cells Unit)
    (hx : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (hy : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt y (m.rhs (y t)) (Icc 0 (T : ℝ)) t)
    (initial : x 0 = y 0) (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (stocks_x : ∀ t ∈ Icc 0 (T : ℝ), r.Contains (x t (.inr ())))
    (stocks_y : ∀ t ∈ Icc 0 (T : ℝ), r.Contains (y t (.inr ())))
    (mass : ∀ t ∈ Icc 0 (T : ℝ), (∫ u in 0..t, |m.responseKernel () () (t - u)|) ≤ kernelMass)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r * kernelMass < 1) :
    ∀ t ∈ Icc 0 (T : ℝ), x t = y t := by
  let cx := rate_continuous m p saturation conductance (HasDerivWithinAt.continuousOn hx)
  let cy := rate_continuous m p saturation conductance (HasDerivWithinAt.continuousOn hy)
  let a := m.responseHistory () (fun j => x 0 (.inl j)) (x 0 (.inr ())) T (fun t => m.rate (x t) ()) cx
  let b := m.responseHistory () (fun j => y 0 (.inl j)) (y 0 (.inr ())) T (fun t => m.rate (y t) ()) cy
  have ha : Admissible p r a := admissible_of_solution m p r x hx field_nonnegative saturation conductance stocks_x
  have hb : Admissible p r b := admissible_of_solution m p r y hy
    (by rw [← initial]; exact field_nonnegative) saturation conductance stocks_y
  have bound := rate_stability T.property p r a b ha hb kernelMass 0 0 0
    (by simp [a, b, Model.responseHistory, initial])
    (by intro t ht; simp [a, b, Model.responseHistory, initial])
    mass
    (by intro t ht; simp [a, b, Model.responseHistory]) gain
  have rates : ∀ t ∈ Icc 0 (T : ℝ), m.rate (x t) () = m.rate (y t) () := by
    intro t ht
    have zero : |m.rate (x t) () - m.rate (y t) ()| ≤ 0 := by simpa [a, b, Model.responseHistory] using bound t ht
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm zero (abs_nonneg _)))
  intro t ht
  have integral : (∫ u in 0..t, m.rate (x u) ()) = ∫ u in 0..t, m.rate (y u) () := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact rates u (uIcc_subset_Icc ⟨le_rfl, T.property⟩ ht hu)
  have sources : m.sourceField () (fun u => m.rate (x u) ()) t =
      m.sourceField () (fun u => m.rate (y u) ()) t := by
    unfold Model.sourceField
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [rates u (uIcc_subset_Icc ⟨le_rfl, T.property⟩ ht hu)]
  rw [trajectory_eq_state m x cx hx ht, trajectory_eq_state m y cy hy ht, initial]
  funext index
  cases index <;> simp only [state, integral, sources]

/-- The finite-grid cap remains available without diffusion-scaling evidence. -/
theorem solutions_equal (m : Model cells Unit) (p : Law) (r : StockRange)
    (T : ℝ≥0) (x y : ℝ → State cells Unit)
    (hx : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (hy : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt y (m.rhs (y t)) (Icc 0 (T : ℝ)) t)
    (initial : x 0 = y 0) (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (stocks_x : ∀ t ∈ Icc 0 (T : ℝ), r.Contains (x t (.inr ())))
    (stocks_y : ∀ t ∈ Icc 0 (T : ℝ), r.Contains (y t (.inr ())))
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r * ((T : ℝ) * m.inverseVolume) < 1) :
    ∀ t ∈ Icc 0 (T : ℝ), x t = y t := by
  let mass : ℝ≥0 := ⟨(T : ℝ) * m.inverseVolume, mul_nonneg T.property m.inverseVolume.property.le⟩
  exact solutions_equal_of_kernel_mass m p r T mass x y hx hy initial field_nonnegative
    saturation conductance stocks_x stocks_y
    (fun t ht => (m.responseKernel_integral_bound () () ht.1).trans
      (mul_le_mul_of_nonneg_right ht.2 m.inverseVolume.property.le)) gain

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.state_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.state_zero

/-- info: 'Navier.Semantics.VolterraDiffusion.state_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.state_derivative

/-- info: 'Navier.Semantics.VolterraDiffusion.trajectory_eq_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.trajectory_eq_state

/-- info: 'Navier.Semantics.VolterraDiffusion.rate_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.rate_continuous

/-- info: 'Navier.Semantics.VolterraDiffusion.admissible_of_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.admissible_of_solution

/-- info: 'Navier.Semantics.VolterraDiffusion.solutions_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.solutions_equal

/-- info: 'Navier.Semantics.VolterraDiffusion.solutions_equal_of_kernel_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.solutions_equal_of_kernel_mass

/-- info: 'Navier.Semantics.VolterraDiffusion.admitted_state_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.admitted_state_derivative
