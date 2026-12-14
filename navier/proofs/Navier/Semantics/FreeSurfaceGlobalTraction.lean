import Navier.Semantics.FreeSurfaceCountableEnergy

/-! Actual temporal L2 physical tractions with summable, frequency-weighted modal work budgets. -/

namespace Navier.Semantics.FreeSurfaceGlobalTraction

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceGlobalStateSpace FreeSurfaceCountableEnergy
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeTractionContinuous
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Data and measured weighted L2 finiteness only; no trajectory is an input field. -/
structure Input (p : Point) (a b : ℝ) where
  normal : Index → ℝ → PhaseVector
  longitudinal : Index → ℝ → PhaseVector
  transverse : Index → ℝ → PhaseVector
  normal_memL2 : ∀ i, MemLp (normal i) 2 (timeMeasure a b)
  longitudinal_memL2 : ∀ i, MemLp (longitudinal i) 2 (timeMeasure a b)
  transverse_memL2 : ∀ i, MemLp (transverse i) 2 (timeMeasure a b)
  budget_summable : Summable (fun i => ∫ r,
    tractionBudgetDensity p (frequency i) (normal i) (longitudinal i) (transverse i) r ∂timeMeasure a b)

def modalLoad {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) :
    ℝ → StrongDual ℝ (V p (frequency i)) :=
  physicalLoad p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i)

def budgetDensity {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) : ℝ → ℝ :=
  tractionBudgetDensity p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i)

def integratedBudget {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) : ℝ :=
  ∫ r, budgetDensity f i r ∂timeMeasure a b

theorem modalLoad_memL2 {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) :
    MemLp (modalLoad f i) 2 (timeMeasure a b) :=
  physicalLoad_memL2 p (frequency i) (f.normal_memL2 i) (f.longitudinal_memL2 i) (f.transverse_memL2 i)

theorem budgetDensity_integrable {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) :
    Integrable (budgetDensity f i) (timeMeasure a b) :=
  tractionBudgetDensity_integrable p (frequency i) (f.normal_memL2 i) (f.longitudinal_memL2 i)
    (f.transverse_memL2 i)

theorem budgetDensity_nonnegative {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) (r : ℝ) :
    0 ≤ budgetDensity f i r := by
  have μ := p.2.viscosity
  have κ := waveNumber_pos (frequency i)
  unfold budgetDensity tractionBudgetDensity
  positivity

theorem integratedBudget_nonnegative {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) :
    0 ≤ integratedBudget f i := integral_nonneg (budgetDensity_nonnegative f i)

theorem integratedBudget_summable {p : Point} {a b : ℝ} (f : Input p a b) :
    Summable (integratedBudget f) := f.budget_summable

theorem modalLoad_norm_sq_le {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) (r : ℝ) :
    ‖modalLoad f i r‖ ^ 2 ≤ budgetDensity f i r :=
  physicalLoad_norm_sq_le p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i) r

/-- The physical frequency weights are kept literally, including the factor two for n and l. -/
theorem budgetDensity_physical_weights {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) (r : ℝ) :
    budgetDensity f i r =
      (‖f.normal i r‖ ^ 2 + ‖f.longitudinal i r‖ ^ 2) / (2 * p.1.viscosity * waveNumber (frequency i)) +
        ‖f.transverse i r‖ ^ 2 / (p.1.viscosity * waveNumber (frequency i)) := rfl

theorem budget_series {p : Point} {a b : ℝ} (f : Input p a b) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => budgetDensity f i r)) ∧
      Integrable (fun r => ∑' i, budgetDensity f i r) (timeMeasure a b) ∧
      (∫ r, ∑' i, budgetDensity f i r ∂timeMeasure a b) = ∑' i, integratedBudget f i :=
  nonnegative_series (timeMeasure a b) (budgetDensity f) (budgetDensity_integrable f)
    (budgetDensity_nonnegative f) (integratedBudget_summable f)

/-- The admitted channels also give the actual countable velocity-form-dual force energy. -/
theorem modalLoad_energy_series {p : Point} {a b : ℝ} (f : Input p a b) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => ‖modalLoad f i r‖ ^ 2)) ∧
      Integrable (fun r => ∑' i, ‖modalLoad f i r‖ ^ 2) (timeMeasure a b) ∧
      (∫ r, ∑' i, ‖modalLoad f i r‖ ^ 2 ∂timeMeasure a b) =
        ∑' i, ∫ r, ‖modalLoad f i r‖ ^ 2 ∂timeMeasure a b := by
  have integrable (i : Index) := (modalLoad_memL2 f i).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have summed : Summable (fun i => ∫ r, ‖modalLoad f i r‖ ^ 2 ∂timeMeasure a b) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (fun r => sq_nonneg ‖modalLoad f i r‖))
      (fun i => integral_mono (integrable i) (budgetDensity_integrable f i) (modalLoad_norm_sq_le f i))
      (integratedBudget_summable f)
  exact nonnegative_series (timeMeasure a b) (fun i r => ‖modalLoad f i r‖ ^ 2) integrable
    (fun i r => sq_nonneg ‖modalLoad f i r‖) summed

theorem subinterval_budget_summable {p : Point} {a b s t : ℝ} (f : Input p a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    Summable (fun i => ∫ r in s..t, budgetDensity f i r) :=
  Summable.of_nonneg_of_le
    (fun i => interval_integral_nonnegative order (budgetDensity_nonnegative f i))
    (fun i => nonnegative_interval_le (budgetDensity_integrable f i) (budgetDensity_nonnegative f i) hs ht order)
    (integratedBudget_summable f)

def zeroInput (p : Point) (a b : ℝ) : Input p a b where
  normal := fun _ _ => 0
  longitudinal := fun _ _ => 0
  transverse := fun _ _ => 0
  normal_memL2 := fun _ => memLp_const _
  longitudinal_memL2 := fun _ => memLp_const _
  transverse_memL2 := fun _ => memLp_const _
  budget_summable := by simp only [tractionBudgetDensity, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, zero_div, integral_zero]; exact summable_zero

theorem norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have triangle := norm_sub_le x y
  nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

theorem tractionBudgetDensity_sub_le (p : Point) (k : Frequency)
    (n l t n' l' t' : ℝ → PhaseVector) (r : ℝ) :
    tractionBudgetDensity p k (n - n') (l - l') (t - t') r ≤
      2 * tractionBudgetDensity p k n l t r + 2 * tractionBudgetDensity p k n' l' t' r := by
  have μ := p.2.viscosity
  have κ := waveNumber_pos k
  have first := div_le_div_of_nonneg_right
    (add_le_add (norm_sub_sq_le (n r) (n' r)) (norm_sub_sq_le (l r) (l' r)))
    (by positivity : (0 : ℝ) ≤ 2 * p.1.viscosity * waveNumber k)
  have second := div_le_div_of_nonneg_right (norm_sub_sq_le (t r) (t' r))
    (by positivity : (0 : ℝ) ≤ p.1.viscosity * waveNumber k)
  unfold tractionBudgetDensity
  simp only [Pi.sub_apply]
  calc
    _ ≤ _ := add_le_add first second
    _ = _ := by ring

/-- Differences retain the measured physical three-channel weights. -/
def difference {p : Point} {a b : ℝ} (f g : Input p a b) : Input p a b where
  normal := f.normal - g.normal
  longitudinal := f.longitudinal - g.longitudinal
  transverse := f.transverse - g.transverse
  normal_memL2 := fun i => (f.normal_memL2 i).sub (g.normal_memL2 i)
  longitudinal_memL2 := fun i => (f.longitudinal_memL2 i).sub (g.longitudinal_memL2 i)
  transverse_memL2 := fun i => (f.transverse_memL2 i).sub (g.transverse_memL2 i)
  budget_summable := by
    have hsub (i : Index) := tractionBudgetDensity_integrable p (frequency i)
      ((f.normal_memL2 i).sub (g.normal_memL2 i))
      ((f.longitudinal_memL2 i).sub (g.longitudinal_memL2 i))
      ((f.transverse_memL2 i).sub (g.transverse_memL2 i))
    have nonnegative (i : Index) (r : ℝ) :
        0 ≤ tractionBudgetDensity p (frequency i) (f.normal i - g.normal i)
          (f.longitudinal i - g.longitudinal i) (f.transverse i - g.transverse i) r := by
      have μ := p.2.viscosity
      have κ := waveNumber_pos (frequency i)
      unfold tractionBudgetDensity
      positivity
    have bound (i : Index) : (∫ r, tractionBudgetDensity p (frequency i) (f.normal i - g.normal i)
        (f.longitudinal i - g.longitudinal i) (f.transverse i - g.transverse i) r ∂timeMeasure a b) ≤
        2 * integratedBudget f i + 2 * integratedBudget g i := by
      have mono := integral_mono (hsub i)
        (((budgetDensity_integrable f i).const_mul 2).add ((budgetDensity_integrable g i).const_mul 2))
        (tractionBudgetDensity_sub_le p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i)
          (g.normal i) (g.longitudinal i) (g.transverse i))
      simp only [Pi.add_apply] at mono
      rw [integral_add ((budgetDensity_integrable f i).const_mul 2)
        ((budgetDensity_integrable g i).const_mul 2), integral_const_mul, integral_const_mul] at mono
      exact mono
    exact Summable.of_nonneg_of_le (fun i => integral_nonneg (nonnegative i)) bound
      (((integratedBudget_summable f).mul_left 2).add ((integratedBudget_summable g).mul_left 2))

theorem difference_modalLoad {p : Point} {a b : ℝ} (f g : Input p a b) (i : Index) :
    modalLoad (difference f g) i = modalLoad f i - modalLoad g i := by
  funext r
  simp only [modalLoad, difference, physicalLoad, FreeSurfaceModeTraction.tractionLoad,
    Pi.sub_apply, map_sub]
  abel

end
end Navier.Semantics.FreeSurfaceGlobalTraction
