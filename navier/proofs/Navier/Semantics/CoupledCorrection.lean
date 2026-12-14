import Navier.Semantics.CoupledAmount

/-! Signed field correction, nonlinear feedback and actual endpoint jumps. -/

namespace Navier.Semantics.CoupledAmount

open Finset AmountComparison
open scoped NNReal

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain]

def fieldOnly (r : HybridModel.Field cells) : State cells Grain
  | .inl j => r j
  | .inr _ => 0

def stockOnly (s : Grain → ℝ) : State cells Grain
  | .inl _ => 0
  | .inr i => s i

theorem fieldOnly_amount (r : HybridModel.Field cells) :
    amount (fieldOnly r : State cells Grain) = amount r := by
  simp [amount, Fintype.sum_sum_type, fieldOnly]

theorem stockOnly_amount (s : Grain → ℝ) :
    amount (stockOnly s : State cells Grain) = amount s := by
  simp [amount, Fintype.sum_sum_type, stockOnly]

theorem Tube.contains_corrected {m : Model cells Grain} (tube : Tube m)
    (z : State cells Grain) (r : HybridModel.Field cells) :
    tube.Contains (z - fieldOnly r) ↔ tube.Contains z := by
  simp [Tube.Contains, fieldOnly]

def Model.exchange (m : Model cells Grain) (rates : Grain → ℝ) : State cells Grain
  | .inl j => ∑ i, m.weight j i * rates i
  | .inr i => -rates i

theorem Model.exchange_amount (m : Model cells Grain) (rates : Grain → ℝ) :
    amount (m.exchange rates) ≤ 2 * amount rates := by
  have field : (∑ j, |∑ i, m.weight j i * rates i|) ≤ amount rates := by
    calc
      _ ≤ ∑ j, ∑ i, |m.weight j i * rates i| :=
        sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
      _ = _ := by
        simp_rw [abs_mul, abs_of_nonneg (m.weight_nonneg _ _)]
        rw [sum_comm]
        simp_rw [← sum_mul, m.weight_sum, one_mul]
        rfl
  simp only [amount, Fintype.sum_sum_type, Model.exchange, abs_neg]
  dsimp [amount] at field
  linarith

theorem Tube.rate_same_stock_bound {m : Model cells Grain} (tube : Tube m)
    {x y : State cells Grain} (hx : tube.Contains x) (hy : tube.Contains y)
    (stocks : ∀ i, x (.inr i) = y (.inr i)) (i : Grain) :
    |m.rate x i - m.rate y i| ≤ tube.bound i * m.inverseVolume *
      |∑ j, m.weight j i * (x (.inl j) - y (.inl j))| := by
  obtain ⟨d, k, _, hk, rates⟩ := tube.rate_secants hx hy
  rw [rates, stocks, sub_self, mul_zero, zero_sub, abs_neg,
    abs_mul, abs_of_nonneg (hk i).1]
  exact mul_le_mul_of_nonneg_right (hk i).2 (abs_nonneg _)

def Model.feedback (m : Model cells Grain) (z : State cells Grain)
    (r : HybridModel.Field cells) : State cells Grain :=
  m.exchange (fun i => m.rate z i - m.rate (z - fieldOnly r) i)

theorem Model.corrected_rhs (m : Model cells Grain) (z : State cells Grain)
    (r : HybridModel.Field cells) :
    m.rhs z - fieldOnly (HybridModel.generator cells m.transport r) =
      m.rhs (z - fieldOnly r) + m.feedback z r := by
  ext (j | i)
  · simp only [Pi.sub_apply, Pi.add_apply, Model.rhs, fieldOnly, Model.feedback,
      Model.exchange]
    rw [show (fun l => z (.inl l) - r l) = (fun l => z (.inl l)) - r from rfl,
      map_sub]
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    ring
  · simp [Model.rhs, Model.feedback, Model.exchange, fieldOnly]
    ring

/-- Sampling controls feedback even when the corrected field has negative cells. -/
theorem Tube.feedback_bound {m : Model cells Grain} (tube : Tube m)
    {z : State cells Grain} (inside : tube.Contains z) (r : HybridModel.Field cells) :
    amount (m.feedback z r) ≤
      2 * ∑ i, (tube.bound i : ℝ) * m.inverseVolume * |∑ j, m.weight j i * r j| := by
  apply (m.exchange_amount _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  simpa only [Pi.sub_apply, fieldOnly, sub_sub_cancel] using
    tube.rate_same_stock_bound inside ((tube.contains_corrected z r).mpr inside)
      (fun _ => by simp [fieldOnly]) i

/-- Subtracting the linear field correction leaves a coupled nonlinear defect. -/
theorem Tube.corrected_error_bound [DecidableEq Grain] {m : Model cells Grain} (tube : Tube m)
    {z y residual : ℝ → State cells Grain} {r : ℝ → HybridModel.Field cells}
    {B D : ℝ → ℝ} {a b : ℝ}
    (cz : ∀ p, ContinuousOn (fun t => z t p) (Set.Icc a b))
    (cy : ∀ p, ContinuousOn (fun t => y t p) (Set.Icc a b))
    (cr : ∀ j, ContinuousOn (fun t => r t j) (Set.Icc a b))
    (dz : ∀ t ∈ Set.Ico a b, ∀ p, HasDerivWithinAt (fun u => z u p)
      (m.rhs (z t) p + residual t p) (Set.Ici t) t)
    (dy : ∀ t ∈ Set.Ico a b, ∀ p, HasDerivWithinAt (fun u => y u p)
      (m.rhs (y t) p) (Set.Ici t) t)
    (dr : ∀ t ∈ Set.Ico a b, ∀ j, HasDerivWithinAt (fun u => r u j)
      (HybridModel.generator cells m.transport (r t) j) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico a b, tube.Contains (z t) ∧ tube.Contains (y t))
    (defect : ∀ t ∈ Set.Ico a b, amount (residual t) +
      2 * ∑ i, (tube.bound i : ℝ) * m.inverseVolume *
        |∑ j, m.weight j i * r t j| ≤ D t)
    (initial : amount (z a - fieldOnly (r a) - y a) ≤ B a)
    (budget_continuous : ContinuousOn B (Set.Icc a b))
    (budget_derivative : ∀ t ∈ Set.Ico a b, HasDerivWithinAt B (D t) (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, amount (z t - fieldOnly (r t) - y t) ≤ B t := by
  have correction_continuous (p : Index cells Grain) :
      ContinuousOn (fun t => fieldOnly (r t) p) (Set.Icc a b) := by
    cases p with
    | inl j => exact cr j
    | inr _ => exact continuousOn_const
  have correction_derivative (t : ℝ) (ht : t ∈ Set.Ico a b) (p : Index cells Grain) :
      HasDerivWithinAt (fun u => fieldOnly (r u) p)
        (fieldOnly (HybridModel.generator cells m.transport (r t)) p) (Set.Ici t) t := by
    cases p with
    | inl j => exact dr t ht j
    | inr _ => exact hasDerivWithinAt_const _ _ _
  apply tube.error_bound (residual := fun t => residual t + m.feedback (z t) (r t))
    (fun p => (cz p).sub (correction_continuous p)) cy ?_ dy ?_ ?_
    initial budget_continuous budget_derivative
  · intro t ht p
    convert (dz t ht p).sub (correction_derivative t ht p) using 1 <;> try rfl
    have identity := congrFun (m.corrected_rhs (z t) (r t)) p
    change m.rhs (z t - fieldOnly (r t)) p +
      (residual t p + m.feedback (z t) (r t) p) =
      m.rhs (z t) p + residual t p -
        fieldOnly (HybridModel.generator cells m.transport (r t)) p
    dsimp only [Pi.sub_apply, Pi.add_apply] at identity
    linarith
  · intro t ht
    exact ⟨(tube.contains_corrected _ _).mpr (inside t ht).1, (inside t ht).2⟩
  · intro t ht
    exact (amount_add _ _).trans ((add_le_add le_rfl
      (tube.feedback_bound (inside t ht).1 _)).trans (defect t ht))

theorem corrected_amount_error (z y : State cells Grain) (r : HybridModel.Field cells) :
    amount (z - y) ≤ amount r + amount (z - fieldOnly r - y) := by
  have split : z - y = fieldOnly r + (z - fieldOnly r - y) := by abel
  rw [split]
  exact (amount_add _ _).trans_eq (by rw [fieldOnly_amount])

theorem corrected_stock_error (z y : State cells Grain) (r : HybridModel.Field cells)
    (i : Grain) : |z (.inr i) - y (.inr i)| ≤ amount (z - fieldOnly r - y) := by
  have bound :=
    single_le_sum (s := univ)
      (fun (p : Index cells Grain) _ => abs_nonneg ((z - fieldOnly r - y : State cells Grain) p))
      (mem_univ (Sum.inr i))
  change |z (.inr i) - 0 - y (.inr i)| ≤ amount (z - fieldOnly r - y) at bound
  simpa only [sub_zero] using bound

/-- The actual field jump enters the signed correction; only stock jumps enter the remainder. -/
theorem corrected_endpoint_bound (actual z y : State cells Grain)
    (r : HybridModel.Field cells) :
    amount (actual - fieldOnly (r + fun j => actual (.inl j) - z (.inl j)) - y) ≤
      amount (z - fieldOnly r - y) + amount (fun i => actual (.inr i) - z (.inr i)) := by
  have split : actual - fieldOnly (r + fun j => actual (.inl j) - z (.inl j)) - y =
      (z - fieldOnly r - y) + stockOnly (fun i => actual (.inr i) - z (.inr i)) := by
    ext (j | i) <;> simp [fieldOnly, stockOnly]
    ring
  rw [split]
  exact (amount_add _ _).trans_eq (by rw [stockOnly_amount])

theorem Model.reset_corrected (m : Model cells Grain) (removed : Grain)
    (z : State cells Grain) (r : HybridModel.Field cells) :
    m.reset removed (z - fieldOnly r) = m.reset removed z - fieldOnly r := by
  ext (j | i) <;> simp [Model.reset, fieldOnly]
  ring

/-- The signed field correction survives reset; every rounded destination residual is charged. -/
theorem Model.reset_corrected_error_bound [DecidableEq Grain]
    (m : Model cells Grain) (removed : Grain)
    (z y : State cells Grain) (r : HybridModel.Field cells)
    (actual : State cells {i : Grain // i ≠ removed}) :
    amount (actual - fieldOnly r - m.reset removed y) ≤
      amount (z - fieldOnly r - y) + amount (actual - m.reset removed z) := by
  have bound := m.reset_error_bound removed (z - fieldOnly r) y (actual - fieldOnly r)
  rw [m.reset_corrected] at bound
  have residual : actual - fieldOnly r - (m.reset removed z - fieldOnly r) =
      actual - m.reset removed z := by abel
  rwa [residual] at bound

theorem field_flow_amount (transport : HybridModel.Coefficients) (duration : ℝ≥0)
    (r : HybridModel.Field cells) :
    amount (HybridModel.flow cells transport duration r) ≤ amount r :=
  positive_contracts _ (HybridModel.flow_nonnegative cells transport duration)
    (HybridModel.flow_mass cells transport duration) r

theorem field_exponential_derivative (transport : HybridModel.Coefficients)
    (initial : HybridModel.Field cells) (t : ℝ) (j : Fin cells) :
    HasDerivAt (fun u => NormedSpace.exp (u • HybridModel.generator cells transport) initial j)
      (HybridModel.generator cells transport
        (NormedSpace.exp (t • HybridModel.generator cells transport) initial) j) t := by
  let evaluation : (HybridModel.Field cells →L[ℝ] HybridModel.Field cells) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ (HybridModel.Field cells) initial)
  have chain := evaluation.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (HybridModel.generator cells transport) t)
  exact chain.congr_deriv (by
    simp only [evaluation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.proj_apply, mul_apply_eq_comp])

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.Model.exchange_amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.exchange_amount

/-- info: 'Navier.Semantics.CoupledAmount.Tube.rate_same_stock_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.rate_same_stock_bound

/-- info: 'Navier.Semantics.CoupledAmount.Model.corrected_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.corrected_rhs

/-- info: 'Navier.Semantics.CoupledAmount.Tube.feedback_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.feedback_bound

/-- info: 'Navier.Semantics.CoupledAmount.Tube.corrected_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.corrected_error_bound

/-- info: 'Navier.Semantics.CoupledAmount.corrected_amount_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.corrected_amount_error

/-- info: 'Navier.Semantics.CoupledAmount.corrected_stock_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.corrected_stock_error

/-- info: 'Navier.Semantics.CoupledAmount.corrected_endpoint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.corrected_endpoint_bound

/-- info: 'Navier.Semantics.CoupledAmount.Model.reset_corrected_error_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.reset_corrected_error_bound

/-- info: 'Navier.Semantics.CoupledAmount.field_flow_amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.field_flow_amount

/-- info: 'Navier.Semantics.CoupledAmount.field_exponential_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.field_exponential_derivative
