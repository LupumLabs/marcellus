import Navier.Semantics.CoupledCorrection

/-! The reset commutator and the interval between two reset clocks. -/

namespace Navier.Semantics.CoupledAmount

open Finset AmountComparison
open scoped NNReal

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain] [DecidableEq Grain]

def Model.without (m : Model cells Grain) (removed : Grain) :
    Model cells {i : Grain // i ≠ removed} where
  transport := m.transport
  weight j i := m.weight j i.val
  weight_nonneg j i := m.weight_nonneg j i.val
  weight_sum i := m.weight_sum i.val
  inverseVolume := m.inverseVolume
  saturation := m.saturation
  conductance i := m.conductance i.val

def Tube.without {m : Model cells Grain} (tube : Tube m) (removed : Grain) :
    Tube (m.without removed) where
  stocks i := tube.stocks i.val
  bound i := tube.bound i.val
  nonneg i := tube.nonneg i.val
  bounded i := tube.bounded i.val
  monotone i := tube.monotone i.val
  dominance j l different := by
    have original := tube.dominance j l different
    rw [Fintype.sum_eq_add_sum_subtype_ne _ removed] at original
    have nonneg : 0 ≤ m.weight j removed * (tube.bound removed : ℝ) *
        m.inverseVolume * m.weight l removed :=
      mul_nonneg (mul_nonneg (mul_nonneg (m.weight_nonneg _ _) (tube.bound _).property)
        m.inverseVolume.property.le) (m.weight_nonneg _ _)
    change (∑ i : {i : Grain // i ≠ removed},
      m.weight j i.val * (tube.bound i.val : ℝ) * m.inverseVolume * m.weight l i.val) ≤
      HybridModel.generator cells m.transport (Pi.single l 1) j
    linarith

theorem Tube.contains_reset {m : Model cells Grain} (tube : Tube m) (removed : Grain)
    {x : State cells Grain} (inside : tube.Contains x) :
    (tube.without removed).Contains (m.reset removed x) :=
  fun i => inside i.val

omit [DecidableEq Grain] in
theorem Model.reset_continuous (m : Model cells Grain) (removed : Grain)
    {x : ℝ → State cells Grain} {domain : Set ℝ}
    (continuous : ∀ p, ContinuousOn (fun t => x t p) domain) :
    ∀ p, ContinuousOn (fun t => m.reset removed (x t) p) domain := by
  intro p
  cases p with
  | inl j => exact (continuous (.inl j)).add ((continuous (.inr removed)).const_mul _)
  | inr i => exact continuous (.inr i.val)

omit [DecidableEq Grain] in
theorem Model.reset_derivative (m : Model cells Grain) (removed : Grain)
    {x : ℝ → State cells Grain} {v : State cells Grain} {domain : Set ℝ} {t : ℝ}
    (derivative : ∀ p, HasDerivWithinAt (fun u => x u p) (v p) domain t) :
    ∀ p, HasDerivWithinAt (fun u => m.reset removed (x u) p)
      (m.reset removed v p) domain t := by
  intro p
  cases p with
  | inl j => exact (derivative (.inl j)).add ((derivative (.inr removed)).const_mul _)
  | inr i => exact derivative (.inr i.val)

theorem Model.reset_rhs (m : Model cells Grain) (removed : Grain) (x : State cells Grain) :
    m.reset removed (m.rhs x) =
      fieldOnly (HybridModel.generator cells m.transport (fun j => x (.inl j))) +
        (m.without removed).exchange (fun i => m.rate x i.val) := by
  ext (j | i)
  · simp only [Model.reset, Model.rhs, Pi.add_apply, fieldOnly, Model.exchange, Model.without]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ removed]
    ring
  · simp [Model.reset, Model.rhs, fieldOnly, Model.exchange]

def Model.resetCommutator (m : Model cells Grain) (removed : Grain) (x : State cells Grain) :
    State cells {i : Grain // i ≠ removed} :=
  m.reset removed (m.rhs x) - (m.without removed).rhs (m.reset removed x)

theorem Model.reset_commutator_identity (m : Model cells Grain) (removed : Grain)
    (x : State cells Grain) :
    m.resetCommutator removed x =
      fieldOnly (-x (.inr removed) •
        HybridModel.generator cells m.transport (fun j => m.weight j removed)) +
      (m.without removed).exchange (fun i =>
        m.rate x i.val - (m.without removed).rate (m.reset removed x) i) := by
  rw [Model.resetCommutator, m.reset_rhs]
  ext (j | i)
  · have field : (fun l => m.reset removed x (.inl l)) =
        (fun l => x (.inl l)) + x (.inr removed) • (fun l => m.weight l removed) := by
      ext l
      simp [Model.reset, mul_comm]
    change _ - (HybridModel.generator cells m.transport (fun l => m.reset removed x (.inl l)) j +
      ∑ i : {i : Grain // i ≠ removed}, m.weight j i.val *
        (m.without removed).rate (m.reset removed x) i) = _
    rw [field, map_add, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fieldOnly,
      Model.exchange, Model.without, mul_sub, sum_sub_distrib]
    ring
  · simp [fieldOnly, Model.rhs, Model.exchange]
    ring

theorem Tube.reset_rate_difference_bound {m : Model cells Grain} (tube : Tube m)
    (removed : Grain) {x : State cells Grain} (inside : tube.Contains x)
    (i : {i : Grain // i ≠ removed}) :
    |m.rate x i.val - (m.without removed).rate (m.reset removed x) i| ≤
      (tube.bound i.val : ℝ) * m.inverseVolume * |x (.inr removed)| *
        ∑ j, m.weight j i.val * m.weight j removed := by
  let deposited := x + fieldOnly (fun j => m.weight j removed * x (.inr removed))
  have stocks (k : Grain) : x (.inr k) = deposited (.inr k) := by simp [deposited, fieldOnly]
  have admissible : tube.Contains deposited := by
    intro k
    rw [← stocks]
    exact inside k
  have rate : m.rate deposited i.val = (m.without removed).rate (m.reset removed x) i := by
    simp [Model.rate, Model.sample, Model.without, Model.reset, deposited, fieldOnly]
  have sample : (∑ j, m.weight j i.val * (x (.inl j) - deposited (.inl j))) =
      -x (.inr removed) * ∑ j, m.weight j i.val * m.weight j removed := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp [deposited, fieldOnly]
    ring
  have nonneg : 0 ≤ ∑ j, m.weight j i.val * m.weight j removed :=
    sum_nonneg fun j _ => mul_nonneg (m.weight_nonneg j i.val) (m.weight_nonneg j removed)
  have bound := tube.rate_same_stock_bound inside admissible stocks i.val
  rw [rate, sample, abs_mul, abs_neg, abs_of_nonneg nonneg] at bound
  simpa only [mul_assoc] using bound

def Tube.resetSensitivity {m : Model cells Grain} (tube : Tube m) (removed : Grain) : ℝ :=
  amount (HybridModel.generator cells m.transport (fun j => m.weight j removed)) +
    2 * ∑ i : {i : Grain // i ≠ removed}, (tube.bound i.val : ℝ) * m.inverseVolume *
      ∑ j, m.weight j i.val * m.weight j removed

theorem Tube.reset_sensitivity_nonneg {m : Model cells Grain} (tube : Tube m)
    (removed : Grain) : 0 ≤ tube.resetSensitivity removed := by
  apply add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (tube.bound _).property m.inverseVolume.property.le)
    (sum_nonneg fun j _ => mul_nonneg (m.weight_nonneg _ _) (m.weight_nonneg _ _))

/-- The removed rate cancels. Diffusion of its deposit and survivor feedback remain. -/
theorem Tube.reset_commutator_bound {m : Model cells Grain} (tube : Tube m)
    (removed : Grain) {x : State cells Grain} (inside : tube.Contains x) :
    amount (m.resetCommutator removed x) ≤ |x (.inr removed)| * tube.resetSensitivity removed := by
  rw [m.reset_commutator_identity]
  apply (amount_add _ _).trans
  rw [fieldOnly_amount, amount_smul, abs_neg]
  apply (add_le_add le_rfl ((m.without removed).exchange_amount _)).trans
  have rates : amount (fun i : {i : Grain // i ≠ removed} =>
      m.rate x i.val - (m.without removed).rate (m.reset removed x) i) ≤
      |x (.inr removed)| * ∑ i : {i : Grain // i ≠ removed},
        (tube.bound i.val : ℝ) * m.inverseVolume * ∑ j, m.weight j i.val * m.weight j removed := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact (tube.reset_rate_difference_bound removed inside i).trans_eq (by ring)
  have scaled := mul_le_mul_of_nonneg_left rates (by norm_num : (0 : ℝ) ≤ 2)
  dsimp [Tube.resetSensitivity]
  nlinarith

/-- Compare an early reset trajectory with resetting the full trajectory later.
Both paths must exist throughout the clock window with their declared stock tubes. -/
theorem Tube.reset_clock_bound {m : Model cells Grain} (tube : Tube m) (removed : Grain)
    {x : ℝ → State cells Grain} {y : ℝ → State cells {i : Grain // i ≠ removed}}
    {a b initialError : ℝ} (stockCap : ℝ≥0)
    (cx : ∀ p, ContinuousOn (fun t => x t p) (Set.Icc a b))
    (cy : ∀ p, ContinuousOn (fun t => y t p) (Set.Icc a b))
    (dx : ∀ t ∈ Set.Ico a b, ∀ p, HasDerivWithinAt (fun u => x u p)
      (m.rhs (x t) p) (Set.Ici t) t)
    (dy : ∀ t ∈ Set.Ico a b, ∀ p, HasDerivWithinAt (fun u => y u p)
      ((m.without removed).rhs (y t) p) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico a b,
      tube.Contains (x t) ∧ (tube.without removed).Contains (y t))
    (stock : ∀ t ∈ Set.Ico a b, |x t (.inr removed)| ≤ stockCap)
    (initial : amount (m.reset removed (x a) - y a) ≤ initialError) :
    ∀ t ∈ Set.Icc a b, amount (m.reset removed (x t) - y t) ≤
      initialError + stockCap * tube.resetSensitivity removed * (t - a) := by
  apply (tube.without removed).error_bound
    (residual := fun t => m.resetCommutator removed (x t))
    (D := fun _ => stockCap * tube.resetSensitivity removed)
    (m.reset_continuous removed cx) cy ?_ dy ?_ ?_ (by simpa using initial) ?_ ?_
  · intro t ht p
    convert m.reset_derivative removed (dx t ht) p using 1
    simp [Model.resetCommutator]
  · intro t ht
    exact ⟨tube.contains_reset removed (inside t ht).1, (inside t ht).2⟩
  · intro t ht
    exact (tube.reset_commutator_bound removed (inside t ht).1).trans
      (mul_le_mul_of_nonneg_right (stock t ht) (tube.reset_sensitivity_nonneg removed))
  · fun_prop
  · intro t _
    simpa using (((hasDerivWithinAt_id t (Set.Ici t)).sub_const a).const_mul
      ((stockCap : ℝ) * tube.resetSensitivity removed)).const_add initialError

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.Tube.without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.without

/-- info: 'Navier.Semantics.CoupledAmount.Model.reset_commutator_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.reset_commutator_identity

/-- info: 'Navier.Semantics.CoupledAmount.Tube.reset_rate_difference_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.reset_rate_difference_bound

/-- info: 'Navier.Semantics.CoupledAmount.Tube.reset_commutator_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.reset_commutator_bound

/-- info: 'Navier.Semantics.CoupledAmount.Tube.reset_clock_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.reset_clock_bound
