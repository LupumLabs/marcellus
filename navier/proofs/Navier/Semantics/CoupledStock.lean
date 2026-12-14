import Navier.Semantics.ScalarComparison
import Navier.Semantics.FieldSampling

/-! Individual stock errors retain their own dissipative rate secant. -/

namespace Navier.Semantics.CoupledAmount

open Finset AmountComparison

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain]

theorem field_amount_le (q : State cells Grain) :
    amount (fun j => q (.inl j)) ≤ amount q := by
  simp only [amount, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem corrected_field_error (z y : State cells Grain) (r : HybridModel.Field cells)
    (j : Fin cells) :
    |z (.inl j) - y (.inl j)| ≤ |r j| + amount (z - fieldOnly r - y) := by
  have component := single_le_sum (s := univ)
    (fun (p : Index cells Grain) _ => abs_nonneg ((z - fieldOnly r - y : State cells Grain) p))
    (mem_univ (Sum.inl j))
  change |z (.inl j) - r j - y (.inl j)| ≤ amount (z - fieldOnly r - y) at component
  have split : z (.inl j) - y (.inl j) = r j + (z (.inl j) - r j - y (.inl j)) := by ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add le_rfl component)

theorem sampled_field_error (z y : State cells Grain) (r w : HybridModel.Field cells)
    {E : ℝ} (remainder : amount (z - fieldOnly r - y) ≤ E) :
    |FieldSampling.sample w (fun j => z (.inl j) - y (.inl j))| ≤
      |FieldSampling.sample w r| + ‖w‖ * E := by
  have split : FieldSampling.sample w (fun j => z (.inl j) - y (.inl j)) =
      FieldSampling.sample w r +
        FieldSampling.sample w (fun j => (z - fieldOnly r - y : State cells Grain) (.inl j)) := by
    simp only [FieldSampling.sample, Pi.sub_apply, fieldOnly, mul_sub, sum_sub_distrib]
    ring
  rw [split]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  exact (FieldSampling.sample_amount _ _).trans
    (mul_le_mul_of_nonneg_left ((field_amount_le _).trans remainder) (norm_nonneg w))

theorem Tube.stock_forcing {m : Model cells Grain} (tube : Tube m)
    {z y : State cells Grain} (hz : tube.Contains z) (hy : tube.Contains y)
    (r : HybridModel.Field cells) {E : ℝ} (remainder : amount (z - fieldOnly r - y) ≤ E)
    (residual : State cells Grain) (i : Grain) :
    ∃ d f : ℝ, 0 ≤ d ∧
      m.rhs z (.inr i) + residual (.inr i) - m.rhs y (.inr i) =
        -d * (z (.inr i) - y (.inr i)) + f ∧
      |f| ≤ (tube.bound i : ℝ) * m.inverseVolume *
        (|FieldSampling.sample (fun j => m.weight j i) r| + ‖fun j => m.weight j i‖ * E) +
        |residual (.inr i)| := by
  obtain ⟨d, k, hd, hk, rates⟩ := tube.rate_secants hz hy
  refine ⟨d i, k i * FieldSampling.sample (fun j => m.weight j i)
    (fun j => z (.inl j) - y (.inl j)) + residual (.inr i), hd i, ?_, ?_⟩
  · dsimp [Model.rhs, FieldSampling.sample]
    linarith [rates i]
  · apply (abs_add_le _ _).trans
    apply add_le_add _ le_rfl
    rw [abs_mul, abs_of_nonneg (hk i).1]
    exact (mul_le_mul_of_nonneg_right (hk i).2 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (sampled_field_error z y r _ remainder)
        (mul_nonneg (tube.bound _).property m.inverseVolume.property.le))

/-- A stock budget charges bath forcing and its own residual, without a positive stock-growth term. -/
theorem Tube.stock_error_bound {m : Model cells Grain} (tube : Tube m) (i : Grain)
    {z y residual : ℝ → State cells Grain} {r : ℝ → HybridModel.Field cells}
    {B D E : ℝ → ℝ} {a b : ℝ}
    (cz : ContinuousOn (fun t => z t (.inr i)) (Set.Icc a b))
    (cy : ContinuousOn (fun t => y t (.inr i)) (Set.Icc a b))
    (dz : ∀ t ∈ Set.Ico a b, HasDerivWithinAt (fun u => z u (.inr i))
      (m.rhs (z t) (.inr i) + residual t (.inr i)) (Set.Ici t) t)
    (dy : ∀ t ∈ Set.Ico a b, HasDerivWithinAt (fun u => y u (.inr i))
      (m.rhs (y t) (.inr i)) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico a b, tube.Contains (z t) ∧ tube.Contains (y t))
    (remainder : ∀ t ∈ Set.Ico a b, amount (z t - fieldOnly (r t) - y t) ≤ E t)
    (forcing : ∀ t ∈ Set.Ico a b, (tube.bound i : ℝ) * m.inverseVolume *
      (|FieldSampling.sample (fun j => m.weight j i) (r t)| + ‖fun j => m.weight j i‖ * E t) +
      |residual t (.inr i)| ≤ D t)
    (initial : |z a (.inr i) - y a (.inr i)| ≤ B a)
    (budget_continuous : ContinuousOn B (Set.Icc a b))
    (budget_derivative : ∀ t ∈ Set.Ico a b, HasDerivWithinAt B (D t) (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, |z t (.inr i) - y t (.inr i)| ≤ B t := by
  apply ScalarComparison.dissipative_bound (cz.sub cy)
    (fun t ht => (dz t ht).sub (dy t ht)) ?_ initial budget_continuous budget_derivative
  intro t ht
  obtain ⟨d, f, nonneg, equation, bound⟩ :=
    tube.stock_forcing (inside t ht).1 (inside t ht).2 (r t) (remainder t ht) (residual t) i
  exact ⟨d, f, nonneg, equation, bound.trans (forcing t ht)⟩

omit [Fintype Grain] in
theorem stock_endpoint_bound (actual reconstruction reference : State cells Grain) (i : Grain) :
    |actual (.inr i) - reference (.inr i)| ≤
      |reconstruction (.inr i) - reference (.inr i)| +
        |actual (.inr i) - reconstruction (.inr i)| := by
  have split : actual (.inr i) - reference (.inr i) =
      (reconstruction (.inr i) - reference (.inr i)) +
        (actual (.inr i) - reconstruction (.inr i)) := by ring
  rw [split]
  exact abs_add_le _ _

/-- The stock defect has its own differentiable budget; the bath contribution is integrated exactly. -/
theorem Tube.stock_segment_bound {m : Model cells Grain} (tube : Tube m) (i : Grain)
    {z y residual : ℝ → State cells Grain} (r : HybridModel.Field cells)
    {h E initialError : ℝ} {defectBudget defectRate : ℝ → ℝ} (duration : 0 ≤ h)
    (cz : ContinuousOn (fun t => z t (.inr i)) (Set.Icc 0 h))
    (cy : ContinuousOn (fun t => y t (.inr i)) (Set.Icc 0 h))
    (dz : ∀ t ∈ Set.Ico 0 h, HasDerivWithinAt (fun u => z u (.inr i))
      (m.rhs (z t) (.inr i) + residual t (.inr i)) (Set.Ici t) t)
    (dy : ∀ t ∈ Set.Ico 0 h, HasDerivWithinAt (fun u => y u (.inr i))
      (m.rhs (y t) (.inr i)) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico 0 h, tube.Contains (z t) ∧ tube.Contains (y t))
    (remainder : ∀ t ∈ Set.Ico 0 h,
      amount (z t - fieldOnly (FieldSampling.evolve m.transport t r) - y t) ≤ E)
    (defect : ∀ t ∈ Set.Ico 0 h, |residual t (.inr i)| ≤ defectRate t)
    (initial : |z 0 (.inr i) - y 0 (.inr i)| ≤ initialError)
    (budget_zero : defectBudget 0 = 0)
    (budget_continuous : ContinuousOn defectBudget (Set.Icc 0 h))
    (budget_derivative : ∀ t ∈ Set.Ico 0 h,
      HasDerivWithinAt defectBudget (defectRate t) (Set.Ici t) t) :
    |z h (.inr i) - y h (.inr i)| ≤ initialError +
      (tube.bound i : ℝ) * m.inverseVolume *
        (FieldSampling.integralEnvelope m.transport (fun j => m.weight j i) r h +
          h * ‖fun j => m.weight j i‖ * E) + defectBudget h := by
  let w := fun j => m.weight j i
  let k : ℝ := tube.bound i * m.inverseVolume
  let B t := initialError + k *
    (FieldSampling.accumulated m.transport w r t + t * ‖w‖ * E) + defectBudget t
  let D t := k * (|FieldSampling.sample w (FieldSampling.evolve m.transport t r)| + ‖w‖ * E) +
    defectRate t
  have bound := tube.stock_error_bound i (B := B) (D := D)
    cz cy dz dy inside remainder (fun t ht => add_le_add le_rfl (defect t ht))
    (by simpa [B, FieldSampling.accumulated, budget_zero] using initial) ?_ ?_
  · have sampled := FieldSampling.sample_integral_bound m.transport
      (fun j => m.weight_nonneg j i) (m.weight_sum i) r duration
    exact (bound h ⟨duration, le_rfl⟩).trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add sampled le_rfl)
        (mul_nonneg (tube.bound _).property m.inverseVolume.property.le))) le_rfl)
  · have accumulated := (FieldSampling.accumulated_continuous m.transport w r).continuousOn
      (s := Set.Icc 0 h)
    exact (continuousOn_const.add ((accumulated.add
      ((continuousOn_id.mul_const ‖w‖).mul_const E)).const_mul k)).add budget_continuous
  · intro t ht
    have accumulated := (FieldSampling.accumulated_derivative m.transport w r t).hasDerivWithinAt
      (s := Set.Ici t)
    have linear := ((hasDerivWithinAt_id t (Set.Ici t)).mul_const ‖w‖).mul_const E
    convert (((accumulated.add linear).const_mul k).const_add initialError).add
      (budget_derivative t ht) using 1 <;> first | rfl | simp [D]

/-- The complete endpoint budget remains an independent cap on each stock coordinate. -/
theorem stock_endpoint_budget (actual reconstruction reference : State cells Grain)
    (r : HybridModel.Field cells) (i : Grain) {B E : ℝ}
    (stock : |reconstruction (.inr i) - reference (.inr i)| ≤ B)
    (joint : amount (actual - fieldOnly r - reference) ≤ E) :
    |actual (.inr i) - reference (.inr i)| ≤
      min (B + |actual (.inr i) - reconstruction (.inr i)|) E :=
  le_min ((stock_endpoint_bound actual reconstruction reference i).trans (add_le_add stock le_rfl))
    ((corrected_stock_error actual reference r i).trans joint)

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.corrected_field_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.corrected_field_error

/-- info: 'Navier.Semantics.CoupledAmount.sampled_field_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.sampled_field_error

/-- info: 'Navier.Semantics.CoupledAmount.Tube.stock_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.stock_forcing

/-- info: 'Navier.Semantics.CoupledAmount.Tube.stock_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.stock_error_bound

/-- info: 'Navier.Semantics.CoupledAmount.Tube.stock_segment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.stock_segment_bound

/-- info: 'Navier.Semantics.CoupledAmount.stock_endpoint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.stock_endpoint_bound

/-- info: 'Navier.Semantics.CoupledAmount.stock_endpoint_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.stock_endpoint_budget
