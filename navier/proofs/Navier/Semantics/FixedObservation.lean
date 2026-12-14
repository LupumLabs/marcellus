import Navier.Semantics.FixedDiffusion

/-! Positive-volume observations of the same fixed diffusion inventory. -/

namespace Navier.Semantics.FixedDiffusion

open Finset
open scoped NNReal

noncomputable section

/-- Cell intersections belong to this model; their sum is the physical window volume. -/
structure Window {cells faces : ℕ} (m : Model cells faces) where
  volume : Fin cells → ℝ≥0
  contained : ∀ i, (volume i : ℝ) ≤ m.volume i
  positive : 0 < ∑ i, (volume i : ℝ)

namespace Window

variable {cells faces : ℕ} {m : Model cells faces} (w : Window m)

def amount (c : Fin cells → ℝ) : ℝ := ∑ i, (w.volume i : ℝ) * c i

def mean (c : Fin cells → ℝ) : ℝ := w.amount c / ∑ i, (w.volume i : ℝ)

theorem mean_constant (value : ℝ) : w.mean (fun _ => value) = value := by
  unfold mean amount
  rw [← sum_mul, mul_div_cancel_left₀ _ (ne_of_gt w.positive)]

theorem amount_monotone {c d : Fin cells → ℝ} (order : ∀ i, c i ≤ d i) :
    w.amount c ≤ w.amount d := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (order i) (w.volume i).property

theorem mean_monotone {c d : Fin cells → ℝ} (order : ∀ i, c i ≤ d i) :
    w.mean c ≤ w.mean d :=
  div_le_div_of_nonneg_right (w.amount_monotone order) (le_of_lt w.positive)

theorem mean_range {c : Fin cells → ℝ} {lower upper : ℝ}
    (range : ∀ i, lower ≤ c i ∧ c i ≤ upper) :
    lower ≤ w.mean c ∧ w.mean c ≤ upper := by
  constructor
  · simpa only [w.mean_constant] using w.mean_monotone (fun i => (range i).1)
  · simpa only [w.mean_constant] using w.mean_monotone (fun i => (range i).2)

theorem mean_sub (c d : Fin cells → ℝ) :
    w.mean (fun i => c i - d i) = w.mean c - w.mean d := by
  simp [mean, amount, mul_sub, sum_sub_distrib, sub_div]

theorem mean_error {c d : Fin cells → ℝ} {error : ℝ}
    (bound : ∀ i, |c i - d i| ≤ error) : |w.mean c - w.mean d| ≤ error := by
  rw [← w.mean_sub]
  exact abs_le.mpr (w.mean_range (fun i => abs_le.mp (bound i)))

theorem amount_le_inventory {c : Fin cells → ℝ} (nonnegative : ∀ i, 0 ≤ c i) :
    w.amount c ≤ ∑ i, (m.volume i : ℝ) * c i := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (w.contained i) (nonnegative i)

theorem partition_amount {parts : ℕ} (windows : Fin parts → Window m)
    (partition : ∀ i, ∑ j, ((windows j).volume i : ℝ) = m.volume i)
    (c : Fin cells → ℝ) :
    ∑ j, (windows j).amount c = ∑ i, (m.volume i : ℝ) * c i := by
  simp only [amount]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, partition]

theorem partition_implicit_ledger {parts : ℕ} (windows : Fin parts → Window m)
    (partition : ∀ i, ∑ j, ((windows j).volume i : ℝ) = m.volume i)
    {dt saturation : ℝ} {old next : Fin cells → ℝ}
    (step : m.ImplicitStep dt saturation old next) :
    (∑ j, (windows j).amount next) - (∑ j, (windows j).amount old) =
      dt * m.release saturation next := by
  rw [partition_amount windows partition next, partition_amount windows partition old,
    ← sum_sub_distrib]
  simpa only [mul_sub] using m.implicit_ledger step

end Window
end
end Navier.Semantics.FixedDiffusion

/-- info: 'Navier.Semantics.FixedDiffusion.Window.mean_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.mean_constant

/-- info: 'Navier.Semantics.FixedDiffusion.Window.amount_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.amount_monotone

/-- info: 'Navier.Semantics.FixedDiffusion.Window.mean_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.mean_monotone

/-- info: 'Navier.Semantics.FixedDiffusion.Window.mean_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.mean_range

/-- info: 'Navier.Semantics.FixedDiffusion.Window.mean_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.mean_sub

/-- info: 'Navier.Semantics.FixedDiffusion.Window.mean_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.mean_error

/-- info: 'Navier.Semantics.FixedDiffusion.Window.amount_le_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.amount_le_inventory

/-- info: 'Navier.Semantics.FixedDiffusion.Window.partition_amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.partition_amount

/-- info: 'Navier.Semantics.FixedDiffusion.Window.partition_implicit_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.Window.partition_implicit_ledger
