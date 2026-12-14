import Minerva.Petri.Relaxation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! One-norm comparison for finite conservative amount dynamics. -/

namespace Navier.Semantics.AmountComparison

open Finset Filter Set
open scoped Topology

noncomputable section

variable {P : Type*} [Fintype P]

def amount (q : P → ℝ) : ℝ := ∑ i, |q i|

theorem amount_add (q r : P → ℝ) : amount (q + r) ≤ amount q + amount r := by
  simpa [amount, sum_add_distrib] using
    sum_le_sum (s := univ) (fun i _ => abs_add_le (q i) (r i))

theorem amount_smul (h : ℝ) (q : P → ℝ) : amount (h • q) = |h| * amount q := by
  simp [amount, abs_mul, mul_sum]

theorem endpoint_error (actual reconstruction reference : P → ℝ) :
    amount (actual - reference) ≤ amount (reconstruction - reference) +
      amount (actual - reconstruction) := by
  have split : actual - reference = (reconstruction - reference) +
      (actual - reconstruction) := by abel
  rw [split]
  exact amount_add _ _

theorem positive_contracts (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (positive : ∀ q, (∀ i, 0 ≤ q i) → ∀ i, 0 ≤ operator q i)
    (mass : ∀ q, ∑ i, operator q i = ∑ i, q i) (q : P → ℝ) :
    amount (operator q) ≤ amount q := by
  have upper := positive ((fun i => |q i|) - q) (fun i => sub_nonneg.mpr (le_abs_self _))
  have lower := positive ((fun i => |q i|) + q) (fun i => by
    change 0 ≤ |q i| + q i; linarith [neg_le_abs (q i)])
  have bound (i : P) : |operator q i| ≤ operator (fun j => |q j|) i := by
    have up := upper i
    have lo := lower i
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply] at up lo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (sum_le_sum (fun i _ => bound i)).trans_eq (mass _)

section Operators

variable [DecidableEq P]

private theorem positive_of_entries (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (entries : ∀ i j, 0 ≤ operator (Pi.single j 1) i)
    (q : P → ℝ) (hq : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ operator q i := by
  intro i
  conv => rhs; rw [← univ_sum_single q]
  rw [map_sum, Finset.sum_apply]
  apply sum_nonneg
  intro j _
  have basis : Pi.single j (q j) = q j • (Pi.single j 1 : P → ℝ) := by
    ext p; by_cases h : p = j <;> simp [h]
  rw [basis, map_smul]
  exact mul_nonneg (hq j) (entries i j)

/-- A conservative Metzler operator contracts the one-norm for small Euler increments.
The increment is used only to prove the directional inequality, not as a solver. -/
theorem euler_contracts (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (metzler : Minerva.Petri.Metzler operator) (mass : ∀ q, ∑ i, operator q i = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ → ∀ q,
      amount (q + h • operator q) ≤ amount q := by
  let outgoing := ∑ i, |operator (Pi.single i 1) i|
  have nonneg : 0 ≤ outgoing := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 / (1 + outgoing), by positivity, ?_⟩
  intro h hh small q
  let step : (P → ℝ) →L[ℝ] (P → ℝ) := 1 + h • operator
  have entries : ∀ i j, 0 ≤ step (Pi.single j 1) i := by
    intro i j
    change 0 ≤ (Pi.single j 1 : P → ℝ) i + h * operator (Pi.single j 1) i
    by_cases same : i = j
    · subst j
      rw [Pi.single_eq_same]
      have diagonal : |operator (Pi.single i 1) i| ≤ outgoing :=
        single_le_sum (fun j _ => abs_nonneg (operator (Pi.single j 1) j)) (mem_univ i)
      have cap : h * (1 + outgoing) ≤ 1 := (le_div_iff₀ (by positivity)).mp small
      have floor := mul_le_mul_of_nonneg_left (neg_abs_le (operator (Pi.single i 1) i)) hh
      have total := mul_le_mul_of_nonneg_left diagonal hh
      nlinarith
    · simp only [Pi.single_eq_of_ne same, zero_add]
      exact mul_nonneg hh (metzler i j same)
  have preserves (r : P → ℝ) : ∑ i, step r i = ∑ i, r i := by
    change (∑ i, (r i + h * operator r i)) = _
    rw [sum_add_distrib, ← mul_sum, mass, mul_zero, add_zero]
  exact positive_contracts step (positive_of_entries step entries) preserves q

end Operators

/-- The first-order remainder transfers the directional inequality to the actual
path, including coordinates whose error is zero. -/
theorem right_slope {e : ℝ → P → ℝ} {v : P → ℝ} {t d : ℝ}
    (derivative : ∀ i, HasDerivWithinAt (fun z => e z i) (v i) (Ici t) t)
    (direction : ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ →
      amount (e t + h • v) ≤ amount (e t) + h * d)
    {r : ℝ} (hr : d < r) :
    ∀ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (amount (e z) - amount (e t)) < r := by
  let remainder z i := (z - t)⁻¹ * (e z i - e t i) - v i
  have slopes (i : P) : Tendsto (slope (fun z => e z i) t) (𝓝[>] t) (𝓝 (v i)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
      ((derivative i).mono Ioi_subset_Ici_self)
  have vanishes : Tendsto (fun z => amount (remainder z)) (𝓝[>] t) (𝓝 0) := by
    simpa [amount, remainder, slope_def_field, div_eq_mul_inv, mul_comm] using
      tendsto_finsetSum univ (fun i _ => ((slopes i).sub_const (v i)).abs)
  obtain ⟨δ, δpos, step⟩ := direction
  have near : ∀ᶠ z in 𝓝[>] t, z < t + δ :=
    (eventually_lt_nhds (show t < t + δ by linarith)).filter_mono nhdsWithin_le_nhds
  have small : ∀ᶠ z in 𝓝[>] t, amount (remainder z) < r - d :=
    vanishes.eventually (gt_mem_nhds (sub_pos.mpr hr))
  filter_upwards [self_mem_nhdsWithin, near, small] with z hz close error
  have positive : 0 < z - t := sub_pos.mpr hz
  have same : e z = (e t + (z - t) • v) + (z - t) • remainder z := by
    ext i
    dsimp [remainder]
    field_simp
    ring
  have growth : amount (e z) ≤ amount (e t) + (z - t) * d +
      (z - t) * amount (remainder z) := by
    calc
      _ = amount ((e t + (z - t) • v) + (z - t) • remainder z) := congrArg amount same
      _ ≤ amount (e t + (z - t) • v) + amount ((z - t) • remainder z) := amount_add _ _
      _ ≤ _ := by
        rw [amount_smul, abs_of_pos positive]
        exact add_le_add (step (z - t) positive.le (by linarith)) le_rfl
  calc
    _ ≤ (z - t)⁻¹ * ((z - t) * (d + amount (remainder z))) :=
      mul_le_mul_of_nonneg_left (by nlinarith [growth]) (inv_nonneg.mpr positive.le)
    _ = d + amount (remainder z) := by field_simp
    _ < r := by linarith

/-- A differentiable accumulated defect budget bounds the entire continuous path. -/
theorem trajectory_bound {e v : ℝ → P → ℝ} {B D : ℝ → ℝ} {a b : ℝ}
    (continuous : ∀ i, ContinuousOn (fun t => e t i) (Icc a b))
    (derivative : ∀ t ∈ Ico a b, ∀ i,
      HasDerivWithinAt (fun z => e z i) (v t i) (Ici t) t)
    (direction : ∀ t ∈ Ico a b, ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ →
      amount (e t + h • v t) ≤ amount (e t) + h * D t)
    (initial : amount (e a) ≤ B a)
    (budget_continuous : ContinuousOn B (Icc a b))
    (budget_derivative : ∀ t ∈ Ico a b, HasDerivWithinAt B (D t) (Ici t) t) :
    ∀ t ∈ Icc a b, amount (e t) ≤ B t := by
  apply image_le_of_liminf_slope_right_le_deriv_boundary
    (continuousOn_finsetSum _ fun i _ => (continuous i).abs) initial
    budget_continuous budget_derivative
  intro t ht r hr
  exact (right_slope (derivative t ht) (direction t ht) hr).frequently

end
end Navier.Semantics.AmountComparison

/-- info: 'Navier.Semantics.AmountComparison.endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AmountComparison.endpoint_error

/-- info: 'Navier.Semantics.AmountComparison.positive_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AmountComparison.positive_contracts

/-- info: 'Navier.Semantics.AmountComparison.euler_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AmountComparison.euler_contracts

/-- info: 'Navier.Semantics.AmountComparison.right_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AmountComparison.right_slope

/-- info: 'Navier.Semantics.AmountComparison.trajectory_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AmountComparison.trajectory_bound
