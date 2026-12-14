import Navier.ObservationCertificates.ResidualMemory
import Navier.ObservationCertificates.Tracer
import Mathlib.Data.Fin.VecNotation

/-!
# Residual memory controls

One deterministic cycle separates an early variance prefix from its limiting
value. A stationary product shows why projected closure can hide a frozen
component. A pair of shift registers agrees on an arbitrarily long prescribed
covariance prefix and gives opposite answers to the unit squared budget.
-/

open Filter Topology
open scoped BigOperators

namespace Navier.ObservationCertificates.ResidualMemory.Regressions

open StationaryKernel ProjectedRate

section Cycle

private def rotationData (offset : Fin 6) (w : Fin 6 → ℚ) : RationalPoissonData (Fin 6) where
  transition i j := if j = i + offset then 1 else 0
  weight _ := 1 / 6
  readout := ![1, 1, 0, -1, -1, 0]
  potential := w

private def fw := rotationData 1 ![0, -1, -2, -2, -1, 0]
private def bw := rotationData 5 ![1, 2, 2, 1, 0, 0]

private theorem fw_passes : fw.check = true := by decide +kernel
private theorem bw_passes : bw.check = true := by decide +kernel

private noncomputable def cycle := fw.toKernel (fw.valid_of_check fw_passes)
private noncomputable def backward := bw.toKernel (bw.valid_of_check bw_passes)
private def r (i : Fin 6) : ℝ := fw.readout i
private def w (i : Fin 6) : ℝ := fw.potential i
private def v (i : Fin 6) : ℝ := bw.potential i

private noncomputable def cycleAdjoint : StationaryAdjoint cycle :=
  adjointOfFlux cycle backward rfl (fun i j => by
    have flux : ∀ i j,
        fw.weight i * fw.transition i j = bw.weight j * bw.transition j i := by
      decide +kernel
    change (fw.weight i : ℝ) * (fw.transition i j : ℝ) =
      (bw.weight j : ℝ) * (bw.transition j i : ℝ)
    exact_mod_cast flux i j)

private theorem cycle_primal : cycle.IsPoissonWitness r w := by
  intro i
  change (fw.readout i : ℝ) = (fw.potential i : ℝ) -
    ∑ j, (fw.transition i j : ℝ) * (fw.potential j : ℝ)
  exact_mod_cast (fw.valid_of_check fw_passes).2.2.2.2.2 i

private theorem cycle_dual : cycleAdjoint.backward.IsPoissonWitness r v := by
  intro i
  change (bw.readout i : ℝ) = (bw.potential i : ℝ) -
    ∑ j, (bw.transition i j : ℝ) * (bw.potential j : ℝ)
  exact_mod_cast (bw.valid_of_check bw_passes).2.2.2.2.2 i

private theorem cycle_action (f : Fin 6 → ℝ) (i : Fin 6) :
    action cycle f i = f (i + 1) := by
  simp [action, rowMean, cycle, RationalPoissonData.toKernel, fw, rotationData,
    apply_ite, ite_mul]

private theorem cycle_c0 : covariance cycle r 0 = 2 / 3 := by
  rw [covariance_eq_pairing_of_centered cycle r (centered_of_poisson cycle cycle_primal)]
  norm_num [power, pairing, average, cycle, RationalPoissonData.toKernel,
    r, fw, rotationData, Fin.sum_univ_succ]

private theorem cycle_c1 : covariance cycle r 1 = 1 / 3 := by
  rw [covariance_eq_pairing_of_centered cycle r (centered_of_poisson cycle cycle_primal)]
  change pairing cycle r (action cycle r) = _
  simp only [pairing, average, cycle_action]
  have check : (∑ i : Fin 6, fw.weight i * (fw.readout i * fw.readout (i + 1))) = 1 / 3 := by
    decide +kernel
  change (∑ i : Fin 6, (fw.weight i : ℝ) * ((fw.readout i : ℝ) * (fw.readout (i + 1) : ℝ))) = _
  have cast := congrArg (fun x : ℚ => (x : ℝ)) check
  push_cast at cast
  exact cast

private theorem cycle_rate : cycle.varianceRate w = 0 := by
  rw [cycle.varianceRate_eq]
  change cycle.average (fun i => w i ^ 2) - cycle.average (fun i => action cycle w i ^ 2) = _
  simp only [average, cycle_action]
  have check : (∑ i : Fin 6, fw.weight i * fw.potential i ^ 2) -
      (∑ i : Fin 6, fw.weight i * fw.potential (i + 1) ^ 2) = 0 := by
    decide +kernel
  change (∑ i : Fin 6, (fw.weight i : ℝ) * (fw.potential i : ℝ) ^ 2) -
    (∑ i : Fin 6, (fw.weight i : ℝ) * (fw.potential (i + 1) : ℝ) ^ 2) = _
  exact_mod_cast check

/-- First-prefix and limiting variance may both fit while a middle prefix exceeds. -/
theorem cycle_prefix_exceeds_first_and_limit :
    normalizedVariance cycle r 1 = 2 / 3 ∧
      Tendsto (normalizedVariance cycle r) atTop (𝓝 0) ∧
      normalizedVariance cycle r 2 = 1 := by
  have centered := centered_of_poisson cycle cycle_primal
  refine ⟨(normalizedVariance_one cycle r centered).trans cycle_c0, ?_, ?_⟩
  · rw [← cycle_rate]
    exact cycle.tendsto_readoutVariance_div cycle_primal
  · rw [normalizedVariance, readoutVariance_eq_fejer cycle r centered]
    norm_num [Finset.sum_range_succ, cycle_c0, cycle_c1]

/-- Even with both checked Poisson equations, using the unshifted endpoint
fails at the first horizon. The correct first prefix is positive. -/
theorem cycle_unshifted_endpoint_fails :
    normalizedVariance cycle r 1 =
      cycle.varianceRate w +
        2 * (pairing cycle v (power cycle 1 (action cycle w)) -
          pairing cycle v (action cycle w)) ∧
    cycle.varianceRate w + 2 * (pairing cycle v (power cycle 1 w) - pairing cycle v w) =
      -(2 / 3) := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_one, div_one] using
      dual_endpoint cycle cycleAdjoint cycle_primal cycle_dual (n := 1) Nat.one_pos
  · rw [cycle_rate]
    change 0 + 2 * (pairing cycle v (action cycle w) - pairing cycle v w) = _
    simp only [pairing, average, cycle_action]
    have check : 2 * ((∑ i : Fin 6, fw.weight i * (bw.potential i * fw.potential (i + 1))) -
        (∑ i : Fin 6, fw.weight i * (bw.potential i * fw.potential i))) = -(2 / 3) := by
      decide +kernel
    change 0 + 2 * ((∑ i : Fin 6,
        (fw.weight i : ℝ) * ((bw.potential i : ℝ) * (fw.potential (i + 1) : ℝ))) -
      (∑ i : Fin 6, (fw.weight i : ℝ) * ((bw.potential i : ℝ) * (fw.potential i : ℝ)))) = _
    rw [zero_add]
    have cast := congrArg (fun x : ℚ => (x : ℝ)) check
    push_cast at cast
    exact cast

end Cycle

section FrozenProduct

private def frozenData : RationalPoissonData (Bool × Bool) where
  transition i j := if i.2 = j.2 then 1 / 2 else 0
  weight _ := 1 / 4
  readout _ := 0
  potential _ := 0

private theorem frozen_passes : frozenData.check = true := by decide +kernel

private noncomputable def frozen := frozenData.toKernel (frozenData.valid_of_check frozen_passes)

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def mixed (δ : ℝ) (i : Bool × Bool) : ℝ := sign i.1 + δ * sign i.2

private def held (δ : ℝ) (i : Bool × Bool) : ℝ := δ * sign i.2

private theorem frozen_action (f : Bool × Bool → ℝ) (i : Bool × Bool) :
    action frozen f i = (f (false, i.2) + f (true, i.2)) / 2 := by
  rcases i with ⟨c, b⟩
  cases b <;>
    norm_num [action, rowMean, frozen, RationalPoissonData.toKernel, frozenData,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

private theorem frozen_average (f : Bool × Bool → ℝ) :
    frozen.average f = (f (false, false) + f (false, true) +
      f (true, false) + f (true, true)) / 4 := by
  norm_num [average, frozen, RationalPoissonData.toKernel, frozenData,
    Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- The unit readout has nonzero stationary mean and zero covariance at every lag. -/
theorem constant_readout_covariance_zero (n : ℕ) :
    covariance frozen (fun _ => 1) n = 0 := by
  have constant (k : ℕ) : power frozen k (fun _ => 1) = fun _ => 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [power, ih]
      funext i
      rw [frozen_action]
      norm_num
  norm_num [covariance, constant, pairing, frozen_average]

private theorem mixed_centered (δ : ℝ) : frozen.average (mixed δ) = 0 := by
  rw [frozen_average]
  norm_num [mixed, sign]
  ring

private theorem mixed_action (δ : ℝ) : action frozen (mixed δ) = held δ := by
  funext i
  rw [frozen_action]
  norm_num [mixed, held, sign]
  ring

private theorem held_action (δ : ℝ) : action frozen (held δ) = held δ := by
  funext i
  rw [frozen_action]
  simp only [held]
  ring

private theorem mixed_power (δ : ℝ) (n : ℕ) : power frozen (n + 1) (mixed δ) = held δ := by
  induction n with
  | zero => exact mixed_action δ
  | succ n ih => rw [power, ih, held_action]

private theorem mixed_c0 (δ : ℝ) : covariance frozen (mixed δ) 0 = 1 + δ ^ 2 := by
  rw [covariance_eq_pairing_of_centered frozen _ (mixed_centered δ), power, pairing, frozen_average]
  norm_num [mixed, sign]
  ring

private theorem mixed_cpos (δ : ℝ) (n : ℕ) : covariance frozen (mixed δ) (n + 1) = δ ^ 2 := by
  rw [covariance_eq_pairing_of_centered frozen _ (mixed_centered δ), mixed_power, pairing,
    frozen_average]
  norm_num [mixed, held, sign]
  ring

private theorem triangular (n : ℕ) :
    (∑ j ∈ Finset.range n, ((n : ℝ) - 1 - j)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_succ, add_sub_cancel_right, sub_self, add_zero]
    rw [show (∑ j ∈ Finset.range n, ((n : ℝ) - j)) =
        ∑ j ∈ Finset.range n, (((n : ℝ) - 1 - j) + 1) by
      apply Finset.sum_congr rfl
      intro j _
      ring]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [ih]
    ring

private theorem mixed_variance (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    normalizedVariance frozen (mixed δ) n = 1 + (n : ℝ) * δ ^ 2 := by
  rw [normalizedVariance, readoutVariance_eq_fejer frozen _ (mixed_centered δ),
    mixed_c0]
  simp only [mixed_cpos]
  rw [← Finset.sum_mul, triangular]
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp
  ring

/-- A one-column projection has exactly zero projected defect and a squared
full defect tending to zero with δ. Every finite budget fails for δ ≠ 0. -/
theorem projected_closure_hides_frozen_memory (δ : ℝ) (hδ : δ ≠ 0) :
    let q := mixed δ
    let α := δ ^ 2 / (1 + δ ^ 2)
    let defect := fun i => action frozen q i - α * q i
    pairing frozen q defect = 0 ∧ pairing frozen defect defect = δ ^ 2 / (1 + δ ^ 2) ∧
      ∀ budget : ℝ, ∃ n : ℕ, 0 < n ∧ budget < normalizedVariance frozen q n := by
  let α := δ ^ 2 / (1 + δ ^ 2)
  change pairing frozen (mixed δ) (fun i => action frozen (mixed δ) i - α * mixed δ i) = 0 ∧
    pairing frozen (fun i => action frozen (mixed δ) i - α * mixed δ i)
      (fun i => action frozen (mixed δ) i - α * mixed δ i) = α ∧
    ∀ budget : ℝ, ∃ n : ℕ, 0 < n ∧ budget < normalizedVariance frozen (mixed δ) n
  have denom : 1 + δ ^ 2 ≠ 0 := by positivity
  rw [mixed_action]
  refine ⟨?_, ?_, ?_⟩
  · rw [pairing, frozen_average]
    norm_num [mixed, held, sign]
    dsimp only [α]
    field_simp
    ring
  · rw [pairing, frozen_average]
    norm_num [mixed, held, sign]
    dsimp only [α]
    field_simp
    ring
  · intro budget
    obtain ⟨n, hn⟩ := exists_nat_gt ((budget - 1) / δ ^ 2)
    refine ⟨n + 1, Nat.succ_pos _, ?_⟩
    rw [mixed_variance δ (Nat.succ_pos n)]
    have h := (div_lt_iff₀ (sq_pos_of_ne_zero hδ)).mp hn
    push_cast
    nlinarith only [h, sq_nonneg δ]

/-- Refreshing the observed sign gives zero dual endpoint slack. The checked
first prefix and cutoff tail fund transfer for twice the observed sign. -/
theorem checked_dual_cutoff_transfers {n : ℕ} (hn : 0 < n) :
    |Real.sqrt (normalizedVariance frozen (fun i => 2 * mixed 0 i) n) - 1| ≤
      1 + 2 * ResidualTransfer.potentialRadius frozen (mixed 0) / Real.sqrt n := by
  have balance (i j : Bool × Bool) :
      frozen.weight i * frozen.transition i j = frozen.weight j * frozen.transition j i := by
    have rational : ∀ i j, frozenData.weight i * frozenData.transition i j =
        frozenData.weight j * frozenData.transition j i := by decide +kernel
    change (frozenData.weight i : ℝ) * (frozenData.transition i j : ℝ) =
      (frozenData.weight j : ℝ) * (frozenData.transition j i : ℝ)
    exact_mod_cast rational i j
  have zero_action : action frozen (mixed 0) = 0 := by
    rw [mixed_action]
    funext i
    simp [held]
  have witness : frozen.IsPoissonWitness (mixed 0) (mixed 0) := by
    intro i
    change mixed 0 i = mixed 0 i - action frozen (mixed 0) i
    simp [zero_action]
  have rate : frozen.varianceRate (mixed 0) = 1 := by
    rw [frozen.varianceRate_eq]
    change frozen.average (fun i => mixed 0 i ^ 2) -
      frozen.average (fun i => action frozen (mixed 0) i ^ 2) = _
    rw [zero_action, frozen_average, frozen_average]
    norm_num [mixed, sign]
  have uniform : ∀ k, 0 < k → normalizedVariance frozen (mixed 0) k ≤ (1 : ℝ) ^ 2 := by
    refine budget_of_dual_cutoff frozen (adjointOfFlux frozen frozen rfl balance)
      witness witness (D := 0) (N := 2) (by norm_num) ?_ (by decide) ?_ ?_
    · norm_num [zero_action, pairing, average]
    · intro k hk hcut
      have h : k = 1 := by omega
      subst k
      rw [mixed_variance 0 hk]
      norm_num
    · norm_num [rate, zero_action, pairing, average]
  have centered : frozen.average (fun i => 2 * mixed 0 i) = 0 := by
    rw [frozen_average]
    norm_num [mixed, sign]
  have residual_eq : (fun i => 2 * mixed 0 i - mixed 0 i +
      frozen.rowMean i (mixed 0)) = mixed 0 := by
    funext i
    change 2 * mixed 0 i - mixed 0 i + action frozen (mixed 0) i = mixed 0 i
    simp only [zero_action, Pi.zero_apply, add_zero]
    ring
  have on_source : ∀ k, 0 < k → normalizedVariance frozen
      (fun i => 2 * mixed 0 i - mixed 0 i + frozen.rowMean i (mixed 0)) k ≤ (1 : ℝ) ^ 2 := by
    rwa [residual_eq]
  simpa only [rate, Real.sqrt_one] using
    transfer_of_budget frozen (fun i => 2 * mixed 0 i) (mixed 0) centered (by norm_num : 0 ≤ (1 : ℝ))
      on_source hn

end FrozenProduct

section Registers

private theorem same_short_covariances (k j : ℕ) (h : j ≤ k) :
    Tracer.covariance k 0 j = Tracer.covariance k (1 / 2) j := by
  have hj : j < k + 1 := Nat.lt_succ_of_le h
  simp only [Tracer.covariance_closed, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, pow_zero]

private theorem iid_covariance (k j : ℕ) (hj : j ≠ 0) : Tracer.covariance k 0 j = 0 := by
  rw [Tracer.covariance_closed]
  split_ifs with h
  · apply zero_pow
    intro hz
    have hj' := Nat.mod_add_div j (k + 1)
    rw [h, hz, mul_zero, add_zero] at hj'
    exact hj hj'.symm
  · rfl

private theorem iid_unit_budget (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Tracer.normalizedVariance k 0 n = 1 := by
  unfold Tracer.normalizedVariance
  rw [Tracer.variance_from_covariances]
  simp only [iid_covariance k _ (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  exact div_self (Nat.cast_pos.mpr hn).ne'

/-- Every inspected covariance through lag k agrees between the two exact
laws, yet only the independent register meets the unit budget. -/
theorem short_covariances_do_not_decide_budget (k : ℕ) :
    (∀ j ≤ k, Tracer.covariance k 0 j = Tracer.covariance k (1 / 2) j) ∧
      (∀ n, 0 < n → Tracer.normalizedVariance k 0 n ≤ 1) ∧
      (∃ n, 0 < n ∧ 1 < Tracer.normalizedVariance k (1 / 2) n) := by
  refine ⟨same_short_covariances k, fun n hn => (iid_unit_budget k hn).le, ?_⟩
  have limit : Tendsto (Tracer.normalizedVariance k (1 / 2)) atTop (𝓝 (3 : ℝ)) := by
    convert Tracer.tendsto_normalized_variance k (1 / 2) (by norm_num) (by norm_num)
      using 1
    norm_num
  obtain ⟨n, h, hn⟩ :=
    ((limit.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3))).and
      (eventually_gt_atTop (0 : ℕ))).exists
  exact ⟨n, hn, h⟩

end Registers

end Navier.ObservationCertificates.ResidualMemory.Regressions
