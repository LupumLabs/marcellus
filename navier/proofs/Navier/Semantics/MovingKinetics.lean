import Navier.Semantics.MovingRadial
import Mathlib.Tactic.Positivity

/-! Exact-real kinetic elimination and closed capacity. No floating or PDE refinement claim. -/

namespace Navier.Semantics.MovingKinetics

open Finset MovingRadial

noncomputable section

/-- `capacity = dt * a_next² * kappa`; `diffusion` already includes `dt`. -/
def intrinsicTrace (capacity diffusion exposed cell : ℝ) : ℝ :=
  (capacity + diffusion * cell) / (capacity + diffusion + exposed)

def diffusiveTrace (capacity diffusion cell : ℝ) : ℝ :=
  (capacity + diffusion * cell) / (capacity + diffusion)

theorem intrinsic_trace_range (k d l x : ℝ) (hk : 0 < k) (hd : 0 ≤ d)
    (hl : 0 ≤ l) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intrinsicTrace k d l x ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < k + d + l := by linarith
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg hd hx.1]) (le_of_lt hden)
  · unfold intrinsicTrace
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hx.2)]

theorem diffusive_trace_range (k d x : ℝ) (hk : 0 < k) (hd : 0 ≤ d)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    diffusiveTrace k d x ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [intrinsicTrace, diffusiveTrace] using intrinsic_trace_range k d 0 x hk hd le_rfl hx

theorem intrinsic_elimination (k d l x : ℝ) (hden : k + d + l ≠ 0) :
    relativeTransfer (d * (intrinsicTrace k d l x - x)) (-l) (intrinsicTrace k d l x) =
      k * (1 - intrinsicTrace k d l x) := by
  unfold intrinsicTrace relativeTransfer
  field_simp
  ring

theorem diffusive_elimination (k d x : ℝ) (hden : k + d ≠ 0) :
    d * (diffusiveTrace k d x - x) = k * (1 - diffusiveTrace k d x) := by
  unfold diffusiveTrace
  field_simp
  ring

theorem intrinsic_trace_unique (k d l x trace : ℝ) (hden : k + d + l ≠ 0)
    (law : relativeTransfer (d * (trace - x)) (-l) trace = k * (1 - trace)) :
    trace = intrinsicTrace k d l x := by
  have known := intrinsic_elimination k d l x hden
  unfold relativeTransfer at law known
  have h : (k + d + l) * (trace - intrinsicTrace k d l x) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hden)

theorem diffusive_trace_unique (k d x trace : ℝ) (hden : k + d ≠ 0)
    (law : d * (trace - x) = k * (1 - trace)) :
    trace = diffusiveTrace k d x := by
  have known := diffusive_elimination k d x hden
  have h : (k + d) * (trace - diffusiveTrace k d x) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hden)

theorem intrinsic_deficit (k d l x : ℝ) (hden : k + d + l ≠ 0) :
    1 - intrinsicTrace k d l x = (l + d * (1 - x)) / (k + d + l) := by
  unfold intrinsicTrace
  field_simp
  ring

theorem diffusive_deficit (k d x : ℝ) (hden : k + d ≠ 0) :
    1 - diffusiveTrace k d x = d * (1 - x) / (k + d) := by
  simpa [intrinsicTrace, diffusiveTrace] using intrinsic_deficit k d 0 x (by simpa using hden)

theorem intrinsic_deficit_source (k d l : ℝ) (hden : k + d + l ≠ 0) :
    l + d * k / (k + d + l) - (d + l) * k / (k + d + l) =
      l * (d + l) / (k + d + l) := by
  field_simp
  ring

/-- Complementing concentration changes the right side, not the linear operator. -/
theorem linear_complement {cells : ℕ} (matrix : Fin cells → Fin cells → ℝ)
    (concentration rhs : Fin cells → ℝ) (i : Fin cells)
    (balance : ∑ j, matrix i j * concentration j = rhs i) :
    ∑ j, matrix i j * (1 - concentration j) = (∑ j, matrix i j) - rhs i := by
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, balance]

theorem intrinsic_stock_transfer (solid exposed diffusion trace capacity : ℝ)
    (balance : solid * exposed = relativeTransfer diffusion (-exposed) trace)
    (kinetics : relativeTransfer diffusion (-exposed) trace = capacity * (1 - trace)) :
    solid * exposed = capacity * (1 - trace) := balance.trans kinetics

theorem diffusive_stock_transfer (solid exposed diffusion trace capacity : ℝ)
    (balance : solid * exposed = relativeTransfer diffusion (-exposed) trace)
    (kinetics : diffusion = capacity * (1 - trace)) :
    (solid - trace) * exposed = capacity * (1 - trace) := by
  rw [← kinetics]
  exact (stefan_balance_iff solid trace exposed diffusion).mp balance

theorem impermeable_no_retreat (solid exposed : ℝ) (hsolid : 0 < solid)
    (balance : solid * exposed = 0) : exposed = 0 :=
  (mul_eq_zero.mp balance).resolve_left (ne_of_gt hsolid)

/-- The eliminated first row retains a positive old-volume gap. -/
theorem intrinsic_row_gap (volume k d l : ℝ) (hv : 0 < volume) (hk : 0 < k)
    (hd : 0 ≤ d) (hl : 0 ≤ l) :
    0 < volume + l + d * k / (k + d + l) := by
  have : 0 ≤ d * k / (k + d + l) := by positivity
  linarith

theorem diffusive_row_gap_identity (k d l : ℝ) (hden : k + d ≠ 0) :
    l + d * (k - l) / (k + d) = (d + l) * k / (k + d) := by
  field_simp
  ring

theorem diffusive_row_gap (volume k d l : ℝ) (hv : 0 < volume) (hk : 0 < k)
    (hd : 0 ≤ d) (hl : 0 ≤ l) :
    0 < volume + l + d * (k - l) / (k + d) := by
  have hden : k + d ≠ 0 := by positivity
  have hsource : 0 ≤ (d + l) * k / (k + d) := by positivity
  have h := diffusive_row_gap_identity k d l hden
  linarith

/-- A maximum-principle premise bounds capacity without a well-mixed assumption. -/
theorem closed_capacity {cells : ℕ} (stock₀ stock₁ escaped : ℝ)
    (fluid₀ fluid₁ : Fin cells → ℝ) (transfer : Fin (cells + 1) → ℝ)
    (liquidVolume : ℝ)
    (balance : account stock₁ fluid₁ escaped = advance (account stock₀ fluid₀ escaped) transfer)
    (range : ∑ i, fluid₁ i ≤ liquidVolume) :
    stock₀ + ∑ i, fluid₀ i ≤ stock₁ + liquidVolume := by
  have ledger := discrete_ledger stock₀ stock₁ escaped escaped fluid₀ fluid₁ transfer balance
  linarith

theorem closed_target_excluded {cells : ℕ} (stock₀ target escaped : ℝ)
    (fluid₀ fluid₁ : Fin cells → ℝ) (transfer : Fin (cells + 1) → ℝ)
    (liquidVolume : ℝ)
    (range : ∑ i, fluid₁ i ≤ liquidVolume)
    (insufficient : target + liquidVolume < stock₀ + ∑ i, fluid₀ i) :
    account target fluid₁ escaped ≠ advance (account stock₀ fluid₀ escaped) transfer := by
  intro balance
  have bound := closed_capacity stock₀ target escaped fluid₀ fluid₁ transfer liquidVolume balance range
  linarith

end

end Navier.Semantics.MovingKinetics

/-- info: 'Navier.Semantics.MovingKinetics.intrinsic_trace_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.intrinsic_trace_range

/-- info: 'Navier.Semantics.MovingKinetics.diffusive_trace_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.diffusive_trace_range

/-- info: 'Navier.Semantics.MovingKinetics.intrinsic_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.intrinsic_elimination

/-- info: 'Navier.Semantics.MovingKinetics.diffusive_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.diffusive_elimination

/-- info: 'Navier.Semantics.MovingKinetics.intrinsic_trace_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.intrinsic_trace_unique

/-- info: 'Navier.Semantics.MovingKinetics.diffusive_trace_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.diffusive_trace_unique

/-- info: 'Navier.Semantics.MovingKinetics.intrinsic_stock_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.intrinsic_stock_transfer

/-- info: 'Navier.Semantics.MovingKinetics.diffusive_stock_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.diffusive_stock_transfer

/-- info: 'Navier.Semantics.MovingKinetics.impermeable_no_retreat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.impermeable_no_retreat

/-- info: 'Navier.Semantics.MovingKinetics.intrinsic_row_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.intrinsic_row_gap

/-- info: 'Navier.Semantics.MovingKinetics.diffusive_row_gap_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.diffusive_row_gap_identity

/-- info: 'Navier.Semantics.MovingKinetics.diffusive_row_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.diffusive_row_gap

/-- info: 'Navier.Semantics.MovingKinetics.closed_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.closed_capacity

/-- info: 'Navier.Semantics.MovingKinetics.closed_target_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.closed_target_excluded

/-- info: 'Navier.Semantics.MovingKinetics.intrinsic_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.intrinsic_deficit

/-- info: 'Navier.Semantics.MovingKinetics.diffusive_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.diffusive_deficit

/-- info: 'Navier.Semantics.MovingKinetics.intrinsic_deficit_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.intrinsic_deficit_source

/-- info: 'Navier.Semantics.MovingKinetics.linear_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingKinetics.linear_complement
