import Mhd.Core.Transfer
import Mathlib.Tactic.Linarith

namespace Mhd.Energy

open scoped BigOperators

/-- Each oriented face has two cell endpoints in a closed circuit. -/
structure FaceIncidence (cells faces : Nat) where
  tail : Fin faces → Fin cells
  head : Fin faces → Fin cells

def FaceIncidence.netInflow {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (current : Fin faces → ℚ) (cell : Fin cells) : ℚ :=
  ∑ face, (atSlot (incidence.head face) (current face) cell -
    atSlot (incidence.tail face) (current face) cell)

def FaceIncidence.electricalPower {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (potential : Fin cells → ℚ) (current : Fin faces → ℚ) (face : Fin faces) : ℚ :=
  (potential (incidence.tail face) - potential (incidence.head face)) * current face

/-- Pairing current with the tail-to-head potential drop gives negative inflow work. -/
theorem electrical_pairing {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (potential : Fin cells → ℚ) (current : Fin faces → ℚ) :
    (∑ face, incidence.electricalPower potential current face) =
      -(∑ cell, potential cell * incidence.netInflow current cell) := by
  simp only [FaceIncidence.electricalPower, FaceIncidence.netInflow, sub_mul, Finset.mul_sum,
    mul_sub]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, neg_sub, ← normal_pairing]

theorem electrical_power_zero {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (potential : Fin cells → ℚ) (current : Fin faces → ℚ)
    (steady : ∀ cell, incidence.netInflow current cell = 0) :
    (∑ face, incidence.electricalPower potential current face) = 0 := by
  rw [electrical_pairing]
  simp [steady]

/-- With zero net inflow, total Lorentz work is the negative of total Ohmic heating. -/
theorem closed_lorentz_power {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (potential : Fin cells → ℚ) (current mechanical ohmic : Fin faces → ℚ)
    (steady : ∀ cell, incidence.netInflow current cell = 0)
    (sameCurrent : ∀ face,
      incidence.electricalPower potential current face - mechanical face = ohmic face) :
    (∑ face, mechanical face) = -(∑ face, ohmic face) := by
  have balance : (∑ face, incidence.electricalPower potential current face) -
      (∑ face, mechanical face) = ∑ face, ohmic face := by
    rw [← Finset.sum_sub_distrib]
    simp only [sameCurrent]
  rw [electrical_power_zero incidence potential current steady, zero_sub] at balance
  linarith only [balance]

/-- Each face deposits half its heat at each endpoint. -/
def FaceIncidence.depositedHeat {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (heat : Fin faces → ℚ) (cell : Fin cells) : ℚ :=
  ∑ face, (atSlot (incidence.tail face) (heat face / 2) cell +
    atSlot (incidence.head face) (heat face / 2) cell)

theorem deposited_heat_total {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (heat : Fin faces → ℚ) :
    (∑ cell, incidence.depositedHeat heat cell) = ∑ face, heat face := by
  unfold FaceIncidence.depositedHeat
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro face _
  simp [atSlot, Finset.sum_add_distrib]

def kineticEnergy {faces : Nat} (mass : ℚ) (velocity : Fin faces → ℚ) : ℚ :=
  ∑ face, mass * velocity face ^ 2 / 2

def temporalDissipation {faces : Nat} (mass : ℚ) (source endpoint : Fin faces → ℚ) : ℚ :=
  ∑ face, mass * (endpoint face - source face) ^ 2 / 2

/-- Integrated work of an acceleration paired with the endpoint velocity. -/
def integratedWork {faces : Nat} (mass timestep : ℚ) (velocity acceleration : Fin faces → ℚ) : ℚ :=
  ∑ face, mass * timestep * velocity face * acceleration face

/-- Test the componentwise backward-Euler momentum equation with endpoint velocity. -/
theorem backward_euler_work {faces : Nat} (mass timestep : ℚ)
    (source endpoint viscous gradient force residual : Fin faces → ℚ)
    (momentum : ∀ face, endpoint face - source face =
      timestep * (viscous face - gradient face + force face + residual face)) :
    kineticEnergy mass endpoint - kineticEnergy mass source +
        temporalDissipation mass source endpoint - integratedWork mass timestep endpoint viscous =
      integratedWork mass timestep endpoint force - integratedWork mass timestep endpoint gradient +
        integratedWork mass timestep endpoint residual := by
  simp only [kineticEnergy, temporalDissipation, integratedWork, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro face _
  have temporal : mass * endpoint face ^ 2 / 2 - mass * source face ^ 2 / 2 +
      mass * (endpoint face - source face) ^ 2 / 2 =
      mass * endpoint face * (endpoint face - source face) := by ring
  rw [temporal, momentum face]
  ring

/-- A closed backward-Euler step balances kinetic energy against its three nonnegative losses. -/
theorem closed_backward_euler {cells faces : Nat} (incidence : FaceIncidence cells faces)
    (potential : Fin cells → ℚ) (current mechanical ohmic : Fin faces → ℚ)
    (mass timestep : ℚ) (source endpoint viscous gradient force residual : Fin faces → ℚ)
    (massNonnegative : 0 ≤ mass) (timestepPositive : 0 < timestep)
    (steady : ∀ cell, incidence.netInflow current cell = 0)
    (sameCurrent : ∀ face,
      incidence.electricalPower potential current face - mechanical face = ohmic face)
    (momentum : ∀ face, endpoint face - source face =
      timestep * (viscous face - gradient face + force face + residual face))
    (sameWork : integratedWork mass timestep endpoint force = timestep * ∑ face, mechanical face)
    (pressureZero : integratedWork mass timestep endpoint gradient = 0)
    (residualZero : integratedWork mass timestep endpoint residual = 0)
    (viscousNonnegative : 0 ≤ -integratedWork mass timestep endpoint viscous)
    (heatNonnegative : ∀ face, 0 ≤ ohmic face) :
    (kineticEnergy mass endpoint - kineticEnergy mass source +
      temporalDissipation mass source endpoint - integratedWork mass timestep endpoint viscous +
      (∑ cell, incidence.depositedHeat (fun face => timestep * ohmic face) cell) = 0) ∧
    kineticEnergy mass endpoint ≤ kineticEnergy mass source := by
  have lorentz := closed_lorentz_power incidence potential current mechanical ohmic steady sameCurrent
  have deposited : (∑ cell, incidence.depositedHeat (fun face => timestep * ohmic face) cell) =
      timestep * ∑ face, ohmic face := by
    rw [deposited_heat_total, Finset.mul_sum]
  have work := backward_euler_work mass timestep source endpoint viscous gradient force residual momentum
  rw [sameWork, lorentz, pressureZero, residualZero, sub_zero, add_zero, mul_neg] at work
  have balance : kineticEnergy mass endpoint - kineticEnergy mass source +
      temporalDissipation mass source endpoint - integratedWork mass timestep endpoint viscous +
      (∑ cell, incidence.depositedHeat (fun face => timestep * ohmic face) cell) = 0 := by
    rw [deposited]
    linarith only [work]
  have temporal : 0 ≤ temporalDissipation mass source endpoint := by
    unfold temporalDissipation
    exact Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg massNonnegative (sq_nonneg _)) (by decide)
  have heat : 0 ≤ ∑ cell, incidence.depositedHeat (fun face => timestep * ohmic face) cell := by
    rw [deposited]
    exact mul_nonneg timestepPositive.le (Finset.sum_nonneg fun face _ => heatNonnegative face)
  exact ⟨balance, by linarith only [balance, temporal, viscousNonnegative, heat]⟩

end Mhd.Energy
