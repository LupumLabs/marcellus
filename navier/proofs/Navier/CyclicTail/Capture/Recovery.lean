import Navier.CyclicTail.Capture.StrongProbe
import Navier.CyclicTail.Capture.Velocity
import Navier.CyclicTail.StrongInverse

/-! Consequences of the two captured comparisons on the strong lattice. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open Aeneas Aeneas.Std NavierCyclicTailCapture hom_poly.cyclic hom_poly.kernel
open RemoteLoss

set_option autoImplicit false

/-- The interval proof supplies the range. A single probe can improve the norm. -/
theorem inverse_of_strong_probe {S : Lattice →L[ℝ] Lattice} (record : StrongTest.Record S)
    (k s : U16) (run : check_strong_probe k s = Result.ok HomStatus.Ok) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude (k.val / (1000 : ℝ)) ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 10000 / s.val := by
  obtain ⟨hk, hs, _⟩ := (check_strong_probe_iff k s).mp run
  have range : k.val / (1000 : ℝ) ∈ Set.Icc (0 : ℝ) 20 := by
    have cap : (k.val : ℝ) ≤ 20000 := by exact_mod_cast hk
    exact ⟨by positivity, by linarith only [cap]⟩
  obtain ⟨H, hH, _⟩ := record.inverse range
  refine ⟨H, hH, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  have bound := check_strong_probe_lower k s record run (H.symm y)
  rw [← hH, ContinuousLinearEquiv.coe_coe, H.apply_symm_apply] at bound
  change ‖H.symm y‖ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [bound]

theorem inverse_twenty {S : Lattice →L[ℝ] Lattice} (record : StrongTest.Record S) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude 20 ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 10000 / 1803 := by
  have run : check_strong_probe 20000#u16 1803#u16 = Result.ok HomStatus.Ok :=
    (check_strong_probe_iff _ _).mpr (by decide)
  have h := inverse_of_strong_probe record _ _ run
  norm_num [UScalar.ofNatCore_val_eq] at h
  exact h

/-- Scaling the six reference coefficients by 1 + 1/1600 spends 8/1600.
Even this single test vector beats the adverse loss allowed after measuring
cube ten. The comparison uses only the existing, coarser reference bracket. -/
theorem scaling_obstruction :
    ⟪atAmplitude (6 * (1 + 1 / 1600)) Rayleigh.witness, Rayleigh.witness⟫_ℝ <
      (688453 / 1000000 - 169747430800000 / 10 ^ 18) * ‖Rayleigh.witness‖ ^ 2 := by
  simp only [atAmplitude, drift, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, sub_apply, inner_add_left,
    real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, Rayleigh.mass, Rayleigh.pairing]
  norm_num

/-- V and E are the symmetric parts of the remote and low perturbations.
The skew parts do not enter the pairing. -/
theorem measured_floor {V E : Lattice →L[ℝ] Lattice} {u : Lattice} {L H : ℝ}
    (ref : Reference (ContinuousLinearMap.id ℝ Lattice + symDrift) (inside 5) (exterior 5)
      u optimalFloor)
    (pert : Perturbation (inside 5) (exterior 5) V u (22 / 100000000))
    (hL : 0 ≤ L) (hH : 0 ≤ H) (low : L ≤ 1 / 100000) (total : L + H ≤ 1 / 100)
    (charge : ‖E‖ ≤ h * L) (x : Lattice) :
    (688453 / 1000000 - 169747430800000 / 10 ^ 18) * ‖x‖ ^ 2 ≤
      ⟪(operator + H • V + E) x, x⟫_ℝ := by
  let b : VelocityBudget := ⟨1000000#u32, 1000#u32⟩
  have run : check_velocity_loss b 169747430800000#u64 = Result.ok HomStatus.Ok :=
    (check_velocity_loss_iff _ _).mpr (by decide)
  have bound := floor_of_velocity_loss b _ run ref pert hL hH
    (by norm_num [b, UScalar.ofNatCore_val_eq]; linarith only [low])
    (by norm_num [b, UScalar.ofNatCore_val_eq]; linarith only [total]) charge x
  simp only [add_apply, ContinuousLinearMap.id_apply, inner_add_left,
    symDrift_energy, drift, sub_apply, inner_sub_left,
    UScalar.ofNatCore_val_eq, Nat.cast_ofNat] at bound ⊢
  linarith only [bound, mul_le_mul_of_nonneg_right optimalFloor_interval.1 (sq_nonneg ‖x‖)]

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.inverse_twenty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.inverse_twenty

/-- info: 'Navier.CyclicTail.Lattice.measured_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.measured_floor
