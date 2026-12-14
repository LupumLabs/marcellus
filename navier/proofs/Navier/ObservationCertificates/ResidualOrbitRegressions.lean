import Navier.ObservationCertificates.ResidualOrbit

/-!
# Half-refresh register controls

The same positive stationary transition law accepts one observable at its
limiting budget and rejects another after a passing first prefix. A block
certificate that checks only its boundary phase misses the latter violation.
-/

open scoped BigOperators

namespace Navier.ObservationCertificates.ResidualOrbit.Regressions

open ProjectedRate ResidualMemory StationaryKernel

private abbrev Register := Bool × Bool × Bool × Bool

private def transition (i j : Register) : ℚ :=
  if (i.2.1, i.2.2.1, i.2.2.2) = (j.1, j.2.1, j.2.2.1) then 9 / 32 else 1 / 32

private def data (reverse : Bool) (r w : Register → ℚ) : RationalPoissonData Register where
  transition i j := if reverse then transition j i else transition i j
  weight _ := 1 / 16
  readout := r
  potential := w

private theorem law_valid (reverse : Bool) : (data reverse 0 0).check = true := by
  cases reverse <;> decide +kernel

private noncomputable def law (reverse : Bool) :=
  (data reverse 0 0).toKernel ((data reverse 0 0).valid_of_check (law_valid reverse))

private def realReadout (f : Register → ℚ) (i : Register) : ℝ := (f i : ℝ)

private noncomputable def reverseAdjoint : StationaryAdjoint (law false) :=
  adjointOfFlux (law false) (law true) rfl (fun _ _ => rfl)

private def row (f : Register → ℚ) (i : Register) : ℚ :=
  ∑ j, transition i j * f j

private def inner (f g : Register → ℚ) : ℚ :=
  ∑ i, (1 / 16 : ℚ) * (f i * g i)

private theorem verified_witness (reverse : Bool) (r w : Register → ℚ)
    (checked : (data reverse r w).check = true) :
    (law reverse).IsPoissonWitness (realReadout r) (realReadout w) := by
  intro i
  change (r i : ℝ) = (w i : ℝ) - ∑ j, ((data reverse r w).transition i j : ℝ) * (w j : ℝ)
  exact_mod_cast ((data reverse r w).valid_of_check checked).2.2.2.2.2 i

private theorem action_cast (f : Register → ℚ) :
    action (law false) (realReadout f) = realReadout (row f) := by
  funext i
  change (∑ j, (transition i j : ℝ) * (f j : ℝ)) = (row f i : ℝ)
  simp only [row, Rat.cast_sum, Rat.cast_mul]

private theorem pairing_cast (f g : Register → ℚ) :
    pairing (law false) (realReadout f) (realReadout g) = (inner f g : ℝ) := by
  change (∑ i, ((1 / 16 : ℚ) : ℝ) * ((f i : ℝ) * (g i : ℝ))) = (inner f g : ℝ)
  simp only [inner, Rat.cast_sum, Rat.cast_mul]

private def sign (b : Bool) : ℚ := if b then 1 else -1

private def readout (a b c d : ℚ) (s : Register) : ℚ :=
  a * sign s.1 + b * sign s.2.1 + c * sign s.2.2.1 + d * sign s.2.2.2

private structure RegisterReadout where
  residual : Register → ℚ
  primal : Register → ℚ
  dual : Register → ℚ
  h : Register → ℚ
  h1 : Register → ℚ
  h2 : Register → ℚ

private def success : RegisterReadout where
  residual := readout 1 0 0 0
  primal := readout 1 (1/2) (1/4) (1/8)
  dual := readout 1 0 0 0
  h := readout 0 (1/2) (1/4) (1/8)
  h1 := readout 0 0 (1/4) (1/8)
  h2 := readout 0 0 0 (1/8)

private def failure : RegisterReadout where
  residual := readout 1 (-3) (-21/4) 1
  primal := readout 1 (-5/2) (-13/2) (-9/4)
  dual := readout (-27/16) (-43/8) (-19/4) 1
  h := readout 0 (1/2) (-5/4) (-13/4)
  h1 := readout 0 0 (1/4) (-5/8)
  h2 := readout 0 0 0 (1/8)

private def RegisterReadout.Valid (d : RegisterReadout) : Prop :=
  (data false d.residual d.primal).check = true ∧
  (data true d.residual d.dual).check = true ∧
  (∀ i, row d.primal i = d.h i) ∧ (∀ i, row d.h i = d.h1 i) ∧
  (∀ i, row d.h1 i = d.h2 i) ∧ (∀ i, row d.h2 i = 0)

private instance (d : RegisterReadout) : Decidable d.Valid := by
  unfold RegisterReadout.Valid
  infer_instance

private theorem success_valid : success.Valid := by decide +kernel
private theorem failure_valid : failure.Valid := by decide +kernel

private theorem primal (d : RegisterReadout) (checked : d.Valid) :
    (law false).IsPoissonWitness (realReadout d.residual) (realReadout d.primal) :=
  verified_witness false _ _ checked.1

private theorem dual (d : RegisterReadout) (checked : d.Valid) :
    reverseAdjoint.backward.IsPoissonWitness (realReadout d.residual) (realReadout d.dual) :=
  verified_witness true _ _ checked.2.1

private theorem orbit_vectors (d : RegisterReadout) (checked : d.Valid) :
    power (law false) 0 (action (law false) (realReadout d.primal)) = realReadout d.h ∧
    power (law false) 1 (action (law false) (realReadout d.primal)) = realReadout d.h1 ∧
    power (law false) 2 (action (law false) (realReadout d.primal)) = realReadout d.h2 ∧
    power (law false) 3 (action (law false) (realReadout d.primal)) = 0 := by
  have initial : action (law false) (realReadout d.primal) = realReadout d.h := by
    rw [action_cast, funext checked.2.2.1]
  have next : action (law false) (realReadout d.h) = realReadout d.h1 := by
    rw [action_cast, funext checked.2.2.2.1]
  have third : action (law false) (realReadout d.h1) = realReadout d.h2 := by
    rw [action_cast, funext checked.2.2.2.2.1]
  have last : action (law false) (realReadout d.h2) = 0 := by
    rw [action_cast, funext checked.2.2.2.2.2]
    funext i
    simp [realReadout]
  exact ⟨initial, by simpa only [power, initial] using next,
    by simpa only [power, initial, next] using third,
    by simpa only [power, initial, next, third] using last⟩

private theorem zero_pairing (f : Register → ℝ) : pairing (law false) f 0 = 0 := by
  simp [pairing, average]

private theorem rate_of_check (d : RegisterReadout) (checked : d.Valid) (b : ℚ)
    (rate : 2 * inner d.residual d.primal - inner d.residual d.residual = b) :
    (law false).varianceRate (realReadout d.primal) = (b : ℝ) := by
  rw [varianceRate_eq_pairing (primal d checked), pairing_cast, pairing_cast]
  have cast := congrArg (fun q : ℚ => (q : ℝ)) rate
  push_cast at cast
  exact cast

private theorem law_nonreversible : ¬IsSelfAdjoint (law false) := by
  intro symmetric
  have flux := (selfAdjoint_iff_detailedBalance.mp symmetric)
    (false, false, false, true) (false, false, true, false)
  change ((1/16 : ℚ) : ℝ) * ((9/32 : ℚ) : ℝ) =
    ((1/16 : ℚ) : ℝ) * ((1/32 : ℚ) : ℝ) at flux
  norm_num at flux

/-- The original nonreversible register admits the exact unit budget by
checked disappearance after three steps. The two potentials differ. -/
theorem half_refresh_finite_memory_accepts :
    (∀ n, 0 < n → normalizedVariance (law false) (realReadout success.residual) n ≤ 1) ∧
      realReadout success.primal ≠ realReadout success.dual ∧ ¬IsSelfAdjoint (law false) := by
  obtain ⟨h0, h1, h2, h3⟩ := orbit_vectors success success_valid
  have p0 : pairing (law false) (realReadout success.dual) (realReadout success.h) = 0 := by
    rw [pairing_cast]
    exact_mod_cast (show inner success.dual success.h = 0 by decide +kernel)
  have p1 : pairing (law false) (realReadout success.dual) (realReadout success.h1) = 0 := by
    rw [pairing_cast]
    exact_mod_cast (show inner success.dual success.h1 = 0 by decide +kernel)
  have p2 : pairing (law false) (realReadout success.dual) (realReadout success.h2) = 0 := by
    rw [pairing_cast]
    exact_mod_cast (show inner success.dual success.h2 = 0 by decide +kernel)
  have hc : pairing (law false) (realReadout success.dual)
      (action (law false) (realReadout success.primal)) = 0 := by
    change pairing (law false) (realReadout success.dual)
      (power (law false) 0 (action (law false) (realReadout success.primal))) = 0
    rw [h0, p0]
  have rate : (law false).varianceRate (realReadout success.primal) = 1 := by
    simpa only [Rat.cast_one] using rate_of_check success success_valid 1 (by decide +kernel)
  refine ⟨?_, ?_, law_nonreversible⟩
  · rw [← rate]
    refine budget_of_finite_memory (law false) reverseAdjoint
      (primal success success_valid) (dual success success_valid) h3 (le_of_eq hc.symm) ?_
    intro n positive before
    have cases : n = 1 ∨ n = 2 := by omega
    rcases cases with rfl | rfl
    · rw [h1, p1, hc]
    · rw [h2, p2, hc]
  · intro h
    have equal := congrFun h (true, true, true, true)
    norm_num [realReadout, success, readout, sign] at equal

private theorem failure_endpoint_zero : pairing (law false) (realReadout failure.dual)
    (action (law false) (realReadout failure.primal)) = 0 := by
  change pairing (law false) (realReadout failure.dual)
    (power (law false) 0 (action (law false) (realReadout failure.primal))) = 0
  rw [(orbit_vectors failure failure_valid).1, pairing_cast]
  exact_mod_cast (show inner failure.dual failure.h = 0 by decide +kernel)

private theorem failure_endpoint_one : pairing (law false) (realReadout failure.dual)
    (power (law false) 1 (action (law false) (realReadout failure.primal))) = -29/16 := by
  rw [(orbit_vectors failure failure_valid).2.1, pairing_cast]
  have check : inner failure.dual failure.h1 = -29/16 := by decide +kernel
  have cast := congrArg (fun q : ℚ => (q : ℝ)) check
  push_cast at cast
  exact cast

private theorem failure_endpoint_two : pairing (law false) (realReadout failure.dual)
    (power (law false) 2 (action (law false) (realReadout failure.primal))) = 1/8 := by
  rw [(orbit_vectors failure failure_valid).2.2.1, pairing_cast]
  have check : inner failure.dual failure.h2 = 1/8 := by decide +kernel
  have cast := congrArg (fun q : ℚ => (q : ℝ)) check
  push_cast at cast
  exact cast

private theorem failure_rate : (law false).varianceRate (realReadout failure.primal) = 675/16 := by
  have rate := rate_of_check failure failure_valid (675/16) (by decide +kernel)
  push_cast at rate
  exact rate

/-- This residual passes the first prefix and violates the exact limiting
budget at the second. Both statements are on the same validated source law. -/
theorem half_refresh_exceeds_after_passing_prefix :
    normalizedVariance (law false) (realReadout failure.residual) 1 = 617/16 ∧
      (law false).varianceRate (realReadout failure.primal) = 675/16 ∧
      normalizedVariance (law false) (realReadout failure.residual) 2 = 677/16 := by
  refine ⟨?_, failure_rate, ?_⟩
  · rw [dual_endpoint (law false) reverseAdjoint (primal failure failure_valid)
      (dual failure failure_valid) Nat.one_pos, failure_rate, failure_endpoint_one,
      failure_endpoint_zero]
    norm_num
  · rw [dual_endpoint (law false) reverseAdjoint (primal failure failure_valid)
      (dual failure failure_valid) (by decide : 0 < 2), failure_rate, failure_endpoint_two,
      failure_endpoint_zero]
    norm_num

private noncomputable def failingSeed : Register → ℝ :=
  action (law false) (realReadout failure.primal)

private def boundaryGenerator (useEntry : Bool) : (Register → ℝ) × ℝ :=
  if useEntry then (realReadout failure.h1, 1) else (0, 1)

private def entryCoefficient (i : Bool) : ℝ := if i then 1 else 0
private def boundaryCoefficient (_ j : Bool) : ℝ := if j then 0 else 1

private noncomputable def failingOutput : ((Register → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
  signedOutput (law false) LinearMap.id (realReadout failure.dual)
    (pairing (law false) (realReadout failure.dual) failingSeed)

/-- Entry and nonnegative two-step closure hold, and every generator is safe
at residue zero. Residue one of the same witness gives a positive output at
horizon two and detects the exceeding prefix. -/
theorem omitted_intermediate_residue_hides_exceedance :
    let T := augment (sourceAction (law false))
    (∀ i, 0 ≤ entryCoefficient i) ∧
    (∀ i j, 0 ≤ boundaryCoefficient i j) ∧
    (T ^ 1) (failingSeed, 1) = combination boundaryGenerator entryCoefficient ∧
    (∀ i, (T ^ 2) (boundaryGenerator i) =
      combination boundaryGenerator (boundaryCoefficient i)) ∧
    (∀ i, failingOutput (boundaryGenerator i) ≤ 0) ∧
    0 < failingOutput (T (boundaryGenerator true)) ∧
    (law false).varianceRate (realReadout failure.primal) <
      normalizedVariance (law false) (realReadout failure.residual) 2 := by
  obtain ⟨_, h1, _, h3⟩ := orbit_vectors failure failure_valid
  change power (law false) 1 failingSeed = _ at h1
  change power (law false) 3 failingSeed = _ at h3
  have at_two : power (law false) 2 (realReadout failure.h1) = 0 := by
    rw [← h1, source_power_add]
    exact h3
  have C : pairing (law false) (realReadout failure.dual) failingSeed = 0 :=
    failure_endpoint_zero
  refine ⟨fun i => ?_, fun i j => ?_, ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · cases i <;> simp [entryCoefficient]
  · cases j <;> simp [boundaryCoefficient]
  · rw [augment_pow_apply, sourceAction_pow_apply, h1]
    simp [combination, entryCoefficient, boundaryGenerator]
  · cases i
    · have stays_zero : power (law false) 2 (0 : Register → ℝ) = 0 := by
        rw [← sourceAction_pow_apply, map_zero]
      simp [augment_pow_apply, sourceAction_pow_apply, stays_zero, combination, boundaryGenerator,
        boundaryCoefficient]
    · simp [augment_pow_apply, sourceAction_pow_apply, at_two, combination, boundaryGenerator,
        boundaryCoefficient]
  · cases i
    · simp [failingOutput, C, boundaryGenerator, zero_pairing]
    · have e := failure_endpoint_one
      change pairing (law false) (realReadout failure.dual) (power (law false) 1 failingSeed)
        = _ at e
      rw [h1] at e
      norm_num [failingOutput, C, boundaryGenerator, e]
  · have e := failure_endpoint_two
    change pairing (law false) (realReadout failure.dual) (power (law false) 2 failingSeed)
      = _ at e
    have next : action (law false) (realReadout failure.h1) = power (law false) 2 failingSeed := by
      rw [← h1]
      rfl
    change 0 < failingOutput (action (law false) (realReadout failure.h1), 1)
    simp [failingOutput, C, next, e]
  · apply lt_of_not_ge
    intro claimed
    have comp := (variance_le_rate_iff (law false) reverseAdjoint (primal failure failure_valid)
      (dual failure failure_valid) (by decide : 0 < 2)).mp claimed
    rw [failure_endpoint_two, failure_endpoint_zero] at comp
    norm_num at comp

/-- The observed endpoint repeats from time zero to time three. The actual
vector has vanished at time three and cannot have returned to its seed. -/
theorem scalar_repetition_does_not_close_the_vector_orbit :
    pairing (law false) (realReadout failure.dual) (power (law false) 3 failingSeed) =
      pairing (law false) (realReadout failure.dual) failingSeed ∧
    power (law false) 3 failingSeed ≠ failingSeed := by
  have disappeared : power (law false) 3 failingSeed = 0 := (orbit_vectors failure failure_valid).2.2.2
  constructor
  · rw [disappeared, zero_pairing, show pairing (law false) (realReadout failure.dual) failingSeed
      = 0 from failure_endpoint_zero]
  · intro returns
    have seed_zero : failingSeed = 0 := returns.symm.trans disappeared
    have later := failure_endpoint_two
    change pairing (law false) (realReadout failure.dual) (power (law false) 2 failingSeed) = _ at later
    rw [← sourceAction_pow_apply, seed_zero, map_zero, zero_pairing] at later
    norm_num at later

end Navier.ObservationCertificates.ResidualOrbit.Regressions
