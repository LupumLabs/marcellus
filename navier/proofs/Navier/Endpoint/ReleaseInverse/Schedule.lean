import Navier.Endpoint.OneRelease
import Navier.PublicInterval
import Navier.Semantics.CyclicFrequencies
import Mathlib.Tactic.NormNum

/-! Exact periodic partition invariance, and schedule comparisons with certified endpoint errors.
The field semigroup uses the fixed stored-rate generator of `PeriodicTransport::evolve`.
The native delay report's radius enters through `Endpoint.Trace` and `Hybrid.Trace`. -/

namespace Navier.ReleaseInverse

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal
open Navier.Semantics
open Navier.Endpoint (Ring State distance distance_symm distance_triangle)
open Navier.Endpoint.Hybrid (Cut advect stationaryEndpoint)

noncomputable section

variable {cells : ℕ} {length : ℝ}

/-- The entire exact hybrid delay, including motion and clock, depends only on elapsed time. -/
theorem advance_partition (c : HybridModel.Coefficients) (steps : List ℝ≥0)
    (x : HybridModel.PilotState cells length) :
    steps.foldl (fun y dt => HybridModel.advance c dt y) x = HybridModel.advance c steps.sum x := by
  induction steps generalizing x with
  | nil => exact (HybridModel.advance_zero c x).symm
  | cons dt rest ih =>
    rw [List.foldl_cons, List.sum_cons, HybridModel.advance_add]
    exact ih _

/-- Finite delay partitions with equal exact sums have the same reference evolution
when the operator and marking are fixed. -/
theorem model_evolve_partition_eq_of_sum [NeZero cells] [Fact (0 < length)]
    (c : HybridModel.Coefficients) (marking : Fin 1 → ℕ)
    {first second : List ℝ≥0} (same : first.sum = second.sum) (x : HybridModel.PilotState cells length) :
    first.foldl (fun y dt => (HybridModel.model cells length c).evolve marking dt y) x =
      second.foldl (fun y dt => (HybridModel.model cells length c).evolve marking dt y) x := by
  change first.foldl (fun y dt => HybridModel.advance c dt y) x =
    second.foldl (fun y dt => HybridModel.advance c dt y) x
  rw [advance_partition, advance_partition, same]

/-- Exact evolution of the real periodic field through a finite partition. -/
theorem field_evolve_partition (c : HybridModel.Coefficients) (steps : List ℝ≥0)
    (q : HybridModel.Field cells) :
    steps.foldl (fun r (dt : ℝ≥0) => FieldSampling.evolve c (dt : ℝ) r) q =
      FieldSampling.evolve c (steps.sum : ℝ) q := by
  induction steps generalizing q with
  | nil => exact (FieldSampling.evolve_zero c q).symm
  | cons dt rest ih =>
    rw [List.foldl_cons, ih, List.sum_cons]
    exact congrArg (fun f : HybridModel.Field cells →L[ℝ] HybridModel.Field cells => f q)
      (HybridModel.flow_add cells c dt rest.sum).symm

/-- The product of the exact Fourier multipliers is the multiplier at elapsed age. -/
theorem multiplier_partition (eigenvalue : ℂ) (steps : List ℝ≥0) :
    (steps.map (fun (dt : ℝ≥0) => Complex.exp (((dt : ℝ) : ℂ) * eigenvalue))).prod =
      Complex.exp (((steps.sum : ℝ) : ℂ) * eigenvalue) := by
  induction steps with
  | nil => simp
  | cons dt rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.sum_cons, NNReal.coe_add, Complex.ofReal_add,
      add_mul, Complex.exp_add]

/-- This is an observation of the actual exact generator evolution, valid for every
finite character and hence for the first mode used by the release inverse. -/
theorem coefficient_evolve_partition [NeZero cells] (c : HybridModel.Coefficients)
    (ψ : AddChar (Fin cells) ℂ) (steps : List ℝ≥0) (q : HybridModel.Field cells) :
    CyclicSpectrum.coefficient ψ
      (steps.foldl (fun r (dt : ℝ≥0) => FieldSampling.evolve c (dt : ℝ) r) q) =
      (steps.map (fun (dt : ℝ≥0) => Complex.exp (((dt : ℝ) : ℂ) * CyclicSpectrum.symbol c ψ))).prod *
        CyclicSpectrum.coefficient ψ q := by
  rw [field_evolve_partition, CyclicSpectrum.coefficient_evolve, multiplier_partition]

theorem first_mode_evolve_partition_eq_of_sum [NeZero cells] (c : HybridModel.Coefficients)
    {first second : List ℝ≥0} (same : first.sum = second.sum) (q : HybridModel.Field cells) :
    CyclicSpectrum.coefficient (CyclicSpectrum.frequency (1 : Fin cells))
      (first.foldl (fun r (dt : ℝ≥0) => FieldSampling.evolve c (dt : ℝ) r) q) =
    CyclicSpectrum.coefficient (CyclicSpectrum.frequency (1 : Fin cells))
      (second.foldl (fun r (dt : ℝ≥0) => FieldSampling.evolve c (dt : ℝ) r) q) := by
  rw [field_evolve_partition, field_evolve_partition, same]

/-- Two half delays of the exact first mode agree with one full delay. -/
theorem first_mode_two_halves [NeZero cells] (c : HybridModel.Coefficients) (q : HybridModel.Field cells) :
    CyclicSpectrum.coefficient (CyclicSpectrum.frequency (1 : Fin cells))
      (FieldSampling.evolve c (1 / 2) (FieldSampling.evolve c (1 / 2) q)) =
    CyclicSpectrum.coefficient (CyclicSpectrum.frequency (1 : Fin cells)) (FieldSampling.evolve c 1 q) := by
  have same : ([1 / 2, 1 / 2] : List ℝ≥0).sum = ([1] : List ℝ≥0).sum := by
    apply NNReal.coe_injective
    norm_num [List.sum_cons]
  simpa using first_mode_evolve_partition_eq_of_sum c same q

/-- With nonzero launch coefficient and nonzero radial decay, equal exact observations
force equal elapsed ages, regardless of the delay partition. -/
theorem coefficient_evolve_partition_age_iff [NeZero cells] (c : HybridModel.Coefficients)
    (ψ : AddChar (Fin cells) ℂ) (q : HybridModel.Field cells)
    (launch : CyclicSpectrum.coefficient ψ q ≠ 0) (decay : (CyclicSpectrum.symbol c ψ).re ≠ 0)
    (first second : List ℝ≥0) :
    CyclicSpectrum.coefficient ψ
      (first.foldl (fun r (dt : ℝ≥0) => FieldSampling.evolve c (dt : ℝ) r) q) =
    CyclicSpectrum.coefficient ψ
      (second.foldl (fun r (dt : ℝ≥0) => FieldSampling.evolve c (dt : ℝ) r) q) ↔ first.sum = second.sum := by
  rw [field_evolve_partition, field_evolve_partition]
  constructor
  · intro observed
    rw [CyclicSpectrum.coefficient_evolve, CyclicSpectrum.coefficient_evolve] at observed
    have h := Complex.norm_exp_eq_iff_re_eq.mp (congrArg norm (mul_right_cancel₀ launch observed))
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    exact NNReal.coe_injective (mul_right_cancel₀ decay h)
  · intro same
    rw [same]

section Release

variable {ring : Ring} {domain : Navier.Spatial.Domain}

private theorem delay_zero (velocity : ℝ) (x : Cut ring domain) : x.delay velocity 0 = x := by
  cases x <;> simp [Cut.delay, advect, ring.endpoint_zero]

private theorem delay_add (velocity : ℝ) (x : Cut ring domain) (first second : ℝ≥0) :
    x.delay velocity (first + second) = (x.delay velocity first).delay velocity second := by
  cases x <;> simp only [Cut.delay, NNReal.coe_add, ring.endpoint_add, advect, mul_add,
    AddCircle.coe_add, add_assoc]

/-- Hybrid trace cuts also collapse a consecutive delay partition. -/
theorem cut_delay_partition (velocity : ℝ) (steps : List ℝ≥0) (x : Cut ring domain) :
    steps.foldl (fun y dt => y.delay velocity dt) x = x.delay velocity steps.sum := by
  induction steps generalizing x with
  | nil => exact (delay_zero velocity x).symm
  | cons dt rest ih =>
    rw [List.foldl_cons, List.sum_cons, delay_add]
    exact ih _

/-- The exact one-release endpoint preserves the elapsed sum on each side of the
release. This also preserves the packet position at release when it is moving. -/
theorem one_release_partition_eq_of_sums (velocity : ℝ) (stock : ℝ≥0) (x : Cut ring domain)
    {before after before' after' : List ℝ≥0}
    (sameBefore : before.sum = before'.sum) (sameAfter : after.sum = after'.sum) :
    after.foldl (fun y dt => y.delay velocity dt)
      ((before.foldl (fun y dt => y.delay velocity dt) x).release stock) =
    after'.foldl (fun y dt => y.delay velocity dt)
      ((before'.foldl (fun y dt => y.delay velocity dt) x).release stock) := by
  simp only [cut_delay_partition, sameBefore, sameAfter]

/-- The split schedule reaches the exact endpoint at the advected release position. -/
theorem release_partition_endpoint (velocity : ℝ) (stock : ℝ≥0) (field : State ring)
    (point : Navier.Spatial.Position domain) (before after : List ℝ≥0) :
    after.foldl (fun (y : Cut ring domain) dt => y.delay velocity dt)
      ((before.foldl (fun (y : Cut ring domain) dt => y.delay velocity dt)
        (.present field point)).release stock) =
    .released (stationaryEndpoint ring domain stock field (advect point velocity before.sum)
      ((before.sum + after.sum : ℝ≥0) : ℝ) (before.sum : ℝ)) := by
  rw [cut_delay_partition, cut_delay_partition]
  simp only [Cut.delay, Cut.release]
  congr 1
  simp only [stationaryEndpoint, NNReal.coe_add, add_sub_cancel_left, ring.endpoint_add]
  change ring.endpoint (after.sum : ℝ)
      (ring.endpoint (before.sum : ℝ) field +
        Navier.Endpoint.Hybrid.stationaryDeposit ring domain stock (advect point velocity before.sum)) = _
  exact map_add _ _ _

/-- Two certified installed delay traces at the same elapsed age can differ by
the sum of their carried radii. `CommittedHistory.History.evidence` supplies these traces. -/
theorem delay_traces_distance_le {source firstTarget secondTarget : State ring}
    (first : Navier.Endpoint.Trace ring source firstTarget) (second : Navier.Endpoint.Trace ring source secondTarget)
    (same : first.elapsed = second.elapsed) :
    distance firstTarget secondTarget ≤ (first.radius : ℝ) + second.radius := by
  have hSecond := second.error
  rw [← same, distance_symm secondTarget] at hSecond
  exact (distance_triangle firstTarget (ring.endpoint (first.elapsed : ℝ) source) secondTarget).trans
    (add_le_add first.error hSecond)

/-- The local-radius specification permits distinct endpoints even for the same
elapsed time. Here the distance between two half delays and one full delay equals
the sum of their certified radii. Both endpoints are nonnegative with equal mass. -/
theorem certified_two_halves_and_one_can_differ (ring : Ring) :
    ∃ (source candidate : State ring) (split : Navier.Endpoint.Trace ring source candidate)
      (whole : Navier.Endpoint.Trace ring source source),
      split.elapsed = 1 ∧ whole.elapsed = 1 ∧ split.radius = 1 ∧ whole.radius = 0 ∧
        distance candidate source = 1 ∧ (∀ i, 0 ≤ candidate i) ∧ (∑ i, candidate i) = ∑ i, source i := by
  classical
  let i : Fin ring.cells := ⟨0, by have h := ring.minimum; omega⟩
  let j : Fin ring.cells := ⟨1, by have h := ring.minimum; omega⟩
  have different : i ≠ j := by intro same; have h := congrArg Fin.val same; simp [i, j] at h
  let source : State ring := fun _ => 1
  let candidate : State ring := fun k => source k + (if i = k then (1 / 2 : ℝ) else 0) -
    (if j = k then (1 / 2 : ℝ) else 0)
  have hAbs (k : Fin ring.cells) : |candidate k - source k| =
      (if i = k then (1 / 2 : ℝ) else 0) + (if j = k then (1 / 2 : ℝ) else 0) := by
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact (different (hi.trans hj.symm)).elim
    all_goals norm_num [candidate, source, hi, hj]
  have hDistance : distance candidate source = 1 := by
    simp [distance, hAbs, Finset.sum_add_distrib]
    norm_num
  have stationary (duration : ℝ) : ring.endpoint duration source = source := ring.endpoint_constant duration 1
  let exactStep (dt : ℝ≥0) : Navier.Endpoint.Step source source := ⟨dt, 0, by simp [stationary, distance]⟩
  let split : Navier.Endpoint.Trace ring source candidate :=
    .cons (exactStep (1 / 2)) (.cons ⟨1 / 2, 1, by rw [stationary]; exact hDistance.le⟩ (.nil _))
  let whole : Navier.Endpoint.Trace ring source source := .cons (exactStep 1) (.nil _)
  refine ⟨source, candidate, split, whole, ?_, ?_, ?_, ?_, hDistance, ?_, ?_⟩
  · apply NNReal.coe_injective
    norm_num [split, exactStep, Navier.Endpoint.Trace.elapsed]
  · simp [whole, exactStep, Navier.Endpoint.Trace.elapsed]
  · simp [split, exactStep, Navier.Endpoint.Trace.radius]
  · simp [whole, exactStep, Navier.Endpoint.Trace.radius]
  · intro k
    by_cases hi : i = k <;> by_cases hj : j = k <;> norm_num [candidate, source, hi, hj]
  · simp [candidate, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Matching the elapsed time and release cut gives a common nominal endpoint even
for moving packets. Each actual endpoint carries its own certified budget. -/
theorem release_traces_distance_le {stock cut : ℝ≥0} {velocity : ℝ}
    {source firstTarget secondTarget : State ring} {point : Navier.Spatial.Position domain}
    (first : Navier.Endpoint.Hybrid.Trace ring domain stock velocity (.present source point) (.released firstTarget))
    (second : Navier.Endpoint.Hybrid.Trace ring domain stock velocity (.present source point) (.released secondTarget))
    (same : first.elapsed = second.elapsed) (firstRelease : first.releaseTimes = [cut])
    (secondRelease : second.releaseTimes = [cut]) :
    distance firstTarget secondTarget ≤
      ((first.grade (Cut.present source point).zeroGrade).fieldRadius : ℝ) +
      (second.grade (Cut.present source point).zeroGrade).fieldRadius := by
  let common := stationaryEndpoint ring domain stock source (advect point velocity cut) first.elapsed cut
  have hFirst := first.from_origin.field_bound
  have hSecond := second.from_origin.field_bound
  rw [first.reference_at_release firstRelease] at hFirst
  rw [second.reference_at_release secondRelease, ← same] at hSecond
  exact (distance_triangle firstTarget common secondTarget).trans
    (add_le_add hFirst ((distance_symm common secondTarget).le.trans hSecond))

end Release

/-- A scalar backward-Euler control at decay rate one. Each factor is the
rational update `(1 + dt)⁻¹` for that surrogate. -/
def backwardEulerControl (steps : List ℚ) : ℚ := (steps.map (fun dt => (1 + dt)⁻¹)).prod

/-- An unrecorded backward-Euler partition aliases two different post-release ages. -/
theorem backwardEuler_control_alias :
    ([1 / 2, 1 / 2] : List ℚ).sum ≠ ([5 / 4] : List ℚ).sum ∧
      backwardEulerControl [1 / 2, 1 / 2] = 4 / 9 ∧ backwardEulerControl [5 / 4] = 4 / 9 := by
  norm_num [backwardEulerControl, List.sum_cons]

/-- Moving the release boundary can keep the total duration unchanged. These two
positive schedules give the same backward-Euler control but distinct exact age multipliers. -/
theorem moved_release_equal_horizon_control :
    ([1, 1 / 2, 1 / 2] : List ℚ).sum = ([3 / 4, 5 / 4] : List ℚ).sum ∧
      (1 : ℚ) ≠ 3 / 4 ∧ backwardEulerControl [1 / 2, 1 / 2] = backwardEulerControl [5 / 4] ∧
      Real.exp (- (1 : ℝ)) ≠ Real.exp (- (5 / 4 : ℝ)) := by
  refine ⟨by norm_num [List.sum_cons], by norm_num, ?_, ?_⟩
  · exact backwardEuler_control_alias.2.1.trans backwardEuler_control_alias.2.2.symm
  · intro h
    have same := Real.exp_injective h
    norm_num at same

private def fourCellDiffusion : HybridModel.Coefficients := ⟨1 / 2, 1 / 2, 0⟩

private def fourCellCenterDeposit : HybridModel.Field 4 :=
  letI : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  HybridModel.deposit (N := 4) (L := 4) 0 ⟨0, 1⟩

private theorem fourCellCenterDeposit_eq : fourCellCenterDeposit = Pi.single 0 1 := by
  letI : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  have representative := AddCircle.equivIco_coe_of_mem
    (by norm_num : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 4))
  rw [AddCircle.coe_zero] at representative
  have coordinate : HybridModel.coordinate 4 (0 : AddCircle (4 : ℝ)) = 0 := by
    simp [HybridModel.coordinate, representative]
  have zeroCell : (Fin.intCast (0 : ℤ) : Fin 4) = 0 := by decide
  simp [fourCellCenterDeposit, HybridModel.deposit, coordinate, zeroCell]

/-- The two release cuts in the control also give different actual exact periodic
first-mode observations of a unit release at the origin of a four-cell ring. -/
theorem moved_release_distinct_exact_first_mode :
    CyclicSpectrum.coefficient (CyclicSpectrum.frequency (1 : Fin 4))
      (FieldSampling.evolve fourCellDiffusion (1 / 2)
        (FieldSampling.evolve fourCellDiffusion (1 / 2) fourCellCenterDeposit)) ≠
    CyclicSpectrum.coefficient (CyclicSpectrum.frequency (1 : Fin 4))
      (FieldSampling.evolve fourCellDiffusion (5 / 4) fourCellCenterDeposit) := by
  let ψ := CyclicSpectrum.frequency (1 : Fin 4)
  have launch : CyclicSpectrum.coefficient ψ fourCellCenterDeposit ≠ 0 := by
    rw [fourCellCenterDeposit_eq]
    simp [CyclicSpectrum.coefficient_apply, Pi.single_apply, apply_ite]
  have decay : (CyclicSpectrum.symbol fourCellDiffusion ψ).re ≠ 0 := by
    rw [CyclicSpectrum.frequency_symbol_re]
    simp only [show (1 : Fin 4).val = 1 by decide, Nat.cast_one, Nat.cast_ofNat]
    rw [show 2 * Real.pi * 1 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num [fourCellDiffusion]
  have distinct : ([1 / 2, 1 / 2] : List ℝ≥0).sum ≠ ([5 / 4] : List ℝ≥0).sum := by
    intro eq
    have h := congrArg (fun t : ℝ≥0 => (t : ℝ)) eq
    norm_num [List.sum_cons] at h
  simpa [ψ] using (coefficient_evolve_partition_age_iff fourCellDiffusion ψ fourCellCenterDeposit
    launch decay [1 / 2, 1 / 2] [5 / 4]).not.mpr distinct

section RoundedClock

open Aeneas Aeneas.Std Result MinervaExtract NavierSource Navier.SourceProofs

private def clockZero : F64 := ⟨0#u64⟩
private def clockTiny : F64 := ⟨4363988038922010624#u64⟩
private def clockOne : F64 := ⟨4607182418800017408#u64⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem decoded_clock_words :
    Navier.Endpoint.decode clockTiny.bits = 1 / (2 : ℚ) ^ 54 ∧
    Navier.Endpoint.decode clockOne.bits = 1 := by
  norm_num [clockTiny, clockOne, Navier.Endpoint.decode, Word.magnitude, Word.exponent, Word.fraction]

/-- With the stated native subtraction results, the extracted interval constructor
keeps the same final clock word but admits different exact sums of duration words. -/
theorem admitted_rounded_clock_partition [PublicTypes] [PublicOperations]
    (first : NavierSource.hybrid.interval.duration_between clockZero clockTiny = ok clockTiny)
    (second : NavierSource.hybrid.interval.duration_between clockTiny clockOne = ok clockOne)
    (whole : NavierSource.hybrid.interval.duration_between clockZero clockOne = ok clockOne) :
    NavierSource.hybrid.interval.DelayInterval.new clockZero clockTiny = ok (.Ok ⟨clockTiny, clockTiny⟩) ∧
    NavierSource.hybrid.interval.DelayInterval.new clockTiny clockOne = ok (.Ok ⟨clockOne, clockOne⟩) ∧
    NavierSource.hybrid.interval.DelayInterval.new clockZero clockOne = ok (.Ok ⟨clockOne, clockOne⟩) ∧
    Navier.Endpoint.decode clockTiny.bits + Navier.Endpoint.decode clockOne.bits ≠
      Navier.Endpoint.decode clockOne.bits := by
  have hTiny : Interval.Valid ⟨clockTiny, clockTiny⟩ := by
    norm_num [clockTiny, Interval.Valid, Interval.Finite, Interval.PositiveFinite, Word.exponent]
  have hOne : Interval.Valid ⟨clockOne, clockOne⟩ := by
    norm_num [clockOne, Interval.Valid, Interval.Finite, Interval.PositiveFinite, Word.exponent]
  refine ⟨(PublicInterval.success_iff _ _ _).mpr ⟨first, hTiny, rfl⟩,
    (PublicInterval.success_iff _ _ _).mpr ⟨second, hOne, rfl⟩,
    (PublicInterval.success_iff _ _ _).mpr ⟨whole, hOne, rfl⟩, ?_⟩
  rw [decoded_clock_words.1, decoded_clock_words.2]
  norm_num

end RoundedClock

end
end Navier.ReleaseInverse

/-- info: 'Navier.ReleaseInverse.model_evolve_partition_eq_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.model_evolve_partition_eq_of_sum

/-- info: 'Navier.ReleaseInverse.coefficient_evolve_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.coefficient_evolve_partition

/-- info: 'Navier.ReleaseInverse.one_release_partition_eq_of_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.one_release_partition_eq_of_sums

/-- info: 'Navier.ReleaseInverse.release_partition_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.release_partition_endpoint

/-- info: 'Navier.ReleaseInverse.release_traces_distance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.release_traces_distance_le

/-- info: 'Navier.ReleaseInverse.certified_two_halves_and_one_can_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.certified_two_halves_and_one_can_differ

/-- info: 'Navier.ReleaseInverse.moved_release_equal_horizon_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.moved_release_equal_horizon_control

/-- info: 'Navier.ReleaseInverse.moved_release_distinct_exact_first_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.moved_release_distinct_exact_first_mode

/-- info: 'Navier.ReleaseInverse.admitted_rounded_clock_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.admitted_rounded_clock_partition
