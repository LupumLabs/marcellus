import Navier.TractionCap.Work
import Navier.TractionCap.Regressions

/-! Actual emitted calls compose with independently supplied stationary work
and norm estimates. Nonzero available cap does not imply nonzero actual work.
The examples are scalar ledgers, without asserting physical realizability.
-/

open Aeneas Aeneas.Std Result WP NavierTractionCapSource
open Navier.TractionCap.Arithmetic Navier.TractionCap.Numeric Navier.TractionCap.Work
open Navier.SourceProofs.Inventory
open Navier.Semantics.TractionCapBoundary
open MeasureTheory Set Filter

namespace Navier.TractionCap.WorkRegressions

set_option autoImplicit false

noncomputable section

/-- A nonzero initial radius and available cap, with positive checked horizon.
The radius and height bounds are two; tolerance is supplied independently. -/
def nonzeroInput (tolerance : Std.U64) : StationaryWitness :=
  let one : RawRatio := ⟨1#u64, 1#u64⟩
  let two : RawRatio := ⟨2#u64, 1#u64⟩
  ⟨⟨one, one, one, one, one⟩, one, one, one, one, one, one,
    two, one, two, ⟨tolerance, 1#u64⟩⟩

private theorem at_least_accept (a b : Natural) (stage : free_surface.traction_cap.Stage)
    (ordered : denote b ≤ denote a) :
    free_surface.traction_cap.at_least a b stage = ok (.Ok ()) := by
  obtain ⟨order, called, meaning⟩ := spec_imp_exists (compare_spec a b)
  unfold free_surface.traction_cap.at_least
  rw [called, bind_tc_ok]
  cases order with
  | lt => change denote a < denote b at meaning; omega
  | eq => rfl
  | gt => rfl

private theorem initial_call (tolerance : Std.U64) :
    free_surface.traction_cap.initial_power (nonzeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.initial_power (nonzeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.initial_power
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, nonzeroInput] at left_value right_value
    rw [at_least_accept left right .InitialPower (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem cap_call (tolerance : Std.U64) :
    free_surface.traction_cap.cap_forcing (nonzeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.cap_forcing (nonzeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.cap_forcing
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, nonzeroInput] at left_value right_value
    rw [at_least_accept left right .CapForcing (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem radius_call (tolerance : Std.U64) :
    free_surface.traction_cap.radius (nonzeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.radius (nonzeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.radius
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨first, reply, same, first_value⟩
    simp only [same, bind_tc_ok]
    step with product_exact_spec as ⟨second, reply, same, second_value⟩
    simp only [same, bind_tc_ok]
    step with product_exact_spec as ⟨third, reply, same, third_value⟩
    simp only [same, bind_tc_ok]
    step with product_exact_spec as ⟨fourth, reply, same, fourth_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, nonzeroInput] at left_value first_value second_value third_value fourth_value
    obtain ⟨sum1, sum1_call, sum1_value⟩ := add_exact first second .Radius (by
      rw [first_value, second_value]; decide)
    rw [sum1_call, bind_tc_ok]
    simp only [bind_tc_ok]
    obtain ⟨sum2, sum2_call, sum2_value⟩ := add_exact sum1 third .Radius (by
      rw [sum1_value, first_value, second_value, third_value]; decide)
    rw [sum2_call, bind_tc_ok]
    simp only [bind_tc_ok]
    obtain ⟨sum3, sum3_call, sum3_value⟩ := add_exact sum2 fourth .Radius (by
      rw [sum2_value, sum1_value, first_value, second_value, third_value, fourth_value]; decide)
    rw [sum3_call, bind_tc_ok]
    simp only [bind_tc_ok]
    rw [at_least_accept left sum3 .Radius (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem height_call (tolerance : Std.U64) :
    free_surface.traction_cap.height (nonzeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.height (nonzeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.height
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, nonzeroInput] at left_value right_value
    rw [at_least_accept left right .Height (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

theorem source_nonzero_success :
    free_surface.traction_cap.check_stationary (nonzeroInput 3#u64) =
      ok (.Ok ⟨nonzeroInput 3#u64, .BelowTolerance⟩) := by
  simp only [free_surface.traction_cap.check_stationary,
    initial_call, cap_call, radius_call, height_call, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem source_nonzero_tolerance_equality :
    free_surface.traction_cap.check_stationary (nonzeroInput 2#u64) =
      ok (.Ok ⟨nonzeroInput 2#u64, .Inconclusive⟩) := by
  simp only [free_surface.traction_cap.check_stationary,
    initial_call, cap_call, radius_call, height_call, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private def constantPremises (tolerance : Std.U64) (a : ℝ) (ha : 0 ≤ a) (initial : a ≤ 1) :
    WorkPremises (nonzeroInput tolerance) (fun _ => a) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuousOn_const, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ha
  · intro t ht
    exact hasDerivAt_const t a
  · intro t ht
    norm_num
  · simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_one,
      div_one, one_pow] using initial

private def zeroNorms (tolerance : Std.U64) {e : ℝ → ℝ}
    (nonnegative : ∀ t ∈ Icc 0 (ratioValue (nonzeroInput tolerance).horizon), 0 ≤ e t) :
    TraceKornPremises (nonzeroInput tolerance) e (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  constructor
  · intro t ht; norm_num
  · intro t ht; norm_num
  · intro t ht; norm_num
  · intro t ht; norm_num
  · intro t ht
    simpa using nonnegative t (Ioo_subset_Icc_self ht)
  · intro t ht; simp
  · intro t ht; norm_num
  · intro t ht; simp

theorem emitted_nonzero_cap_zero_work_radius : Real.sqrt (1 : ℝ) ≤ 2 := by
  have premises := constantPremises 3#u64 1 (by norm_num) (by norm_num)
  have bound := checked_radius_bound_of_trace_korn (nonzeroInput 3#u64)
    ⟨nonzeroInput 3#u64, .BelowTolerance⟩ source_nonzero_success premises
    (zeroNorms 3#u64 premises.nonnegative) (by intro t ht; simp)
  simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_ofNat,
    Nat.cast_one, div_one] using bound

theorem emitted_nonzero_cap_zero_work_signed_height : |(-1 : ℝ)| ≤ 2 := by
  have premises := constantPremises 3#u64 1 (by norm_num) (by norm_num)
  have bound := checked_height_bound_of_trace_korn (nonzeroInput 3#u64)
    ⟨nonzeroInput 3#u64, .BelowTolerance⟩ source_nonzero_success premises
    (zeroNorms 3#u64 premises.nonnegative) (by intro t ht; simp)
    (observation := -1) (by norm_num [nonzeroInput, ratioValue])
  simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_ofNat,
    Nat.cast_one, div_one] using bound

theorem emitted_nonzero_cap_zero_work_strict_accuracy : |(-1 : ℝ)| < 3 := by
  have premises := constantPremises 3#u64 1 (by norm_num) (by norm_num)
  have bound := checked_strict_accuracy_of_trace_korn (nonzeroInput 3#u64)
    ⟨nonzeroInput 3#u64, .BelowTolerance⟩ source_nonzero_success rfl premises
    (zeroNorms 3#u64 premises.nonnegative) (by intro t ht; simp)
    (observation := -1) (by norm_num [nonzeroInput, ratioValue])
  simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_ofNat,
    Nat.cast_one, div_one] using bound

/-- Negative work supplies energy in the signed balance. The trace, Korn,
kinetic and quartic estimates are all equalities at these norm values. -/
theorem emitted_adverse_signed_work_radius : Real.sqrt (1 : ℝ) ≤ 2 := by
  have premises : WorkPremises (nonzeroInput 3#u64) (fun _ => 1) (fun _ => 0)
      (fun _ => 1 / 2) (fun _ => -1) := by
    refine ⟨continuousOn_const, ?_, ?_, ?_, ?_⟩
    · intro t ht; norm_num
    · intro t ht; exact hasDerivAt_const t 1
    · intro t ht; norm_num
    · norm_num [nonzeroInput, ratioValue]
  have norms : TraceKornPremises (nonzeroInput 3#u64) (fun _ => 1)
      (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2)
      (fun _ => 1) := by
    constructor <;> intro t ht <;> norm_num [nonzeroInput, ratioValue]
  have bound := checked_radius_bound_of_trace_korn (nonzeroInput 3#u64)
    ⟨nonzeroInput 3#u64, .BelowTolerance⟩ source_nonzero_success premises norms
    (by intro t ht; norm_num [nonzeroInput, ratioValue])
  simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_ofNat,
    Nat.cast_one, div_one] using bound

/-- Equality of the proposed height bound and tolerance retains its non-strict
height conclusion while the actual emitted decision remains inconclusive. -/
theorem emitted_equality_inconclusive_still_bounds :
    (⟨nonzeroInput 2#u64, .Inconclusive⟩ : free_surface.traction_cap.Checked).accuracy =
      .Inconclusive ∧ |(-1 : ℝ)| ≤ 2 := by
  refine ⟨rfl, ?_⟩
  have premises := constantPremises 2#u64 1 (by norm_num) (by norm_num)
  have bound := checked_height_bound_of_trace_korn (nonzeroInput 2#u64)
    ⟨nonzeroInput 2#u64, .Inconclusive⟩ source_nonzero_tolerance_equality premises
    (zeroNorms 2#u64 premises.nonnegative) (by intro t ht; simp)
    (observation := -1) (by norm_num [nonzeroInput, ratioValue])
  simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_ofNat,
    Nat.cast_one, div_one] using bound

theorem emitted_zero_energy_nonzero_cap_radius : Real.sqrt (0 : ℝ) ≤ 2 := by
  have premises := constantPremises 3#u64 0 (by norm_num) (by norm_num)
  have bound := checked_radius_bound_of_trace_korn (nonzeroInput 3#u64)
    ⟨nonzeroInput 3#u64, .BelowTolerance⟩ source_nonzero_success premises
    (zeroNorms 3#u64 premises.nonnegative) (by intro t ht; simp)
  simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_ofNat,
    Nat.cast_one, div_one] using bound

theorem emitted_zero_cap_zero_radius : Real.sqrt (0 : ℝ) ≤ 0 := by
  let w := Navier.TractionCap.Regressions.zeroInput Navier.TractionCap.Regressions.unitRatio
  have premises : WorkPremises w (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    refine ⟨continuousOn_const, ?_, ?_, ?_, ?_⟩
    · intro t ht; norm_num
    · intro t ht; exact hasDerivAt_const t 0
    · intro t ht; norm_num
    · norm_num [w, Navier.TractionCap.Regressions.zeroInput, ratioValue]
  have norms : TraceKornPremises w (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    constructor <;> intro t ht <;> simp
  have bound := checked_radius_bound_of_trace_korn w ⟨w, .BelowTolerance⟩
    Navier.TractionCap.Regressions.source_success premises norms (by intro t ht; simp)
  simpa only [w, Navier.TractionCap.Regressions.zeroInput, ratioValue,
    Navier.TractionCap.Regressions.zeroRatio, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_zero,
    Nat.cast_one, zero_div] using bound

private def afterHorizonEnergy (t : ℝ) : ℝ := 1 + (max 0 (t - 1)) ^ 2

private def horizonPremises : WorkPremises (nonzeroInput 3#u64)
    afterHorizonEnergy (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.add ((continuous_const.max
      (continuous_id.sub continuous_const)).pow 2)).continuousOn
  · intro t ht
    dsimp [afterHorizonEnergy]
    positivity
  · intro t ht
    have before : t < 1 := by simpa only [nonzeroInput, ratioValue,
      UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_one, div_one] using ht.2
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds before] with s hs
    simp only [afterHorizonEnergy, max_eq_left (by linarith : s - 1 ≤ 0)]
    norm_num
  · intro t ht; norm_num
  · norm_num [afterHorizonEnergy, nonzeroInput, ratioValue]

/-- Interior-time premises at the checked horizon do not establish a bound
after that horizon. The displayed trajectory is continuous even outside it. -/
theorem emitted_bound_stops_at_checked_horizon :
    Real.sqrt (afterHorizonEnergy (ratioValue (nonzeroInput 3#u64).horizon)) ≤
      ratioValue (nonzeroInput 3#u64).radius_upper ∧
    ratioValue (nonzeroInput 3#u64).radius_upper ^ 2 < afterHorizonEnergy 3 := by
  constructor
  · exact checked_radius_bound_of_trace_korn (nonzeroInput 3#u64)
      ⟨nonzeroInput 3#u64, .BelowTolerance⟩ source_nonzero_success horizonPremises
      (zeroNorms 3#u64 horizonPremises.nonnegative) (by intro t ht; simp)
  · norm_num [afterHorizonEnergy, nonzeroInput, ratioValue]

/-- A complete Cartesian cap and the top trace share the unit point measure.
The nonzero available cap and energy coexist with zero actual boundary work. -/
theorem emitted_stationary_boundary_radius : Real.sqrt (1 : ℝ) ≤ 2 := by
  let projected : Measure Unit := Measure.dirac ()
  have zero_horizontal : horizontal (0 : Cartesian) = 0 := by
    ext i
    fin_cases i <;> simp [horizontal]
  have zero_cap : capSquared 0 0 (0 : Cartesian) = 0 := by
    simp [capSquared, zero_horizontal]
  have top_mem : ∀ t ∈ Ioo 0 (ratioValue (nonzeroInput 3#u64).horizon),
      MemLp (fun _ : Unit => (0 : Cartesian)) 2 projected := by
    intro t ht
    exact MemLp.zero
  have boundary_mem : ∀ t ∈ Ioo 0 (ratioValue (nonzeroInput 3#u64).horizon),
      MemLp (fun _ : Unit => stationaryBoundary 0 0 0 0 0) 2 projected := by
    intro t ht
    simp only [stationaryBoundary, sub_self, boundary, zero_smul, smul_zero]
    exact MemLp.zero
  have premises := constantPremises 3#u64 1 (by norm_num) (by norm_num)
  have bound := checked_radius_bound_of_stationary_boundary
    (nonzeroInput 3#u64) ⟨nonzeroInput 3#u64, .BelowTolerance⟩ source_nonzero_success
    projected (M := 0) (by norm_num)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (by simp only [sub_self, zero_cap]; exact integrable_zero Unit ℝ projected)
    (by simp only [sub_self, zero_cap, integral_zero]; norm_num [nonzeroInput, ratioValue])
    (fun _ _ => 0) (fun _ _ => 0) (by intro t ht; simp)
    (fun _ _ => 0) boundary_mem top_mem premises
    (zeroNorms 3#u64 premises.nonnegative)
    (by intro t ht; simp)
    (by intro t ht; change (0 : ℝ) = ‖(0 : Lp Cartesian 2 projected)‖; simp)
  simpa only [nonzeroInput, ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.cast_ofNat,
    Nat.cast_one, div_one] using bound

end

end Navier.TractionCap.WorkRegressions

/-- info: 'Navier.TractionCap.WorkRegressions.nonzeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.nonzeroInput

/-- info: 'Navier.TractionCap.WorkRegressions.source_nonzero_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.source_nonzero_success

/-- info: 'Navier.TractionCap.WorkRegressions.source_nonzero_tolerance_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.source_nonzero_tolerance_equality

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_signed_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_signed_height

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_strict_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_strict_accuracy

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_adverse_signed_work_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_adverse_signed_work_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_equality_inconclusive_still_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_equality_inconclusive_still_bounds

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_zero_energy_nonzero_cap_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_zero_energy_nonzero_cap_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_zero_cap_zero_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_zero_cap_zero_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_bound_stops_at_checked_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_bound_stops_at_checked_horizon

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_stationary_boundary_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.WorkRegressions.emitted_stationary_boundary_radius
