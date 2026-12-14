import Navier.FreeSurface.ResidualFinish
import Navier.FreeSurface.ResidualMomentRegressions
import Navier.FreeSurface.ResidualKinematicRegressions

/-! Exact source-call controls for the private completion helper. No fixture asserts check_completion reachability. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualMoment Navier.FreeSurface.ResidualFinish

namespace Navier.FreeSurface.ResidualFinishRegressions

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

attribute [local irreducible] natValue signedValue coefficient timeNumerator

def zeroPhase : PhaseArray := Array.repeat 2#usize zero

def constant (x : Signed) : Stored := replace zero 0#usize x

def constantPhase (x : Signed) : PhaseArray := Array.repeat 2#usize (constant x)

theorem constant_coefficient (x : Signed) (i : Nat) :
    coefficient (constant x) i = if i = 0 then signedValue x else 0 := by
  unfold constant
  rw [coefficient_replace_formula]
  by_cases at_zero : i = 0
  · subst i
    simp only [show (0#usize : Std.Usize).val = 0 from rfl,
      if_pos (by decide : (0 : Nat) < 12), ↓reduceIte]
  · simp only [show (0#usize : Std.Usize).val = 0 from rfl,
      if_neg (Ne.symm at_zero), zero_coefficient, if_neg at_zero]

private theorem constant_bound (x : Signed) (small : (signedValue x).natAbs ≤ 1) :
    MagnitudeBound (constant x) 1 :=
  magnitude_replace _ _ _ 1 (zero_magnitude_bound 1) small

private theorem units : ∃ one : Natural, ∃ x : Signed,
    natValue one = 1 ∧ Canonical x ∧ signedValue x = 1 := by
  obtain ⟨one, _, value⟩ := spec_imp_exists (natural_spec 1#u64)
  obtain ⟨x, _, canonical, exact_value⟩ := spec_imp_exists (ResidualArithmetic.positive_spec one)
  change natValue one = 1 at value
  refine ⟨one, x, value, canonical, ?_⟩
  simpa only [value, Nat.cast_one] using exact_value

def unitContext (one : Natural) : Context := {
  kappa_denominator := one
  kappa_native := one
  kappa_target := one
  native_denominator := one
  alpha_numerator := one
  alpha_denominator := one
  density_denominator := one
  depth_denominator_fourth := one
  depth_square_numerator := one
  depth_square_denominator := one
  density_load_scale := one
  density_strain_scale := one
  density_mass_scale := one
  auxiliary_scale := one
  chart := zero
  mass := zero
  beta := free_surface.residual.arithmetic.Signed.ZERO }

def zeroSlab : Slab := ⟨zeroPhase, zeroPhase, zeroPhase, zeroPhase,
  zeroPhase, zeroPhase, zeroPhase, zeroPhase⟩

def negativeSlab (one : Signed) : Slab := ⟨zeroPhase, zeroPhase, constantPhase one, zeroPhase,
  constantPhase one, zeroPhase, constantPhase one, zeroPhase⟩

private theorem zero_phase_bound (phase : Fin 2) : MagnitudeBound (arrayEntry zeroPhase phase) 1 := by
  simpa only [zeroPhase, arrayEntry, Array.repeat, List.getElem_replicate] using zero_magnitude_bound 1

private theorem constant_phase_bound (one : Signed) (value : signedValue one = 1) (phase : Fin 2) :
    MagnitudeBound (arrayEntry (constantPhase one) phase) 1 := by
  simpa only [constantPhase, arrayEntry, Array.repeat, List.getElem_replicate] using
    constant_bound one (by rw [value]; decide)

set_option exponentiation.threshold 8192 in
private theorem finite_capacity :
    1000000 * momentLcm * momentLcm * scale * scale < capacity := by
  norm_num [momentLcm, scale, capacity, Navier.SourceProofs.Inventory.radix]

private theorem phase_bound (a0 a1 b0 b1 : PhaseArray)
    (left : ∀ phase slot, MagnitudeBound (phaseLeft a0 a1 phase slot) 1)
    (right : ∀ phase slot, MagnitudeBound (phaseRight b0 b1 phase slot) 1)
    (phase : Nat) : (phaseTerm a0 a1 b0 b1 phase).natAbs ≤ 24 * (144 * momentLcm) := by
  unfold phaseTerm
  split
  · have bound0 := moment_numerator_bound _ _ 1 1 (left ⟨phase, by assumption⟩ ⟨0, by decide⟩) (right ⟨phase, by assumption⟩ ⟨0, by decide⟩)
    have bound1 := moment_numerator_bound _ _ 1 1 (left ⟨phase, by assumption⟩ ⟨1, by decide⟩) (right ⟨phase, by assumption⟩ ⟨1, by decide⟩)
    have bound2 := moment_numerator_bound _ _ 1 1 (left ⟨phase, by assumption⟩ ⟨2, by decide⟩) (right ⟨phase, by assumption⟩ ⟨2, by decide⟩)
    have bound3 := moment_numerator_bound _ _ 1 1 (left ⟨phase, by assumption⟩ ⟨3, by decide⟩) (right ⟨phase, by assumption⟩ ⟨3, by decide⟩)
    have t0 := Int.natAbs_add_le
      (6 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨0, by decide⟩ +
        3 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨1, by decide⟩ +
        3 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨2, by decide⟩)
      (2 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨3, by decide⟩)
    have t1 := Int.natAbs_add_le
      (6 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨0, by decide⟩ +
        3 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨1, by decide⟩)
      (3 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨2, by decide⟩)
    have t2 := Int.natAbs_add_le
      (6 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨0, by decide⟩)
      (3 * phasePair a0 a1 b0 b1 ⟨phase, by assumption⟩ ⟨1, by decide⟩)
    simp only [Int.natAbs_mul] at t0 t1 t2
    norm_num only at t0 t1 t2
    simp only [phasePair, one_mul, mul_one] at *
    omega
  · simp only [Int.natAbs_zero]
    omega

private theorem time_small (a0 a1 b0 b1 : PhaseArray)
    (a0bound : ∀ phase, MagnitudeBound (arrayEntry a0 phase) 1)
    (a1bound : ∀ phase, MagnitudeBound (arrayEntry a1 phase) 1)
    (b0bound : ∀ phase, MagnitudeBound (arrayEntry b0 phase) 1)
    (b1bound : ∀ phase, MagnitudeBound (arrayEntry b1 phase) 1) :
    ∃ out, free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = timeNumerator a0 a1 b0 b1 := by
  have left (phase : Fin 2) (slot : Fin 4) : MagnitudeBound (phaseLeft a0 a1 phase slot) 1 := by
    unfold phaseLeft
    split
    · exact a0bound phase
    · exact a1bound phase
  have right (phase : Fin 2) (slot : Fin 4) : MagnitudeBound (phaseRight b0 b1 phase slot) 1 := by
    unfold phaseRight
    split
    · exact b0bound phase
    · exact b1bound phase
  have terms := phase_bound a0 a1 b0 b1 left right
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (time_pair_spec a0 a1 b0 b1)
  cases reply with
  | Ok out => exact ⟨out, called, time_pair_success _ _ _ _ _ called⟩
  | Err error =>
    obtain ⟨phase, current, _, completed, failed⟩ := meaning
    cases failed with
    | moment slot failed =>
      have impossible := pair_failure_capacity _ _ 1 1 (left phase slot) (right phase slot) failed
      have large := finite_capacity
      norm_num [momentLcm, scale] at impossible large
      omega
    | weighted pairs values index failed =>
      have pairs_bound (slot : Fin 4) : (signedValue (arrayEntry pairs slot)).natAbs ≤ 144 * momentLcm := by
        rw [values]
        exact moment_numerator_bound _ _ 1 1 (left phase slot) (right phase slot)
      have current_bound : (signedValue current).natAbs ≤ 48 * (144 * momentLcm) := by
        rw [completed.1, partial_zero, signed_zero_value, zero_add]
        have bound := sum_magnitude_bound _ _ phase.val (fun i _ => terms i)
        calc
          _ ≤ phase.val * (24 * (144 * momentLcm)) := bound
          _ ≤ 2 * (24 * (144 * momentLcm)) := Nat.mul_le_mul_right _ (by omega : phase.val ≤ 2)
          _ = _ := by ring
      have impossible := weighted_failure_capacity pairs timeWeights current (144 * momentLcm) 6
        (48 * (144 * momentLcm)) pairs_bound time_weights_bound current_bound index failed
      have large := finite_capacity
      norm_num [momentLcm, scale] at impossible large
      omega

private theorem zero_time : ∃ out,
    free_surface.residual.time_pair zeroPhase zeroPhase zeroPhase zeroPhase = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = 0 := by
  obtain ⟨out, called, canonical, value⟩ := time_small _ _ _ _ zero_phase_bound zero_phase_bound
    zero_phase_bound zero_phase_bound
  refine ⟨out, called, canonical, value.trans ?_⟩
  norm_num [timeNumerator, phaseTerm, phasePair, phaseLeft, phaseRight, momentNumerator,
    momentRow, momentTerm, zeroPhase, arrayEntry, Array.repeat, zero_coefficient, Finset.sum_range_succ]

private theorem constant_time (one : Signed) (value : signedValue one = 1) : ∃ out,
    free_surface.residual.time_pair (constantPhase one) zeroPhase (constantPhase one) zeroPhase =
      ok (.Ok out) ∧ Canonical out ∧ signedValue out = 12 * momentLcm := by
  obtain ⟨out, called, canonical, exact_value⟩ := time_small _ _ _ _ (constant_phase_bound one value)
    zero_phase_bound (constant_phase_bound one value) zero_phase_bound
  refine ⟨out, called, canonical, exact_value.trans ?_⟩
  norm_num [timeNumerator, phaseTerm, phasePair, phaseLeft, phaseRight, momentNumerator,
    momentRow, momentTerm, constantPhase, zeroPhase, arrayEntry, Array.repeat, zero_coefficient,
    constant_coefficient, value, Finset.sum_range_succ]
  ring

def unitCenterDen : Nat := scale * momentLcm * 192
def unitDefectDen : Nat := momentLcm * 192 * 118

private theorem prod_positive (factors : List Nat) (positive : ∀ x ∈ factors, 1 ≤ x) :
    1 ≤ factors.prod := by
  induction factors with
  | nil => exact Nat.le_refl _
  | cons first rest induction =>
    have first_positive := positive first (by simp)
    have rest_positive := induction (fun x member => positive x (by simp only [List.mem_cons]; exact Or.inr member))
    exact Nat.mul_le_mul first_positive rest_positive

private theorem prefix_le (factors : List Nat) (positive : ∀ x ∈ factors, 1 ≤ x) (count : Nat) :
    (factors.take count).prod ≤ factors.prod := by
  induction factors generalizing count with
  | nil => simp only [List.take_nil, List.prod_nil, le_refl]
  | cons first rest induction =>
    cases count with
    | zero => exact prod_positive _ positive
    | succ count =>
      simp only [List.take_succ_cons, List.prod_cons]
      exact Nat.mul_le_mul_left _ (induction
        (fun x member => positive x (by simp only [List.mem_cons]; exact Or.inr member)) count)

private theorem no_overflow (factors : List Nat) (positive : ∀ x ∈ factors, 1 ≤ x)
    (fits : factors.prod < capacity) : ¬ ResidualContext.PrefixOverflow factors := by
  rintro ⟨count, _, _, failed⟩
  exact Nat.not_le_of_lt ((prefix_le factors positive count).trans_lt fits) failed

private theorem unit_products :
    ¬ ResidualContext.PrefixOverflow [1, scale, momentLcm, 192] ∧
    ¬ ResidualContext.PrefixOverflow [1, 1, momentLcm, 192] ∧
    ¬ ResidualContext.PrefixOverflow [momentLcm * 192, 1, 118] ∧
    ¬ ResidualContext.PrefixOverflow [unitCenterDen, unitDefectDen] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply no_overflow
    · simp [unitCenterDen, unitDefectDen, scale, momentLcm]
    · have large := finite_capacity
      norm_num [List.prod_cons, List.prod_nil, unitCenterDen, unitDefectDen, scale, momentLcm] at large ⊢
      omega

private theorem product_small (calculation : Check Natural) (factors : List Nat)
    (correct : calculation ⦃ reply => ResidualContext.ProductReply factors .Momentum reply ⦄)
    (fits : ¬ ResidualContext.PrefixOverflow factors) :
    ∃ out, calculation = ok (.Ok out) ∧ natValue out = factors.prod := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists correct
  cases reply with
  | Ok out => exact ⟨out, called, meaning⟩
  | Err error => exact False.elim (fits meaning.2)

private theorem signed_small (calculation : Result (core.result.Result Signed Unit)) (wanted : Int)
    (correct : calculation ⦃ reply => SignedReply reply wanted ⦄) (fits : wanted.natAbs < capacity) :
    ∃ out, checkedSigned calculation .Momentum = ok (.Ok out) ∧ Canonical out ∧ signedValue out = wanted := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (checked_signed_spec calculation .Momentum wanted correct)
  cases reply with
  | Ok out => exact ⟨out, called, meaning⟩
  | Err error => exact False.elim (Nat.not_le_of_lt fits meaning.2)

private theorem nonnegative_sign (out : Signed) (canonical : Canonical out) (nonnegative : 0 ≤ signedValue out) :
    out.negative = false := by
  cases negative : out.negative with
  | false => rfl
  | true =>
    have zero : natValue out.magnitude = 0 := by
      simp only [signedValue, negative, ↓reduceIte] at nonnegative
      omega
    have contradiction := canonical zero
    rw [negative] at contradiction
    contradiction

private structure UnitFits (load energy defect : Int) : Prop where
  doubled : (load * 2).natAbs < capacity
  center : (load * 2 - energy).natAbs < capacity
  defect_small : defect.natAbs < capacity
  defect125 : (defect * 125).natAbs < capacity
  upperCenter : ((load * 2 - energy) * (unitDefectDen : Int)).natAbs < capacity
  upperDefect : (defect * 125 * (unitCenterDen : Int)).natAbs < capacity
  upperSum : ((load * 2 - energy) * (unitDefectDen : Int) + defect * 125 * (unitCenterDen : Int)).natAbs < capacity
  defect_nonnegative : 0 ≤ defect
  upper_nonnegative : 0 ≤ (load * 2 - energy) * (unitDefectDen : Int) + defect * 125 * (unitCenterDen : Int)

private def withKinematic (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (lower upper : ResidualRational.Stored) (reply : core.result.Result ResidualRational.Stored Refusal) :
    core.result.Result Completion Refusal :=
  match reply with
  | .Ok kinematic => .Ok ⟨receipt, mode, auxiliary, lower, upper, kinematic⟩
  | .Err error => .Err error

/-- Construct the complete successful momentum prefix. The actual kinematic reply is propagated last. -/
private theorem unit_tail (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (density_value : natValue context.density_denominator = 1)
    (alphaNum_value : natValue context.alpha_numerator = 1) (alphaDen_value : natValue context.alpha_denominator = 1)
    (native : Native) (slab : Slab)
    (load energy defect : Signed) (loadNumber energyNumber defectNumber : Int)
    (load_call : free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1 = ok (.Ok load))
    (energy_call : free_surface.residual.time_pair slab.ay0 slab.ay1 slab.y0 slab.y1 = ok (.Ok energy))
    (defect_call : free_surface.residual.time_pair slab.d0 slab.d1 slab.d0 slab.d1 = ok (.Ok defect))
    (load_value : signedValue load = loadNumber) (energy_value : signedValue energy = energyNumber)
    (defect_value : signedValue defect = defectNumber) (defect_canonical : Canonical defect)
    (fits : UnitFits loadNumber energyNumber defectNumber) :
    ∃ lower upper, ∀ reply,
      free_surface.residual.kinematic context receipt
        (arrayEntry native ⟨0, by decide⟩) (arrayEntry native ⟨1, by decide⟩) = ok reply →
      free_surface.residual.finish_completion receipt mode auxiliary context native slab =
        ok (withKinematic receipt mode auxiliary lower upper reply) := by
  obtain ⟨constants, calls, q_value, moment_value, time_value, coercivity_value⟩ := constants_exist
  obtain ⟨doubled, doubled_call, _, doubled_value⟩ := signed_small _ _ (signed_scale_word_spec load 2#u64)
    (by change (signedValue load * 2).natAbs < capacity; rw [load_value]; exact fits.doubled)
  change signedValue doubled = signedValue load * 2 at doubled_value
  have doubled_exact : signedValue doubled = loadNumber * 2 := by simpa only [load_value] using doubled_value
  obtain ⟨center, center_call, _, center_value⟩ := signed_small _ _ (signed_subtract_spec doubled energy)
    (by simpa only [doubled_exact, energy_value] using fits.center)
  have center_exact : signedValue center = loadNumber * 2 - energyNumber := by
    simpa only [doubled_exact, energy_value] using center_value
  obtain ⟨centerDen, centerDen_call, centerDen_value⟩ := product_small _ _
    (ResidualContext.product4_spec context.density_denominator constants.q48 constants.moment constants.time .Momentum)
    (by simpa only [density_value, q_value, moment_value, time_value] using unit_products.1)
  have centerDen_exact : natValue centerDen = unitCenterDen := by
    simpa only [density_value, q_value, moment_value, time_value, List.prod_cons, List.prod_nil,
      Nat.mul_one, one_mul, unitCenterDen, Nat.mul_assoc] using centerDen_value
  have centerDen_positive : 0 < natValue centerDen := by rw [centerDen_exact]; norm_num [unitCenterDen, scale, momentLcm]
  obtain ⟨lower, lower_call⟩ := (ResidualRational.new_success_iff (clipped center) centerDen .Momentum).mpr
    ⟨clipped_sign center, centerDen_positive⟩
  have defect_sign : defect.negative = false :=
    nonnegative_sign defect defect_canonical (by rw [defect_value]; exact fits.defect_nonnegative)
  obtain ⟨defectBase, defectBase_call, defectBase_value⟩ := product_small _ _
    (ResidualContext.product4_spec context.density_denominator context.density_denominator constants.moment constants.time .Momentum)
    (by simpa only [density_value, moment_value, time_value] using unit_products.2.1)
  have defectBase_exact : natValue defectBase = momentLcm * 192 := by
    simpa only [density_value, moment_value, time_value, List.prod_cons, List.prod_nil, Nat.mul_one, one_mul] using defectBase_value
  obtain ⟨defectScaled, defectScaled_call, _, defectScaled_value⟩ := signed_small _ _ (signed_scale_spec defect context.alpha_denominator)
    (by simpa only [alphaDen_value, defect_value, Nat.cast_one, mul_one] using fits.defect_small)
  have defectScaled_exact : signedValue defectScaled = defectNumber := by
    simpa only [alphaDen_value, defect_value, Nat.cast_one, mul_one] using defectScaled_value
  obtain ⟨defect125, defect125_call, _, defect125_value⟩ := signed_small _ _ (signed_scale_word_spec defectScaled 125#u64)
    (by change (signedValue defectScaled * 125).natAbs < capacity; rw [defectScaled_exact]; exact fits.defect125)
  change signedValue defect125 = signedValue defectScaled * 125 at defect125_value
  have defect125_exact : signedValue defect125 = defectNumber * 125 := by
    simpa only [defectScaled_exact] using defect125_value
  obtain ⟨defectDen, defectDen_call, defectDen_value⟩ := product_small _ _
    (ResidualContext.product3_spec defectBase context.alpha_numerator constants.coercivity .Momentum)
    (by simpa only [defectBase_exact, alphaNum_value, coercivity_value] using unit_products.2.2.1)
  have defectDen_exact : natValue defectDen = unitDefectDen := by
    simpa only [defectBase_exact, alphaNum_value, coercivity_value, List.prod_cons, List.prod_nil,
      Nat.mul_one, mul_one, unitDefectDen] using defectDen_value
  obtain ⟨upperCenter, upperCenter_call, _, upperCenter_value⟩ := signed_small _ _ (signed_scale_spec center defectDen)
    (by simpa only [center_exact, defectDen_exact] using fits.upperCenter)
  have upperCenter_exact : signedValue upperCenter = (loadNumber * 2 - energyNumber) * (unitDefectDen : Int) := by
    simpa only [center_exact, defectDen_exact] using upperCenter_value
  obtain ⟨upperDefect, upperDefect_call, _, upperDefect_value⟩ := signed_small _ _ (signed_scale_spec defect125 centerDen)
    (by simpa only [defect125_exact, centerDen_exact] using fits.upperDefect)
  have upperDefect_exact : signedValue upperDefect = defectNumber * 125 * (unitCenterDen : Int) := by
    simpa only [defect125_exact, centerDen_exact] using upperDefect_value
  obtain ⟨upperNumerator, upperNumerator_call, upperNumerator_canonical, upperNumerator_value⟩ := signed_small _ _
    (signed_add_spec upperCenter upperDefect)
    (by simpa only [upperCenter_exact, upperDefect_exact] using fits.upperSum)
  have upperNumerator_exact : signedValue upperNumerator =
      (loadNumber * 2 - energyNumber) * (unitDefectDen : Int) + defectNumber * 125 * (unitCenterDen : Int) := by
    simpa only [upperCenter_exact, upperDefect_exact] using upperNumerator_value
  have upperNumerator_sign := nonnegative_sign upperNumerator upperNumerator_canonical
    (by rw [upperNumerator_exact]; exact fits.upper_nonnegative)
  obtain ⟨upperDen, upperDen_call, upperDen_value⟩ := product_small _ _
    (ResidualContext.product2_spec centerDen defectDen .Momentum)
    (by simpa only [centerDen_exact, defectDen_exact] using unit_products.2.2.2)
  have upperDen_positive : 0 < natValue upperDen := by
    rw [upperDen_value, centerDen_exact, defectDen_exact]
    norm_num [List.prod_cons, List.prod_nil, unitCenterDen, unitDefectDen, scale, momentLcm]
  obtain ⟨upper, upper_call⟩ := (ResidualRational.new_success_iff upperNumerator upperDen .Momentum).mpr
    ⟨upperNumerator_sign, upperDen_positive⟩
  refine ⟨lower, upper, ?_⟩
  intro reply kinematic_call
  cases reply with
  | Ok kinematic =>
    apply (success_path_iff receipt mode auxiliary context native slab constants _ calls).mpr
    exact ⟨load, load_call, energy, energy_call, doubled, doubled_call, center, center_call,
      centerDen, centerDen_call, lower, lower_call, defect, defect_call, defect_sign,
      defectBase, defectBase_call, defectScaled, defectScaled_call, defect125, defect125_call,
      defectDen, defectDen_call, upperCenter, upperCenter_call, upperDefect, upperDefect_call,
      upperNumerator, upperNumerator_call, upperDen, upperDen_call, upper, upper_call,
      kinematic, kinematic_call, rfl⟩
  | Err error =>
    apply (refusal_path_iff receipt mode auxiliary context native slab constants error calls).mpr
    exact Or.inr ⟨load, load_call, Or.inr ⟨energy, energy_call, Or.inr ⟨doubled, doubled_call,
      Or.inr ⟨center, center_call, Or.inr ⟨centerDen, centerDen_call, Or.inr ⟨lower, lower_call,
      Or.inr ⟨defect, defect_call, by
        simp only [defect_sign, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨defectBase, defectBase_call, Or.inr ⟨defectScaled, defectScaled_call,
          Or.inr ⟨defect125, defect125_call, Or.inr ⟨defectDen, defectDen_call,
          Or.inr ⟨upperCenter, upperCenter_call, Or.inr ⟨upperDefect, upperDefect_call,
          Or.inr ⟨upperNumerator, upperNumerator_call, Or.inr ⟨upperDen, upperDen_call,
          Or.inr ⟨upper, upper_call, Or.inl kinematic_call⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem zero_fits : UnitFits 0 0 0 := by
  constructor <;> have large := finite_capacity <;> norm_num at * <;> omega

private theorem negative_fits : UnitFits 0 (12 * (momentLcm : Int)) (12 * (momentLcm : Int)) := by
  constructor <;> have large := finite_capacity <;>
    norm_num [unitCenterDen, unitDefectDen, momentLcm, scale] at large ⊢ <;> omega

def zeroNative : Native := Array.repeat 2#usize ResidualKinematicRegressions.zeroNative

private theorem zero_kinematic (one : Natural) (value : natValue one = 1) (receipt : free_surface.CellReceipt)
    (eta : ResidualKinematic.etaStart receipt = ResidualKinematic.etaEnd receipt) :
    ∃ out, free_surface.residual.kinematic (unitContext one) receipt
      (arrayEntry zeroNative ⟨0, by decide⟩) (arrayEntry zeroNative ⟨1, by decide⟩) = ok (.Ok out) ∧
      ResidualRational.ZeroNormalized out := by
  obtain ⟨out, called, normalized, _⟩ := ResidualKinematicRegressions.zero_kinematic_wrapper_source
    (unitContext one) receipt value value eta
  exact ⟨out, by simpa only [zeroNative, arrayEntry, Array.repeat, List.getElem_replicate] using called, normalized⟩

/-- An actual zero completion of the private helper; arbitrary unchanged receipt/mode/auxiliary. -/
theorem zero_completion_source (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (eta : ResidualKinematic.etaStart receipt = ResidualKinematic.etaEnd receipt) :
    ∃ one out, natValue one = 1 ∧
      free_surface.residual.finish_completion receipt mode auxiliary (unitContext one) zeroNative zeroSlab = ok (.Ok out) ∧
      ResidualRational.ZeroNormalized out.momentum_lower ∧ ResidualRational.ZeroNormalized out.momentum_upper ∧
      ResidualRational.ZeroNormalized out.kinematic_square ∧
      out.receipt = receipt ∧ out.mode = mode ∧ out.auxiliary = auxiliary := by
  obtain ⟨one, _, one_value, _, _⟩ := units
  obtain ⟨zero, zero_call, zero_canonical, zero_value⟩ := zero_time
  obtain ⟨kinematic, kinematic_call, kinematic_zero⟩ := zero_kinematic one one_value receipt eta
  obtain ⟨lower, upper, tail⟩ := unit_tail receipt mode auxiliary (unitContext one) one_value one_value one_value zeroNative zeroSlab
    zero zero zero 0 0 0 zero_call zero_call zero_call zero_value zero_value zero_value zero_canonical zero_fits
  have called := tail (.Ok kinematic) kinematic_call
  have facts := finish_success receipt mode auxiliary (unitContext one) zeroNative zeroSlab _ called
  have time_zero : timeNumerator zeroPhase zeroPhase zeroPhase zeroPhase = 0 :=
    (time_pair_success _ _ _ _ _ zero_call).2.symm.trans zero_value
  have center_zero : centerInteger zeroSlab = 0 := by
    simp only [centerInteger, zeroSlab, time_zero, mul_zero, sub_self]
  have upper_zero : upperValue (unitContext one) zeroSlab = 0 := by
    unfold upperValue integratedCenter
    rw [center_zero]
    simp only [Int.cast_zero, zero_div, zero_add, correction, defectNumerator, defectInteger,
      zeroSlab, time_zero, zero_mul]
  exact ⟨one, _, one_value, called, facts.lower_zero (by rw [center_zero]),
    facts.upper_zero upper_zero, kinematic_zero, rfl, rfl, rfl⟩

private theorem zero_left_time (one : Signed) (value : signedValue one = 1) : ∃ out,
    free_surface.residual.time_pair zeroPhase zeroPhase (constantPhase one) zeroPhase = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = 0 := by
  obtain ⟨out, called, canonical, exact_value⟩ := time_small _ _ _ _ zero_phase_bound zero_phase_bound
    (constant_phase_bound one value) zero_phase_bound
  refine ⟨out, called, canonical, exact_value.trans ?_⟩
  norm_num [timeNumerator, phaseTerm, phasePair, phaseLeft, phaseRight, momentNumerator,
    momentRow, momentTerm, constantPhase, zeroPhase, arrayEntry, Array.repeat, zero_coefficient,
    constant_coefficient, value, Finset.sum_range_succ]

/-- The lower clips a negative integrated center, while the successful upper retains that negative term. -/
theorem negative_center_source (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (eta : ResidualKinematic.etaStart receipt = ResidualKinematic.etaEnd receipt) :
    ∃ one x out, natValue one = 1 ∧ signedValue x = 1 ∧
      free_surface.residual.finish_completion receipt mode auxiliary (unitContext one) zeroNative (negativeSlab x) = ok (.Ok out) ∧
      integratedCenter (unitContext one) (negativeSlab x) = -(1 / (16 * (scale : ℚ))) ∧
      ResidualRational.ZeroNormalized out.momentum_lower ∧
      ResidualRational.value out.momentum_upper = (125 / 1888 : ℚ) - 1 / (16 * (scale : ℚ)) ∧
      0 < ResidualRational.value out.momentum_upper := by
  obtain ⟨one, x, one_value, _, x_value⟩ := units
  obtain ⟨load, load_call, _, load_value⟩ := zero_left_time x x_value
  obtain ⟨energy, energy_call, energy_canonical, energy_value⟩ := constant_time x x_value
  obtain ⟨kinematic, kinematic_call, _⟩ := zero_kinematic one one_value receipt eta
  obtain ⟨lower, upper, tail⟩ := unit_tail receipt mode auxiliary (unitContext one) one_value one_value one_value zeroNative (negativeSlab x)
    load energy energy 0 (12 * (momentLcm : Int)) (12 * (momentLcm : Int))
    load_call energy_call energy_call load_value energy_value energy_value energy_canonical negative_fits
  have called := tail (.Ok kinematic) kinematic_call
  have facts := finish_success receipt mode auxiliary (unitContext one) zeroNative (negativeSlab x) _ called
  have load_number : timeNumerator zeroPhase zeroPhase (constantPhase x) zeroPhase = 0 :=
    (time_pair_success _ _ _ _ _ load_call).2.symm.trans load_value
  have energy_number : timeNumerator (constantPhase x) zeroPhase (constantPhase x) zeroPhase = 12 * momentLcm :=
    (time_pair_success _ _ _ _ _ energy_call).2.symm.trans energy_value
  have center_number : centerInteger (negativeSlab x) = -(12 * (momentLcm : Int)) := by
    simp only [centerInteger, negativeSlab, load_number, energy_number, mul_zero, zero_sub]
  have defect_number : defectInteger (negativeSlab x) = 12 * (momentLcm : Int) := energy_number
  have center_ratio : integratedCenter (unitContext one) (negativeSlab x) = -(1 / (16 * (scale : ℚ))) := by
    simp only [integratedCenter, center_number, centerDenominator, unitContext, one_value, one_mul]
    norm_num [scale, momentLcm]
  have upper_ratio : upperValue (unitContext one) (negativeSlab x) =
      (125 / 1888 : ℚ) - 1 / (16 * (scale : ℚ)) := by
    unfold upperValue
    rw [center_ratio]
    simp only [correction, defectNumerator, defect_number,
      defectDenominator, unitContext, one_value, one_mul, Nat.cast_one, mul_one]
    norm_num [scale, momentLcm]
  refine ⟨one, x, _, one_value, x_value, called, center_ratio, facts.lower_zero ?_,
    facts.upper_value.trans upper_ratio, ?_⟩
  · rw [center_number]
    norm_num [momentLcm]
  · rw [facts.upper_value, upper_ratio]
    norm_num [scale]

/-- The accepted both-phase source control independently exposes the factor192=6*32. -/
theorem both_phase_time_factor_source : ∃ a0 a1 b0 b1 out,
    phaseTerm a0 a1 b0 b1 0 = 64 * momentLcm ∧ phaseTerm a0 a1 b0 b1 1 = 64 * momentLcm ∧
      free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Ok out) ∧
      (signedValue out : ℚ) / (momentLcm * 192 : Nat) = 2 / 3 := by
  obtain ⟨a0, a1, b0, b1, out, first, second, called, _, value, _⟩ :=
    ResidualMomentRegressions.both_phases_affine_source
  refine ⟨a0, a1, b0, b1, out, first, second, called, ?_⟩
  rw [value]
  norm_num [momentLcm]

/-- Reuses the accepted actual moment failure and checks its first-call propagation into finish_completion. -/
theorem moment_refusal_source (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) : ∃ slab,
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err (.ArithmeticCapacity .Moment)) := by
  obtain ⟨_, a, b, _, _, _, _, _, _, failed⟩ := ResidualMomentRegressions.product_refusal_and_propagation_source
  let slab : Slab := ⟨Array.repeat 2#usize a, zeroPhase, Array.repeat 2#usize b, zeroPhase,
    zeroPhase, zeroPhase, zeroPhase, zeroPhase⟩
  exact ⟨slab, first_time_refusal receipt mode auxiliary context native slab _ failed⟩

/-- A wrapper refusal premise is propagated exactly; this does not promote arbitrary loop seeds to wrapper reachability. -/
theorem time_integral_refusal_preserved (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab)
    (actual : free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1 = ok (.Err (.ArithmeticCapacity .TimeIntegral))) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err (.ArithmeticCapacity .TimeIntegral)) :=
  first_time_refusal receipt mode auxiliary context native slab _ actual

/-- The previously accepted near-capacity TimeIntegral control remains explicitly an arbitrary loop seed. -/
theorem arbitrary_seed_time_integral_control : ∃ a0 a1 b0 b1,
    free_surface.residual.time_pair_loop a0 a1 b0 b1 ResidualMomentRegressions.nearlyFull 0#usize =
      ok (.Err (.ArithmeticCapacity .TimeIntegral)) :=
  ResidualMomentRegressions.time_integral_stage_propagation_source

/-- Raw negative zero fails before normalization, even though its mathematical signed value is zero. -/
theorem negative_zero_guard_source (denominator : Natural) :
    signedValue ResidualPolynomialRegressions.negativeZero = 0 ∧
      free_surface.residual.NonnegativeRational.new ResidualPolynomialRegressions.negativeZero denominator .Momentum =
        ok (.Err (.ArithmeticInvariant .Momentum)) := by
  exact ⟨ResidualPolynomialRegressions.negative_zero_value,
    (ResidualRational.new_refusal_iff _ _ _).mpr (Or.inl rfl)⟩

/-- A zero numerator does not bypass the positive-denominator guard. -/
theorem zero_denominator_guard_source :
    free_surface.residual.NonnegativeRational.new free_surface.residual.arithmetic.Signed.ZERO
      free_surface.residual.arithmetic.Signed.ZERO.magnitude .Momentum = ok (.Err (.ArithmeticInvariant .Momentum)) :=
  (ResidualRational.new_refusal_iff _ _ _).mpr (Or.inr zero_magnitude)

/-- Successful raw completion is impossible with alpha numerator zero; earlier refusals remain ordered by the source path. -/
theorem alpha_zero_never_succeeds (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (zero : natValue context.alpha_numerator = 0) (out : Completion) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab ≠ ok (.Ok out) := by
  intro actual
  have positive := (finish_success receipt mode auxiliary context native slab out actual).alpha_numerator_positive
  omega

/-- Kinematic's first rate product is preserved after a completely successful zero momentum prefix. -/
theorem kinematic_refusal_source (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary) :
    ∃ one, natValue one = 1 ∧
      let context := { unitContext one with
        kappa_denominator := ResidualPolynomialRegressions.highNatural
        native_denominator := reference.Register.ZERO 64#usize }
      natValue context.native_denominator = 0 ∧
        free_surface.residual.finish_completion receipt mode auxiliary context zeroNative zeroSlab =
          ok (.Err (.ArithmeticCapacity .Kinematic)) := by
  obtain ⟨one, _, one_value, _, _⟩ := units
  let context := { unitContext one with
    kappa_denominator := ResidualPolynomialRegressions.highNatural
    native_denominator := reference.Register.ZERO 64#usize }
  obtain ⟨zero, zero_call, zero_canonical, zero_value⟩ := zero_time
  obtain ⟨lower, upper, tail⟩ := unit_tail receipt mode auxiliary context one_value one_value one_value zeroNative zeroSlab
    zero zero zero 0 0 0 zero_call zero_call zero_call zero_value zero_value zero_value zero_canonical zero_fits
  have failed := ResidualKinematicRegressions.earlier_rate_capacity_before_zero_denominator_source
    (unitContext one) receipt (arrayEntry zeroNative ⟨0, by decide⟩) (arrayEntry zeroNative ⟨1, by decide⟩)
  exact ⟨one, one_value, failed.1, tail (.Err (.ArithmeticCapacity .Kinematic)) failed.2⟩

private theorem zero_prefix (factors : List Nat) : ¬ ResidualContext.PrefixOverflow (0 :: factors) := by
  rintro ⟨count, positive, _, failed⟩
  cases count with
  | zero => omega
  | succ count =>
    simp only [List.take_succ_cons, List.prod_cons, zero_mul] at failed
    have large := finite_capacity
    omega

private theorem zero_head_prefix (first : Nat) (rest : List Nat) (zero : first = 0) :
    ¬ ResidualContext.PrefixOverflow (first :: rest) := by
  rw [zero]
  exact zero_prefix rest

private theorem zero_head_product (first : Nat) (rest : List Nat) (zero : first = 0) :
    (first :: rest).prod = 0 := by
  rw [List.prod_cons, zero, zero_mul]

private theorem zero_density_prefix (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (density_zero : natValue context.density_denominator = 0)
    (zero : Signed) (zero_value : signedValue zero = 0)
    (load_call : free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1 = ok (.Ok zero))
    (energy_call : free_surface.residual.time_pair slab.ay0 slab.ay1 slab.y0 slab.y1 = ok (.Ok zero)) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err (.ArithmeticInvariant .Momentum)) := by
  obtain ⟨constants, calls, _, _, _, _⟩ := constants_exist
  have capacity_positive : 0 < capacity := by have large := finite_capacity; omega
  obtain ⟨doubled, doubled_call, _, doubled_value⟩ := signed_small _ _ (signed_scale_word_spec zero 2#u64)
    (by simpa only [zero_value, zero_mul, Int.natAbs_zero] using capacity_positive)
  have doubled_zero : signedValue doubled = 0 := by simpa only [zero_value, zero_mul] using doubled_value
  obtain ⟨center, center_call, _, _⟩ := signed_small _ _ (signed_subtract_spec doubled zero)
    (by simpa only [doubled_zero, zero_value, sub_self, Int.natAbs_zero] using capacity_positive)
  obtain ⟨denominator, denominator_call, denominator_value⟩ := product_small _ _
    (ResidualContext.product4_spec context.density_denominator constants.q48 constants.moment constants.time .Momentum)
    (zero_head_prefix _ _ density_zero)
  have denominator_zero : natValue denominator = 0 :=
    denominator_value.trans (zero_head_product _ _ density_zero)
  have failed := (ResidualRational.new_refusal_iff (clipped center) denominator .Momentum).mpr (Or.inr denominator_zero)
  apply (refusal_path_iff receipt mode auxiliary context native slab constants _ calls).mpr
  exact Or.inr ⟨zero, load_call, Or.inr ⟨zero, energy_call, Or.inr ⟨doubled, doubled_call,
    Or.inr ⟨center, center_call, Or.inr ⟨denominator, denominator_call, Or.inl failed⟩⟩⟩⟩⟩

/-- The positive lower denominator is checked before the defect time_pair, irrespective of its data. -/
theorem zero_density_guard_precedes_defect (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (native : Native) (defect0 defect1 : PhaseArray) : ∃ one, natValue one = 1 ∧
    free_surface.residual.finish_completion receipt mode auxiliary
      { unitContext one with density_denominator := free_surface.residual.arithmetic.Signed.ZERO.magnitude }
      native { zeroSlab with d0 := defect0, d1 := defect1 } = ok (.Err (.ArithmeticInvariant .Momentum)) := by
  obtain ⟨one, _, one_value, _, _⟩ := units
  obtain ⟨zero, zero_call, _, zero_value⟩ := zero_time
  exact ⟨one, one_value, zero_density_prefix receipt mode auxiliary _ native _ zero_magnitude
    zero zero_value zero_call zero_call⟩

/-- An actual arithmetic refusal can precede a mathematically fitting later cancellation. -/
theorem overflow_before_cancellation_source :
    checkedSigned (free_surface.residual.arithmetic.Signed.scale_word ResidualPolynomialRegressions.highSigned 2#u64) .Momentum =
      ok (.Err (.ArithmeticCapacity .Momentum)) ∧
      (signedValue ResidualPolynomialRegressions.highSigned * 2 - signedValue ResidualPolynomialRegressions.highSigned).natAbs < capacity := by
  have failed : free_surface.residual.arithmetic.Signed.scale_word ResidualPolynomialRegressions.highSigned 2#u64 = ok (.Err ()) := by
    apply (signed_scale_word_refusal_iff _ _).mpr
    change capacity ≤ (signedValue ResidualPolynomialRegressions.highSigned * 2).natAbs
    rw [ResidualPolynomialRegressions.high_double_capacity]
  constructor
  · simp only [checkedSigned, failed, bind_tc_ok, free_surface.residual.checked]
  · have cancellation : signedValue ResidualPolynomialRegressions.highSigned * 2 -
        signedValue ResidualPolynomialRegressions.highSigned = signedValue ResidualPolynomialRegressions.highSigned := by ring
    rw [cancellation, signedValue_abs]
    exact natValue_bound _

/-- Conditional source-prefix propagation; no reachability of the chosen time_pair outputs is asserted. -/
theorem doubled_refusal_preserved (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab)
    (load : free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1 = ok (.Ok ResidualPolynomialRegressions.highSigned))
    (energy : free_surface.residual.time_pair slab.ay0 slab.ay1 slab.y0 slab.y1 = ok (.Ok ResidualPolynomialRegressions.highSigned)) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err (.ArithmeticCapacity .Momentum)) := by
  obtain ⟨constants, calls, _⟩ := constants_exist
  apply (refusal_path_iff receipt mode auxiliary context native slab constants _ calls).mpr
  exact Or.inr ⟨_, load, Or.inr ⟨_, energy, Or.inl overflow_before_cancellation_source.1⟩⟩

theorem source_accessor_preservation (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (out : Completion)
    (actual : free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Ok out)) :
    free_surface.residual.Completion.impl.receipt out = ok receipt ∧
      free_surface.residual.Completion.impl.mode out = ok mode ∧
      free_surface.residual.Completion.impl.auxiliary out = ok auxiliary := by
  have facts := finish_success receipt mode auxiliary context native slab out actual
  exact ⟨(receipt_accessor out).trans (congrArg ok facts.receipt_exact),
    (mode_accessor out).trans (congrArg ok facts.mode_exact),
    (auxiliary_accessor out).trans (congrArg ok facts.auxiliary_exact)⟩

end
end Navier.FreeSurface.ResidualFinishRegressions
