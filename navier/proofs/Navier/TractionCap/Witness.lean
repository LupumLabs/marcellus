import Navier.TractionCap.Arithmetic
import Navier.TractionCap.Numeric

/-! Actual successful source calls retain the same input and imply the four
stationary polynomial premises. Physical interpretation remains independent. -/

open Aeneas Aeneas.Std Result WP NavierTractionCapSource
open Navier.TractionCap.Arithmetic Navier.TractionCap.Numeric
open Navier.SourceProofs.Inventory
open Set

namespace Navier.TractionCap.Witness

set_option backward.isDefEq.respectTransparency false

abbrev Refusal := free_surface.traction_cap.Refusal
abbrev Checked := free_surface.traction_cap.Checked
abbrev Check (α : Type) := Result (core.result.Result α Refusal)

private theorem bind_success {α β : Type} (calculation : Result α)
    (next : α → Result β) (out : β) :
    (calculation >>= next) = ok out ↔
      ∃ value, calculation = ok value ∧ next value = ok out := by
  cases calculation <;> simp

theorem product_success (factors : Array Std.U64 14#usize)
    (stage : free_surface.traction_cap.Stage) (out : Natural)
    (called : free_surface.traction_cap.arithmetic.product factors stage = ok (.Ok out)) :
    denote out = productPrefix factors 14 := by
  have meaning := product_spec factors stage
  rw [called] at meaning
  exact meaning

theorem add_success (a b out : Natural) (stage : free_surface.traction_cap.Stage)
    (called : free_surface.traction_cap.arithmetic.add a b stage = ok (.Ok out)) :
    denote out = denote a + denote b := by
  have meaning := add_spec a b stage
  rw [called] at meaning
  exact meaning

theorem at_least_success (a b : Natural) (stage : free_surface.traction_cap.Stage)
    (called : free_surface.traction_cap.at_least a b stage = ok (.Ok ())) :
    denote b ≤ denote a := by
  obtain ⟨order, compared, meaning⟩ := spec_imp_exists (compare_spec a b)
  unfold free_surface.traction_cap.at_least at called
  rw [compared, bind_tc_ok] at called
  cases order <;> simp_all [Ordered, bind_tc_ok]
  omega

theorem validate_success (r : RawRatio) (field : free_surface.traction_cap.Field)
    (positive : Bool) (out : Unit)
    (called : free_surface.traction_cap.validate r field positive = ok (.Ok out)) :
    ValidRatio r ∧ (positive = true → 0 < r.numerator.val) := by
  unfold free_surface.traction_cap.validate at called
  split at called
  · cases called
  · rename_i denominator_nonzero
    have valid : ValidRatio r := by unfold ValidRatio; scalar_tac
    refine ⟨valid, ?_⟩
    intro is_positive
    subst positive
    simp only [↓reduceIte] at called
    split at called
    · cases called
    · scalar_tac

theorem initial_power_success (w : StationaryWitness)
    (called : free_surface.traction_cap.initial_power w = ok (.Ok ())) : InitialCross w := by
  unfold free_surface.traction_cap.initial_power at called
  obtain ⟨reply, left_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with left | error
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, right_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with right | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  have compared := called
  have left_value := product_success _ _ _ left_call
  have right_value := product_success _ _ _ right_call
  simp [productPrefix, Array.make] at left_value right_value
  have ordered := at_least_success _ _ _ compared
  unfold InitialCross
  calc
    _ = denote right := by rw [right_value]; ring
    _ ≤ denote left := ordered
    _ = _ := by rw [left_value]; ring

theorem cap_forcing_success (w : StationaryWitness)
    (called : free_surface.traction_cap.cap_forcing w = ok (.Ok ())) : CapCross w := by
  unfold free_surface.traction_cap.cap_forcing at called
  obtain ⟨reply, left_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with left | error
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, right_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with right | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  have compared := called
  have left_value := product_success _ _ _ left_call
  have right_value := product_success _ _ _ right_call
  simp [productPrefix, Array.make] at left_value right_value
  have ordered := at_least_success _ _ _ compared
  unfold CapCross
  calc
    _ = denote right := by rw [right_value]; ring
    _ ≤ denote left := ordered
    _ = _ := by rw [left_value]; ring

theorem radius_success (w : StationaryWitness)
    (called : free_surface.traction_cap.radius w = ok (.Ok ())) : RadiusCross w := by
  unfold free_surface.traction_cap.radius at called
  obtain ⟨reply, left_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with left | error
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, first_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with first | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, second_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with second | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, third_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with third | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, fourth_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with fourth | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, sum1_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with sum1 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, sum2_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with sum2 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, sum3_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with sum3 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  have compared := called
  have left_value := product_success _ _ _ left_call
  have first_value := product_success _ _ _ first_call
  have second_value := product_success _ _ _ second_call
  have third_value := product_success _ _ _ third_call
  have fourth_value := product_success _ _ _ fourth_call
  simp [productPrefix, Array.make] at left_value first_value second_value third_value fourth_value
  have sum1_value := add_success _ _ _ _ sum1_call
  have sum2_value := add_success _ _ _ _ sum2_call
  have sum3_value := add_success _ _ _ _ sum3_call
  rw [sum2_value, sum1_value, first_value, second_value, third_value, fourth_value] at sum3_value
  have ordered := at_least_success _ _ _ compared
  unfold RadiusCross
  calc
    _ = denote sum3 := by rw [sum3_value]; ring
    _ ≤ denote left := ordered
    _ = _ := by rw [left_value]; ring

theorem height_success (w : StationaryWitness)
    (called : free_surface.traction_cap.height w = ok (.Ok ())) : HeightCross w := by
  unfold free_surface.traction_cap.height at called
  obtain ⟨reply, left_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with left | error
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, right_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with right | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  have compared := called
  have left_value := product_success _ _ _ left_call
  have right_value := product_success _ _ _ right_call
  simp [productPrefix, Array.make] at left_value right_value
  have ordered := at_least_success _ _ _ compared
  unfold HeightCross
  calc
    _ = denote right := by rw [right_value]; ring
    _ ≤ denote left := ordered
    _ = _ := by rw [left_value]; ring

theorem witness_accessor (out : Checked) :
    free_surface.traction_cap.Checked.impl.witness out = ok out.witness := rfl

theorem accuracy_accessor (out : Checked) :
    free_surface.traction_cap.Checked.impl.accuracy out = ok out.accuracy := rfl

theorem height_accessor (out : Checked) :
    free_surface.traction_cap.Checked.height_upper out = ok out.witness.height_upper := rfl

theorem radius_accessor (out : Checked) :
    free_surface.traction_cap.Checked.radius_upper out = ok out.witness.radius_upper := rfl

def decision (w : StationaryWitness) : free_surface.traction_cap.Accuracy :=
  if w.height_upper.numerator.val * w.tolerance.denominator.val <
      w.tolerance.numerator.val * w.height_upper.denominator.val
  then .BelowTolerance else .Inconclusive

private theorem wide_product (a b : Std.U64) :
    ∃ out, core.convert.num.FromU128U64.from a * core.convert.num.FromU128U64.from b = ok out ∧
      out.val = a.val * b.val := by
  have bounded := Navier.SourceProofs.Tolerance.multiply_add_bound a.val b.val 0
    Navier.SourceProofs.Inventory.radix a.bv.isLt b.bv.isLt (by decide)
  obtain ⟨out, called, meaning⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := core.convert.num.FromU128U64.from a)
      (y := core.convert.num.FromU128U64.from b) (by
        simp only [core.convert.num.FromU128U64.from_val_eq]
        change a.val * b.val + 0 < 2 ^ 128 at bounded
        scalar_tac))
  exact ⟨out, called, by simpa only [core.convert.num.FromU128U64.from_val_eq] using meaning⟩

private def finish (w : StationaryWitness) : Check Checked := do
  let a ← lift (core.convert.num.FromU128U64.from w.height_upper.numerator)
  let b ← lift (core.convert.num.FromU128U64.from w.tolerance.denominator)
  let left ← a * b
  let c ← lift (core.convert.num.FromU128U64.from w.tolerance.numerator)
  let d ← lift (core.convert.num.FromU128U64.from w.height_upper.denominator)
  let right ← c * d
  if left < right then ok (.Ok ⟨w, .BelowTolerance⟩) else ok (.Ok ⟨w, .Inconclusive⟩)

private theorem finish_eq (w : StationaryWitness) : finish w = ok (.Ok ⟨w, decision w⟩) := by
  obtain ⟨left, left_call, left_value⟩ := wide_product w.height_upper.numerator w.tolerance.denominator
  obtain ⟨right, right_call, right_value⟩ := wide_product w.tolerance.numerator w.height_upper.denominator
  unfold finish
  simp only [lift, bind_tc_ok, left_call, right_call]
  by_cases strict : w.height_upper.numerator.val * w.tolerance.denominator.val <
      w.tolerance.numerator.val * w.height_upper.denominator.val
  · have actual : left < right := by scalar_tac
    simp only [if_pos actual, decision, if_pos strict]
  · have actual : ¬ left < right := by scalar_tac
    simp only [if_neg actual, decision, if_neg strict]

/-- Actual checker success implies finite input validity and all four real
polynomial premises, retaining the complete original input and tolerance decision. -/
theorem check_success (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out)) :
    out.witness = w ∧ out.accuracy = decision w ∧ ValidInput w ∧ Polynomial w := by
  unfold free_surface.traction_cap.check_stationary at called
  obtain ⟨reply, depth_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit1 | error
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, density_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit2 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, viscosity_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit3 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, gravity_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit4 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, tension_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit5 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, initial_radius_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit6 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, initial_power_valid_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit7 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, korn_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit8 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, defect_cap_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit9 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, cap_forcing_valid_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit10 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, horizon_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit11 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, radius_valid_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit12 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, observation_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit13 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, height_valid_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit14 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, tolerance_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with unit15 | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  obtain ⟨reply, initial_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with initial_unit | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  cases initial_unit
  obtain ⟨reply, cap_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with cap_unit | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  cases cap_unit
  obtain ⟨reply, radius_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with radius_unit | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  cases radius_unit
  obtain ⟨reply, height_call, remaining⟩ := (bind_success _ _ _).mp called
  rcases reply with height_unit | error
  swap
  · simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at remaining
    cases remaining
  simp only [bind_tc_ok] at remaining
  have called := remaining
  cases height_unit
  change finish w = ok (.Ok out) at called
  rw [finish_eq] at called
  have same : out = ⟨w, decision w⟩ := by simpa using called.symm
  have vd := validate_success _ _ _ _ depth_call
  have vr := validate_success _ _ _ _ density_call
  have vm := validate_success _ _ _ _ viscosity_call
  have vg := validate_success _ _ _ _ gravity_call
  have vs := validate_success _ _ _ _ tension_call
  have vi := validate_success _ _ _ _ initial_radius_call
  have vq := validate_success _ _ _ _ initial_power_valid_call
  have vk := validate_success _ _ _ _ korn_call
  have vb := validate_success _ _ _ _ defect_cap_call
  have vc := validate_success _ _ _ _ cap_forcing_valid_call
  have vt := validate_success _ _ _ _ horizon_call
  have vy := validate_success _ _ _ _ radius_valid_call
  have vn := validate_success _ _ _ _ observation_call
  have vh := validate_success _ _ _ _ height_valid_call
  have vtol := validate_success _ _ _ _ tolerance_call
  have valid : ValidInput w := {
    depth := ⟨vd.1, vd.2 rfl⟩
    density := ⟨vr.1, vr.2 rfl⟩
    viscosity := ⟨vm.1, vm.2 rfl⟩
    gravity := ⟨vg.1, vg.2 rfl⟩
    surface_tension := ⟨vs.1, vs.2 rfl⟩
    initial_radius := vi.1
    initial_power := vq.1
    korn := vk.1
    defect_cap := vb.1
    cap_forcing := vc.1
    horizon := vt.1
    radius_upper := vy.1
    observation_norm_squared := vn.1
    height_upper := vh.1
    tolerance := vtol.1
  }
  have cross : CrossWitness w := ⟨initial_power_success w initial_call,
    cap_forcing_success w cap_call, radius_success w radius_call, height_success w height_call⟩
  exact ⟨by rw [same], by rw [same], valid, polynomial_of_cross w valid cross⟩

theorem below_tolerance (w : StationaryWitness) (valid : ValidInput w)
    (strict : decision w = .BelowTolerance) : ratioValue w.height_upper < ratioValue w.tolerance := by
  have numerical : w.height_upper.numerator.val * w.tolerance.denominator.val <
      w.tolerance.numerator.val * w.height_upper.denominator.val := by
    unfold decision at strict
    split at strict
    · assumption
    · contradiction
  have dh : (0 : ℝ) < w.height_upper.denominator.val := by exact_mod_cast valid.height_upper
  have dt : (0 : ℝ) < w.tolerance.denominator.val := by exact_mod_cast valid.tolerance
  apply (div_lt_div_iff₀ dh dt).2
  exact_mod_cast numerical

/-- Independent scalar evolution hypotheses for the same numeric input.
These statements do not follow from accepting rational words. -/
structure EvolutionPremises (w : StationaryWitness) (e e' : ℝ → ℝ) : Prop where
  continuous : ContinuousOn e (Icc 0 (ratioValue w.horizon))
  nonnegative : ∀ t ∈ Icc 0 (ratioValue w.horizon), 0 ≤ e t
  derivative : ∀ t ∈ Ioo 0 (ratioValue w.horizon), HasDerivAt e (e' t) t
  forcing : ∀ t ∈ Ioo 0 (ratioValue w.horizon), e' t ≤ (3 / 2 : ℝ) *
    Navier.Semantics.TractionCap.capRate (ratioValue w.«parameters».density)
      (ratioValue w.«parameters».viscosity) (ratioValue w.korn) (ratioValue w.defect_cap) *
        (e t) ^ (1 / 3 : ℝ)
  initial : e 0 ≤ ratioValue w.initial_radius ^ 2

/-- The returned full radius has a meaning independently of a selected observation. -/
theorem checked_radius_bound (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e e' : ℝ → ℝ} (premises : EvolutionPremises w e e') :
    Real.sqrt (e (ratioValue w.horizon)) ≤ ratioValue out.witness.radius_upper := by
  have checked := check_success w out called
  rw [checked.1]
  apply Real.sqrt_le_iff.mpr
  exact ⟨checked.2.2.2.radius_upper_nonneg,
    Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound checked.2.2.2
      premises.continuous premises.nonnegative premises.derivative premises.forcing premises.initial⟩

theorem checked_height_bound (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e e' : ℝ → ℝ} {observation : ℝ} (premises : EvolutionPremises w e e')
    (observation_energy : observation ^ 2 * ratioValue w.«parameters».density *
      ratioValue w.«parameters».gravity ≤ ratioValue w.observation_norm_squared * e (ratioValue w.horizon)) :
    |observation| ≤ ratioValue out.witness.height_upper := by
  have checked := check_success w out called
  rw [checked.1]
  exact Navier.Semantics.TractionCap.PolynomialWitness.height_bound checked.2.2.2
    premises.continuous premises.nonnegative premises.derivative premises.forcing
    premises.initial observation_energy

theorem checked_strict_accuracy (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    (below : out.accuracy = .BelowTolerance)
    {e e' : ℝ → ℝ} {observation : ℝ} (premises : EvolutionPremises w e e')
    (observation_energy : observation ^ 2 * ratioValue w.«parameters».density *
      ratioValue w.«parameters».gravity ≤ ratioValue w.observation_norm_squared * e (ratioValue w.horizon)) :
    |observation| < ratioValue out.witness.tolerance := by
  have checked := check_success w out called
  have bound := checked_height_bound w out called premises observation_energy
  rw [checked.1] at bound ⊢
  have strict : decision w = .BelowTolerance := checked.2.1.symm.trans below
  exact bound.trans_lt (below_tolerance w checked.2.2.1 strict)

end Navier.TractionCap.Witness

/-- info: 'Navier.TractionCap.Witness.check_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.check_success
/-- info: 'Navier.TractionCap.Witness.checked_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.checked_radius_bound
/-- info: 'Navier.TractionCap.Witness.checked_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.checked_height_bound
/-- info: 'Navier.TractionCap.Witness.checked_strict_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.checked_strict_accuracy
/-- info: 'Navier.TractionCap.Witness.witness_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.witness_accessor
/-- info: 'Navier.TractionCap.Witness.accuracy_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.accuracy_accessor
/-- info: 'Navier.TractionCap.Witness.height_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.height_accessor
/-- info: 'Navier.TractionCap.Witness.radius_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.radius_accessor
