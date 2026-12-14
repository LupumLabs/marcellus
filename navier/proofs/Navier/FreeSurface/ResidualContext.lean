import Navier.FreeSurface.ResidualPolynomial
import Navier.FreeSurface.Admission
import Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab

/-! Source-bound parameter, mode and chart construction for residual checking. -/

open Aeneas Aeneas.Std Result WP ControlFlow
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial

namespace Navier.FreeSurface.ResidualContext

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Check (α : Type) := Result (core.result.Result α Refusal)

/-- An actual scalar capacity failure carries its source operation stage. -/
def CapacityReply (stage : Stage) (wanted : Nat)
    (reply : core.result.Result Natural Refusal) : Prop :=
  match reply with
  | .Ok out => natValue out = wanted
  | .Err error => error = .ArithmeticCapacity stage ∧ capacity ≤ wanted

/-- Products refuse at an overflowing prefix, including before a later zero. -/
def PrefixOverflow (factors : List Nat) : Prop :=
  ∃ count, 0 < count ∧ count ≤ factors.length ∧ capacity ≤ (factors.take count).prod

def ProductReply (factors : List Nat) (stage : Stage)
    (reply : core.result.Result Natural Refusal) : Prop :=
  match reply with
  | .Ok out => natValue out = factors.prod
  | .Err error => error = .ArithmeticCapacity stage ∧ PrefixOverflow factors

attribute [local irreducible] natValue signedValue coefficient rational stored

private def capacityCheck (calculation : Result (core.result.Result Natural Unit))
    (stage : Stage) : Check Natural := do
  let reply ← calculation
  free_surface.residual.checked reply stage

private theorem capacityCheck_spec (calculation : Result (core.result.Result Natural Unit))
    (stage : Stage) (wanted : Nat)
    (total : calculation ⦃ reply => NaturalReply reply wanted ⦄) :
    capacityCheck calculation stage ⦃ reply => CapacityReply stage wanted reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok out =>
    simp only [capacityCheck, called, bind_tc_ok, free_surface.residual.checked, spec_ok]
    exact meaning
  | Err error =>
    simp only [capacityCheck, called, bind_tc_ok, free_surface.residual.checked, spec_ok]
    exact ⟨rfl, meaning⟩

private def checkBind {α β : Type} (calculation : Check α) (next : α → Check β) : Check β := do
  let reply ← calculation
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | core.ops.control_flow.ControlFlow.Continue value => next value
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      β (core.convert.FromSame Refusal) residual

private theorem checkBind_spec {α β : Type} (calculation : Check α) (next : α → Check β)
    (post : core.result.Result β Refusal → Prop)
    (total : calculation ⦃ reply => match reply with
      | .Ok value => next value ⦃ out => post out ⦄
      | .Err error => post (.Err error) ⦄) :
    checkBind calculation next ⦃ out => post out ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok value =>
    simpa only [checkBind, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] using meaning
  | Err error =>
    simpa only [checkBind, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok] using meaning

private theorem outerBind_spec {α β : Type} (calculation : Result α) (next : α → Result β)
    (post : β → Prop) (total : calculation ⦃ value => next value ⦃ out => post out ⦄ ⦄) :
    (do let value ← calculation; next value) ⦃ out => post out ⦄ := by
  obtain ⟨value, called, meaning⟩ := spec_imp_exists total
  rw [called, bind_tc_ok]
  exact meaning

private theorem capacity_single (stage : Stage) (wanted : Nat)
    (reply : core.result.Result Natural Refusal) (meaning : CapacityReply stage wanted reply) :
    ProductReply [wanted] stage reply := by
  cases reply with
  | Ok out =>
    change natValue out = wanted at meaning
    simpa only [ProductReply, List.prod_cons, List.prod_nil, Nat.mul_one] using meaning
  | Err error =>
    exact ⟨meaning.1, ⟨1, by decide, by simp, by simpa only [List.take_succ_cons,
      List.take_zero, List.prod_cons, List.prod_nil, Nat.mul_one] using meaning.2⟩⟩

theorem prefix_overflow_append (factors : List Nat) (last : Nat)
    (overflow : PrefixOverflow factors) : PrefixOverflow (factors ++ [last]) := by
  obtain ⟨count, positive, bounded, too_large⟩ := overflow
  refine ⟨count, positive, by simp; omega, ?_⟩
  simpa only [List.take_append_of_le_length bounded] using too_large

theorem prefix_overflow_full (factors : List Nat) (last : Nat)
    (overflow : capacity ≤ factors.prod * last) : PrefixOverflow (factors ++ [last]) := by
  refine ⟨(factors ++ [last]).length, by simp, Nat.le_refl _, ?_⟩
  simpa only [List.take_length, List.prod_append, List.prod_singleton] using overflow

private theorem extend_product_spec (factors : List Nat) (calculation : Check Natural)
    (last : Natural) (stage : Stage)
    (total : calculation ⦃ reply => ProductReply factors stage reply ⦄) :
    checkBind calculation (fun value =>
      capacityCheck (free_surface.residual.arithmetic.multiply value last) stage)
      ⦃ reply => ProductReply (factors ++ [natValue last]) stage reply ⦄ := by
  apply checkBind_spec
  apply spec_mono total
  intro reply meaning
  cases reply with
  | Err error =>
    exact ⟨meaning.1, prefix_overflow_append factors (natValue last) meaning.2⟩
  | Ok value =>
    have next := capacityCheck_spec
      (free_surface.residual.arithmetic.multiply value last) stage
      (natValue value * natValue last) (multiply_spec value last)
    change natValue value = factors.prod at meaning
    rw [meaning] at next
    apply spec_mono next
    intro out correct
    cases out with
    | Ok output =>
      change natValue output = factors.prod * natValue last at correct
      simpa only [ProductReply, List.prod_append, List.prod_singleton] using correct
    | Err error =>
      exact ⟨correct.1, prefix_overflow_full factors (natValue last) correct.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem product2_spec (first second : Natural) (stage : Stage) :
    free_surface.residual.product2 first second stage ⦃ reply =>
      ProductReply [natValue first, natValue second] stage reply ⦄ := by
  have actual : free_surface.residual.product2 first second stage =
      (do
        let one ← free_surface.residual.arithmetic.natural 1#u64
        checkBind (capacityCheck (free_surface.residual.arithmetic.multiply one first) stage)
          (fun value => capacityCheck (free_surface.residual.arithmetic.multiply value second) stage)) := by
    simp only [free_surface.residual.product2, checkBind, capacityCheck, bind_assoc_eq, Refusal, Natural]
    congr 1
    funext one
    congr 1
    funext raw
    congr 1
    funext reply
    congr 1
    funext flow
    cases flow <;> rfl
  rw [actual]
  apply outerBind_spec
  apply spec_mono (natural_spec 1#u64)
  intro one one_value
  change natValue one = 1 at one_value
  have total := capacityCheck_spec
    (free_surface.residual.arithmetic.multiply one first) stage
    (natValue one * natValue first) (multiply_spec one first)
  rw [one_value, Nat.one_mul] at total
  have first_total : capacityCheck (free_surface.residual.arithmetic.multiply one first) stage
      ⦃ reply => ProductReply [natValue first] stage reply ⦄ :=
    spec_mono total (fun reply meaning => capacity_single stage (natValue first) reply meaning)
  exact extend_product_spec [natValue first]
    (capacityCheck (free_surface.residual.arithmetic.multiply one first) stage) second stage first_total

set_option backward.isDefEq.respectTransparency false in
theorem product3_spec (first second third : Natural) (stage : Stage) :
    free_surface.residual.product3 first second third stage ⦃ reply =>
      ProductReply [natValue first, natValue second, natValue third] stage reply ⦄ := by
  have actual : free_surface.residual.product3 first second third stage =
      checkBind (free_surface.residual.product2 first second stage)
        (fun value => capacityCheck (free_surface.residual.arithmetic.multiply value third) stage) := by
    simp only [free_surface.residual.product3, checkBind, capacityCheck, Refusal, Natural]
    congr 1
    funext reply
    congr 1
    funext flow
    cases flow <;> rfl
  rw [actual]
  exact extend_product_spec [natValue first, natValue second]
    (free_surface.residual.product2 first second stage) third stage (product2_spec first second stage)

set_option backward.isDefEq.respectTransparency false in
theorem product4_spec (first second third fourth : Natural) (stage : Stage) :
    free_surface.residual.product4 first second third fourth stage ⦃ reply =>
      ProductReply [natValue first, natValue second, natValue third, natValue fourth] stage reply ⦄ := by
  have actual : free_surface.residual.product4 first second third fourth stage =
      checkBind (free_surface.residual.product3 first second third stage)
        (fun value => capacityCheck (free_surface.residual.arithmetic.multiply value fourth) stage) := by
    simp only [free_surface.residual.product4, checkBind, capacityCheck, Refusal, Natural]
    congr 1
    funext reply
    congr 1
    funext flow
    cases flow <;> rfl
  rw [actual]
  exact extend_product_spec [natValue first, natValue second, natValue third]
    (free_surface.residual.product3 first second third stage) fourth stage (product3_spec first second third stage)

theorem square_spec (value : Natural) (stage : Stage) :
    free_surface.residual.square value stage ⦃ reply =>
      CapacityReply stage (natValue value * natValue value) reply ⦄ :=
  capacityCheck_spec (free_surface.residual.arithmetic.multiply value value)
    stage (natValue value * natValue value) (multiply_spec value value)

private def modeMagnitude (word : Std.I32) : Result Std.U64 := do
  let component ← lift (core.convert.num.FromI64I32.from word)
  if component < 0#i64 then do
    let positive ← -. component
    ok (IScalar.hcast .U64 positive)
  else ok (IScalar.hcast .U64 component)

private theorem modeMagnitude_spec (word : Std.I32) :
    modeMagnitude word ⦃ magnitude =>
      magnitude.val = word.val.natAbs ∧ magnitude.val ≤ 2 ^ 31 ⦄ := by
  let component := core.convert.num.FromI64I32.from word
  have component_value : component.val = word.val :=
    core.convert.num.FromI64I32.from_val_eq word
  have word_bounds : -(2 ^ 31 : Int) ≤ word.val ∧ word.val ≤ 2 ^ 31 - 1 := by
    scalar_tac
  have absolute_bound : word.val.natAbs ≤ 2 ^ 31 := by
    have cast_abs := Int.natCast_natAbs word.val
    by_cases nonnegative : 0 ≤ word.val
    · rw [abs_of_nonneg nonnegative] at cast_abs
      omega
    · have negative : word.val < 0 := by omega
      rw [abs_of_neg negative] at cast_abs
      omega
  unfold modeMagnitude
  change (do
    if component < 0#i64 then do
      let positive ← -. component
      ok (IScalar.hcast .U64 positive)
    else ok (IScalar.hcast .U64 component)) ⦃ magnitude =>
      magnitude.val = word.val.natAbs ∧ magnitude.val ≤ 2 ^ 31 ⦄
  by_cases negative : component < 0#i64
  · have not_min : component ≠ IScalar.min .I64 := by
      scalar_tac
    obtain ⟨positive, negated, positive_value⟩ := spec_imp_exists
      (IScalar.neg_step component not_min)
    have positive_nonnegative : 0 ≤ positive.val := by scalar_tac
    have positive_bound : positive.val ≤ (UScalar.max .U64 : Int) := by scalar_tac
    obtain ⟨magnitude, casted, magnitude_value⟩ := spec_imp_exists
      (IScalar.hcast_inBounds_spec .U64 positive ⟨positive_nonnegative, positive_bound⟩)
    have actual_abs : (word.val.natAbs : Int) = -word.val := by
      rw [Int.natCast_natAbs, abs_of_neg (by scalar_tac)]
    simp only [if_pos negative, HNeg.hNeg, negated, bind_tc_ok, spec_ok]
    have magnitude_same : magnitude = IScalar.hcast .U64 positive := by
      simpa only [lift] using (Result.ok.inj casted).symm
    rw [← magnitude_same]
    have result_value : magnitude.val = word.val.natAbs := by omega
    exact ⟨result_value, by omega⟩

  · have component_nonnegative : 0 ≤ component.val := by scalar_tac
    have component_bound : component.val ≤ (UScalar.max .U64 : Int) := by scalar_tac
    obtain ⟨magnitude, casted, magnitude_value⟩ := spec_imp_exists
      (IScalar.hcast_inBounds_spec .U64 component ⟨component_nonnegative, component_bound⟩)
    have actual_abs : (word.val.natAbs : Int) = word.val := by
      rw [Int.natCast_natAbs, abs_of_nonneg (by scalar_tac)]
    simp only [if_neg negative, spec_ok]
    have magnitude_same : magnitude = IScalar.hcast .U64 component := by
      simpa only [lift] using (Result.ok.inj casted).symm
    rw [← magnitude_same]
    have result_value : magnitude.val = word.val.natAbs := by omega
    exact ⟨result_value, by omega⟩


def modeTerm (mode : Array Std.I32 2#usize) (index : Nat) : Nat :=
  if inside : index < 2 then (arrayEntry mode ⟨index, inside⟩).val.natAbs ^ 2 else 0

def modePrefix (mode : Array Std.I32 2#usize) (count : Nat) : Nat :=
  ∑ index ∈ Finset.range count, modeTerm mode index

def modeSquare (mode : Array Std.I32 2#usize) : Nat := modePrefix mode 2

theorem mode_term_bound (mode : Array Std.I32 2#usize) (index : Nat) :
    modeTerm mode index ≤ 2 ^ 62 := by
  unfold modeTerm
  split
  · obtain ⟨magnitude, _, value, bounded⟩ := spec_imp_exists
      (modeMagnitude_spec (arrayEntry mode ⟨index, by assumption⟩))
    have product := Nat.mul_le_mul bounded bounded
    rw [value] at product
    norm_num only [pow_two] at product ⊢
    omega
  · omega

theorem mode_prefix_bound (mode : Array Std.I32 2#usize) (count : Nat) :
    modePrefix mode count ≤ count * 2 ^ 62 := by
  unfold modePrefix
  calc
    _ ≤ ∑ _index ∈ Finset.range count, 2 ^ 62 :=
      Finset.sum_le_sum (fun i _ => mode_term_bound mode i)
    _ = count * 2 ^ 62 := by simp

private theorem checked_u64_multiply (x y : Std.U64) (fits : x.val * y.val < 2 ^ 64) :
    ∃ out, U64.checked_mul x y = some out ∧ out.val = x.val * y.val := by
  have meaning := U64.checked_mul_bv_spec x y
  cases called : U64.checked_mul x y with
  | none => simp only [called, U64.max_eq] at meaning; omega
  | some out =>
    simp only [called] at meaning
    exact ⟨out, rfl, meaning.2.1⟩

private theorem checked_u64_add (x y : Std.U64) (fits : x.val + y.val < 2 ^ 64) :
    ∃ out, U64.checked_add x y = some out ∧ out.val = x.val + y.val := by
  have meaning := U64.checked_add_bv_spec x y
  cases called : U64.checked_add x y with
  | none => simp only [called, U64.max_eq] at meaning; omega
  | some out =>
    simp only [called] at meaning
    exact ⟨out, rfl, meaning.2.1⟩

private theorem mode_step (mode : Array Std.I32 2#usize) (squared : Std.U64)
    (index : Std.Usize) (inside : index < 2#usize)
    (prior : squared.val = modePrefix mode index.val) :
    ∃ (next : Std.U64) (next_index : Std.Usize),
      free_surface.residual.mode_square_loop.body mode squared index =
        ok (cont (next, next_index)) ∧
      next.val = modePrefix mode (index.val + 1) ∧ next_index.val = index.val + 1 := by
  have index_bound : index.val < 2 := by scalar_tac
  let word := arrayEntry mode ⟨index.val, index_bound⟩
  have read := array_read mode index index_bound
  obtain ⟨magnitude, magnitude_call, magnitude_value, magnitude_bound⟩ := spec_imp_exists
    (modeMagnitude_spec word)
  have term_bound := Nat.mul_le_mul magnitude_bound magnitude_bound
  obtain ⟨term, term_call, term_value⟩ := checked_u64_multiply magnitude magnitude (by
    norm_num at term_bound ⊢
    omega)
  have next_prefix : modePrefix mode (index.val + 1) =
      modePrefix mode index.val + term.val := by
    change (∑ i ∈ Finset.range (index.val + 1), modeTerm mode i) = _
    rw [Finset.sum_range_succ]
    change modePrefix mode index.val + modeTerm mode index.val = _
    simp only [modeTerm, dif_pos index_bound, term_value, magnitude_value, pow_two]
    rfl
  have full_bound := mode_prefix_bound mode (index.val + 1)
  obtain ⟨next, next_call, next_value⟩ := checked_u64_add squared term (by
    rw [prior, ← next_prefix]
    have : index.val + 1 ≤ 2 := by omega
    have := Nat.mul_le_mul_right (2 ^ 62) this
    norm_num at this ⊢
    omega)
  obtain ⟨next_index, advanced, index_value⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  refine ⟨next, next_index, ?_, by omega, by scalar_tac⟩
  unfold free_surface.residual.mode_square_loop.body
  simp only [if_pos inside, read, bind_tc_ok]
  change (do
    let magnitude ← modeMagnitude word
    let product ← lift (U64.checked_mul magnitude magnitude)
    match product with
    | none => ok (done (core.result.Result.Err (free_surface.residual.Refusal.ArithmeticCapacity free_surface.residual.Stage.Mode)))
    | some term => do
      let sum ← lift (U64.checked_add squared term)
      match sum with
      | none => ok (done (core.result.Result.Err (free_surface.residual.Refusal.ArithmeticCapacity free_surface.residual.Stage.Mode)))
      | some sum => do
        let advanced ← index + 1#usize
        ok (cont (sum, advanced))) = _
  simp only [magnitude_call, term_call, next_call, advanced, lift, bind_tc_ok]

def ModeReply (mode : Array Std.I32 2#usize)
    (reply : core.result.Result Std.U64 Refusal) : Prop :=
  match reply with
  | .Ok squared => squared.val = modeSquare mode ∧ 0 < squared.val
  | .Err error => error = .ZeroMode ∧ modeSquare mode = 0

private theorem mode_loop_spec (mode : Array Std.I32 2#usize)
    (squared : Std.U64) (index : Std.Usize) (bound : index.val ≤ 2)
    (prior : squared.val = modePrefix mode index.val) :
    free_surface.residual.mode_square_loop mode squared index ⦃ reply => ModeReply mode reply ⦄ := by
  unfold free_surface.residual.mode_square_loop
  apply loop.spec_decr_nat
    (measure := fun next : Std.U64 × Std.Usize => 2 - next.2.val)
    (inv := fun next => next.2.val ≤ 2 ∧ next.1.val = modePrefix mode next.2.val)
    (post := fun reply => ModeReply mode reply)
    (body := fun next => free_surface.residual.mode_square_loop.body mode next.1 next.2)
    (x := (squared, index))
  · intro current invariant
    rcases current with ⟨current_square, current_index⟩
    obtain ⟨current_bound, current_value⟩ := invariant
    by_cases inside : current_index < 2#usize
    · obtain ⟨next, next_index, called, next_value, next_count⟩ :=
        mode_step mode current_square current_index inside current_value
      rw [called]
      simp only [spec_ok]
      exact ⟨⟨by scalar_tac, by simpa only [next_count] using next_value⟩, by scalar_tac⟩
    · have finished : current_index.val = 2 := by scalar_tac
      have full : current_square.val = modeSquare mode := by
        simpa only [finished, modeSquare] using current_value
      unfold free_surface.residual.mode_square_loop.body
      simp only [if_neg inside, free_surface.residual.nonzero_mode]
      by_cases empty : current_square = 0#u64
      · simp only [if_pos empty, bind_tc_ok, spec_ok, ModeReply]
        exact ⟨True.intro, by scalar_tac⟩
      · simp only [if_neg empty, bind_tc_ok, spec_ok, ModeReply]
        exact ⟨full, by scalar_tac⟩
  · exact ⟨bound, prior⟩

/-- Every nonzero `i32` mode fits the exact `u64` square sum, including `MIN`. -/
theorem mode_square_spec (mode : Array Std.I32 2#usize) :
    free_surface.residual.mode_square mode ⦃ reply => ModeReply mode reply ⦄ := by
  exact mode_loop_spec mode 0#u64 0#usize (by decide) (by rfl)

theorem mode_square_bound (mode : Array Std.I32 2#usize) : modeSquare mode ≤ 2 ^ 63 := by
  have bounded := mode_prefix_bound mode 2
  norm_num only [modeSquare] at bounded ⊢
  omega

theorem mode_square_success (mode : Array Std.I32 2#usize) (squared : Std.U64)
    (actual : free_surface.residual.mode_square mode = ok (.Ok squared)) :
    squared.val = modeSquare mode ∧ 0 < squared.val ∧ squared.val ≤ 2 ^ 63 := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (mode_square_spec mode)
  have same := Result.ok.inj (called.symm.trans actual)
  simp only [same, ModeReply] at meaning
  exact ⟨meaning.1, meaning.2, by rw [meaning.1]; exact mode_square_bound mode⟩

def chartWord (words : Array Std.I64 4#usize) (index : Nat) : Int :=
  if inside : index < 4 then (arrayEntry words ⟨index, inside⟩).val else 0

def chartTerm (words : Array Std.I64 4#usize) (index : Nat) : Int :=
  chartWord words index * (index + 2 : Nat) * (index + 1 : Nat)

def chartBeta (words : Array Std.I64 4#usize) (count : Nat) : Int :=
  ∑ index ∈ Finset.range count, chartWord words index

def ChartPrefix (words : Array Std.I64 4#usize) (count : Nat) (chart : Stored)
    (beta : Signed) : Prop :=
  AllCanonical chart ∧ Canonical beta ∧ signedValue beta = chartBeta words count ∧
    ∀ index, coefficient chart index = if index < count then chartTerm words index else 0

theorem chart_word_bound (words : Array Std.I64 4#usize) (index : Nat) :
    (chartWord words index).natAbs ≤ 2 ^ 63 := by
  unfold chartWord
  split
  · exact i64_magnitude_bound _
  · exact Nat.zero_le _

theorem chart_beta_bound (words : Array Std.I64 4#usize) (count : Nat) :
    (chartBeta words count).natAbs ≤ count * 2 ^ 63 := by
  unfold chartBeta
  calc
    _ ≤ ∑ index ∈ Finset.range count, (chartWord words index).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _index ∈ Finset.range count, 2 ^ 63 :=
      Finset.sum_le_sum (fun index _ => chart_word_bound words index)
    _ = count * 2 ^ 63 := by simp

private theorem signed_add_fits (first second : Signed)
    (fits : (signedValue first + signedValue second).natAbs < capacity) :
    ∃ out, free_surface.residual.arithmetic.Signed.add first second = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = signedValue first + signedValue second := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (signed_add_spec first second)
  cases reply with
  | Ok out => exact ⟨out, called, meaning⟩
  | Err error =>
    change capacity ≤ (signedValue first + signedValue second).natAbs at meaning
    exact False.elim (by omega)

private theorem signed_scale_word_fits (input : Signed) (factor : Std.U64)
    (fits : (signedValue input * (factor.val : Int)).natAbs < capacity) :
    ∃ out, free_surface.residual.arithmetic.Signed.scale_word input factor = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = signedValue input * (factor.val : Int) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (signed_scale_word_spec input factor)
  cases reply with
  | Ok out => exact ⟨out, called, meaning⟩
  | Err error =>
    change capacity ≤ (signedValue input * (factor.val : Int)).natAbs at meaning
    exact False.elim (by omega)

theorem chart_prefix_step (words : Array Std.I64 4#usize) (chart : Stored) (beta : Signed)
    (index : Std.Usize) (within : index.val < 4) (scaled next_beta : Signed)
    (prior : ChartPrefix words index.val chart beta)
    (scaled_canonical : Canonical scaled) (beta_canonical : Canonical next_beta)
    (scaled_value : signedValue scaled = chartTerm words index.val)
    (beta_value : signedValue next_beta = signedValue beta + chartWord words index.val) :
    ChartPrefix words (index.val + 1) (replace chart index scaled) next_beta := by
  refine ⟨canonical_replace _ _ _ prior.1 scaled_canonical, beta_canonical, ?_, ?_⟩
  · rw [beta_value, prior.2.2.1]
    simp only [chartBeta, Finset.sum_range_succ]
  · intro i
    by_cases same : index.val = i
    · subst i
      rw [coefficient_replace_same _ _ _ (by omega), if_pos (Nat.lt_succ_self _)]
      exact scaled_value
    · rw [coefficient_replace_ne _ _ _ _ same, prior.2.2.2]
      have iff_bounds : i < index.val ↔ i < index.val + 1 := by omega
      simp only [iff_bounds]

private theorem chart_initial (words : Array Std.I64 4#usize) :
    ChartPrefix words 0 zero free_surface.residual.arithmetic.Signed.ZERO := by
  have canonical_zero := zero_canonical ⟨0, by decide⟩
  rw [stored_zero] at canonical_zero
  refine ⟨zero_canonical, canonical_zero, ?_, ?_⟩
  · rw [signed_value_zero _ zero_magnitude]
    rfl
  · intro index
    simp only [zero_coefficient, Nat.not_lt_zero, ↓reduceIte]

private theorem chart_capacity : 20 * 2 ^ 63 < capacity := by
  norm_num [capacity, Navier.SourceProofs.Inventory.radix]

private theorem chart_step (words : Array Std.I64 4#usize) (chart : Stored) (beta : Signed)
    (index : Std.Usize) (inside : index < 4#usize)
    (prior : ChartPrefix words index.val chart beta) :
    ∃ next_chart next_beta next_index,
      free_surface.residual.chart_data_loop.body words chart beta index =
        ok (cont (next_chart, next_beta, next_index)) ∧
      next_index.val = index.val + 1 ∧
      ChartPrefix words (index.val + 1) next_chart next_beta := by
  have index_bound : index.val < 4 := by scalar_tac
  let input := arrayEntry words ⟨index.val, index_bound⟩
  have read : Array.index_usize words index = ok input := array_read words index index_bound
  obtain ⟨word, converted, word_canonical, word_value⟩ := spec_imp_exists
    (from_word_spec (IScalar.hcast .U64 input))
  have exact_word : signedValue word = chartWord words index.val := by
    rw [word_value]
    simpa only [wordValue, chartWord, dif_pos index_bound] using signed_word_cast input
  have beta_sum : signedValue beta + signedValue word = chartBeta words (index.val + 1) := by
    rw [prior.2.2.1, exact_word]
    simp only [chartBeta, Finset.sum_range_succ]
  obtain ⟨next_beta, beta_call, beta_canonical, beta_value⟩ := signed_add_fits beta word (by
    rw [beta_sum]
    have bounded := chart_beta_bound words (index.val + 1)
    have small : index.val + 1 ≤ 20 := by omega
    have scaled := Nat.mul_le_mul_right (2 ^ 63) small
    have enough := chart_capacity
    omega)
  have cast_value : (UScalar.cast .U64 index).val = index.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change index.val < 2 ^ 64; omega)
  obtain ⟨first, first_call, first_value⟩ := spec_imp_exists
    (U64.add_spec (x := UScalar.cast .U64 index) (y := 2#u64) (by scalar_tac))
  obtain ⟨second, second_call, second_value⟩ := spec_imp_exists
    (U64.add_spec (x := UScalar.cast .U64 index) (y := 1#u64) (by scalar_tac))
  have first_count : first.val = index.val + 2 := by scalar_tac
  have second_count : second.val = index.val + 1 := by scalar_tac
  have product_bound : first.val * second.val ≤ 20 := by
    calc
      _ ≤ 5 * 4 := Nat.mul_le_mul (by omega) (by omega)
      _ = 20 := rfl
  obtain ⟨factor, factor_call, factor_value⟩ := spec_imp_exists
    (U64.mul_spec (x := first) (y := second) (by scalar_tac))
  have factor_count : factor.val = (index.val + 2) * (index.val + 1) := by
    rw [factor_value, first_count, second_count]
  have factor_bound : factor.val ≤ 20 := by
    rw [factor_count]
    calc
      _ ≤ 5 * 4 := Nat.mul_le_mul (by omega) (by omega)
      _ = 20 := rfl
  obtain ⟨scaled, scaled_call, scaled_canonical, scaled_value⟩ :=
    signed_scale_word_fits word factor (by
      rw [Int.natAbs_mul, Int.natAbs_natCast, exact_word]
      have bounded := Nat.mul_le_mul (chart_word_bound words index.val) factor_bound
      have enough := chart_capacity
      rw [Nat.mul_comm] at enough
      omega)
  have exact_scaled : signedValue scaled = chartTerm words index.val := by
    rw [scaled_value, exact_word, factor_count, chartTerm]
    push_cast
    ring
  obtain ⟨next_index, advanced, index_value⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  have updated := array_update chart.coefficients index scaled (by scalar_tac)
  refine ⟨replace chart index scaled, next_beta, next_index, ?_, by scalar_tac, ?_⟩
  · simp only [free_surface.residual.chart_data_loop.body, if_pos inside, read, lift,
      bind_tc_ok, converted, beta_call, free_surface.residual.checked,
      core.result.Result.Insts.CoreOpsTry.branch, first_call, second_call, factor_call,
      scaled_call, updated, advanced, replace]
  · exact chart_prefix_step words chart beta index index_bound scaled next_beta prior
      scaled_canonical beta_canonical exact_scaled (by simpa only [exact_word] using beta_value)

def ChartReply (words : Array Std.I64 4#usize)
    (reply : core.result.Result (Stored × Signed) Refusal) : Prop :=
  match reply with
  | .Ok (chart, beta) => ChartPrefix words 4 chart beta
  | .Err _ => False

private theorem chart_loop_spec (words : Array Std.I64 4#usize) (chart : Stored) (beta : Signed)
    (index : Std.Usize) (bound : index.val ≤ 4)
    (prior : ChartPrefix words index.val chart beta) :
    free_surface.residual.chart_data_loop words chart beta index ⦃ reply => ChartReply words reply ⦄ := by
  unfold free_surface.residual.chart_data_loop
  apply loop.spec_decr_nat
    (measure := fun next : Stored × Signed × Std.Usize => 4 - next.2.2.val)
    (inv := fun next => next.2.2.val ≤ 4 ∧ ChartPrefix words next.2.2.val next.1 next.2.1)
    (post := fun reply => ChartReply words reply)
    (body := fun next => free_surface.residual.chart_data_loop.body words next.1 next.2.1 next.2.2)
    (x := (chart, beta, index))
  · rintro ⟨current_chart, current_beta, current_index⟩ ⟨current_bound, current⟩
    by_cases inside : current_index < 4#usize
    · obtain ⟨next_chart, next_beta, next_index, called, next_count, completed⟩ :=
        chart_step words current_chart current_beta current_index inside current
      rw [called]
      simp only [spec_ok]
      exact ⟨⟨by scalar_tac, by simpa only [next_count] using completed⟩, by scalar_tac⟩
    · have finished : current_index.val = 4 := by scalar_tac
      simp only [free_surface.residual.chart_data_loop.body, if_neg inside, spec_ok, ChartReply]
      simpa only [finished] using current
  · exact ⟨bound, prior⟩

/-- Conversion of all four stored words succeeds and retains the exact second derivative. -/
theorem chart_data_spec (words : Array Std.I64 4#usize) :
    free_surface.residual.chart_data words ⦃ reply => ChartReply words reply ⦄ := by
  simp only [free_surface.residual.chart_data, zero_equation, bind_tc_ok]
  exact chart_loop_spec words zero free_surface.residual.arithmetic.Signed.ZERO 0#usize
    (by decide) (chart_initial words)

theorem chart_data_success (words : Array Std.I64 4#usize) (chart : Stored) (beta : Signed)
    (actual : free_surface.residual.chart_data words = ok (.Ok (chart, beta))) :
    ChartPrefix words 4 chart beta := by
  have meaning := chart_data_spec words
  rw [actual] at meaning
  exact meaning

theorem chart_data_total (words : Array Std.I64 4#usize) :
    ∃ chart beta, free_surface.residual.chart_data words = ok (.Ok (chart, beta)) ∧
      ChartPrefix words 4 chart beta := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (chart_data_spec words)
  cases reply with
  | Ok value => exact ⟨value.1, value.2, called, meaning⟩
  | Err error => exact False.elim meaning

noncomputable def chartPolynomial (words : Array Std.I64 4#usize) : Polynomial ℚ :=
  ∑ index ∈ Finset.range 4, Polynomial.monomial index ((chartTerm words index : ℚ) / 2 ^ 48)

theorem chart_rational (words : Array Std.I64 4#usize) (chart : Stored) (beta : Signed)
    (meaning : ChartPrefix words 4 chart beta) :
    rational chart auxiliaryDenominator = chartPolynomial words := by
  apply Polynomial.ext
  intro index
  rw [rational_coefficient, meaning.2.2.2]
  simp only [chartPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range, auxiliaryDenominator]
  split <;> simp_all only [Int.cast_zero, zero_div, Nat.cast_pow, Nat.cast_ofNat]

theorem chartPolynomial_derivative (words : Array Std.I64 4#usize) :
    chartPolynomial words =
      (Navier.Semantics.FreeSurfacePolynomial.storedPolynomial
        (Navier.FreeSurface.Meaning.coefficientWords words)).derivative.derivative := by
  apply Polynomial.ext
  intro index
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  simp only [chartPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range,
    Navier.Semantics.FreeSurfacePolynomial.storedPolynomial, Fin.sum_univ_succ]
  by_cases inside : index < 4
  · interval_cases index <;>
      norm_num [chartTerm, chartWord, Navier.FreeSurface.Meaning.coefficientWords,
        arrayEntry, Polynomial.coeff_monomial] <;> ring
  · have not_zero : index ≠ 0 := by omega
    simp [inside, not_zero, Polynomial.coeff_monomial,
      show 3 ≠ index + 1 + 1 by omega,
      show 4 ≠ index + 1 + 1 by omega, show 5 ≠ index + 1 + 1 by omega]

theorem chart_beta_rational (words : Array Std.I64 4#usize) :
    (chartBeta words 4 : ℚ) / 2 ^ 48 =
      Navier.Semantics.FreeSurfacePolynomial.beta (Navier.FreeSurface.Meaning.coefficientWords words) := by
  norm_num [chartBeta, chartWord, Navier.Semantics.FreeSurfacePolynomial.beta,
    Navier.Semantics.FreeSurfacePolynomial.storedPolynomial,
    Navier.FreeSurface.Meaning.coefficientWords, arrayEntry,
    Finset.sum_range_succ, Fin.sum_univ_succ]
  ring

theorem chart_source_success (reconstruction : free_surface.CellReconstruction)
    (words : Array Std.I64 4#usize) (chart : Stored) (beta : Signed)
    (words_call : free_surface.profile.Chart.coefficients_q48 reconstruction.chart = ok words)
    (chart_call : free_surface.residual.chart_data words = ok (.Ok (chart, beta))) :
    rational chart auxiliaryDenominator =
        Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.chartRat reconstruction ∧
      (signedValue beta : ℚ) / 2 ^ 48 =
        Navier.Semantics.FreeSurfacePolynomial.beta
          (Navier.FreeSurface.Meaning.semanticWords reconstruction.chart) := by
  have meaning := chart_data_success words chart beta chart_call
  constructor
  · rw [chart_rational words chart beta meaning, chartPolynomial_derivative,
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.chartRat_from_source
        reconstruction words words_call]
  · rw [meaning.2.2.1, chart_beta_rational,
      Navier.FreeSurface.Meaning.coefficient_words_of_success words_call]

theorem rational_primitive_denominator (p : Stored) (d : Denominator) :
    rational p d = (primitiveLcm : ℚ) • rational p (denominatorPrimitive d) := by
  apply Polynomial.ext
  intro index
  simp only [rational_coefficient, Polynomial.coeff_smul, smul_eq_mul,
    denominatorPrimitive, Nat.cast_mul]
  have denominator_ne : (d.val : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt d.property
  have lcm_ne : (primitiveLcm : ℚ) ≠ 0 := by norm_num [primitiveLcm]
  field_simp

noncomputable def primitivePolynomial (backward : Bool) (p : Polynomial ℚ) : Polynomial ℚ :=
  (primitiveLcm : ℚ) •
    (if backward then Navier.Semantics.FreeSurfacePolynomialDenotation.backwardRat p
      else Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat p)

theorem primitive_same_denominator_success (input out : Stored) (backward : Bool) (d : Denominator)
    (actual : free_surface.residual.Polynomial.primitive input backward = ok (.Ok out)) :
    rational out d = primitivePolynomial backward (rational input d) := by
  rw [rational_primitive_denominator out d]
  cases backward
  · rw [primitive_forward_success input out d actual]
    rfl
  · rw [primitive_backward_success input out d actual]
    rfl

noncomputable def massPolynomial (chart : Stored) (rho_n frequency a2 b2 l2 : Natural)
    (d : Denominator) : Polynomial ℚ :=
  (natValue rho_n * natValue frequency * natValue a2 : ℚ) •
      primitivePolynomial true (primitivePolynomial true
        (primitivePolynomial false (primitivePolynomial false (rational chart d)))) +
    (natValue rho_n * natValue b2 * natValue l2 : ℚ) •
      primitivePolynomial true (primitivePolynomial false (rational chart d))

def MassReply (chart : Stored) (rho_n frequency a2 b2 l2 : Natural)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => AllCanonical out ∧
      ∀ d, rational out d = massPolynomial chart rho_n frequency a2 b2 l2 d
  | .Err error => error = .ArithmeticCapacity .Primitive ∨ error = .ArithmeticCapacity .Mass

private theorem checkBind_known {α β : Type} (calculation : Check α) (next : α → Check β)
    (middle : core.result.Result α Refusal → Prop) (post : core.result.Result β Refusal → Prop)
    (total : calculation ⦃ reply => middle reply ⦄)
    (continued : ∀ value, middle (.Ok value) → calculation = ok (.Ok value) →
      next value ⦃ reply => post reply ⦄)
    (refused : ∀ error, middle (.Err error) → post (.Err error)) :
    checkBind calculation next ⦃ reply => post reply ⦄ := by
  apply checkBind_spec
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  rw [called, spec_ok]
  cases reply with
  | Ok value => exact continued value meaning called
  | Err error => exact refused error meaning

private def addValue (initial other : Stored) (factor : Natural) : Check Stored := do
  let (reply, out) ← free_surface.residual.Polynomial.add_scaled initial other factor false .Mass
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | core.ops.control_flow.ControlFlow.Continue _ => ok (.Ok out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Stored (core.convert.FromSame Refusal) residual

private def AddValueReply (initial other : Stored) (factor : Natural)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => CompletedPrefix initial other factor false 12 out
  | .Err error => error = .ArithmeticCapacity .Mass

private theorem addValue_spec (initial other : Stored) (factor : Natural) :
    addValue initial other factor ⦃ reply => AddValueReply initial other factor reply ⦄ := by
  obtain ⟨⟨reply, out⟩, called, meaning⟩ := spec_imp_exists
    (add_scaled_spec initial other factor false .Mass)
  simp only [addValue, called, bind_tc_ok, Aeneas.Std.uncurry]
  cases reply with
  | Ok returned_unit =>
    change CompletedPrefix initial other factor false 12 out at meaning
    simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok,
      AddValueReply] using meaning
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, AddValueReply]
    exact meaning.1

private def massProgram (chart : Stored) (rho_n frequency a2 b2 l2 : Natural) : Check Stored :=
  checkBind (free_surface.residual.Polynomial.primitive chart false) fun f =>
  checkBind (free_surface.residual.Polynomial.primitive f false) fun ff =>
  checkBind (free_surface.residual.Polynomial.primitive ff true) fun bff =>
  checkBind (free_surface.residual.Polynomial.primitive bff true) fun bbff =>
  checkBind (free_surface.residual.Polynomial.primitive f true) fun bf =>
  checkBind (free_surface.residual.product3 rho_n frequency a2 .Mass) fun first_scale =>
  checkBind (free_surface.residual.product3 rho_n b2 l2 .Mass) fun second_scale => do
    let initial ← free_surface.residual.Polynomial.zero
    checkBind (addValue initial bbff first_scale) fun first_mass =>
      addValue first_mass bf second_scale

set_option backward.isDefEq.respectTransparency false in
private theorem mass_program_eq (chart : Stored) (rho_n frequency a2 b2 l2 : Natural) :
    free_surface.residual.mass_data chart rho_n frequency a2 b2 l2 =
      massProgram chart rho_n frequency a2 b2 l2 := by
  unfold free_surface.residual.mass_data massProgram checkBind addValue
  simp only [bind_assoc_eq, Aeneas.Std.uncurry]
  congr 1
  funext reply_f
  congr 1
  funext flow_f
  cases flow_f with
  | Break residual => rfl
  | Continue f =>
    dsimp! only
    congr 1
    funext reply_ff
    congr 1
    funext flow_ff
    cases flow_ff with
    | Break residual => rfl
    | Continue ff =>
      dsimp! only
      congr 1
      funext reply_bff
      congr 1
      funext flow_bff
      cases flow_bff with
      | Break residual => rfl
      | Continue bff =>
        dsimp! only
        congr 1
        funext reply_bbff
        congr 1
        funext flow_bbff
        cases flow_bbff with
        | Break residual => rfl
        | Continue bbff =>
          dsimp! only
          congr 1
          funext reply_bf
          congr 1
          funext flow_bf
          cases flow_bf with
          | Break residual => rfl
          | Continue bf =>
            dsimp! only
            congr 1
            funext reply_first_scale
            congr 1
            funext flow_first_scale
            cases flow_first_scale with
            | Break residual => rfl
            | Continue first_scale =>
              dsimp! only
              congr 1
              funext reply_second_scale
              congr 1
              funext flow_second_scale
              cases flow_second_scale with
              | Break residual => rfl
              | Continue second_scale =>
                dsimp! only
                congr 1
                funext initial
                congr 1
                funext pair
                rcases pair with ⟨reply, first_mass⟩
                dsimp only [Aeneas.Std.uncurry]
                congr 1
                funext flow
                cases flow with
                | Break residual =>
                  cases residual with
                  | Ok impossible => cases impossible
                  | Err error => rfl
                | Continue returned_unit =>
                  dsimp! only
                  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
                  congr 1

private def PrimitiveValueReply (input : Stored) (backward : Bool)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => ∀ d, rational out d = primitivePolynomial backward (rational input d)
  | .Err error => error = .ArithmeticCapacity .Primitive

private structure MassCalculations where
  primitive : Stored → Bool → Check Stored
  product : Natural → Natural → Natural → Check Natural
  empty : Result Stored
  append : Stored → Stored → Natural → Check Stored

private structure MassCalculationSound (calculations : MassCalculations) : Prop where
  primitive : ∀ input backward, calculations.primitive input backward
    ⦃ reply => PrimitiveValueReply input backward reply ⦄
  product : ∀ a b c, calculations.product a b c
    ⦃ reply => ProductReply [natValue a, natValue b, natValue c] .Mass reply ⦄
  empty : calculations.empty ⦃ out => ∀ d, rational out d = 0 ⦄
  append : ∀ initial other factor, calculations.append initial other factor
    ⦃ reply => AddValueReply initial other factor reply ⦄

private def genericMassProgram (calculations : MassCalculations)
    (chart : Stored) (rho_n frequency a2 b2 l2 : Natural) : Check Stored :=
  checkBind (calculations.primitive chart false) fun f =>
  checkBind (calculations.primitive f false) fun ff =>
  checkBind (calculations.primitive ff true) fun bff =>
  checkBind (calculations.primitive bff true) fun bbff =>
  checkBind (calculations.primitive f true) fun bf =>
  checkBind (calculations.product rho_n frequency a2) fun first_scale =>
  checkBind (calculations.product rho_n b2 l2) fun second_scale => do
    let initial ← calculations.empty
    checkBind (calculations.append initial bbff first_scale) fun first_mass =>
      calculations.append first_mass bf second_scale

private theorem primitive_same_denominator_contract (input out : Stored) (backward : Bool)
    (d : Denominator) (meaning : PrimitiveReply input backward (.Ok out)) :
    rational out d = primitivePolynomial backward (rational input d) := by
  rw [rational_primitive_denominator out d]
  cases backward
  · rw [primitive_forward_rational input out d (primitive_top_zero input out false meaning) meaning.2]
    rfl
  · rw [primitive_backward_rational input out d (primitive_top_zero input out true meaning) meaning.2]
    rfl

private def sourceMassCalculations : MassCalculations where
  primitive := free_surface.residual.Polynomial.primitive
  product := fun a b c => free_surface.residual.product3 a b c .Mass
  empty := free_surface.residual.Polynomial.zero
  append := addValue

private theorem sourceMassCalculations_sound : MassCalculationSound sourceMassCalculations := by
  constructor
  · intro input backward
    apply spec_mono (primitive_spec input backward)
    intro reply meaning
    cases reply with
    | Err error => exact meaning.1
    | Ok out => exact fun d => primitive_same_denominator_contract input out backward d meaning
  · exact fun a b c => product3_spec a b c .Mass
  · rw [show sourceMassCalculations.empty = free_surface.residual.Polynomial.zero from rfl,
      zero_equation, spec_ok]
    exact fun d => zero_rational d
  · exact fun initial other factor => addValue_spec initial other factor

private theorem allM_equal_self {α : Type} (inst : core.cmp.PartialEq α α)
    (same : ∀ value, inst.ne value value = ok false) (values : List α) :
    List.allM (fun (first, second) => do
      let different ← inst.ne first second
      ok (¬different)) (values.zip values) = ok true := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [List.zip_cons_cons, List.allM, same, bind_tc_ok, Bool.false_eq_true,
      not_false_eq_true, decide_true, ih]

private theorem array_equal_self {α : Type} {size : Std.Usize}
    (inst : core.cmp.PartialEq α α) (same : ∀ value, inst.ne value value = ok false)
    (values : Array α size) :
    core.array.equality.PartialEqArray.eq inst values values = ok true := by
  simp only [core.array.equality.PartialEqArray.eq]
  exact allM_equal_self inst same values.val

private theorem u32_ne_self (value : Std.U32) : core.cmp.PartialEqU32.ne value value = ok false := by
  simp [liftFun2, core.cmp.impls.PartialEqU32.ne]

private theorem ratios_equal_self (ratios : Navier.FreeSurface.Admission.Ratios) :
    core.array.equality.PartialEqArray.eq
      (Array.Insts.CoreCmpPartialEqArray 2#usize core.cmp.PartialEqU32) ratios ratios = ok true := by
  apply array_equal_self
  intro row
  simp [core.array.equality.PartialEqArray.ne,
    array_equal_self core.cmp.PartialEqU32 u32_ne_self row]

abbrev CachedEqual (first second : free_surface.Parameters24) : Prop :=
  first.kappa_numerator = second.kappa_numerator ∧ first.kappa_denominator = second.kappa_denominator

theorem parameters_compare_same_ratios (first second : free_surface.Parameters24)
    (same_ratios : first.ratios = second.ratios) :
    core.cmp.impls.PartialEqShared.ne
      free_surface.Parameters24.Insts.CoreCmpPartialEqParameters24 first second =
      ok (decide (¬CachedEqual first second)) := by
  simp only [core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,
    free_surface.Parameters24.Insts.CoreCmpPartialEqParameters24.eq]
  by_cases numerator_same : first.kappa_numerator = second.kappa_numerator
  · by_cases denominator_same : first.kappa_denominator = second.kappa_denominator
    · rw [if_pos numerator_same, if_pos denominator_same, same_ratios, ratios_equal_self]
      simp [CachedEqual, numerator_same, denominator_same]
    · rw [if_pos numerator_same, if_neg denominator_same]
      simp [CachedEqual, numerator_same, denominator_same]
  · rw [if_neg numerator_same]
    simp [CachedEqual, numerator_same]

theorem cached_equal_parameters (first second : free_surface.Parameters24)
    (same_ratios : first.ratios = second.ratios) (cached : CachedEqual first second) : first = second := by
  rcases first with ⟨first_ratios, first_numerator, first_denominator⟩
  rcases second with ⟨second_ratios, second_numerator, second_denominator⟩
  dsimp only [CachedEqual] at cached
  rcases cached with ⟨rfl, rfl⟩
  cases same_ratios
  rfl

/-- Successful construction re-admits the actual tuple and checks every cached parameter word. -/
theorem context_new_parameters (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context)
    (actual : free_surface.residual.Context.new receipt m = ok (.Ok context)) :
    Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters := by
  obtain ⟨reply, admitted_call, meaning⟩ := Navier.FreeSurface.Admission.parameters_new_exact
    receipt.reconstruction.parameters.ratios
  simp only [free_surface.residual.Context.new, free_surface.CellReceipt.impl.reconstruction,
    free_surface.CellReconstruction.impl.parameters, NavierFreeSurfaceSource.free_surface.profile.Parameters24.ratios,
    free_surface.profile.Parameters24.new, bind_tc_ok] at actual
  rw [admitted_call, bind_tc_ok] at actual
  cases reply with
  | Err error => cases actual
  | Ok fresh =>
    have same_ratios := meaning.2.1
    have compared := parameters_compare_same_ratios fresh receipt.reconstruction.parameters same_ratios
    simp only [compared, bind_tc_ok] at actual
    have cached : CachedEqual fresh receipt.reconstruction.parameters := by
      by_contra different
      simp only [different] at actual
      cases actual
    have same := cached_equal_parameters fresh receipt.reconstruction.parameters same_ratios cached
    rw [← same]
    exact Navier.FreeSurface.Success.parameters_of_constructor _ fresh admitted_call

attribute [local irreducible] primitivePolynomial massPolynomial

private theorem mass_shape (forward backward : Polynomial ℚ → Polynomial ℚ)
    (chart f ff bff bbff bf first_mass second_mass : Polynomial ℚ) (first_scale second_scale : ℚ)
    (f_value : f = forward chart) (ff_value : ff = forward f)
    (bff_value : bff = backward ff) (bbff_value : bbff = backward bff)
    (bf_value : bf = backward f) (first_value : first_mass = first_scale • bbff)
    (second_value : second_mass = first_mass + second_scale • bf) :
    second_mass = first_scale • backward (backward (forward (forward chart))) +
      second_scale • backward (forward chart) := by
  rw [second_value, first_value, bbff_value, bff_value, ff_value, bf_value, f_value]

private theorem nat_product3_rational (first second third out : Nat)
    (meaning : out = [first, second, third].prod) :
    (out : ℚ) = (first : ℚ) * second * third := by
  rw [meaning]
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.cast_mul, mul_assoc]

private theorem product3_rational (first second third out : Natural)
    (meaning : ProductReply [natValue first, natValue second, natValue third] .Mass (.Ok out)) :
    (natValue out : ℚ) = (natValue first : ℚ) * natValue second * natValue third :=
  nat_product3_rational (natValue first) (natValue second) (natValue third) (natValue out) meaning

private theorem mass_complete (chart initial f ff bff bbff bf first_mass second_mass : Stored)
    (rho_n frequency a2 b2 l2 first_scale second_scale : Natural)
    (initial_value : ∀ d, rational initial d = 0)
    (f_meaning : ∀ d, rational f d = primitivePolynomial false (rational chart d))
    (ff_meaning : ∀ d, rational ff d = primitivePolynomial false (rational f d))
    (bff_meaning : ∀ d, rational bff d = primitivePolynomial true (rational ff d))
    (bbff_meaning : ∀ d, rational bbff d = primitivePolynomial true (rational bff d))
    (bf_meaning : ∀ d, rational bf d = primitivePolynomial true (rational f d))
    (first_scale_meaning : ProductReply [natValue rho_n, natValue frequency, natValue a2] .Mass (.Ok first_scale))
    (second_scale_meaning : ProductReply [natValue rho_n, natValue b2, natValue l2] .Mass (.Ok second_scale))
    (first_mass_meaning : CompletedPrefix initial bbff first_scale false 12 first_mass)
    (second_mass_meaning : CompletedPrefix first_mass bf second_scale false 12 second_mass) :
    MassReply chart rho_n frequency a2 b2 l2 (.Ok second_mass) := by
  refine ⟨(prefix_complete _ _ _ _ _ second_mass_meaning).1, ?_⟩
  intro d
  have first_value := completed_rational initial bbff first_mass first_scale false d first_mass_meaning
  have second_value := completed_rational first_mass bf second_mass second_scale false d second_mass_meaning
  simp only [Bool.false_eq_true, ↓reduceIte, initial_value d, zero_add] at first_value second_value
  have shape := mass_shape (primitivePolynomial false) (primitivePolynomial true)
    (rational chart d) (rational f d) (rational ff d) (rational bff d) (rational bbff d)
    (rational bf d) (rational first_mass d) (rational second_mass d)
    (natValue first_scale : ℚ) (natValue second_scale : ℚ)
    (f_meaning d) (ff_meaning d) (bff_meaning d) (bbff_meaning d) (bf_meaning d)
    first_value second_value
  rw [product3_rational rho_n frequency a2 first_scale first_scale_meaning,
    product3_rational rho_n b2 l2 second_scale second_scale_meaning] at shape
  simpa only [massPolynomial] using shape


def targetNumerator (ratios : Navier.FreeSurface.Admission.Ratios) (m : Nat) : Nat :=
  Navier.FreeSurface.Admission.numerator ratios 1 * Navier.FreeSurface.Admission.numerator ratios 3 *
      Navier.FreeSurface.Admission.denominator ratios 4 +
    Navier.FreeSurface.Admission.numerator ratios 4 * Navier.FreeSurface.Admission.denominator ratios 1 *
      Navier.FreeSurface.Admission.denominator ratios 3 * m

def alphaNumerator (ratios : Navier.FreeSurface.Admission.Ratios) : Nat :=
  Navier.FreeSurface.Admission.numerator ratios 2 * Navier.FreeSurface.Admission.denominator ratios 0 ^ 3

def alphaDenominator (ratios : Navier.FreeSurface.Admission.Ratios) (m : Nat) : Nat :=
  Navier.FreeSurface.Admission.denominator ratios 2 * m * Navier.FreeSurface.Admission.numerator ratios 0 ^ 3

def nativeDenominator (ratios : Navier.FreeSurface.Admission.Ratios) : Nat :=
  2 ^ 44 * Navier.FreeSurface.Admission.kappaDenominator ratios

def curvatureDenominator (ratios : Navier.FreeSurface.Admission.Ratios) : Nat :=
  2 ^ 48 * primitiveLcm ^ 4 * Navier.FreeSurface.Admission.denominator ratios 0 ^ 4

def massDenominator (ratios : Navier.FreeSurface.Admission.Ratios) (m : Nat) : Nat :=
  Navier.FreeSurface.Admission.denominator ratios 1 * Navier.FreeSurface.Admission.denominator ratios 0 *
    m * Navier.FreeSurface.Admission.numerator ratios 0

/-- Every cache entry is related to the actual source words, with native and target springs separate. -/
structure ContextNumbers (ratios : Navier.FreeSurface.Admission.Ratios) (m : Nat)
    (context : free_surface.residual.Context) : Prop where
  kappa_denominator : natValue context.kappa_denominator = Navier.FreeSurface.Admission.kappaDenominator ratios
  kappa_native : natValue context.kappa_native = Navier.FreeSurface.Admission.kappaNumerator ratios
  kappa_target : natValue context.kappa_target = targetNumerator ratios m
  native_denominator : natValue context.native_denominator = nativeDenominator ratios
  alpha_numerator : natValue context.alpha_numerator = alphaNumerator ratios
  alpha_denominator : natValue context.alpha_denominator = alphaDenominator ratios m
  density_denominator : natValue context.density_denominator = nativeDenominator ratios *
    alphaDenominator ratios m * curvatureDenominator ratios * massDenominator ratios m
  depth_denominator_fourth : natValue context.depth_denominator_fourth =
    Navier.FreeSurface.Admission.denominator ratios 0 ^ 4
  depth_square_numerator : natValue context.depth_square_numerator =
    Navier.FreeSurface.Admission.numerator ratios 0 ^ 2 * m
  depth_square_denominator : natValue context.depth_square_denominator =
    Navier.FreeSurface.Admission.denominator ratios 0 ^ 2
  density_load_scale : natValue context.density_load_scale =
    alphaDenominator ratios m * curvatureDenominator ratios * massDenominator ratios m
  density_strain_scale : natValue context.density_strain_scale = alphaNumerator ratios * massDenominator ratios m
  density_mass_scale : natValue context.density_mass_scale =
    alphaDenominator ratios m * Navier.FreeSurface.Admission.denominator ratios 0 ^ 4
  auxiliary_scale : natValue context.auxiliary_scale =
    alphaNumerator ratios * nativeDenominator ratios * massDenominator ratios m

noncomputable def sourceMassPolynomial (reconstruction : free_surface.CellReconstruction) (m : Nat) : Polynomial ℚ :=
  let ratios := reconstruction.parameters.ratios
  let chart := Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.chartRat reconstruction
  (Navier.FreeSurface.Admission.numerator ratios 1 * m *
      Navier.FreeSurface.Admission.numerator ratios 0 ^ 2 : ℚ) •
      primitivePolynomial true (primitivePolynomial true (primitivePolynomial false (primitivePolynomial false chart))) +
    (Navier.FreeSurface.Admission.numerator ratios 1 * Navier.FreeSurface.Admission.denominator ratios 0 ^ 2 *
      primitiveLcm ^ 2 : ℚ) • primitivePolynomial true (primitivePolynomial false chart)

/-- This predicate is discharged by the actual checked constructor, never supplied by its caller. -/
structure ContextMeaning (reconstruction : free_surface.CellReconstruction) (m : Nat)
    (context : free_surface.residual.Context) : Prop where
  parameters : Navier.FreeSurface.Success.ParametersAdmitted reconstruction.parameters
  numbers : ContextNumbers reconstruction.parameters.ratios m context
  chart_canonical : AllCanonical context.chart
  mass_canonical : AllCanonical context.mass
  beta_canonical : Canonical context.beta
  chart_rational : rational context.chart auxiliaryDenominator =
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.chartRat reconstruction
  beta_rational : (signedValue context.beta : ℚ) / 2 ^ 48 =
    Navier.Semantics.FreeSurfacePolynomial.beta (Navier.FreeSurface.Meaning.semanticWords reconstruction.chart)
  mass_rational : rational context.mass auxiliaryDenominator = sourceMassPolynomial reconstruction m

theorem ContextMeaning.kappa_denominator_positive {reconstruction : free_surface.CellReconstruction}
    {m : Nat} {context : free_surface.residual.Context} (meaning : ContextMeaning reconstruction m context) :
    0 < natValue context.kappa_denominator := by
  rw [meaning.numbers.kappa_denominator]
  exact (Navier.FreeSurface.Admission.kappa_bounds _ meaning.parameters.1).2.2.1

theorem ContextMeaning.native_denominator_eq {reconstruction : free_surface.CellReconstruction}
    {m : Nat} {context : free_surface.residual.Context} (meaning : ContextMeaning reconstruction m context) :
    natValue context.native_denominator = 2 ^ 44 * natValue context.kappa_denominator := by
  rw [meaning.numbers.native_denominator, meaning.numbers.kappa_denominator]
  rfl


private theorem genericMass_spec (calculations : MassCalculations)
    (sound : MassCalculationSound calculations) (chart : Stored) (rho_n frequency a2 b2 l2 : Natural) :
    genericMassProgram calculations chart rho_n frequency a2 b2 l2 ⦃ reply =>
      MassReply chart rho_n frequency a2 b2 l2 reply ⦄ := by
  unfold genericMassProgram
  refine checkBind_known _ _ (PrimitiveValueReply chart false) _ (sound.primitive chart false) ?_ ?_
  · intro f f_meaning f_call
    refine checkBind_known _ _ (PrimitiveValueReply f false) _ (sound.primitive f false) ?_ ?_
    · intro ff ff_meaning ff_call
      refine checkBind_known _ _ (PrimitiveValueReply ff true) _ (sound.primitive ff true) ?_ ?_
      · intro bff bff_meaning bff_call
        refine checkBind_known _ _ (PrimitiveValueReply bff true) _ (sound.primitive bff true) ?_ ?_
        · intro bbff bbff_meaning bbff_call
          refine checkBind_known _ _ (PrimitiveValueReply f true) _ (sound.primitive f true) ?_ ?_
          · intro bf bf_meaning bf_call
            refine checkBind_known _ _ (ProductReply [natValue rho_n, natValue frequency, natValue a2] .Mass) _ (sound.product rho_n frequency a2) ?_ ?_
            · intro first_scale first_scale_meaning first_scale_call
              refine checkBind_known _ _ (ProductReply [natValue rho_n, natValue b2, natValue l2] .Mass) _ (sound.product rho_n b2 l2) ?_ ?_
              · intro second_scale second_scale_meaning second_scale_call
                apply outerBind_spec
                apply spec_mono sound.empty
                intro initial initial_value
                refine checkBind_known _ _ (AddValueReply initial bbff first_scale) _
                  (sound.append initial bbff first_scale) ?_ ?_
                · intro first_mass first_mass_meaning _first_mass_call
                  apply spec_mono (sound.append first_mass bf second_scale)
                  intro reply second_mass_meaning
                  cases reply with
                  | Err error => exact Or.inr second_mass_meaning
                  | Ok second_mass =>
                    exact mass_complete chart initial f ff bff bbff bf first_mass second_mass
                      rho_n frequency a2 b2 l2 first_scale second_scale initial_value
                      f_meaning ff_meaning bff_meaning bbff_meaning bf_meaning
                      first_scale_meaning second_scale_meaning first_mass_meaning second_mass_meaning
                · intro error meaning
                  exact Or.inr meaning
              · intro error meaning
                exact Or.inr meaning.1
            · intro error meaning
              exact Or.inr meaning.1
          · intro error meaning
            exact Or.inl meaning
        · intro error meaning
          exact Or.inl meaning
      · intro error meaning
        exact Or.inl meaning
    · intro error meaning
      exact Or.inl meaning
  · intro error meaning
    exact Or.inl meaning

theorem mass_data_spec (chart : Stored) (rho_n frequency a2 b2 l2 : Natural) :
    free_surface.residual.mass_data chart rho_n frequency a2 b2 l2 ⦃ reply =>
      MassReply chart rho_n frequency a2 b2 l2 reply ⦄ := by
  rw [mass_program_eq]
  exact genericMass_spec sourceMassCalculations sourceMassCalculations_sound chart rho_n frequency a2 b2 l2


/-- The integer requested at a checked signed operation, with its actual capacity refusal. -/
def SignedCapacityReply (stage : Stage) (wanted : Int)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Canonical out ∧ signedValue out = wanted
  | .Err error => error = .ArithmeticCapacity stage ∧ capacity ≤ wanted.natAbs

private def checkedSigned (calculation : Result (core.result.Result Signed Unit))
    (stage : Stage) : Check Signed := do
  let reply ← calculation
  free_surface.residual.checked reply stage

private theorem checkedSigned_spec (calculation : Result (core.result.Result Signed Unit))
    (stage : Stage) (wanted : Int) (total : calculation ⦃ reply => SignedReply reply wanted ⦄) :
    checkedSigned calculation stage ⦃ reply => SignedCapacityReply stage wanted reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok out =>
    simp only [checkedSigned, called, bind_tc_ok, free_surface.residual.checked, spec_ok]
    exact meaning
  | Err error =>
    simp only [checkedSigned, called, bind_tc_ok, free_surface.residual.checked, spec_ok]
    exact ⟨rfl, meaning⟩

def endpointFactor (context : free_surface.residual.Context) (target : Bool) : Natural :=
  if target then context.kappa_target else context.kappa_native

def endpointNumerator (context : free_surface.residual.Context) (force eta : Std.U64)
    (target : Bool) : Int :=
  wordValue force * (natValue context.kappa_denominator : Int) -
    wordValue eta * (natValue (endpointFactor context target) : Int)

/-- Refusal retains the three ordered attempted signed expressions. -/
def EndpointReply (context : free_surface.residual.Context) (force eta : Std.U64) (target : Bool)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Canonical out ∧ signedValue out = endpointNumerator context force eta target
  | .Err error => error = .ArithmeticCapacity .Density ∧
      (capacity ≤ (wordValue force * (natValue context.kappa_denominator : Int)).natAbs ∨
       capacity ≤ (wordValue eta * (natValue (endpointFactor context target) : Int)).natAbs ∨
       capacity ≤ (endpointNumerator context force eta target).natAbs)

private def endpointProgram (context : free_surface.residual.Context) (force eta : Std.U64)
    (target : Bool) : Check Signed := do
  let force_value ← free_surface.residual.arithmetic.Signed.from_word force
  checkBind (checkedSigned
    (free_surface.residual.arithmetic.Signed.scale force_value context.kappa_denominator) .Density)
    fun first => do
      let eta_value ← free_surface.residual.arithmetic.Signed.from_word eta
      checkBind (checkedSigned
        (free_surface.residual.arithmetic.Signed.scale eta_value (endpointFactor context target)) .Density)
        fun second => checkedSigned
          (free_surface.residual.arithmetic.Signed.subtract first second) .Density

private theorem selected_factor (target : Bool) (yes no : Natural) :
    (if target then ok yes else ok no : Result Natural) = ok (if target then yes else no) := by
  cases target <;> rfl

private theorem endpoint_program_eq (context : free_surface.residual.Context) (force eta : Std.U64)
    (target : Bool) :
    free_surface.residual.Context.endpoint context force eta target = endpointProgram context force eta target := by
  simp only [free_surface.residual.Context.endpoint, endpointProgram, checkedSigned, checkBind,
    endpointFactor, selected_factor, bind_tc_ok, bind_assoc_eq]
  congr 1
  funext force_value
  congr 1
  funext first_reply
  congr 1
  funext checked_first
  congr 1
  funext flow
  cases flow with
  | Break residual => rfl
  | Continue first =>
    dsimp! only
    congr 1
    funext eta_value
    congr 1
    funext second_reply
    congr 1
    funext checked_second
    congr 1
    funext second_flow
    cases second_flow <;> rfl

private theorem endpoint_finish (first second out : Signed) (force eta : Std.U64)
    (context : free_surface.residual.Context) (target : Bool)
    (first_value : signedValue first = wordValue force * (natValue context.kappa_denominator : Int))
    (second_value : signedValue second = wordValue eta * (natValue (endpointFactor context target) : Int))
    (meaning : SignedCapacityReply .Density (signedValue first - signedValue second) (.Ok out)) :
    EndpointReply context force eta target (.Ok out) := by
  exact ⟨meaning.1, meaning.2.trans (congrArg₂ (fun x y : Int => x - y) first_value second_value)⟩

/-- The actual source endpoint uses only receipt words and the internally constructed cache. -/
theorem endpoint_spec (context : free_surface.residual.Context) (force eta : Std.U64) (target : Bool) :
    free_surface.residual.Context.endpoint context force eta target ⦃ reply =>
      EndpointReply context force eta target reply ⦄ := by
  rw [endpoint_program_eq]
  unfold endpointProgram
  apply outerBind_spec
  apply spec_mono (from_word_spec force)
  intro force_value force_meaning
  have first_total := checkedSigned_spec
    (free_surface.residual.arithmetic.Signed.scale force_value context.kappa_denominator) .Density
    (signedValue force_value * (natValue context.kappa_denominator : Int))
    (signed_scale_spec force_value context.kappa_denominator)
  rw [force_meaning.2] at first_total
  refine checkBind_known _ _ _ _ first_total ?_ ?_
  · intro first first_meaning _first_call
    apply outerBind_spec
    apply spec_mono (from_word_spec eta)
    intro eta_value eta_meaning
    have second_total := checkedSigned_spec
      (free_surface.residual.arithmetic.Signed.scale eta_value (endpointFactor context target)) .Density
      (signedValue eta_value * (natValue (endpointFactor context target) : Int))
      (signed_scale_spec eta_value (endpointFactor context target))
    rw [eta_meaning.2] at second_total
    refine checkBind_known _ _ _ _ second_total ?_ ?_
    · intro second second_meaning _second_call
      apply spec_mono (checkedSigned_spec
        (free_surface.residual.arithmetic.Signed.subtract first second) .Density
        (signedValue first - signedValue second) (signed_subtract_spec first second))
      intro reply meaning
      cases reply with
      | Ok out => exact endpoint_finish first second out force eta context target first_meaning.2 second_meaning.2 meaning
      | Err error =>
        refine ⟨meaning.1, Or.inr (Or.inr ?_)⟩
        have values := congrArg₂ (fun x y : Int => x - y) first_meaning.2 second_meaning.2
        exact (congrArg Int.natAbs values) ▸ meaning.2
    · intro error meaning
      exact ⟨meaning.1, Or.inr (Or.inl meaning.2)⟩
  · intro error meaning
    exact ⟨meaning.1, Or.inl meaning.2⟩

theorem endpoint_success (context : free_surface.residual.Context) (force eta : Std.U64)
    (target : Bool) (out : Signed)
    (actual : free_surface.residual.Context.endpoint context force eta target = ok (.Ok out)) :
    Canonical out ∧ signedValue out = endpointNumerator context force eta target := by
  have total := endpoint_spec context force eta target
  simpa only [actual, spec_ok, EndpointReply] using total


private def ratioInput (ratios : Navier.FreeSurface.Admission.Ratios) (index : Std.Usize) :
    Result (Natural × Natural) := do
  let row ← Array.index_usize ratios index
  let n ← Array.index_usize row 0#usize
  let n64 ← lift (core.convert.num.FromU64U32.from n)
  let numerator ← free_surface.residual.arithmetic.natural n64
  let d ← Array.index_usize row 1#usize
  let d64 ← lift (core.convert.num.FromU64U32.from d)
  let denominator ← free_surface.residual.arithmetic.natural d64
  ok (numerator, denominator)

private theorem ratioInput_spec (ratios : Navier.FreeSurface.Admission.Ratios)
    (index : Std.Usize) (inside : index.val < 5) :
    ratioInput ratios index ⦃ out =>
      natValue out.1 = Navier.FreeSurface.Admission.numerator ratios index.val ∧
      natValue out.2 = Navier.FreeSurface.Admission.denominator ratios index.val ⦄ := by
  let row := arrayEntry ratios ⟨index.val, inside⟩
  let nw := arrayEntry row ⟨0, by decide⟩
  let dw := arrayEntry row ⟨1, by decide⟩
  obtain ⟨n, n_call, n_value⟩ := spec_imp_exists (natural_spec (core.convert.num.FromU64U32.from nw))
  obtain ⟨d, d_call, d_value⟩ := spec_imp_exists (natural_spec (core.convert.num.FromU64U32.from dw))
  have row_call : Array.index_usize ratios index = ok row := array_read ratios index inside
  have nw_call : Array.index_usize row 0#usize = ok nw := array_read row 0#usize (by decide)
  have dw_call : Array.index_usize row 1#usize = ok dw := array_read row 1#usize (by decide)
  rw [ratioInput, row_call, bind_tc_ok, nw_call, bind_tc_ok, lift, bind_tc_ok, n_call,
    bind_tc_ok, dw_call, bind_tc_ok, lift, bind_tc_ok, d_call, bind_tc_ok, spec_ok]
  have index_inside : index.val < ratios.val.length := by simpa using inside
  have row_as_get : row = ratios.val[index.val]! := by
    simp only [row, arrayEntry, getElem!_pos ratios.val index.val index_inside]
  have nw_inside : 0 < row.val.length := by rw [row.property]; decide
  have dw_inside : 1 < row.val.length := by rw [row.property]; decide
  have nw_as_get : nw = row.val[0]! := by
    simp only [nw, arrayEntry, getElem!_pos row.val 0 nw_inside]
  have dw_as_get : dw = row.val[1]! := by
    simp only [dw, arrayEntry, getElem!_pos row.val 1 dw_inside]
  have nw_value : nw.val = Navier.FreeSurface.Admission.numerator ratios index.val := by
    simp only [Navier.FreeSurface.Admission.numerator, Navier.FreeSurface.Admission.ratioWord,
      ← row_as_get, ← nw_as_get]
  have dw_value : dw.val = Navier.FreeSurface.Admission.denominator ratios index.val := by
    simp only [Navier.FreeSurface.Admission.denominator, Navier.FreeSurface.Admission.ratioWord,
      ← row_as_get, ← dw_as_get]
  exact ⟨n_value.trans ((core.convert.num.FromU64U32.from_val_eq nw).trans nw_value),
    d_value.trans ((core.convert.num.FromU64U32.from_val_eq dw).trans dw_value)⟩

private structure ContextInputs where
  a : Natural
  b : Natural
  rho_n : Natural
  rho_d : Natural
  mu_n : Natural
  mu_d : Natural
  g_n : Natural
  g_d : Natural
  gamma_n : Natural
  gamma_d : Natural
  frequency : Natural
  s44 : Natural
  s48 : Natural
  l2 : Natural

private def contextInputs (ratios : Navier.FreeSurface.Admission.Ratios) (m : Std.U64) : Result ContextInputs := do
  let depth ← ratioInput ratios 0#usize
  let rho ← ratioInput ratios 1#usize
  let mu ← ratioInput ratios 2#usize
  let gravity ← ratioInput ratios 3#usize
  let gamma ← ratioInput ratios 4#usize
  let frequency ← free_surface.residual.arithmetic.natural m
  let word44 ← free_surface.residual.Q44
  let s44 ← free_surface.residual.arithmetic.natural word44
  let word48 ← free_surface.residual.Q48
  let s48 ← free_surface.residual.arithmetic.natural word48
  let l2word ← free_surface.residual.PRIMITIVE_LCM * free_surface.residual.PRIMITIVE_LCM
  let l2 ← free_surface.residual.arithmetic.natural l2word
  ok ⟨depth.1, depth.2, rho.1, rho.2, mu.1, mu.2, gravity.1, gravity.2, gamma.1, gamma.2,
    frequency, s44, s48, l2⟩

private structure ContextInputsMeaning (ratios : Navier.FreeSurface.Admission.Ratios) (m : Nat)
    (input : ContextInputs) : Prop where
  a : natValue input.a = Navier.FreeSurface.Admission.numerator ratios 0
  b : natValue input.b = Navier.FreeSurface.Admission.denominator ratios 0
  rho_n : natValue input.rho_n = Navier.FreeSurface.Admission.numerator ratios 1
  rho_d : natValue input.rho_d = Navier.FreeSurface.Admission.denominator ratios 1
  mu_n : natValue input.mu_n = Navier.FreeSurface.Admission.numerator ratios 2
  mu_d : natValue input.mu_d = Navier.FreeSurface.Admission.denominator ratios 2
  g_n : natValue input.g_n = Navier.FreeSurface.Admission.numerator ratios 3
  g_d : natValue input.g_d = Navier.FreeSurface.Admission.denominator ratios 3
  gamma_n : natValue input.gamma_n = Navier.FreeSurface.Admission.numerator ratios 4
  gamma_d : natValue input.gamma_d = Navier.FreeSurface.Admission.denominator ratios 4
  frequency : natValue input.frequency = m
  s44 : natValue input.s44 = 2 ^ 44
  s48 : natValue input.s48 = 2 ^ 48
  l2 : natValue input.l2 = primitiveLcm ^ 2

private theorem contextInputs_spec (ratios : Navier.FreeSurface.Admission.Ratios) (m : Std.U64) :
    contextInputs ratios m ⦃ out => ContextInputsMeaning ratios m.val out ⦄ := by
  obtain ⟨depth, depth_call, depth_meaning⟩ := spec_imp_exists (ratioInput_spec ratios 0#usize (by decide))
  obtain ⟨rho, rho_call, rho_meaning⟩ := spec_imp_exists (ratioInput_spec ratios 1#usize (by decide))
  obtain ⟨mu, mu_call, mu_meaning⟩ := spec_imp_exists (ratioInput_spec ratios 2#usize (by decide))
  obtain ⟨gravity, gravity_call, gravity_meaning⟩ := spec_imp_exists (ratioInput_spec ratios 3#usize (by decide))
  obtain ⟨gamma, gamma_call, gamma_meaning⟩ := spec_imp_exists (ratioInput_spec ratios 4#usize (by decide))
  obtain ⟨frequency, frequency_call, frequency_meaning⟩ := spec_imp_exists (natural_spec m)
  obtain ⟨s44, s44_call, s44_meaning⟩ := spec_imp_exists (natural_spec 17592186044416#u64)
  obtain ⟨s48, s48_call, s48_meaning⟩ := spec_imp_exists (natural_spec 281474976710656#u64)
  obtain ⟨l2, l2_call, l2_meaning⟩ := spec_imp_exists (natural_spec 768398400#u64)
  have q44 : free_surface.residual.Q44 = ok 17592186044416#u64 := by unfold free_surface.residual.Q44; rfl
  have q48 : free_surface.residual.Q48 = ok 281474976710656#u64 := by unfold free_surface.residual.Q48; rfl
  have l2word : free_surface.residual.PRIMITIVE_LCM * free_surface.residual.PRIMITIVE_LCM = ok 768398400#u64 := by unfold free_surface.residual.PRIMITIVE_LCM; rfl
  simp only [contextInputs, depth_call, rho_call, mu_call, gravity_call, gamma_call,
    frequency_call, q44, q48, s44_call, s48_call, l2word, l2_call, bind_tc_ok, spec_ok]
  exact ⟨depth_meaning.1, depth_meaning.2, rho_meaning.1, rho_meaning.2, mu_meaning.1, mu_meaning.2,
    gravity_meaning.1, gravity_meaning.2, gamma_meaning.1, gamma_meaning.2,
    frequency_meaning, s44_meaning, s48_meaning, l2_meaning⟩

private def numericContext (r : free_surface.CellReconstruction) (m : Std.U64) (input : ContextInputs) :
    Check free_surface.residual.Context := do
  let a1 := input.a
  let b1 := input.b
  let rho_n := input.rho_n
  let rho_d := input.rho_d
  let mu_n := input.mu_n
  let mu_d := input.mu_d
  let g_n := input.g_n
  let g_d := input.g_d
  let gamma_n := input.gamma_n
  let gamma_d := input.gamma_d
  let frequency := input.frequency
  let s44 := input.s44
  let s48 := input.s48
  let l2 := input.l2
  let r2 ←
    free_surface.residual.square l2 free_surface.residual.Stage.Parameters
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ←
      free_surface.residual.square a1
        free_surface.residual.Stage.Parameters
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r4 ←
        free_surface.residual.product2 val1 a1
          free_surface.residual.Stage.Parameters
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r5 ←
          free_surface.residual.square b1
            free_surface.residual.Stage.Parameters
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r6 ←
            free_surface.residual.product2 val3 b1
              free_surface.residual.Stage.Parameters
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r7 ←
              free_surface.residual.square val3
                free_surface.residual.Stage.Parameters
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let r8 ←
                free_surface.residual.product3 rho_d g_d gamma_d
                  free_surface.residual.Stage.Parameters
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let r9 ←
                  free_surface.residual.product3 rho_n g_n gamma_d
                    free_surface.residual.Stage.Parameters
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let r10 ←
                    free_surface.residual.product3 gamma_n rho_d g_d
                      free_surface.residual.Stage.Parameters
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let r11 ←
                      free_surface.residual.arithmetic.add val7 val8
                    let r12 ←
                      free_surface.residual.checked r11
                        free_surface.residual.Stage.Parameters
                    let cf9 ←
                      core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue val9 =>
                      let r13 ←
                        free_surface.residual.arithmetic.mul_word val8 m
                      let r14 ←
                        free_surface.residual.checked r13
                          free_surface.residual.Stage.Parameters
                      let cf10 ←
                        core.result.Result.Insts.CoreOpsTry.branch r14
                      match cf10 with
                      | core.ops.control_flow.ControlFlow.Continue val10 =>
                        let r15 ←
                          free_surface.residual.arithmetic.add val7 val10
                        let r16 ←
                          free_surface.residual.checked r15
                            free_surface.residual.Stage.Parameters
                        let cf11 ←
                          core.result.Result.Insts.CoreOpsTry.branch r16
                        match cf11 with
                        | core.ops.control_flow.ControlFlow.Continue val11
                          =>
                          let r17 ←
                            free_surface.residual.product2 s44 val6
                              free_surface.residual.Stage.Parameters
                          let cf12 ←
                            core.result.Result.Insts.CoreOpsTry.branch r17
                          match cf12 with
                          | core.ops.control_flow.ControlFlow.Continue
                            val12 =>
                            let r18 ←
                              free_surface.residual.product2 mu_n val4
                                free_surface.residual.Stage.Parameters
                            let cf13 ←
                              core.result.Result.Insts.CoreOpsTry.branch
                                r18
                            match cf13 with
                            | core.ops.control_flow.ControlFlow.Continue
                              val13 =>
                              let r19 ←
                                free_surface.residual.product3 mu_d
                                  frequency val2
                                  free_surface.residual.Stage.Parameters
                              let cf14 ←
                                core.result.Result.Insts.CoreOpsTry.branch
                                  r19
                              match cf14 with
                              | core.ops.control_flow.ControlFlow.Continue
                                val14 =>
                                let r20 ←
                                  free_surface.residual.product3 s48 val
                                    val5
                                    free_surface.residual.Stage.Parameters
                                let cf15 ←
                                  core.result.Result.Insts.CoreOpsTry.branch
                                    r20
                                match cf15 with
                                |
                                  core.ops.control_flow.ControlFlow.Continue
                                  val15 =>
                                  let r21 ←
                                    free_surface.residual.product4 rho_d b1
                                      frequency a1
                                      free_surface.residual.Stage.Parameters
                                  let cf16 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r21
                                  match cf16 with
                                  |
                                    core.ops.control_flow.ControlFlow.Continue
                                    val16 =>
                                    let r22 ←
                                      free_surface.residual.product4 val12
                                        val14 val15 val16
                                        free_surface.residual.Stage.Parameters
                                    let cf17 ←
                                      core.result.Result.Insts.CoreOpsTry.branch
                                        r22
                                    match cf17 with
                                    |
                                      core.ops.control_flow.ControlFlow.Continue
                                      val17 =>
                                      let r23 ←
                                        free_surface.residual.product3
                                          val14 val15 val16
                                          free_surface.residual.Stage.Parameters
                                      let cf18 ←
                                        core.result.Result.Insts.CoreOpsTry.branch
                                          r23
                                      match cf18 with
                                      |
                                        core.ops.control_flow.ControlFlow.Continue
                                        val18 =>
                                        let r24 ←
                                          free_surface.residual.product2
                                            val13 val16
                                            free_surface.residual.Stage.Parameters
                                        let cf19 ←
                                          core.result.Result.Insts.CoreOpsTry.branch
                                            r24
                                        match cf19 with
                                        |
                                          core.ops.control_flow.ControlFlow.Continue
                                          val19 =>
                                          let r25 ←
                                            free_surface.residual.product2
                                              val14 val5
                                              free_surface.residual.Stage.Parameters
                                          let cf20 ←
                                            core.result.Result.Insts.CoreOpsTry.branch
                                              r25
                                          match cf20 with
                                          |
                                            core.ops.control_flow.ControlFlow.Continue
                                            val20 =>
                                            let r26 ←
                                              free_surface.residual.product3
                                                val13 val12 val16
                                                free_surface.residual.Stage.Parameters
                                            let cf21 ←
                                              core.result.Result.Insts.CoreOpsTry.branch
                                                r26
                                            match cf21 with
                                            |
                                              core.ops.control_flow.ControlFlow.Continue
                                              val21 =>
                                              let r27 ←
                                                free_surface.residual.arithmetic.mul_word
                                                  val1 m
                                              let r28 ←
                                                free_surface.residual.checked
                                                  r27
                                                  free_surface.residual.Stage.Parameters
                                              let cf22 ←
                                                core.result.Result.Insts.CoreOpsTry.branch
                                                  r28
                                              match cf22 with
                                              |
                                                core.ops.control_flow.ControlFlow.Continue
                                                val22 =>
                                                let c ←
                                                  free_surface.CellReconstruction.impl.chart
                                                    r
                                                let a6 ←
                                                  free_surface.profile.Chart.coefficients_q48
                                                    c
                                                let r29 ←
                                                  free_surface.residual.chart_data
                                                    a6
                                                let cf23 ←
                                                  core.result.Result.Insts.CoreOpsTry.branch
                                                    r29
                                                match cf23 with
                                                |
                                                  core.ops.control_flow.ControlFlow.Continue
                                                  val23 =>
                                                  let (chart, beta) :=
                                                    val23
                                                  let r30 ←
                                                    free_surface.residual.mass_data
                                                      chart rho_n frequency
                                                      val1 val3 l2
                                                  let cf24 ←
                                                    core.result.Result.Insts.CoreOpsTry.branch
                                                      r30
                                                  match cf24 with
                                                  |
                                                    core.ops.control_flow.ControlFlow.Continue
                                                    val24 =>
                                                    ok
                                                      (core.result.Result.Ok
                                                      {
                                                        kappa_denominator :=
                                                          val6,
                                                        kappa_native :=
                                                          val9,
                                                        kappa_target :=
                                                          val11,
                                                        native_denominator :=
                                                          val12,
                                                        alpha_numerator :=
                                                          val13,
                                                        alpha_denominator :=
                                                          val14,
                                                        density_denominator :=
                                                          val17,
                                                        depth_denominator_fourth :=
                                                          val5,
                                                        depth_square_numerator :=
                                                          val22,
                                                        depth_square_denominator :=
                                                          val3,
                                                        density_load_scale :=
                                                          val18,
                                                        density_strain_scale :=
                                                          val19,
                                                        density_mass_scale :=
                                                          val20,
                                                        auxiliary_scale :=
                                                          val21,
                                                        chart,
                                                        mass := val24,
                                                        beta
                                                      })
                                                  |
                                                    core.ops.control_flow.ControlFlow.Break
                                                    residual =>
                                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                                      free_surface.residual.Context
                                                      (core.convert.FromSame
                                                      free_surface.residual.Refusal)
                                                      residual
                                                |
                                                  core.ops.control_flow.ControlFlow.Break
                                                  residual =>
                                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                                    free_surface.residual.Context
                                                    (core.convert.FromSame
                                                    free_surface.residual.Refusal)
                                                    residual
                                              |
                                                core.ops.control_flow.ControlFlow.Break
                                                residual =>
                                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                                  free_surface.residual.Context
                                                  (core.convert.FromSame
                                                  free_surface.residual.Refusal)
                                                  residual
                                            |
                                              core.ops.control_flow.ControlFlow.Break
                                              residual =>
                                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                                free_surface.residual.Context
                                                (core.convert.FromSame
                                                free_surface.residual.Refusal)
                                                residual
                                          |
                                            core.ops.control_flow.ControlFlow.Break
                                            residual =>
                                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                              free_surface.residual.Context
                                              (core.convert.FromSame
                                              free_surface.residual.Refusal)
                                              residual
                                        |
                                          core.ops.control_flow.ControlFlow.Break
                                          residual =>
                                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                            free_surface.residual.Context
                                            (core.convert.FromSame
                                            free_surface.residual.Refusal)
                                            residual
                                      |
                                        core.ops.control_flow.ControlFlow.Break
                                        residual =>
                                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                          free_surface.residual.Context
                                          (core.convert.FromSame
                                          free_surface.residual.Refusal)
                                          residual
                                    |
                                      core.ops.control_flow.ControlFlow.Break
                                      residual =>
                                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                        free_surface.residual.Context
                                        (core.convert.FromSame
                                        free_surface.residual.Refusal)
                                        residual
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      free_surface.residual.Context
                                      (core.convert.FromSame
                                      free_surface.residual.Refusal)
                                      residual
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    free_surface.residual.Context
                                    (core.convert.FromSame
                                    free_surface.residual.Refusal) residual
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  free_surface.residual.Context
                                  (core.convert.FromSame
                                  free_surface.residual.Refusal) residual
                            | core.ops.control_flow.ControlFlow.Break
                              residual =>
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                free_surface.residual.Context
                                (core.convert.FromSame
                                free_surface.residual.Refusal) residual
                          | core.ops.control_flow.ControlFlow.Break
                            residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              free_surface.residual.Context
                              (core.convert.FromSame
                              free_surface.residual.Refusal) residual
                        | core.ops.control_flow.ControlFlow.Break residual
                          =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            free_surface.residual.Context
                            (core.convert.FromSame
                            free_surface.residual.Refusal) residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          free_surface.residual.Context
                          (core.convert.FromSame
                          free_surface.residual.Refusal) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        free_surface.residual.Context
                        (core.convert.FromSame
                        free_surface.residual.Refusal) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      free_surface.residual.Context (core.convert.FromSame
                      free_surface.residual.Refusal) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    free_surface.residual.Context (core.convert.FromSame
                    free_surface.residual.Refusal) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  free_surface.residual.Context (core.convert.FromSame
                  free_surface.residual.Refusal) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                free_surface.residual.Context (core.convert.FromSame
                free_surface.residual.Refusal) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              free_surface.residual.Context (core.convert.FromSame
              free_surface.residual.Refusal) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            free_surface.residual.Context (core.convert.FromSame
            free_surface.residual.Refusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          free_surface.residual.Context (core.convert.FromSame
          free_surface.residual.Refusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        free_surface.residual.Context (core.convert.FromSame
        free_surface.residual.Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      free_surface.residual.Context (core.convert.FromSame
      free_surface.residual.Refusal) residual

private def contextProgram (receipt : free_surface.CellReceipt) (m : Std.U64) :
    Check free_surface.residual.Context := do
  let reconstruction ← free_surface.CellReceipt.impl.reconstruction receipt
  let parameters ← free_surface.CellReconstruction.impl.parameters reconstruction
  let ratios ← free_surface.profile.Parameters24.ratios parameters
  let admitted ← free_surface.profile.Parameters24.new ratios
  match admitted with
  | .Err _ => ok (.Err .ParameterAdmission)
  | .Ok fresh => do
    let different ← core.cmp.impls.PartialEqShared.ne
      free_surface.Parameters24.Insts.CoreCmpPartialEqParameters24 fresh parameters
    if different then ok (.Err .ParameterAdmission) else do
      let input ← contextInputs ratios m
      numericContext reconstruction m input

private theorem context_program_eq (receipt : free_surface.CellReceipt) (m : Std.U64) :
    free_surface.residual.Context.new receipt m = contextProgram receipt m := by
  simp only [free_surface.residual.Context.new, contextProgram, numericContext, contextInputs,
    ratioInput, bind_assoc_eq, bind_tc_ok,
    free_surface.CellReceipt.impl.reconstruction,
    free_surface.CellReconstruction.impl.parameters,
    NavierFreeSurfaceSource.free_surface.profile.Parameters24.ratios]
  congr 1
  funext admitted
  cases admitted with
  | Err error => rfl
  | Ok fresh =>
    dsimp! only
    congr 1


private theorem bind_success {α β : Type} {calculation : Result α} {next : α → Result β}
    {out : β} (actual : (do let value ← calculation; next value) = ok out) :
    ∃ value, calculation = ok value ∧ next value = ok out := by
  cases called : calculation with
  | ok value => exact ⟨value, rfl, by simpa only [called, bind_tc_ok] using actual⟩
  | fail error => simp only [called, bind_tc_fail] at actual; cases actual
  | div => simp only [called, bind_tc_div] at actual; cases actual

private theorem try_success {α β : Type} {calculation : Check α} {next : α → Check β}
    {out : β}
    (actual : (do
      let reply ← calculation
      let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
      match flow with
      | core.ops.control_flow.ControlFlow.Continue value => next value
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          β (core.convert.FromSame Refusal) residual) = ok (.Ok out)) :
    ∃ value, calculation = ok (.Ok value) ∧ next value = ok (.Ok out) := by
  obtain ⟨reply, called, continued⟩ := bind_success actual
  cases reply with
  | Ok value =>
    refine ⟨value, called, ?_⟩
    simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continued
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at continued
    cases continued

private theorem numericContext_head (r : free_surface.CellReconstruction) (m : Std.U64)
    (input : ContextInputs) (context : free_surface.residual.Context)
    (actual : numericContext r m input = ok (.Ok context)) :
    ∃ l4, free_surface.residual.square input.l2 .Parameters = ok (.Ok l4) := by
  unfold numericContext at actual
  dsimp only at actual
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (square_spec input.l2 .Parameters)
  rw [called, bind_tc_ok] at actual
  cases reply with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  | Ok l4 => exact ⟨l4, called⟩


private theorem numericContext_success (r : free_surface.CellReconstruction) (m : Std.U64)
    (input : ContextInputs) (context : free_surface.residual.Context)
    (admitted : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (input_meaning : ContextInputsMeaning r.parameters.ratios m.val input)
    (actual : numericContext r m input = ok (.Ok context)) :
    ContextMeaning r m.val context := by
  unfold numericContext at actual
  dsimp only at actual
  obtain ⟨reply, l4_call, l4_meaning⟩ := spec_imp_exists (square_spec input.l2 .Parameters)
  rw [l4_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i l4
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, a2_call, a2_meaning⟩ := spec_imp_exists (square_spec input.a .Parameters)
  rw [a2_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i a2
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, a3_call, a3_meaning⟩ := spec_imp_exists (product2_spec a2 input.a .Parameters)
  rw [a3_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i a3
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, b2_call, b2_meaning⟩ := spec_imp_exists (square_spec input.b .Parameters)
  rw [b2_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i b2
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, b3_call, b3_meaning⟩ := spec_imp_exists (product2_spec b2 input.b .Parameters)
  rw [b3_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i b3
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, b4_call, b4_meaning⟩ := spec_imp_exists (square_spec b2 .Parameters)
  rw [b4_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i b4
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, kd_call, kd_meaning⟩ := spec_imp_exists (product3_spec input.rho_d input.g_d input.gamma_d .Parameters)
  rw [kd_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i kd
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, gravity_call, gravity_meaning⟩ := spec_imp_exists (product3_spec input.rho_n input.g_n input.gamma_d .Parameters)
  rw [gravity_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i gravity
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, tension_call, tension_meaning⟩ := spec_imp_exists (product3_spec input.gamma_n input.rho_d input.g_d .Parameters)
  rw [tension_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i tension
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, kn_call, kn_meaning⟩ := spec_imp_exists (add_spec gravity tension)
  rw [kn_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [free_surface.residual.checked, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i kn
  simp only [free_surface.residual.checked, bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, target_tension_call, target_tension_meaning⟩ := spec_imp_exists (mul_word_spec tension m)
  rw [target_tension_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i target_tension
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, kt_call, kt_meaning⟩ := spec_imp_exists (add_spec gravity target_tension)
  rw [kt_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i kt
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, da_call, da_meaning⟩ := spec_imp_exists (product2_spec input.s44 kd .Parameters)
  rw [da_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i da
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, alpha_n_call, alpha_n_meaning⟩ := spec_imp_exists (product2_spec input.mu_n b3 .Parameters)
  rw [alpha_n_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i alpha_n
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, alpha_d_call, alpha_d_meaning⟩ := spec_imp_exists (product3_spec input.mu_d input.frequency a3 .Parameters)
  rw [alpha_d_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i alpha_d
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, curvature_d_call, curvature_d_meaning⟩ := spec_imp_exists (product3_spec input.s48 l4 b4 .Parameters)
  rw [curvature_d_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i curvature_d
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, mass_d_call, mass_d_meaning⟩ := spec_imp_exists (product4_spec input.rho_d input.b input.frequency input.a .Parameters)
  rw [mass_d_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i mass_d
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, density_d_call, density_d_meaning⟩ := spec_imp_exists (product4_spec da alpha_d curvature_d mass_d .Parameters)
  rw [density_d_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i density_d
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, load_scale_call, load_scale_meaning⟩ := spec_imp_exists (product3_spec alpha_d curvature_d mass_d .Parameters)
  rw [load_scale_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i load_scale
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, strain_scale_call, strain_scale_meaning⟩ := spec_imp_exists (product2_spec alpha_n mass_d .Parameters)
  rw [strain_scale_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i strain_scale
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, mass_scale_call, mass_scale_meaning⟩ := spec_imp_exists (product2_spec alpha_d b4 .Parameters)
  rw [mass_scale_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i mass_scale
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, aux_scale_call, aux_scale_meaning⟩ := spec_imp_exists (product3_spec alpha_n da mass_d .Parameters)
  rw [aux_scale_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i aux_scale
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨reply, depth_square_call, depth_square_meaning⟩ := spec_imp_exists (mul_word_spec a2 m)
  rw [depth_square_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i depth_square
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  simp only [free_surface.CellReconstruction.impl.chart, bind_tc_ok] at actual
  obtain ⟨words, words_call, actual⟩ := bind_success actual
  obtain ⟨reply, chart_call, chart_meaning⟩ := spec_imp_exists (chart_data_spec words)
  rw [chart_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i pair
  rcases pair with ⟨chart, beta⟩
  simp only [bind_tc_ok] at actual
  try dsimp! only [Aeneas.Std.uncurry] at actual
  obtain ⟨reply, mass_call, mass_meaning⟩ := spec_imp_exists
    (mass_data_spec chart input.rho_n input.frequency a2 b2 input.l2)
  rw [mass_call, bind_tc_ok] at actual
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
    cases actual
  rename_i mass
  simp only [bind_tc_ok] at actual
  try dsimp! only at actual
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at actual
  cases actual
  have source_chart := chart_source_success r words chart beta words_call chart_call
  refine ⟨admitted, ?_, chart_meaning.1, mass_meaning.1, chart_meaning.2.1,
    source_chart.1, source_chart.2, ?_⟩
  · constructor
    · change natValue kd = _
      change natValue kd = [natValue input.rho_d, natValue input.g_d, natValue input.gamma_d].prod at kd_meaning
      simpa only [Navier.FreeSurface.Admission.kappaDenominator, List.prod_cons, List.prod_nil,
        Nat.mul_one, input_meaning.rho_d, input_meaning.g_d, input_meaning.gamma_d, mul_assoc] using kd_meaning
    · change natValue kn = _
      change natValue kn = natValue gravity + natValue tension at kn_meaning
      change natValue gravity = [natValue input.rho_n, natValue input.g_n, natValue input.gamma_d].prod at gravity_meaning
      change natValue tension = [natValue input.gamma_n, natValue input.rho_d, natValue input.g_d].prod at tension_meaning
      rw [kn_meaning, gravity_meaning, tension_meaning]
      simp only [Navier.FreeSurface.Admission.kappaNumerator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.rho_n, input_meaning.g_n, input_meaning.gamma_n,
        input_meaning.rho_d, input_meaning.g_d, input_meaning.gamma_d, mul_assoc]
    · change natValue kt = _
      change natValue kt = natValue gravity + natValue target_tension at kt_meaning
      change natValue target_tension = natValue tension * m.val at target_tension_meaning
      change natValue gravity = [natValue input.rho_n, natValue input.g_n, natValue input.gamma_d].prod at gravity_meaning
      change natValue tension = [natValue input.gamma_n, natValue input.rho_d, natValue input.g_d].prod at tension_meaning
      rw [kt_meaning, target_tension_meaning, gravity_meaning, tension_meaning]
      simp only [targetNumerator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.rho_n, input_meaning.g_n, input_meaning.gamma_n,
        input_meaning.rho_d, input_meaning.g_d, input_meaning.gamma_d, mul_assoc]
    · change natValue da = _
      change natValue da = [natValue input.s44, natValue kd].prod at da_meaning
      change natValue kd = [natValue input.rho_d, natValue input.g_d, natValue input.gamma_d].prod at kd_meaning
      rw [da_meaning, kd_meaning]
      simp only [nativeDenominator, Navier.FreeSurface.Admission.kappaDenominator,
        List.prod_cons, List.prod_nil, Nat.mul_one, input_meaning.s44,
        input_meaning.rho_d, input_meaning.g_d, input_meaning.gamma_d, mul_assoc]
    · change natValue alpha_n = _
      change natValue alpha_n = [natValue input.mu_n, natValue b3].prod at alpha_n_meaning
      change natValue b3 = [natValue b2, natValue input.b].prod at b3_meaning
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      rw [alpha_n_meaning, b3_meaning, b2_meaning]
      simp only [alphaNumerator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.mu_n, input_meaning.b, pow_succ, pow_zero, Nat.mul_one, Nat.one_mul, mul_assoc]
    · change natValue alpha_d = _
      change natValue alpha_d = [natValue input.mu_d, natValue input.frequency, natValue a3].prod at alpha_d_meaning
      change natValue a3 = [natValue a2, natValue input.a].prod at a3_meaning
      change natValue a2 = natValue input.a * natValue input.a at a2_meaning
      rw [alpha_d_meaning, a3_meaning, a2_meaning]
      simp only [alphaDenominator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.mu_d, input_meaning.frequency, input_meaning.a, pow_succ, pow_zero, Nat.mul_one, Nat.one_mul, mul_assoc]
    · change natValue density_d = _
      change natValue density_d = [natValue da, natValue alpha_d, natValue curvature_d, natValue mass_d].prod at density_d_meaning
      change natValue da = [natValue input.s44, natValue kd].prod at da_meaning
      change natValue kd = [natValue input.rho_d, natValue input.g_d, natValue input.gamma_d].prod at kd_meaning
      change natValue alpha_d = [natValue input.mu_d, natValue input.frequency, natValue a3].prod at alpha_d_meaning
      change natValue a3 = [natValue a2, natValue input.a].prod at a3_meaning
      change natValue a2 = natValue input.a * natValue input.a at a2_meaning
      change natValue curvature_d = [natValue input.s48, natValue l4, natValue b4].prod at curvature_d_meaning
      change natValue l4 = natValue input.l2 * natValue input.l2 at l4_meaning
      change natValue b4 = natValue b2 * natValue b2 at b4_meaning
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      change natValue mass_d = [natValue input.rho_d, natValue input.b, natValue input.frequency, natValue input.a].prod at mass_d_meaning
      rw [density_d_meaning, da_meaning, kd_meaning, alpha_d_meaning, a3_meaning, a2_meaning,
        curvature_d_meaning, l4_meaning, b4_meaning, b2_meaning, mass_d_meaning]
      simp only [nativeDenominator, alphaDenominator, curvatureDenominator, massDenominator,
        Navier.FreeSurface.Admission.kappaDenominator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.s44, input_meaning.s48, input_meaning.l2, input_meaning.a, input_meaning.b,
        input_meaning.rho_d, input_meaning.g_d, input_meaning.gamma_d, input_meaning.mu_d, input_meaning.frequency,
        pow_succ, pow_zero, Nat.mul_one, Nat.one_mul, mul_assoc]
    · change natValue b4 = _
      change natValue b4 = natValue b2 * natValue b2 at b4_meaning
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      rw [b4_meaning, b2_meaning]
      simp only [input_meaning.b, pow_succ, pow_zero, Nat.one_mul, mul_assoc]
    · change natValue depth_square = _
      change natValue depth_square = natValue a2 * m.val at depth_square_meaning
      change natValue a2 = natValue input.a * natValue input.a at a2_meaning
      rw [depth_square_meaning, a2_meaning, input_meaning.a, pow_two]
    · change natValue b2 = _
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      rw [b2_meaning, input_meaning.b, pow_two]
    · change natValue load_scale = _
      change natValue load_scale = [natValue alpha_d, natValue curvature_d, natValue mass_d].prod at load_scale_meaning
      change natValue alpha_d = [natValue input.mu_d, natValue input.frequency, natValue a3].prod at alpha_d_meaning
      change natValue a3 = [natValue a2, natValue input.a].prod at a3_meaning
      change natValue a2 = natValue input.a * natValue input.a at a2_meaning
      change natValue curvature_d = [natValue input.s48, natValue l4, natValue b4].prod at curvature_d_meaning
      change natValue l4 = natValue input.l2 * natValue input.l2 at l4_meaning
      change natValue b4 = natValue b2 * natValue b2 at b4_meaning
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      change natValue mass_d = [natValue input.rho_d, natValue input.b, natValue input.frequency, natValue input.a].prod at mass_d_meaning
      rw [load_scale_meaning, alpha_d_meaning, a3_meaning, a2_meaning, curvature_d_meaning,
        l4_meaning, b4_meaning, b2_meaning, mass_d_meaning]
      simp only [alphaDenominator, curvatureDenominator, massDenominator,
        List.prod_cons, List.prod_nil, Nat.mul_one, input_meaning.s48, input_meaning.l2,
        input_meaning.a, input_meaning.b, input_meaning.mu_d, input_meaning.rho_d, input_meaning.frequency,
        pow_succ, pow_zero, Nat.mul_one, Nat.one_mul, mul_assoc]
    · change natValue strain_scale = _
      change natValue strain_scale = [natValue alpha_n, natValue mass_d].prod at strain_scale_meaning
      change natValue alpha_n = [natValue input.mu_n, natValue b3].prod at alpha_n_meaning
      change natValue b3 = [natValue b2, natValue input.b].prod at b3_meaning
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      change natValue mass_d = [natValue input.rho_d, natValue input.b, natValue input.frequency, natValue input.a].prod at mass_d_meaning
      rw [strain_scale_meaning, alpha_n_meaning, b3_meaning, b2_meaning, mass_d_meaning]
      simp only [alphaNumerator, massDenominator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.mu_n, input_meaning.b, input_meaning.rho_d, input_meaning.frequency, input_meaning.a,
        pow_succ, pow_zero, Nat.mul_one, Nat.one_mul, mul_assoc]
    · change natValue mass_scale = _
      change natValue mass_scale = [natValue alpha_d, natValue b4].prod at mass_scale_meaning
      change natValue alpha_d = [natValue input.mu_d, natValue input.frequency, natValue a3].prod at alpha_d_meaning
      change natValue a3 = [natValue a2, natValue input.a].prod at a3_meaning
      change natValue a2 = natValue input.a * natValue input.a at a2_meaning
      change natValue b4 = natValue b2 * natValue b2 at b4_meaning
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      rw [mass_scale_meaning, alpha_d_meaning, a3_meaning, a2_meaning, b4_meaning, b2_meaning]
      simp only [alphaDenominator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.mu_d, input_meaning.frequency, input_meaning.a, input_meaning.b,
        pow_succ, pow_zero, Nat.mul_one, Nat.one_mul, mul_assoc]
    · change natValue aux_scale = _
      change natValue aux_scale = [natValue alpha_n, natValue da, natValue mass_d].prod at aux_scale_meaning
      change natValue alpha_n = [natValue input.mu_n, natValue b3].prod at alpha_n_meaning
      change natValue b3 = [natValue b2, natValue input.b].prod at b3_meaning
      change natValue b2 = natValue input.b * natValue input.b at b2_meaning
      change natValue da = [natValue input.s44, natValue kd].prod at da_meaning
      change natValue kd = [natValue input.rho_d, natValue input.g_d, natValue input.gamma_d].prod at kd_meaning
      change natValue mass_d = [natValue input.rho_d, natValue input.b, natValue input.frequency, natValue input.a].prod at mass_d_meaning
      rw [aux_scale_meaning, alpha_n_meaning, b3_meaning, b2_meaning, da_meaning, kd_meaning, mass_d_meaning]
      simp only [alphaNumerator, nativeDenominator, massDenominator,
        Navier.FreeSurface.Admission.kappaDenominator, List.prod_cons, List.prod_nil, Nat.mul_one,
        input_meaning.s44, input_meaning.rho_d, input_meaning.g_d, input_meaning.gamma_d,
        input_meaning.mu_n, input_meaning.b, input_meaning.frequency, input_meaning.a,
        pow_succ, pow_zero, Nat.mul_one, Nat.one_mul, mul_assoc]
  · rw [mass_meaning.2 auxiliaryDenominator]
    simp only [massPolynomial, sourceMassPolynomial, source_chart.1, input_meaning.rho_n,
      input_meaning.frequency, input_meaning.l2]
    change natValue a2 = natValue input.a * natValue input.a at a2_meaning
    change natValue b2 = natValue input.b * natValue input.b at b2_meaning
    rw [a2_meaning, b2_meaning, input_meaning.a, input_meaning.b]
    simp only [Nat.cast_mul, pow_two]


/-- Cache meaning is derived from the actual source constructor and its internal re-admission. -/
theorem context_new_meaning (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context)
    (actual : free_surface.residual.Context.new receipt m = ok (.Ok context)) :
    ContextMeaning receipt.reconstruction m.val context := by
  have parameters := context_new_parameters receipt m context actual
  obtain ⟨fresh, fresh_call, fresh_meaning⟩ := Navier.FreeSurface.Admission.parameters_total
    receipt.reconstruction.parameters.ratios parameters.1
  have cached : CachedEqual fresh receipt.reconstruction.parameters :=
    ⟨UScalar.eq_of_val_eq (fresh_meaning.2.1.trans parameters.2.1.symm),
      UScalar.eq_of_val_eq (fresh_meaning.2.2.trans parameters.2.2.symm)⟩
  have compared := parameters_compare_same_ratios fresh receipt.reconstruction.parameters fresh_meaning.1
  have false_comparison : decide (¬ CachedEqual fresh receipt.reconstruction.parameters) = false := by
    exact decide_eq_false (fun different => different cached)
  rw [false_comparison] at compared
  rw [context_program_eq] at actual
  simp only [contextProgram, free_surface.CellReceipt.impl.reconstruction,
    free_surface.CellReconstruction.impl.parameters, NavierFreeSurfaceSource.free_surface.profile.Parameters24.ratios,
    free_surface.profile.Parameters24.new, fresh_call, bind_tc_ok] at actual
  rw [compared, bind_tc_ok] at actual
  try dsimp! only at actual
  obtain ⟨input, input_call, input_meaning⟩ := spec_imp_exists
    (contextInputs_spec receipt.reconstruction.parameters.ratios m)
  rw [input_call, bind_tc_ok] at actual
  exact numericContext_success receipt.reconstruction m input context parameters input_meaning actual

private theorem endpoint_fraction (force eta : Int) (numerator denominator : Nat)
    (positive : 0 < denominator) :
    (((force * (denominator : Int) - eta * (numerator : Int)) : Int) : ℚ) /
        ((2 ^ 44 * denominator : Nat) : ℚ) =
      (force : ℚ) / 2 ^ 44 - ((numerator : ℚ) / denominator) * ((eta : ℚ) / 2 ^ 44) := by
  have nonzero : (denominator : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Actual normal-only source authority uses the unit native spring even for a nonunit target mode. -/
theorem endpoint_source_success (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context) (later : Bool) (phase : Fin 2) (out : Signed)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (actual : free_surface.residual.Context.endpoint context
      (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.force_end else receipt.reconstruction.force_start) phase)
      (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.eta_end else receipt.reconstruction.eta_start) phase)
      false = ok (.Ok out)) :
    (signedValue out : ℚ) / natValue context.native_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint receipt.reconstruction later phase := by
  have meaning := context_new_meaning receipt m context constructed
  have value := (endpoint_success context _ _ false out actual).2
  have spring : (natValue context.kappa_native : ℚ) / natValue context.kappa_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.kappa1Rat receipt.reconstruction := by
    rw [meaning.numbers.kappa_native, meaning.numbers.kappa_denominator]
    exact Navier.FreeSurface.Admission.kappa_rational _ meaning.parameters.1
  have fraction := endpoint_fraction
    (wordValue (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.force_end else receipt.reconstruction.force_start) phase))
    (wordValue (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.eta_end else receipt.reconstruction.eta_start) phase))
    (natValue context.kappa_native) (natValue context.kappa_denominator) meaning.kappa_denominator_positive
  rw [spring] at fraction
  rw [value, meaning.native_denominator_eq]
  exact fraction

/-- The stored receipt facts required by the separate kinematic integral are constructor-derived. -/
theorem context_new_kinematic_facts (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context)) :
    0 < natValue context.kappa_denominator ∧
      natValue context.native_denominator = 2 ^ 44 * natValue context.kappa_denominator ∧
      (signedValue context.beta : ℚ) / 2 ^ 48 =
        Navier.Semantics.FreeSurfacePolynomial.beta
          (Navier.FreeSurface.Meaning.semanticWords receipt.reconstruction.chart) := by
  have meaning := context_new_meaning receipt m context constructed
  exact ⟨meaning.kappa_denominator_positive, meaning.native_denominator_eq, meaning.beta_rational⟩


private def NumericContextReply (reply : core.result.Result free_surface.residual.Context Refusal) : Prop :=
  match reply with
  | .Ok _ => True
  | .Err error => error = .ArithmeticCapacity .Parameters ∨
      error = .ArithmeticCapacity .Primitive ∨ error = .ArithmeticCapacity .Mass

private theorem numericContext_total (r : free_surface.CellReconstruction) (m : Std.U64)
    (input : ContextInputs) : numericContext r m input ⦃ reply => NumericContextReply reply ⦄ := by
  unfold numericContext
  dsimp only
  obtain ⟨reply, l4_call, l4_meaning⟩ := spec_imp_exists (square_spec input.l2 .Parameters)
  rw [l4_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl l4_meaning.1
  rename_i l4
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, a2_call, a2_meaning⟩ := spec_imp_exists (square_spec input.a .Parameters)
  rw [a2_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl a2_meaning.1
  rename_i a2
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, a3_call, a3_meaning⟩ := spec_imp_exists (product2_spec a2 input.a .Parameters)
  rw [a3_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl a3_meaning.1
  rename_i a3
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, b2_call, b2_meaning⟩ := spec_imp_exists (square_spec input.b .Parameters)
  rw [b2_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl b2_meaning.1
  rename_i b2
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, b3_call, b3_meaning⟩ := spec_imp_exists (product2_spec b2 input.b .Parameters)
  rw [b3_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl b3_meaning.1
  rename_i b3
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, b4_call, b4_meaning⟩ := spec_imp_exists (square_spec b2 .Parameters)
  rw [b4_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl b4_meaning.1
  rename_i b4
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, kd_call, kd_meaning⟩ := spec_imp_exists (product3_spec input.rho_d input.g_d input.gamma_d .Parameters)
  rw [kd_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl kd_meaning.1
  rename_i kd
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, gravity_call, gravity_meaning⟩ := spec_imp_exists (product3_spec input.rho_n input.g_n input.gamma_d .Parameters)
  rw [gravity_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl gravity_meaning.1
  rename_i gravity
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, tension_call, tension_meaning⟩ := spec_imp_exists (product3_spec input.gamma_n input.rho_d input.g_d .Parameters)
  rw [tension_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl tension_meaning.1
  rename_i tension
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, kn_call, kn_meaning⟩ := spec_imp_exists (add_spec gravity tension)
  rw [kn_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [free_surface.residual.checked, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl rfl
  rename_i kn
  simp only [free_surface.residual.checked, bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, target_tension_call, target_tension_meaning⟩ := spec_imp_exists (mul_word_spec tension m)
  rw [target_tension_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl rfl
  rename_i target_tension
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, kt_call, kt_meaning⟩ := spec_imp_exists (add_spec gravity target_tension)
  rw [kt_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl rfl
  rename_i kt
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, da_call, da_meaning⟩ := spec_imp_exists (product2_spec input.s44 kd .Parameters)
  rw [da_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl da_meaning.1
  rename_i da
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, alpha_n_call, alpha_n_meaning⟩ := spec_imp_exists (product2_spec input.mu_n b3 .Parameters)
  rw [alpha_n_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl alpha_n_meaning.1
  rename_i alpha_n
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, alpha_d_call, alpha_d_meaning⟩ := spec_imp_exists (product3_spec input.mu_d input.frequency a3 .Parameters)
  rw [alpha_d_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl alpha_d_meaning.1
  rename_i alpha_d
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, curvature_d_call, curvature_d_meaning⟩ := spec_imp_exists (product3_spec input.s48 l4 b4 .Parameters)
  rw [curvature_d_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl curvature_d_meaning.1
  rename_i curvature_d
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, mass_d_call, mass_d_meaning⟩ := spec_imp_exists (product4_spec input.rho_d input.b input.frequency input.a .Parameters)
  rw [mass_d_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl mass_d_meaning.1
  rename_i mass_d
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, density_d_call, density_d_meaning⟩ := spec_imp_exists (product4_spec da alpha_d curvature_d mass_d .Parameters)
  rw [density_d_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl density_d_meaning.1
  rename_i density_d
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, load_scale_call, load_scale_meaning⟩ := spec_imp_exists (product3_spec alpha_d curvature_d mass_d .Parameters)
  rw [load_scale_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl load_scale_meaning.1
  rename_i load_scale
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, strain_scale_call, strain_scale_meaning⟩ := spec_imp_exists (product2_spec alpha_n mass_d .Parameters)
  rw [strain_scale_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl strain_scale_meaning.1
  rename_i strain_scale
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, mass_scale_call, mass_scale_meaning⟩ := spec_imp_exists (product2_spec alpha_d b4 .Parameters)
  rw [mass_scale_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl mass_scale_meaning.1
  rename_i mass_scale
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, aux_scale_call, aux_scale_meaning⟩ := spec_imp_exists (product3_spec alpha_n da mass_d .Parameters)
  rw [aux_scale_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl aux_scale_meaning.1
  rename_i aux_scale
  simp only [bind_tc_ok]
  try dsimp! only
  obtain ⟨reply, depth_square_call, depth_square_meaning⟩ := spec_imp_exists (mul_word_spec a2 m)
  rw [depth_square_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl rfl
  rename_i depth_square
  simp only [bind_tc_ok]
  try dsimp! only
  simp only [free_surface.CellReconstruction.impl.chart, bind_tc_ok]
  obtain ⟨words, words_call, _words_meaning⟩ := Navier.FreeSurface.Meaning.coefficients_success r.chart
  change free_surface.profile.Chart.coefficients_q48 r.chart = ok words at words_call
  rw [words_call, bind_tc_ok]
  obtain ⟨reply, chart_call, chart_meaning⟩ := spec_imp_exists (chart_data_spec words)
  rw [chart_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact False.elim chart_meaning
  rename_i pair
  rcases pair with ⟨chart, beta⟩
  simp only [bind_tc_ok]
  try dsimp! only [Aeneas.Std.uncurry]
  obtain ⟨reply, mass_call, mass_meaning⟩ := spec_imp_exists
    (mass_data_spec chart input.rho_n input.frequency a2 b2 input.l2)
  rw [mass_call, bind_tc_ok]
  cases reply
  case Err error =>
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    rcases mass_meaning with primitive | mass
    · exact Or.inr (Or.inl primitive)
    · exact Or.inr (Or.inr mass)
  rename_i mass
  simp only [bind_tc_ok]
  try dsimp! only
  rw [spec_ok]
  trivial

/-- Failure is either actual admission rejection or a checked leaf in the admitted constructor. -/
def ContextReply (reconstruction : free_surface.CellReconstruction) (m : Nat)
    (reply : core.result.Result free_surface.residual.Context Refusal) : Prop :=
  match reply with
  | .Ok context => ContextMeaning reconstruction m context
  | .Err error =>
    (error = .ParameterAdmission ∧ ¬ Navier.FreeSurface.Success.ParametersAdmitted reconstruction.parameters) ∨
    (Navier.FreeSurface.Success.ParametersAdmitted reconstruction.parameters ∧
      (error = .ArithmeticCapacity .Parameters ∨ error = .ArithmeticCapacity .Primitive ∨
        error = .ArithmeticCapacity .Mass))

private theorem admitted_iff_cached (stored fresh : free_surface.Parameters24)
    (fresh_call : free_surface.profile.Parameters24.new stored.ratios = ok (.Ok fresh))
    (fresh_meaning : Navier.FreeSurface.Admission.ParametersMeaning stored.ratios fresh) :
    Navier.FreeSurface.Success.ParametersAdmitted stored ↔ CachedEqual fresh stored := by
  constructor
  · intro admitted
    exact ⟨UScalar.eq_of_val_eq (fresh_meaning.2.1.trans admitted.2.1.symm),
      UScalar.eq_of_val_eq (fresh_meaning.2.2.trans admitted.2.2.symm)⟩
  · intro cached
    have same := cached_equal_parameters fresh stored fresh_meaning.1 cached
    rw [← same]
    exact Navier.FreeSurface.Success.parameters_of_constructor _ fresh fresh_call

/-- All bounded source calls terminate externally; checked inner refusals retain source ordering and stage. -/
theorem context_new_spec (receipt : free_surface.CellReceipt) (m : Std.U64) :
    free_surface.residual.Context.new receipt m ⦃ reply => ContextReply receipt.reconstruction m.val reply ⦄ := by
  rw [context_program_eq]
  simp only [contextProgram, free_surface.CellReceipt.impl.reconstruction,
    free_surface.CellReconstruction.impl.parameters, NavierFreeSurfaceSource.free_surface.profile.Parameters24.ratios,
    free_surface.profile.Parameters24.new, bind_tc_ok]
  obtain ⟨reply, admitted_call, admitted_meaning⟩ := Navier.FreeSurface.Admission.parameters_new_exact
    receipt.reconstruction.parameters.ratios
  rw [admitted_call, bind_tc_ok]
  cases reply with
  | Err error =>
    rw [spec_ok]
    exact Or.inl ⟨rfl, fun admitted => admitted_meaning.2 admitted.1⟩
  | Ok fresh =>
    dsimp! only
    have iff_cached := admitted_iff_cached receipt.reconstruction.parameters fresh admitted_call admitted_meaning.2
    have compared := parameters_compare_same_ratios fresh receipt.reconstruction.parameters admitted_meaning.2.1
    rw [compared, bind_tc_ok]
    by_cases cached : CachedEqual fresh receipt.reconstruction.parameters
    · have no_difference : decide (¬ CachedEqual fresh receipt.reconstruction.parameters) = false :=
        decide_eq_false (fun different => different cached)
      rw [no_difference, if_neg Bool.false_ne_true]
      have parameters := iff_cached.mpr cached
      obtain ⟨input, input_call, input_meaning⟩ := spec_imp_exists
        (contextInputs_spec receipt.reconstruction.parameters.ratios m)
      rw [input_call, bind_tc_ok]
      obtain ⟨reply, called, meaning⟩ := spec_imp_exists (numericContext_total receipt.reconstruction m input)
      rw [called, spec_ok]
      cases reply with
      | Ok context => exact numericContext_success receipt.reconstruction m input context parameters input_meaning called
      | Err error => exact Or.inr ⟨parameters, meaning⟩
    · have different : decide (¬ CachedEqual fresh receipt.reconstruction.parameters) = true :=
        decide_eq_true cached
      rw [different, if_pos rfl]
      rw [spec_ok]
      exact Or.inl ⟨rfl, fun admitted => cached (iff_cached.mp admitted)⟩

theorem context_new_total (receipt : free_surface.CellReceipt) (m : Std.U64) :
    ∃ reply, free_surface.residual.Context.new receipt m = ok reply ∧
      ContextReply receipt.reconstruction m.val reply :=
  spec_imp_exists (context_new_spec receipt m)

theorem context_new_admission_refusal (receipt : free_surface.CellReceipt) (m : Std.U64)
    (rejected : ¬ Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters) :
    free_surface.residual.Context.new receipt m = ok (.Err .ParameterAdmission) := by
  obtain ⟨reply, called, meaning⟩ := context_new_total receipt m
  cases reply with
  | Ok context => exact False.elim (rejected meaning.parameters)
  | Err error =>
    rcases meaning with admission | capacity
    · simpa only [admission.1] using called
    · exact False.elim (rejected capacity.1)


theorem modeSquare_formula (mode : Array Std.I32 2#usize) :
    modeSquare mode = (arrayEntry mode ⟨0, by decide⟩).val.natAbs ^ 2 +
      (arrayEntry mode ⟨1, by decide⟩).val.natAbs ^ 2 := by
  norm_num [modeSquare, modePrefix, modeTerm, Finset.sum_range_succ]

/-- This frequency retains exactly the two emitted signed source coordinates. -/
def modeFrequency (mode : Array Std.I32 2#usize) (positive : 0 < modeSquare mode) :
    Navier.Semantics.FreeSurfaceModeFamily.Frequency where
  wavevector := fun phase => (arrayEntry mode phase).val
  nonzero := by
    intro vanished
    have first : (arrayEntry mode ⟨0, by decide⟩).val = 0 := congrFun vanished 0
    have second : (arrayEntry mode ⟨1, by decide⟩).val = 0 := congrFun vanished 1
    have zero_square : modeSquare mode = 0 := by
      rw [modeSquare_formula, first, second]
      rfl
    omega

private theorem rational_abs_square (value : Int) : (value.natAbs : ℚ) ^ 2 = (value : ℚ) ^ 2 := by
  have identity : (value.natAbs : Int) ^ 2 = value ^ 2 := by
    simp only [Int.natCast_natAbs, sq_abs]
  have casted := congrArg (fun x : Int => (x : ℚ)) identity
  simpa only [Int.cast_pow, Int.cast_natCast] using casted

theorem modeFrequency_waveSquareRat (mode : Array Std.I32 2#usize) (positive : 0 < modeSquare mode) :
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.waveSquareRat (modeFrequency mode positive) =
      (modeSquare mode : ℚ) := by
  rw [modeSquare_formula]
  simp only [Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.waveSquareRat, modeFrequency,
    Nat.cast_add, Nat.cast_pow, rational_abs_square]
  rfl

theorem mode_frequency_success (mode : Array Std.I32 2#usize) (m : Std.U64)
    (actual : free_surface.residual.mode_square mode = ok (.Ok m)) :
    ∃ positive : 0 < modeSquare mode,
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.waveSquareRat (modeFrequency mode positive) =
        (m.val : ℚ) := by
  have meaning := mode_square_success mode m actual
  have positive : 0 < modeSquare mode := by omega
  refine ⟨positive, ?_⟩
  rw [modeFrequency_waveSquareRat, meaning.1]

private theorem target_spring_fraction (ratios : Navier.FreeSurface.Admission.Ratios) (m : Nat)
    (admitted : Navier.FreeSurface.Admission.RatiosAdmitted ratios) :
    (targetNumerator ratios m : ℚ) / Navier.FreeSurface.Admission.kappaDenominator ratios =
      Navier.FreeSurface.Admission.ratioValue ratios 1 * Navier.FreeSurface.Admission.ratioValue ratios 3 +
        Navier.FreeSurface.Admission.ratioValue ratios 4 * m := by
  have rho_d : (Navier.FreeSurface.Admission.denominator ratios 1 : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (admitted 1 (by decide)).2.1
  have gravity_d : (Navier.FreeSurface.Admission.denominator ratios 3 : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (admitted 3 (by decide)).2.1
  have tension_d : (Navier.FreeSurface.Admission.denominator ratios 4 : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (admitted 4 (by decide)).2.1
  simp only [targetNumerator, Navier.FreeSurface.Admission.kappaDenominator,
    Navier.FreeSurface.Admission.ratioValue, Nat.cast_add, Nat.cast_mul]
  field_simp

theorem ContextMeaning.target_spring_rational {r : free_surface.CellReconstruction} {m : Nat}
    {context : free_surface.residual.Context} (meaning : ContextMeaning r m context)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.waveSquareRat k = (m : ℚ)) :
    (natValue context.kappa_target : ℚ) / natValue context.kappa_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.kappaRat r k := by
  rw [meaning.numbers.kappa_target, meaning.numbers.kappa_denominator]
  rw [target_spring_fraction _ m meaning.parameters.1]
  simp only [Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.kappaRat,
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.ratio, same_mode]

/-- The target load uses the requested frequency while the reconstructed candidate remains native. -/
theorem endpoint_target_source_success (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.waveSquareRat k = (m.val : ℚ))
    (later : Bool) (phase : Fin 2) (out : Signed)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (actual : free_surface.residual.Context.endpoint context
      (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.force_end else receipt.reconstruction.force_start) phase)
      (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.eta_end else receipt.reconstruction.eta_start) phase)
      true = ok (.Ok out)) :
    (signedValue out : ℚ) / natValue context.native_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.targetEndpoint receipt.reconstruction k later phase := by
  have meaning := context_new_meaning receipt m context constructed
  have value := (endpoint_success context _ _ true out actual).2
  have fraction := endpoint_fraction
    (wordValue (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.force_end else receipt.reconstruction.force_start) phase))
    (wordValue (Navier.FreeSurface.Evolution.phaseWord (if later then receipt.reconstruction.eta_end else receipt.reconstruction.eta_start) phase))
    (natValue context.kappa_target) (natValue context.kappa_denominator) meaning.kappa_denominator_positive
  rw [meaning.target_spring_rational k same_mode] at fraction
  rw [value, meaning.native_denominator_eq]
  exact fraction

end Navier.FreeSurface.ResidualContext
