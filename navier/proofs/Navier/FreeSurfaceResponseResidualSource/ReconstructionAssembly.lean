import Navier.FreeSurfaceResponseResidualSource.ReconstructionArithmetic
import Navier.FreeSurfaceResponseResidualSource.ReconstructionDescriptors
import Navier.FreeSurfaceResponseResidualSource.ReconstructionCalls
import Navier.FreeSurfaceResponseResidualSource.ReconstructionSelections

/-! Exact reconstruction from the actual source and stored stage words. The
common denominator is 5040 times the original dyadic scale. BE and Radau are
interpolation choices; no continuous kinematic equation is assumed. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response free_surface.response.residual
open ReconstructionArithmetic (Integer64 branch_spec)

def stageCount (method : Method) : Nat := match method with
  | .BackwardEuler => 2
  | .RadauIIA => 3

def shapeCount (receipt : Receipt) (component : Fin 3) : Usize :=
  if component = 0 then receipt.operator.order.poloidal
  else if component = 1 then receipt.operator.order.transverse else 1#usize

def DepthValid (component : Fin 3) (depth : Nat) : Prop :=
  (component = 0 → depth < 10) ∧ (component = 1 → depth < 9)

/-- Stage zero names the original source; stages one and two name stored candidates. -/
def originalWord (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (stage : Fin 3) : U64 :=
  ReconstructionSelections.coefficientWord (ReconstructionSelections.candidate receipt mode stage) phase component index

def descriptor (component : Fin 3) (index : Fin 8) (depth : Nat) : I64 × U64 :=
  if component = 0 then
    if inside : depth < 10 then
      let c := ReconstructionDescriptors.poloidalDescriptor index ⟨depth, inside⟩
      (c.numerator, core.convert.num.FromU64U16.from c.denominator)
    else (0#i64, 1#u64)
  else if component = 1 then
    if inside : depth < 9 then
      let c := ReconstructionDescriptors.transverseDescriptor index ⟨depth, inside⟩
      (c.numerator, core.convert.num.FromU64U16.from c.denominator)
    else (0#i64, 1#u64)
  else (1#i64, 1#u64)

/-- The transverse descriptor denotes velocity chi, the derivative of its potential. -/
def spatialWeight (component : Fin 3) (index : Fin 8) (depth : Nat) : ℚ :=
  if component = 0 then (Navier.FreeSurfaceResponse.poloidal index).polynomial.coeff depth
  else if component = 1 then
    (Navier.FreeSurfaceResponse.transversePotential index).polynomial.derivative.coeff depth
  else 1

def contributionValue (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (depth : Nat) (index : Fin 8) (stage : Fin 3) : ℚ :=
  spatialWeight component index depth * ReconstructionSelections.weight receipt.method power stage *
    Navier.FreeSurfaceResponse.ResidualWords.rationalWord (originalWord receipt mode phase component index stage).val

def reconstructionPrefix (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (depth count : Nat) : ℚ :=
  ∑ cursor ∈ Finset.range count,
    if index_bound : cursor / stageCount receipt.method < 8 then
      if stage_bound : cursor % stageCount receipt.method < 3 then
        contributionValue receipt mode phase component power depth
          ⟨cursor / stageCount receipt.method, index_bound⟩ ⟨cursor % stageCount receipt.method, stage_bound⟩
      else 0
    else 0

def reconstructionValue (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (depth : Nat) : ℚ :=
  reconstructionPrefix receipt mode phase component power depth ((shapeCount receipt component).val * stageCount receipt.method)

/-- A total integer definition. Successful calls prove the unfloored rational
argument equals the returned integer, so the floor introduces no rounding. -/
def reconstructionIntegerValue (receipt : Receipt) (inputs : assembly.Inputs)
    (mode : Fin 3) (phase : Fin 2) (component power : Fin 3) (depth : Nat) : ℤ :=
  ⌊(5040 : ℚ) * 2^inputs.fractional_bits.val * reconstructionValue receipt mode phase component power depth⌋

private theorem from_u16_value (word : U16) :
    (core.convert.num.FromU64U16.from word).val = word.val := by
  change (UScalar.cast .U64 word).val = word.val
  exact UScalar.cast_val_mod_pow_of_inBounds_eq .U64 word (by scalar_tac)

private theorem stageCount_bounds (method : Method) : 0 < stageCount method ∧ stageCount method ≤ 3 := by
  cases method <;> decide

private theorem word_call (receipt : Receipt) (mode phase component index stage : Usize)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) (component_bound : component.val < 3)
    (index_bound : index.val < 8) (stage_bound : stage.val < 3) :
    assembly.reconstruction_word receipt mode phase component index stage =
      ok (originalWord receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩
        ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ ⟨stage.val, stage_bound⟩) := by
  have a : ReconstructionSelections.address ⟨mode.val, mode_bound⟩ (by decide) = mode := UScalar.eq_imp _ _ rfl
  have b : ReconstructionSelections.address ⟨phase.val, phase_bound⟩ (by decide) = phase := UScalar.eq_imp _ _ rfl
  have c : ReconstructionSelections.address ⟨component.val, component_bound⟩ (by decide) = component := UScalar.eq_imp _ _ rfl
  have d : ReconstructionSelections.address ⟨index.val, index_bound⟩ (by decide) = index := UScalar.eq_imp _ _ rfl
  have e : ReconstructionSelections.address ⟨stage.val, stage_bound⟩ (by decide) = stage := UScalar.eq_imp _ _ rfl
  simpa only [a, b, c, d, e, originalWord] using
    ReconstructionSelections.reconstruction_call receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩
      ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ ⟨stage.val, stage_bound⟩

private theorem time_call (method : Method) (power stage : Usize)
    (power_bound : power.val < 3) (stage_bound : stage.val < 3) :
    assembly.time_weight method power stage =
      ok (ReconstructionSelections.pair method ⟨power.val, power_bound⟩ ⟨stage.val, stage_bound⟩) := by
  have a : ReconstructionSelections.address ⟨power.val, power_bound⟩ (by decide) = power := UScalar.eq_imp _ _ rfl
  have b : ReconstructionSelections.address ⟨stage.val, stage_bound⟩ (by decide) = stage := UScalar.eq_imp _ _ rfl
  simpa only [a, b] using ReconstructionSelections.actual_call method ⟨power.val, power_bound⟩ ⟨stage.val, stage_bound⟩

private theorem descriptor_bounds (component : Fin 3) (index : Fin 8) (depth : Nat)
    (valid : DepthValid component depth) :
    -20000 ≤ (descriptor component index depth).1.val ∧
      (descriptor component index depth).1.val ≤ 20000 ∧
      0 < (descriptor component index depth).2.val ∧
      (descriptor component index depth).2.val ≤ 72 ∧
      (descriptor component index depth).2.val ∣ 2520 := by
  unfold descriptor
  by_cases poloidal : component = 0
  · rw [if_pos poloidal, dif_pos (valid.1 poloidal)]
    simpa only [from_u16_value, ReconstructionDescriptors.Bounded] using ReconstructionDescriptors.poloidal_bounds index ⟨depth, valid.1 poloidal⟩
  · rw [if_neg poloidal]
    by_cases transverse : component = 1
    · rw [if_pos transverse, dif_pos (valid.2 transverse)]
      simpa only [from_u16_value, ReconstructionDescriptors.Bounded] using ReconstructionDescriptors.transverse_bounds index ⟨depth, valid.2 transverse⟩
    · rw [if_neg transverse]
      norm_num

private theorem descriptor_value (component : Fin 3) (index : Fin 8) (depth : Nat)
    (valid : DepthValid component depth) :
    ((descriptor component index depth).1.val : ℚ) / ((descriptor component index depth).2.val : ℚ) =
      spatialWeight component index depth := by
  unfold descriptor spatialWeight
  by_cases poloidal : component = 0
  · rw [if_pos poloidal, if_pos poloidal, dif_pos (valid.1 poloidal)]
    simpa only [from_u16_value, ReconstructionDescriptors.rationalValue] using
      ReconstructionDescriptors.poloidal_value index ⟨depth, valid.1 poloidal⟩
  · rw [if_neg poloidal, if_neg poloidal]
    by_cases transverse : component = 1
    · rw [if_pos transverse, if_pos transverse, dif_pos (valid.2 transverse)]
      simpa only [from_u16_value, ReconstructionDescriptors.rationalValue] using
        ReconstructionDescriptors.transverse_value index ⟨depth, valid.2 transverse⟩
    · rw [if_neg transverse, if_neg transverse]
      norm_num

private theorem coefficient_rational (numerator weight : ℤ) (denominator time_denominator : Nat)
    (denominator_positive : 0 < denominator) (time_positive : 0 < time_denominator)
    (divides : denominator * time_denominator ∣ 5040) :
    (numerator : ℚ) * weight * (5040 / (denominator*time_denominator) : Nat) =
      5040 * ((numerator : ℚ) / denominator) * ((weight : ℚ) / time_denominator) := by
  rw [Nat.cast_div divides (by positivity : ((denominator*time_denominator : Nat) : ℚ) ≠ 0), Nat.cast_mul]
  have dn : (denominator : ℚ) ≠ 0 := by positivity
  have tn : (time_denominator : ℚ) ≠ 0 := by positivity
  field_simp [dn, tn]
  ring


def StepMeaning (initial : Integer64) (cursor : Usize) (term : ℚ) (returned : ReconstructionCalls.Flow) : Prop :=
  match returned with
  | .cont (output, next) => next.val = cursor.val+1 ∧
      (SignedArithmetic.denote output : ℚ) = (SignedArithmetic.denote initial : ℚ) + term
  | .done reply => SignedArithmetic.Meaning (fun _ => False) reply

def weightedWord (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (index : Fin 8) (stage : Fin 3) (numerator : ℤ) (denominator : Nat) : ℚ :=
  ((numerator : ℚ) / denominator) * ReconstructionSelections.weight receipt.method power stage *
    Navier.FreeSurfaceResponse.ResidualWords.rationalWord (originalWord receipt mode phase component index stage).val

private theorem signed_min_bound : I64.min ≤ -1000000000 := by scalar_tac
private theorem signed_max_bound : (1000000000 : ℤ) ≤ I64.max := by scalar_tac
private theorem cast_max_bound : (5040 : ℤ) ≤ IScalar.max .I64 := by scalar_tac

set_option backward.isDefEq.respectTransparency false in
private theorem accumulate_spec (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power index stage : Usize) (numerator : I64) (denominator : U64)
    (initial : Integer64) (cursor : Usize)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) (component_bound : component.val < 3)
    (power_bound : power.val < 3) (index_bound : index.val < 8) (stage_bound : stage.val < 3)
    (bits_bound : inputs.fractional_bits.val < 256) (cursor_bound : cursor.val < 24)
    (lower : -20000 ≤ numerator.val) (upper : numerator.val ≤ 20000)
    (denominator_positive : 0 < denominator.val) (denominator_bound : denominator.val ≤ 72)
    (denominator_divides : denominator.val ∣ 2520) :
    ReconstructionCalls.accumulate receipt inputs mode phase component power index stage numerator denominator initial cursor
      ⦃ returned => StepMeaning initial cursor ((5040 : ℚ) * 2^inputs.fractional_bits.val *
        weightedWord receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
          ⟨power.val, power_bound⟩ ⟨index.val, index_bound⟩ ⟨stage.val, stage_bound⟩ numerator.val denominator.val) returned ⦄ := by
  let temporal := ReconstructionSelections.pair receipt.method ⟨power.val, power_bound⟩ ⟨stage.val, stage_bound⟩
  obtain ⟨weight_lower, weight_upper, time_denominator_cases⟩ :=
    ReconstructionSelections.bounds receipt.method ⟨power.val, power_bound⟩ ⟨stage.val, stage_bound⟩
  change -9 ≤ temporal.1.val at weight_lower
  change temporal.1.val ≤ 9 at weight_upper
  change temporal.2.val = 1 ∨ temporal.2.val = 2 at time_denominator_cases
  have time_denominator_positive : 0 < temporal.2.val := by omega
  have time_denominator_bound : temporal.2.val ≤ 2 := by omega
  have time_denominator_divides : temporal.2.val ∣ 2 := by
    rcases time_denominator_cases with one | two
    · simpa only [one] using (one_dvd (2 : Nat))
    · simpa only [two] using (dvd_refl (2 : Nat))
  have product_bound : denominator.val * temporal.2.val ≤ 144 :=
    Nat.mul_le_mul denominator_bound time_denominator_bound
  obtain ⟨total_denominator, denominator_call, denominator_value⟩ := spec_imp_exists
    (U64.mul_spec (x := denominator) (y := temporal.2) (by scalar_tac))
  have total_positive : total_denominator.val ≠ 0 := by
    rw [denominator_value]
    exact Nat.ne_of_gt (Nat.mul_pos denominator_positive time_denominator_positive)
  have divides : denominator.val * temporal.2.val ∣ 5040 :=
    Nat.mul_dvd_mul denominator_divides time_denominator_divides
  have l_value : assembly.L.val = 5040 := by rw [assembly.L]; rfl
  obtain ⟨divisible, divisible_call, divisible_value⟩ := spec_imp_exists
    (core.num.U64.is_multiple_of.spec assembly.L total_denominator)
  have exact_mod : assembly.L.val % total_denominator.val = 0 := by
    rw [l_value, denominator_value]
    exact Nat.mod_eq_zero_of_dvd divides
  have checked : divisible = true := Eq.mpr divisible_value exact_mod
  have magnitude_bound : |numerator.val * temporal.1.val| ≤ 180000 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨lower, upper⟩) (abs_le.2 ⟨weight_lower, weight_upper⟩)
      (abs_nonneg _) (by norm_num)
  have signed_product_bounds : -180000 ≤ numerator.val * temporal.1.val ∧
      numerator.val * temporal.1.val ≤ 180000 := abs_le.1 magnitude_bound
  obtain ⟨signed_weight, weight_call, weight_value⟩ := spec_imp_exists
    (I64.mul_spec (x := numerator) (y := temporal.1)
      (le_trans signed_min_bound (le_trans (by norm_num : (-1000000000 : ℤ) ≤ -180000) signed_product_bounds.1))
      (le_trans signed_product_bounds.2 (le_trans (by norm_num : (180000 : ℤ) ≤ 1000000000) signed_max_bound)))
  have signed_lower : -180000 ≤ signed_weight.val := by rw [weight_value]; exact signed_product_bounds.1
  have signed_upper : signed_weight.val ≤ 180000 := by rw [weight_value]; exact signed_product_bounds.2
  obtain ⟨quotient, quotient_call, quotient_value⟩ := spec_imp_exists
    (U64.div_spec (x := assembly.L) (y := total_denominator) total_positive)
  have quotient_bound : quotient.val ≤ 5040 := by
    rw [quotient_value, l_value]
    exact Nat.div_le_self _ _
  let converted := UScalar.hcast .I64 quotient
  have quotient_bound_int : (quotient.val : ℤ) ≤ 5040 := by exact_mod_cast quotient_bound
  have converted_value : converted.val = (quotient.val : ℤ) :=
    UScalar.hcast_inBounds_spec .I64 quotient (le_trans quotient_bound_int cast_max_bound)
  have converted_lower : 0 ≤ converted.val := by rw [converted_value]; exact Int.natCast_nonneg _
  have converted_upper : converted.val ≤ 5040 := by rw [converted_value]; exact quotient_bound_int
  have coefficient_lower : -907200000 ≤ signed_weight.val * converted.val := by
    calc
      -907200000 = (-180000 : ℤ) * 5040 := by norm_num
      _ ≤ (-180000 : ℤ) * converted.val := mul_le_mul_of_nonpos_left converted_upper (by norm_num)
      _ ≤ signed_weight.val * converted.val := mul_le_mul_of_nonneg_right signed_lower converted_lower
  have coefficient_upper : signed_weight.val * converted.val ≤ 907200000 := by
    calc
      signed_weight.val * converted.val ≤ (180000 : ℤ) * converted.val :=
        mul_le_mul_of_nonneg_right signed_upper converted_lower
      _ ≤ (180000 : ℤ) * 5040 := mul_le_mul_of_nonneg_left converted_upper (by norm_num)
      _ = 907200000 := by norm_num
  obtain ⟨coefficient, coefficient_call, coefficient_equation⟩ := spec_imp_exists
    (I64.mul_spec (x := signed_weight) (y := converted)
      (le_trans signed_min_bound (le_trans (by norm_num : (-1000000000 : ℤ) ≤ -907200000) coefficient_lower))
      (le_trans coefficient_upper (le_trans (by norm_num : (907200000 : ℤ) ≤ 1000000000) signed_max_bound)))
  have coefficient_value : coefficient.val = numerator.val * temporal.1.val * (quotient.val : ℤ) := by
    rw [coefficient_equation, weight_value, converted_value]
  have safe_lower : -1000000000 ≤ coefficient.val := by
    rw [coefficient_equation]
    exact le_trans (by norm_num : (-1000000000 : ℤ) ≤ -907200000) coefficient_lower
  have safe_upper : coefficient.val ≤ 1000000000 := by
    rw [coefficient_equation]
    exact le_trans coefficient_upper (by norm_num : (907200000 : ℤ) ≤ 1000000000)
  obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
    (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
  have exact_next : next.val = cursor.val+1 := by scalar_tac
  let word := originalWord receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
    ⟨index.val, index_bound⟩ ⟨stage.val, stage_bound⟩
  obtain ⟨scaled, scaled_call, scaled_meaning⟩ := spec_imp_exists
    (WordAdmission.scaled_word_spec word inputs.fractional_bits bits_bound)
  have temporal_call : assembly.time_weight receipt.method power stage = ok (temporal.1, temporal.2) :=
    time_call receipt.method power stage power_bound stage_bound
  unfold ReconstructionCalls.accumulate
  rw [temporal_call, bind_tc_ok]
  dsimp! only
  rw [word_call receipt mode phase component index stage mode_bound phase_bound component_bound index_bound stage_bound,
    bind_tc_ok, scaled_call, bind_tc_ok]
  cases scaled with
  | Err error => trivial
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [denominator_call, bind_tc_ok, divisible_call, bind_tc_ok]
    simp only [checked, ↓reduceIte]
    rw [weight_call, bind_tc_ok, quotient_call, bind_tc_ok]
    simp only [lift, bind_tc_ok]
    rw [coefficient_call, bind_tc_ok]
    refine branch_spec _ _ _ _
      (ReconstructionArithmetic.signed_scale_spec value coefficient safe_lower safe_upper)
      (by intro error; change True; trivial) ?_
    intro term term_value
    dsimp only
    refine branch_spec _ _ _ _ (SignedArithmetic.add_spec initial term)
      (by intro error; change True; trivial) ?_
    intro output output_value
    dsimp only
    rw [next_call, bind_tc_ok, spec_ok]
    change next.val = cursor.val+1 ∧ _
    refine ⟨exact_next, ?_⟩
    change SignedArithmetic.denote term = _ at term_value
    change SignedArithmetic.denote output = _ at output_value
    have scaled_value : (SignedArithmetic.denote value : ℚ) =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val * (2 : ℚ)^inputs.fractional_bits.val :=
      (div_eq_iff (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).1 scaled_meaning.2.1
    rw [output_value, term_value]
    push_cast
    rw [scaled_value, coefficient_value]
    push_cast
    rw [quotient_value, l_value, denominator_value,
      coefficient_rational numerator.val temporal.1.val denominator.val temporal.2.val
        denominator_positive time_denominator_positive divides]
    unfold weightedWord ReconstructionSelections.weight
    change (SignedArithmetic.denote initial : ℚ) +
      (Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val * (2 : ℚ)^inputs.fractional_bits.val) *
        (5040 * ((numerator.val : ℚ) / denominator.val) * ((temporal.1.val : ℚ) / temporal.2.val)) = _
    ring


private theorem contribution_call (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth index stage : Usize) (initial : Integer64) (cursor : Usize)
    (component_bound : component.val < 3) (index_bound : index.val < 8)
    (valid : DepthValid ⟨component.val, component_bound⟩ depth.val) :
    ReconstructionCalls.contribution receipt inputs mode phase component power depth index stage initial cursor =
      ReconstructionCalls.accumulate receipt inputs mode phase component power index stage
        (descriptor ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ depth.val).1
        (descriptor ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ depth.val).2 initial cursor := by
  by_cases zero : component = 0#usize
  · have zero_fin : (⟨component.val, component_bound⟩ : Fin 3) = 0 := by apply Fin.ext; scalar_tac
    have not_height : component ≠ 2#usize := by scalar_tac
    simp only [ReconstructionCalls.contribution, if_neg not_height, if_pos zero,
      ReconstructionDescriptors.poloidal_call index depth index_bound (valid.1 zero_fin), bind_tc_ok,
      lift, descriptor, if_pos zero_fin, dif_pos (valid.1 zero_fin)]
  · have not_zero_fin : (⟨component.val, component_bound⟩ : Fin 3) ≠ 0 := by intro h; have exact_value := congrArg Fin.val h; apply zero; scalar_tac
    by_cases one : component = 1#usize
    · have one_fin : (⟨component.val, component_bound⟩ : Fin 3) = 1 := by apply Fin.ext; scalar_tac
      have not_height : component ≠ 2#usize := by scalar_tac
      simp only [ReconstructionCalls.contribution, if_neg not_height, if_neg zero,
        ReconstructionDescriptors.transverse_call index depth index_bound (valid.2 one_fin), bind_tc_ok,
        lift, descriptor, if_neg not_zero_fin, if_pos one_fin, dif_pos (valid.2 one_fin)]
    · have height : component = 2#usize := by scalar_tac
      have not_one_fin : (⟨component.val, component_bound⟩ : Fin 3) ≠ 1 := by intro h; have exact_value := congrArg Fin.val h; apply one; scalar_tac
      simp only [ReconstructionCalls.contribution, if_pos height, descriptor, if_neg not_zero_fin, if_neg not_one_fin]

private theorem contribution_spec (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth index stage : Usize) (initial : Integer64) (cursor : Usize)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) (component_bound : component.val < 3)
    (power_bound : power.val < 3) (index_bound : index.val < 8) (stage_bound : stage.val < 3)
    (bits_bound : inputs.fractional_bits.val < 256) (cursor_bound : cursor.val < 24)
    (valid : DepthValid ⟨component.val, component_bound⟩ depth.val) :
    ReconstructionCalls.contribution receipt inputs mode phase component power depth index stage initial cursor
      ⦃ returned => StepMeaning initial cursor ((5040 : ℚ) * 2^inputs.fractional_bits.val *
        contributionValue receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
          ⟨power.val, power_bound⟩ depth.val ⟨index.val, index_bound⟩ ⟨stage.val, stage_bound⟩) returned ⦄ := by
  obtain ⟨lower, upper, positive, bound, divides⟩ :=
    descriptor_bounds ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ depth.val valid
  rw [contribution_call receipt inputs mode phase component power depth index stage initial cursor component_bound index_bound valid]
  have result := accumulate_spec receipt inputs mode phase component power index stage
    (descriptor ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ depth.val).1
    (descriptor ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ depth.val).2 initial cursor
    mode_bound phase_bound component_bound power_bound index_bound stage_bound bits_bound cursor_bound
    lower upper positive bound divides
  simpa only [weightedWord, contributionValue,
    descriptor_value ⟨component.val, component_bound⟩ ⟨index.val, index_bound⟩ depth.val valid] using result

private theorem prefix_succ (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component power : Fin 3) (depth cursor : Nat)
    (index_bound : cursor / stageCount receipt.method < 8) (stage_bound : cursor % stageCount receipt.method < 3) :
    reconstructionPrefix receipt mode phase component power depth (cursor+1) = reconstructionPrefix receipt mode phase component power depth cursor +
      contributionValue receipt mode phase component power depth
        ⟨cursor / stageCount receipt.method, index_bound⟩ ⟨cursor % stageCount receipt.method, stage_bound⟩ := by
  simp only [reconstructionPrefix, Finset.sum_range_succ, dif_pos index_bound, dif_pos stage_bound]

set_option backward.isDefEq.respectTransparency false in
/-- Exact partial sums of the actual reconstructed coefficient loop. -/
theorem loop_spec (count : Usize) (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth : Usize) (initial : Integer64) (stages start : Usize) (base : ℚ)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) (component_bound : component.val < 3)
    (power_bound : power.val < 3) (count_bound : count.val ≤ 8)
    (stages_value : stages.val = stageCount receipt.method)
    (bits_bound : inputs.fractional_bits.val < 256)
    (valid : DepthValid ⟨component.val, component_bound⟩ depth.val)
    (start_bound : start.val ≤ count.val * stages.val)
    (initial_value : (SignedArithmetic.denote initial : ℚ) = base + (5040 : ℚ) * 2^inputs.fractional_bits.val *
      reconstructionPrefix receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
        ⟨power.val, power_bound⟩ depth.val start.val) :
    ReconstructionCalls.run count receipt inputs mode phase component power depth initial stages start
      ⦃ returned => SignedArithmetic.Meaning (fun output => (SignedArithmetic.denote output : ℚ) = base +
        (5040 : ℚ) * 2^inputs.fractional_bits.val *
          reconstructionPrefix receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
            ⟨power.val, power_bound⟩ depth.val (count.val * stages.val)) returned ⦄ := by
  obtain ⟨stages_positive, stages_bound⟩ := stageCount_bounds receipt.method
  have stages_nonzero : stages.val ≠ 0 := by omega
  have product_bound : count.val * stages.val ≤ 24 := Nat.mul_le_mul count_bound (by omega : stages.val ≤ 3)
  obtain ⟨limit, limit_call, limit_value⟩ := spec_imp_exists
    (Usize.mul_spec (x := count) (y := stages) (by scalar_tac))
  unfold ReconstructionCalls.run
  apply loop.spec_decr_nat
    (measure := fun (_, cursor) => count.val * stages.val - cursor.val)
    (inv := fun (current, cursor) => cursor.val ≤ count.val * stages.val ∧
      (SignedArithmetic.denote current : ℚ) = base + (5040 : ℚ) * 2^inputs.fractional_bits.val *
        reconstructionPrefix receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
          ⟨power.val, power_bound⟩ depth.val cursor.val)
    (post := fun returned => SignedArithmetic.Meaning (fun output => (SignedArithmetic.denote output : ℚ) = base +
      (5040 : ℚ) * 2^inputs.fractional_bits.val *
        reconstructionPrefix receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
          ⟨power.val, power_bound⟩ depth.val (count.val * stages.val)) returned)
    (body := fun (current, cursor) => ReconstructionCalls.body count receipt inputs mode phase component power depth stages current cursor)
    (x := (initial, start))
  · rintro ⟨current, cursor⟩ ⟨within, current_value⟩
    dsimp only
    unfold ReconstructionCalls.body
    rw [limit_call, bind_tc_ok]
    by_cases active : cursor.val < count.val * stages.val
    · have active' : cursor < limit := by scalar_tac
      obtain ⟨index, index_call, index_value⟩ := spec_imp_exists (Usize.div_spec (x := cursor) (y := stages) stages_nonzero)
      obtain ⟨stage, stage_call, stage_value⟩ := spec_imp_exists (Usize.rem_spec (x := cursor) (y := stages) stages_nonzero)
      have index_inside : index.val < count.val := by
        rw [index_value]
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < stages.val)).2 active
      have index_bound : index.val < 8 := by omega
      have stage_inside : stage.val < stages.val := by rw [stage_value]; exact Nat.mod_lt _ (by omega)
      have stage_bound : stage.val < 3 := by omega
      have exact_index : index.val = cursor.val / stageCount receipt.method := by rw [index_value, stages_value]
      have exact_stage : stage.val = cursor.val % stageCount receipt.method := by rw [stage_value, stages_value]
      have index_prefix_bound : cursor.val / stageCount receipt.method < 8 := by omega
      have stage_prefix_bound : cursor.val % stageCount receipt.method < 3 := by omega
      obtain ⟨returned, called, meaning⟩ := spec_imp_exists
        (contribution_spec receipt inputs mode phase component power depth index stage current cursor
          mode_bound phase_bound component_bound power_bound index_bound stage_bound bits_bound (by omega) valid)
      rw [if_pos active', index_call, bind_tc_ok, stage_call, bind_tc_ok, called, spec_ok]
      cases returned with
      | done reply =>
        cases reply with
        | Err _ => trivial
        | Ok output => exact False.elim meaning
      | cont state =>
        rcases state with ⟨output, next⟩
        rcases meaning with ⟨next_value, output_value⟩
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [output_value, current_value, next_value,
          prefix_succ receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
            ⟨power.val, power_bound⟩ depth.val cursor.val index_prefix_bound stage_prefix_bound]
        simp only [exact_index, exact_stage]
        ring
    · have inactive : ¬cursor < limit := by scalar_tac
      have complete : cursor.val = count.val * stages.val := by omega
      rw [if_neg inactive, spec_ok]
      change (SignedArithmetic.denote current : ℚ) = _
      simpa only [complete] using current_value
  · exact ⟨start_bound, initial_value⟩

private theorem method_stages_spec (method : Method) :
    Method.stages method ⦃ output => output.val+1 = stageCount method ⦄ := by
  by_cases euler : method = .BackwardEuler
  · have called : Method.stages method = ok 1#usize := by rw [euler]; rfl
    rw [called, spec_ok]
    simpa only [euler, stageCount] using (show (1#usize : Usize).val+1 = 2 by decide)
  · have radau : method = .RadauIIA := by cases method <;> simp_all
    have called : Method.stages method = ok 2#usize := by rw [radau]; rfl
    rw [called, spec_ok]
    simpa only [radau, stageCount] using (show (2#usize : Usize).val+1 = 3 by decide)

set_option backward.isDefEq.respectTransparency false in
/-- Total actual-call reconstruction equation, directly in original rational words. -/
theorem reconstruct_spec (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth : Usize)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) (component_bound : component.val < 3)
    (power_bound : power.val < 3) (poloidal_bound : receipt.operator.order.poloidal.val ≤ 8)
    (transverse_bound : receipt.operator.order.transverse.val ≤ 8)
    (bits_bound : inputs.fractional_bits.val < 256)
    (valid : DepthValid ⟨component.val, component_bound⟩ depth.val) :
    assembly.reconstruct receipt inputs mode phase component power depth ⦃ returned =>
      SignedArithmetic.Meaning (fun output => (SignedArithmetic.denote output : ℚ) =
        (5040 : ℚ) * 2^inputs.fractional_bits.val *
          reconstructionValue receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
            ⟨power.val, power_bound⟩ depth.val) returned ⦄ := by
  obtain ⟨method_stages, method_call, method_value⟩ := spec_imp_exists (method_stages_spec receipt.method)
  obtain ⟨positive, bounded⟩ := stageCount_bounds receipt.method
  obtain ⟨stages, stages_call, stages_equation⟩ := spec_imp_exists
    (Usize.add_spec (x := method_stages) (y := 1#usize) (by scalar_tac))
  have stages_value : stages.val = stageCount receipt.method := by scalar_tac
  unfold assembly.reconstruct
  by_cases zero : component = 0#usize
  · have zero_fin : (⟨component.val, component_bound⟩ : Fin 3) = 0 := by apply Fin.ext; scalar_tac
    rw [if_pos zero, method_call, bind_tc_ok, stages_call, bind_tc_ok, ReconstructionCalls.poloidal_loop]
    have result := loop_spec receipt.operator.order.poloidal receipt inputs mode phase component power depth
      (arithmetic.Integer.ZERO 64#usize) stages 0#usize 0
      mode_bound phase_bound component_bound power_bound poloidal_bound stages_value bits_bound valid (by scalar_tac)
      (by simp [SignedArithmetic.zero_value, reconstructionPrefix])
    simpa only [reconstructionValue, shapeCount, if_pos zero_fin, zero_add, stages_value] using result
  · have not_zero_fin : (⟨component.val, component_bound⟩ : Fin 3) ≠ 0 := by intro h; have exact_value := congrArg Fin.val h; apply zero; scalar_tac
    rw [if_neg zero]
    by_cases one : component = 1#usize
    · have one_fin : (⟨component.val, component_bound⟩ : Fin 3) = 1 := by apply Fin.ext; scalar_tac
      rw [if_pos one, method_call, bind_tc_ok, stages_call, bind_tc_ok, ReconstructionCalls.transverse_loop]
      have result := loop_spec receipt.operator.order.transverse receipt inputs mode phase component power depth
        (arithmetic.Integer.ZERO 64#usize) stages 0#usize 0
        mode_bound phase_bound component_bound power_bound transverse_bound stages_value bits_bound valid (by scalar_tac)
        (by simp [SignedArithmetic.zero_value, reconstructionPrefix])
      simpa only [reconstructionValue, shapeCount, if_neg not_zero_fin, if_pos one_fin, zero_add, stages_value] using result
    · have not_one_fin : (⟨component.val, component_bound⟩ : Fin 3) ≠ 1 := by intro h; have exact_value := congrArg Fin.val h; apply one; scalar_tac
      rw [if_neg one, method_call, bind_tc_ok, stages_call, bind_tc_ok, ReconstructionCalls.height_loop]
      have result := loop_spec 1#usize receipt inputs mode phase component power depth
        (arithmetic.Integer.ZERO 64#usize) stages 0#usize 0
        mode_bound phase_bound component_bound power_bound (by decide) stages_value bits_bound valid (by scalar_tac)
        (by simp [SignedArithmetic.zero_value, reconstructionPrefix])
      simpa only [reconstructionValue, shapeCount, if_neg not_zero_fin, if_neg not_one_fin, zero_add, stages_value] using result

/-- The returned integer has both its exact integer equation and the original
rational-word coefficient after division by 5040 times the common dyadic scale. -/
theorem reconstruct_successful (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth : Usize) (output : Integer64)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2) (component_bound : component.val < 3)
    (power_bound : power.val < 3) (poloidal_bound : receipt.operator.order.poloidal.val ≤ 8)
    (transverse_bound : receipt.operator.order.transverse.val ≤ 8)
    (bits_bound : inputs.fractional_bits.val < 256)
    (valid : DepthValid ⟨component.val, component_bound⟩ depth.val)
    (called : assembly.reconstruct receipt inputs mode phase component power depth = ok (.Ok output)) :
    SignedArithmetic.denote output = reconstructionIntegerValue receipt inputs
        ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩ ⟨power.val, power_bound⟩ depth.val ∧
      (SignedArithmetic.denote output : ℚ) / ((5040 : ℚ) * 2^inputs.fractional_bits.val) =
        reconstructionValue receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
          ⟨power.val, power_bound⟩ depth.val := by
  have result := reconstruct_spec receipt inputs mode phase component power depth
    mode_bound phase_bound component_bound power_bound poloidal_bound transverse_bound bits_bound valid
  have exact_value : (SignedArithmetic.denote output : ℚ) = (5040 : ℚ) * 2^inputs.fractional_bits.val *
      reconstructionValue receipt ⟨mode.val, mode_bound⟩ ⟨phase.val, phase_bound⟩ ⟨component.val, component_bound⟩
        ⟨power.val, power_bound⟩ depth.val := by
    simpa only [called, spec_ok, SignedArithmetic.Meaning] using result
  constructor
  · unfold reconstructionIntegerValue
    rw [← exact_value, Int.floor_intCast]
  · apply (div_eq_iff (by positivity : (5040 : ℚ) * 2^inputs.fractional_bits.val ≠ 0)).2
    rw [exact_value]
    ring

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionAssembly
