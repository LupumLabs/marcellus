import Navier.FreeSurfaceResponseResidualSource.FunsParts.ReferenceClock
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic

/-! Exact indexed reads and signed moment products of the actual source calls.
These statements concern arbitrary stored workspace integers. Their residual
meaning and triangular traversal belong to the owner invariant. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.MomentContraction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual

def spatialSize (channel : Usize) : Nat :=
  if channel = 0#usize then 12 else if channel = 1#usize then 10 else 1

def coefficientCount (channel : Usize) : Nat := 3 * spatialSize channel

private def readAt {α : Type} {N : Usize} (words : Array α N) (index : Fin N.val) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

private theorem readAt_call {α : Type} {N : Usize} (words : Array α N) (index : Usize)
    (bound : index.val < N.val) :
    Array.index_usize words index = ok (readAt words ⟨index.val, bound⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using bound))
  have exact_value : value = readAt words ⟨index.val, bound⟩ := same
  simpa only [exact_value] using called

def coefficient (workspace : Workspace) (channel : Usize)
    (index : Fin (coefficientCount channel)) : arithmetic.Integer 64#usize :=
  if zero : channel = 0#usize then
    have bound : index.val < 36 := by simpa only [coefficientCount, spatialSize, if_pos zero] using index.isLt
    let row := readAt workspace.fp ⟨index.val / 12, by change index.val / 12 < 3; omega⟩
    readAt row ⟨index.val % 12, by change index.val % 12 < 12; omega⟩
  else if one : channel = 1#usize then
    have bound : index.val < 30 := by
      simpa only [coefficientCount, spatialSize, if_neg zero, if_pos one] using index.isLt
    let row := readAt workspace.ft ⟨index.val / 10, by change index.val / 10 < 3; omega⟩
    readAt row ⟨index.val % 10, by change index.val % 10 < 10; omega⟩
  else
    readAt workspace.kappa ⟨index.val, by
      have bound : index.val < 3 := by
        simpa only [coefficientCount, spatialSize, if_neg zero, if_neg one] using index.isLt
      simpa only [show (3#usize : Usize).val = 3 from rfl] using bound⟩

theorem spatialSize_bounds (channel : Usize) : 0 < spatialSize channel ∧ spatialSize channel ≤ 12 := by
  unfold spatialSize
  split_ifs <;> decide

set_option backward.isDefEq.respectTransparency false in
theorem residual_coefficient_call (workspace : Workspace) (channel index : Usize)
    (_channel_bound : channel.val < 3) (bound : index.val < coefficientCount channel) :
    residual_coefficient workspace channel index = ok (coefficient workspace channel ⟨index.val, bound⟩) := by
  unfold residual_coefficient
  by_cases zero : channel = 0#usize
  · have within : index.val < 36 := by simpa only [coefficientCount, spatialSize, if_pos zero] using bound
    obtain ⟨row_index, divided, row_value⟩ := spec_imp_exists (Usize.div_spec index (y := 12#usize) (by decide))
    obtain ⟨power_index, remainder, power_value⟩ := spec_imp_exists (Usize.rem_spec index (y := 12#usize) (by decide))
    have row_eq : row_index.val = index.val / 12 := by simpa using row_value
    have power_eq : power_index.val = index.val % 12 := by simpa using power_value
    have row_bound : row_index.val < (3#usize : Usize).val := by scalar_tac
    have power_bound : power_index.val < (12#usize : Usize).val := by scalar_tac
    have row_read := readAt_call workspace.fp row_index row_bound
    rw [if_pos zero, divided, bind_tc_ok, remainder, bind_tc_ok, row_read, bind_tc_ok]
    rw [readAt_call _ power_index power_bound, bind_tc_ok, SignedArithmetic.clone_spec]
    congr 1
    simp only [coefficient, dif_pos zero, row_eq, power_eq]
  · rw [if_neg zero]
    by_cases one : channel = 1#usize
    · have within : index.val < 30 := by
        simpa only [coefficientCount, spatialSize, if_neg zero, if_pos one] using bound
      obtain ⟨row_index, divided, row_value⟩ := spec_imp_exists (Usize.div_spec index (y := 10#usize) (by decide))
      obtain ⟨power_index, remainder, power_value⟩ := spec_imp_exists (Usize.rem_spec index (y := 10#usize) (by decide))
      have row_eq : row_index.val = index.val / 10 := by simpa using row_value
      have power_eq : power_index.val = index.val % 10 := by simpa using power_value
      have row_bound : row_index.val < (3#usize : Usize).val := by scalar_tac
      have power_bound : power_index.val < (10#usize : Usize).val := by scalar_tac
      have row_read := readAt_call workspace.ft row_index row_bound
      rw [if_pos one, divided, bind_tc_ok, remainder, bind_tc_ok, row_read, bind_tc_ok]
      rw [readAt_call _ power_index power_bound, bind_tc_ok, SignedArithmetic.clone_spec]
      congr 1
      simp only [coefficient, dif_neg zero, dif_pos one, row_eq, power_eq]
    · have within : index.val < (3#usize : Usize).val := by
        simpa only [coefficientCount, spatialSize, if_neg zero, if_neg one,
          show (3#usize : Usize).val = 3 from rfl] using bound
      rw [if_neg one, readAt_call _ index within, bind_tc_ok, SignedArithmetic.clone_spec]
      congr 1
      simp only [coefficient, dif_neg zero, dif_neg one]

theorem residual_coefficient_spec (workspace : Workspace) (channel index : Usize)
    (channel_bound : channel.val < 3) (bound : index.val < coefficientCount channel) :
    residual_coefficient workspace channel index
      ⦃ output => output = coefficient workspace channel ⟨index.val, bound⟩ ⦄ := by
  rw [residual_coefficient_call workspace channel index channel_bound bound, spec_ok]

def pairDenominator (channel first second : Usize) : Nat :=
  (first.val / spatialSize channel + second.val / spatialSize channel + 1) *
    (first.val % spatialSize channel + second.val % spatialSize channel + 1)

def pairWeight (channel first second : Usize) : Nat :=
  (321253732800 / pairDenominator channel first second) * if first = second then 1 else 2

theorem pairDenominator_bounds (channel first second : Usize)
    (first_bound : first.val < coefficientCount channel)
    (second_bound : second.val < coefficientCount channel) :
    0 < pairDenominator channel first second ∧ pairDenominator channel first second ≤ 115 := by
  obtain ⟨positive, width⟩ := spatialSize_bounds channel
  have first_time : first.val / spatialSize channel < 3 := by
    apply (Nat.div_lt_iff_lt_mul positive).2
    simpa only [coefficientCount, Nat.mul_comm] using first_bound
  have second_time : second.val / spatialSize channel < 3 := by
    apply (Nat.div_lt_iff_lt_mul positive).2
    simpa only [coefficientCount, Nat.mul_comm] using second_bound
  have first_power := Nat.mod_lt first.val positive
  have second_power := Nat.mod_lt second.val positive
  unfold pairDenominator
  constructor
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · calc
      _ ≤ 5 * 23 := Nat.mul_le_mul (by omega) (by omega)
      _ = 115 := rfl

def PairMeaning (workspace : Workspace) (channel first second : Usize)
    (first_bound : first.val < coefficientCount channel)
    (second_bound : second.val < coefficientCount channel)
    (returned : core.result.Result (arithmetic.Integer 128#usize) arithmetic.Capacity) : Prop :=
  SignedArithmetic.Meaning (fun output => pairDenominator channel first second ∣ 321253732800 ∧
    SignedArithmetic.denote output = (pairWeight channel first second : ℤ) *
      SignedArithmetic.denote (coefficient workspace channel ⟨first.val, first_bound⟩) *
      SignedArithmetic.denote (coefficient workspace channel ⟨second.val, second_bound⟩)) returned

set_option backward.isDefEq.respectTransparency false in
theorem contract_pair_spec (workspace : Workspace) (channel first second : Usize)
    (channel_bound : channel.val < 3)
    (first_bound : first.val < coefficientCount channel)
    (second_bound : second.val < coefficientCount channel) :
    contract_pair workspace channel first second
      ⦃ returned => PairMeaning workspace channel first second first_bound second_bound returned ⦄ := by
  let spatial : Usize := if channel = 0#usize then 12#usize else if channel = 1#usize then 10#usize else 1#usize
  have spatial_value : spatial.val = spatialSize channel := by
    unfold spatial spatialSize
    split_ifs <;> rfl
  have spatial_call : (if channel = 0#usize then ok 12#usize else
      if channel = 1#usize then ok 10#usize else ok 1#usize) = ok spatial := by
    unfold spatial
    split_ifs <;> rfl
  obtain ⟨positive, width_bound⟩ := spatialSize_bounds channel
  have spatial_nonzero : spatial.val ≠ 0 := by omega
  obtain ⟨time_first, divide_first, time_first_value⟩ := spec_imp_exists (Usize.div_spec first (y := spatial) spatial_nonzero)
  obtain ⟨time_second, divide_second, time_second_value⟩ := spec_imp_exists (Usize.div_spec second (y := spatial) spatial_nonzero)
  obtain ⟨power_first, rem_first, power_first_value⟩ := spec_imp_exists (Usize.rem_spec first (y := spatial) spatial_nonzero)
  obtain ⟨power_second, rem_second, power_second_value⟩ := spec_imp_exists (Usize.rem_spec second (y := spatial) spatial_nonzero)
  have first_time : time_first.val < 3 := by
    rw [time_first_value, spatial_value]
    apply (Nat.div_lt_iff_lt_mul positive).2
    simpa only [coefficientCount, Nat.mul_comm] using first_bound
  have second_time : time_second.val < 3 := by
    rw [time_second_value, spatial_value]
    apply (Nat.div_lt_iff_lt_mul positive).2
    simpa only [coefficientCount, Nat.mul_comm] using second_bound
  have first_power : power_first.val < spatialSize channel := by
    rw [power_first_value, spatial_value]
    exact Nat.mod_lt _ positive
  have second_power : power_second.val < spatialSize channel := by
    rw [power_second_value, spatial_value]
    exact Nat.mod_lt _ positive
  obtain ⟨time_sum, time_sum_call, time_sum_value⟩ := spec_imp_exists
    (Usize.add_spec (x := time_first) (y := time_second) (by scalar_tac))
  obtain ⟨time_den, time_den_call, time_den_value⟩ := spec_imp_exists
    (Usize.add_spec (x := time_sum) (y := 1#usize) (by scalar_tac))
  obtain ⟨power_sum, power_sum_call, power_sum_value⟩ := spec_imp_exists
    (Usize.add_spec (x := power_first) (y := power_second) (by scalar_tac))
  obtain ⟨power_den, power_den_call, power_den_value⟩ := spec_imp_exists
    (Usize.add_spec (x := power_sum) (y := 1#usize) (by scalar_tac))
  have time_bound : time_den.val ≤ 5 := by scalar_tac
  have power_bound : power_den.val ≤ 23 := by scalar_tac
  obtain ⟨den, den_call, den_value⟩ := spec_imp_exists
    (Usize.mul_spec (x := time_den) (y := power_den) (by scalar_tac))
  have exact_den : den.val = pairDenominator channel first second := by
    simp only [pairDenominator, den_value, time_den_value, time_sum_value,
      power_den_value, power_sum_value, time_first_value, time_second_value,
      power_first_value, power_second_value, spatial_value,
      show (1#usize : Usize).val = 1 from rfl]
  obtain ⟨den_positive, den_bound⟩ := pairDenominator_bounds channel first second first_bound second_bound
  have cast_den : (UScalar.cast .U64 den).val = den.val := by
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U64 den (by scalar_tac)
  let denominator := UScalar.cast .U64 den
  have denominator_value : denominator.val = pairDenominator channel first second := by
    exact cast_den.trans exact_den
  have moment_value : assembly.MOMENT.val = 321253732800 := by
    rw [assembly.MOMENT]
    rfl
  obtain ⟨divisible, divisibility_call, divisible_value⟩ := spec_imp_exists
    (core.num.U64.is_multiple_of.spec assembly.MOMENT denominator)
  unfold contract_pair
  rw [spatial_call, bind_tc_ok, divide_first, bind_tc_ok, divide_second, bind_tc_ok,
    time_sum_call, bind_tc_ok, time_den_call, bind_tc_ok, rem_first, bind_tc_ok,
    rem_second, bind_tc_ok, power_sum_call, bind_tc_ok, power_den_call, bind_tc_ok,
    den_call, bind_tc_ok]
  simp only [lift, bind_tc_ok]
  rw [divisibility_call, bind_tc_ok]
  cases divisible with
  | false => trivial
  | true =>
    have divides : pairDenominator channel first second ∣ 321253732800 := by
      have checked : assembly.MOMENT.val % denominator.val = 0 := Eq.mp divisible_value rfl
      have remainder : 321253732800 % pairDenominator channel first second = 0 := by
        simpa only [moment_value, denominator_value] using checked
      exact Nat.dvd_of_mod_eq_zero remainder
    have denominator_nonzero : denominator.val ≠ 0 := by omega
    obtain ⟨quotient, quotient_call, quotient_value⟩ := spec_imp_exists
      (U64.div_spec assembly.MOMENT (y := denominator) denominator_nonzero)
    dsimp only [denominator] at quotient_call
    have quotient_bound : quotient.val ≤ 321253732800 := by
      rw [quotient_value]
      simpa only [moment_value] using Nat.div_le_self assembly.MOMENT.val denominator.val
    let multiplicity : U64 := if first = second then 1#u64 else 2#u64
    have multiplicity_call : (if first = second then ok 1#u64 else ok 2#u64) = ok multiplicity := by
      unfold multiplicity
      split_ifs <;> rfl
    have multiplicity_value : multiplicity.val = if first = second then 1 else 2 := by
      unfold multiplicity
      split_ifs <;> rfl
    have multiplicity_bound : multiplicity.val ≤ 2 := by rw [multiplicity_value]; split_ifs <;> decide
    obtain ⟨weight, weight_call, weight_value⟩ := spec_imp_exists
      (U64.mul_spec (x := quotient) (y := multiplicity) (by scalar_tac))
    have exact_weight : weight.val = pairWeight channel first second := by
      simp only [weight_value, quotient_value, moment_value, denominator_value,
        multiplicity_value, pairWeight]
    simp only [↓reduceIte, quotient_call, bind_tc_ok, multiplicity_call, weight_call]
    rw [residual_coefficient_call workspace channel first channel_bound first_bound, bind_tc_ok,
      residual_coefficient_call workspace channel second channel_bound second_bound, bind_tc_ok]
    obtain ⟨product, product_call, product_value⟩ := spec_imp_exists
      (SignedArithmetic.multiply_spec 128#usize
        (coefficient workspace channel ⟨first.val, first_bound⟩)
        (coefficient workspace channel ⟨second.val, second_bound⟩))
    rw [product_call, bind_tc_ok]
    cases product with
    | Err _ => trivial
    | Ok product =>
      change arithmetic.Integer.scale_word product weight ⦃ _ ⦄
      obtain ⟨result, scaled, equation⟩ := spec_imp_exists (SignedArithmetic.scale_word_spec product weight)
      rw [scaled, spec_ok]
      cases result with
      | Err _ => trivial
      | Ok output =>
        refine ⟨divides, ?_⟩
        rw [equation, exact_weight, product_value]
        ring

theorem contract_pair_successful (workspace : Workspace) (channel first second : Usize)
    (channel_bound : channel.val < 3)
    (first_bound : first.val < coefficientCount channel)
    (second_bound : second.val < coefficientCount channel) (output : arithmetic.Integer 128#usize)
    (called : contract_pair workspace channel first second = ok (.Ok output)) :
    pairDenominator channel first second ∣ 321253732800 ∧
      SignedArithmetic.denote output = (pairWeight channel first second : ℤ) *
        SignedArithmetic.denote (coefficient workspace channel ⟨first.val, first_bound⟩) *
        SignedArithmetic.denote (coefficient workspace channel ⟨second.val, second_bound⟩) := by
  have result := contract_pair_spec workspace channel first second channel_bound first_bound second_bound
  simpa only [called, spec_ok, PairMeaning, SignedArithmetic.Meaning] using result

end Navier.FreeSurfaceResponseResidualSource.MomentContraction
