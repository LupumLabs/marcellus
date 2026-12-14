import Navier.Endpoint.NativeDivision

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.Endpoint.Uniformization.NativeDivisionRegressions

private def pair (low high : Std.U64) : reference.Register 2#usize :=
  ⟨⟨[low, high], by simp⟩⟩

private theorem pair_value (low high : Std.U64) :
    denote (pair low high) = low.val + high.val * radix := by
  simp [denote, pair, value_succ, value_zero]

theorem zero_width_refused (register : reference.Register 0#usize) :
    reference.NonZeroRegister.new register = ok none := by
  obtain ⟨result, actual, correct⟩ := spec_imp_exists (nonzero_new_spec register)
  have zero : denote register = 0 := value_zero _
  simpa [zero] using actual.trans (congrArg ok correct)

theorem cross_limb_quotient :
    ∃ returned, reference.Register.div_rem (pair 3#u64 1#u64) (pair 2#u64 0#u64) = ok returned ∧
      denote returned.quotient = 2 ^ 63 + 1 ∧ denote returned.remainder = 1 := by
  have positive : 0 < denote (pair 2#u64 0#u64) := by norm_num [pair_value]
  obtain ⟨returned, actual, equation, reduced⟩ :=
    div_rem_ordinary (pair 3#u64 1#u64) (pair 2#u64 0#u64) positive
  have floor := native_floor (pair 3#u64 1#u64) (pair 2#u64 0#u64) positive returned actual
  norm_num [pair_value, radix] at floor equation reduced ⊢
  have rounded : ⌊(18446744073709551619 : ℚ) / 2⌋₊ = 9223372036854775809 := by decide +kernel
  rw [rounded] at floor
  exact ⟨returned, actual, floor.symm, by omega⟩

theorem cross_limb_ceiling (returned : reference.Division 2#usize)
    (actual : reference.Register.div_rem (pair 3#u64 1#u64) (pair 2#u64 0#u64) = ok returned) :
    denote returned.quotient + (if denote returned.remainder = 0 then 0 else 1) = 2 ^ 63 + 2 := by
  have ceiling := native_ceiling (pair 3#u64 1#u64) (pair 2#u64 0#u64)
    (by norm_num [pair_value]) returned actual
  norm_num [pair_value, radix] at ceiling ⊢
  have rounded : ⌈(18446744073709551619 : ℚ) / 2⌉₊ = 9223372036854775810 := by decide +kernel
  simpa only [rounded] using ceiling.symm

theorem carried_shift :
    ∃ returned, reference.Register.shift_in (pair 0#u64 9223372036854775808#u64) true = ok returned ∧
      returned.1 = true ∧ denote returned.2 = 1 := by
  obtain ⟨⟨carry, result⟩, actual, equation⟩ := spec_imp_exists
    (shift_spec (pair 0#u64 9223372036854775808#u64) true)
  dsimp only at equation
  have bounded := denote_bound result
  norm_num [pair_value, radix] at equation bounded
  cases carry
  · norm_num at equation
    omega
  · norm_num at equation
    exact ⟨(true, result), actual, rfl, by dsimp only; omega⟩

end Navier.Endpoint.Uniformization.NativeDivisionRegressions

/-- info: 'Navier.Endpoint.Uniformization.NativeDivisionRegressions.zero_width_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.NativeDivisionRegressions.zero_width_refused

/-- info: 'Navier.Endpoint.Uniformization.NativeDivisionRegressions.cross_limb_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.NativeDivisionRegressions.cross_limb_quotient

/-- info: 'Navier.Endpoint.Uniformization.NativeDivisionRegressions.cross_limb_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.NativeDivisionRegressions.cross_limb_ceiling

/-- info: 'Navier.Endpoint.Uniformization.NativeDivisionRegressions.carried_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.NativeDivisionRegressions.carried_shift
