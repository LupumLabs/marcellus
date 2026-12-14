import Navier.PeriodicPatchTractionSource.Funs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact admitted calls of the retained patch Q64 long division. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace NavierPeriodicPatchTractionSource

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::geometry::Ratio}::dyadic]: loop body 0:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 186:8-198:5
    Visibility: public -/
@[rust_loop_body]
def cartesian.stokes3.stress.patch.geometry.Ratio.dyadic_loop.body
  (i : Std.U128) (remainder : Std.U128) (word : Std.U64) (bit : Std.I32) :
  Result (ControlFlow (Std.U128 × Std.U64 × Std.I32) (core.result.Result
    Std.U64 cartesian.stokes3.stress.patch.PatchTraction3Error))
  := do
  if bit < 64#i32
  then
    let o ← lift (U128.checked_mul remainder 2#u128)
    let r ←
      core.option.Option.ok_or o
        cartesian.stokes3.stress.patch.PatchTraction3Error.Capacity
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let word1 ← word <<< 1#i32
      let (remainder1, word2) ←
        if val >= i
        then
          do
          let remainder2 ← val - i
          let word3 ← lift (word1 ||| 1#u64)
          ok (remainder2, word3)
        else ok (val, word1)
      let bit1 ← bit + 1#i32
      ok (cont (remainder1, word2, bit1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U64 (core.convert.FromSame
          cartesian.stokes3.stress.patch.PatchTraction3Error) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok word))

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::geometry::Ratio}::dyadic]: loop 0:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 186:8-198:5
    Visibility: public -/
@[rust_loop]
def cartesian.stokes3.stress.patch.geometry.Ratio.dyadic_loop
  (i : Std.U128) (remainder : Std.U128) (word : Std.U64) (bit : Std.I32) :
  Result (core.result.Result Std.U64
    cartesian.stokes3.stress.patch.PatchTraction3Error)
  := do
  loop
    (fun (remainder1, word1, bit1) =>
      cartesian.stokes3.stress.patch.geometry.Ratio.dyadic_loop.body i
      remainder1 word1 bit1)
    (remainder, word, bit)

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::geometry::Ratio}::dyadic]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 182:4-198:5
    Visibility: public -/
@[reducible]
def cartesian.stokes3.stress.patch.geometry.Ratio.dyadic
  (self : cartesian.stokes3.stress.patch.geometry.Ratio) :
  Result (core.result.Result Std.U64
    cartesian.stokes3.stress.patch.PatchTraction3Error)
  := do
  cartesian.stokes3.stress.patch.geometry.Ratio.dyadic_loop self.d self.n 0#u64
    0#i32

end NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.RatioDyadic

open NavierPeriodicPatchTractionSource
open NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry (Ratio)

set_option autoImplicit false

private theorem checked_double (input : U128) (small : input.val < 2 ^ 118) :
    ∃ output, U128.checked_mul input 2#u128 = some output ∧
      output.val = input.val * 2 := by
  have spec := U128.checked_mul_bv_spec input 2#u128
  cases called : U128.checked_mul input 2#u128 with
  | none =>
    rw [called] at spec
    change U128.max < input.val * 2 at spec
    have capacity : 2 ^ 119 ≤ U128.max := by norm_num [U128.max, U128.size, U128.numBits]
    omega
  | some output =>
    rw [called] at spec
    exact ⟨output, rfl, spec.2.1⟩

private theorem word_shift (word : U64) (fit : word.val * 2 < 2 ^ 64) :
    ∃ output, (word <<< 1#i32) = ok output ∧ output.val = word.val * 2 := by
  obtain ⟨output, called, value, _⟩ :=
    spec_imp_exists (U64.ShiftLeft_IScalar_spec word 1#i32 (by decide) (by decide))
  have capacity : word.val * 2 < U64.size := by
    rwa [show U64.size = 2 ^ 64 by norm_num [U64.size_eq]]
  refine ⟨output, called, ?_⟩
  simpa only [Nat.shiftLeft_eq, show (1#i32).toNat = 1 from rfl, pow_one,
    Nat.mod_eq_of_lt capacity] using value

private theorem word_set (word shifted : U64) (value : shifted.val = word.val * 2) :
    (shifted ||| 1#u64).val = word.val * 2 + 1 := by
  rw [UScalar.val_or, value]
  change word.val * 2 ||| 1 = word.val * 2 + 1
  simpa only [pow_one, Nat.mul_comm, Nat.add_comm] using
    (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) word.val).symm

private theorem remainder_spec (ratio : Ratio) (reduced : ratio.n.val < ratio.d.val)
    (bounded : ratio.d.val ≤ 2 ^ 118) :
    Ratio.dyadic ratio ⦃ result =>
      match result with
      | .Ok output => ∃ r : Nat, 2 ^ 64 * ratio.n.val = output.val * ratio.d.val + r ∧
          r < ratio.d.val
      | .Err _ => False ⦄ := by
  unfold Ratio.dyadic Ratio.dyadic_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, bit) => 64 - bit.val.toNat)
    (inv := fun (remainder, word, bit) =>
      0 ≤ bit.val ∧ bit.val.toNat ≤ 64 ∧ remainder.val < ratio.d.val ∧
        word.val < 2 ^ bit.val.toNat ∧
        2 ^ bit.val.toNat * ratio.n.val = word.val * ratio.d.val + remainder.val)
    (body := fun (r, word, bit) => Ratio.dyadic_loop.body ratio.d r word bit)
    (x := (ratio.n, 0#u64, 0#i32))
  · rintro ⟨remainder, word, bit⟩ ⟨bitNonneg, bitBound, remBound, wordBound, equation⟩
    dsimp only
    by_cases unfinished : bit < 64#i32
    · have bitSmall : bit.val.toNat < 64 := by scalar_tac
      have nextBound : bit.val.toNat + 1 ≤ 64 := by omega
      have prefixFit : 2 ^ (bit.val.toNat + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) nextBound
      have doubleFit : word.val * 2 < 2 ^ (bit.val.toNat + 1) := by rw [pow_succ]; omega
      obtain ⟨doubled, doubleCall, doubleValue⟩ :=
        checked_double remainder (lt_of_lt_of_le remBound bounded)
      obtain ⟨shifted, shiftCall, shiftValue⟩ := word_shift word (doubleFit.trans_le prefixFit)
      obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
        (I32.add_spec (x := bit) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      have nextNonneg : 0 ≤ next.val := by scalar_tac
      have nextIndex : next.val.toNat = bit.val.toNat + 1 := by scalar_tac
      have nextBitBound : next.val.toNat ≤ 64 := nextIndex.symm ▸ nextBound
      have nextMeasure : 64 - next.val.toNat < 64 - bit.val.toNat := by omega
      have doubledEquation : 2 ^ (bit.val.toNat + 1) * ratio.n.val =
          (word.val * 2) * ratio.d.val + doubled.val := by
        rw [pow_succ, mul_right_comm (2 ^ bit.val.toNat) 2 ratio.n.val, equation, doubleValue]
        ring
      unfold Ratio.dyadic_loop.body
      simp only [if_pos unfinished, doubleCall, lift, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, shiftCall]
      by_cases one : ratio.d ≤ doubled
      · have enough : ratio.d.val ≤ doubled.val := UScalar.le_equiv _ _ |>.mp one
        obtain ⟨rest, restCall, restValue⟩ := spec_imp_exists (U128.sub_spec enough)
        have restSum : rest.val + ratio.d.val = doubled.val := by
          rw [restValue.1, Nat.sub_add_cancel enough]
        have nextRestBound : rest.val < ratio.d.val := by omega
        have setValue := word_set word shifted shiftValue
        have nextWordBound : (shifted ||| 1#u64).val < 2 ^ (bit.val.toNat + 1) := by
          rw [setValue, pow_succ]
          omega
        have nextEquation : 2 ^ next.val.toNat * ratio.n.val =
            (shifted ||| 1#u64).val * ratio.d.val + rest.val := by
          rw [nextIndex, setValue, doubledEquation, ← restSum, add_mul, one_mul]
          ac_rfl
        simp only [if_pos one, restCall, bind_tc_ok, nextCall]
        exact ⟨⟨nextNonneg, nextBitBound, nextRestBound, nextIndex.symm ▸ nextWordBound,
          nextEquation⟩, nextMeasure⟩
      · have nextRestBound : doubled.val < ratio.d.val := by
          simpa only [UScalar.le_equiv, not_le] using one
        have nextWordBound : shifted.val < 2 ^ next.val.toNat := by
          simpa only [nextIndex, shiftValue] using doubleFit
        have nextEquation : 2 ^ next.val.toNat * ratio.n.val =
            shifted.val * ratio.d.val + doubled.val := by
          simpa only [nextIndex, shiftValue] using doubledEquation
        simp only [if_neg one, bind_tc_ok, nextCall]
        exact ⟨⟨nextNonneg, nextBitBound, nextRestBound, nextWordBound, nextEquation⟩, nextMeasure⟩
    · have finished : bit.val.toNat = 64 := by scalar_tac
      simp only [Ratio.dyadic_loop.body, if_neg unfinished, spec_ok]
      exact ⟨remainder.val, by simpa only [finished] using equation, remBound⟩
  · exact ⟨by decide, by decide, reduced, by decide, by simp⟩

/-- The retained root returns the Q64 floor and a one-unit phase enclosure. -/
theorem dyadic_returns (ratio : Ratio) (positive : 0 < ratio.d.val)
    (bounded : ratio.d.val ≤ 2 ^ 118) (reduced : ratio.n.val < ratio.d.val) :
    ∃ output : U64, Ratio.dyadic ratio = ok (.Ok output) ∧
      output.val = 2 ^ 64 * ratio.n.val / ratio.d.val ∧
      (output.val : ℝ) / 2 ^ 64 ≤ (ratio.n.val : ℝ) / (ratio.d.val : ℝ) ∧
      |(ratio.n.val : ℝ) / (ratio.d.val : ℝ) - (output.val : ℝ) / 2 ^ 64| < 1 / 2 ^ 64 := by
  obtain ⟨returned, actual, exactValue⟩ := spec_imp_exists (remainder_spec ratio reduced bounded)
  cases returned with
  | Err error => exact False.elim exactValue
  | Ok output =>
    obtain ⟨remainder, exactValue, reducedRemainder⟩ := exactValue
    have lower : output.val * ratio.d.val ≤ 2 ^ 64 * ratio.n.val := by omega
    have upper : 2 ^ 64 * ratio.n.val < (output.val + 1) * ratio.d.val := by
      rw [exactValue, add_mul, one_mul]
      omega
    have den : 0 < (ratio.d.val : ℝ) := by exact_mod_cast positive
    have scale : 0 < (2 : ℝ) ^ 64 := by positivity
    have floorLower : (output.val : ℝ) / 2 ^ 64 ≤ (ratio.n.val : ℝ) / (ratio.d.val : ℝ) := by
      apply (div_le_div_iff₀ scale den).2
      rw [mul_comm (ratio.n.val : ℝ)]
      exact_mod_cast lower
    have floorUpper : (ratio.n.val : ℝ) / (ratio.d.val : ℝ) < ((output.val : ℝ) + 1) / 2 ^ 64 := by
      apply (div_lt_div_iff₀ den scale).2
      rw [mul_comm (ratio.n.val : ℝ)]
      exact_mod_cast upper
    refine ⟨output, actual, (Nat.div_eq_of_lt_le lower upper).symm, floorLower, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr floorLower)]
    rw [add_div] at floorUpper
    linarith only [floorUpper]

end Navier.PeriodicPatchTractionSource.RatioDyadic

/-- info: 'Navier.PeriodicPatchTractionSource.RatioDyadic.dyadic_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.RatioDyadic.dyadic_returns
