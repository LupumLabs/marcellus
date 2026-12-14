import Navier.PeriodicPatchTractionSource.Funs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Exact modular multiplication by a mode index for the retained patch geometry. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace NavierPeriodicPatchTractionSource

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::geometry::Ratio}::add_mod]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 164:4-166:5 -/
def cartesian.stokes3.stress.patch.geometry.Ratio.add_mod
  (a : Std.U128) (b : Std.U128) (d : Std.U128) : Result Std.U128 := do
  let i ← d - b
  if a >= i
  then a - i
  else a + b

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::geometry::Ratio}::mode]: loop body 0:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 170:8-178:9
    Visibility: public -/
@[rust_loop_body]
def cartesian.stokes3.stress.patch.geometry.Ratio.mode_loop.body
  (i : Std.U128) (mode : Std.Usize) (n : Std.U128) (addend : Std.U128) :
  Result (ControlFlow (Std.Usize × Std.U128 × Std.U128) Std.U128)
  := do
  if mode != 0#usize
  then
    let i1 ← lift (mode &&& 1#usize)
    let n1 ←
      if i1 != 0#usize
      then cartesian.stokes3.stress.patch.geometry.Ratio.add_mod n addend i
      else ok n
    let mode1 ← mode >>> 1#i32
    if mode1 != 0#usize
    then
      let addend1 ←
        cartesian.stokes3.stress.patch.geometry.Ratio.add_mod addend addend i
      ok (cont (mode1, n1, addend1))
    else ok (cont (mode1, n1, addend))
  else ok (done n)

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::geometry::Ratio}::mode]: loop 0:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 170:8-178:9
    Visibility: public -/
@[rust_loop]
def cartesian.stokes3.stress.patch.geometry.Ratio.mode_loop
  (i : Std.U128) (mode : Std.Usize) (n : Std.U128) (addend : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (mode1, n1, addend1) =>
      cartesian.stokes3.stress.patch.geometry.Ratio.mode_loop.body i mode1 n1
      addend1)
    (mode, n, addend)

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::geometry::Ratio}::mode]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 167:4-180:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.geometry.Ratio.mode
  (self : cartesian.stokes3.stress.patch.geometry.Ratio) (mode : Std.Usize) :
  Result cartesian.stokes3.stress.patch.geometry.Ratio
  := do
  let n ←
    cartesian.stokes3.stress.patch.geometry.Ratio.mode_loop self.d mode 0#u128
      self.n
  ok { self with n }

end NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.RatioMode

open NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry (Ratio)

set_option autoImplicit false

/-- The retained helper adds two reduced residues, with a bounded sum in the
no-wrap branch and bounded subtractions in the wrap branch. -/
theorem add_mod_returns (a b d : U128) (aSmall : a.val < d.val)
    (bSmall : b.val < d.val) :
    ∃ output, Ratio.add_mod a b d = ok output ∧
      output.val = (a.val + b.val) % d.val ∧ output.val < d.val := by
  obtain ⟨gap, gapCall, gapValue, _⟩ := spec_imp_exists (U128.sub_spec bSmall.le)
  unfold Ratio.add_mod
  rw [gapCall, bind_tc_ok]
  by_cases wraps : gap ≤ a
  · have sufficient : gap.val ≤ a.val := (UScalar.le_equiv _ _).mp wraps
    obtain ⟨output, called, value, _⟩ := spec_imp_exists (U128.sub_spec sufficient)
    have outputSmall : output.val < d.val := by omega
    have total : a.val + b.val = output.val + d.val := by omega
    refine ⟨output, by rwa [if_pos wraps], ?_, outputSmall⟩
    rw [total, Nat.add_mod_right, Nat.mod_eq_of_lt outputSmall]
  · have tooSmall : a.val < gap.val := by simpa only [UScalar.le_equiv, not_le] using wraps
    have totalSmall : a.val + b.val < d.val := by omega
    have capacity : a.val + b.val ≤ U128.max := by
      have cap := d.le_max
      rw [U128.max_eq]
      omega
    obtain ⟨output, called, value⟩ := spec_imp_exists (U128.add_spec capacity)
    refine ⟨output, by rwa [if_neg wraps], ?_, value.symm ▸ totalSmall⟩
    rw [value, Nat.mod_eq_of_lt totalSmall]

private theorem mode_zero_iff (mode : Usize) : mode = 0#usize ↔ mode.val = 0 := by
  constructor
  · intro equal
    subst mode
    rfl
  · intro equal
    exact UScalar.eq_of_val_eq equal

private theorem mode_shift (mode : Usize) :
    ∃ output, (mode >>> 1#i32) = ok output ∧ output.val = mode.val / 2 := by
  have width : (1#i32).val < System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> scalar_tac
  obtain ⟨output, called, value, _⟩ :=
    spec_imp_exists (Usize.ShiftRight_IScalar_spec mode 1#i32 (by decide) width)
  refine ⟨output, called, ?_⟩
  simpa only [Nat.shiftRight_eq_div_pow, show (1#i32).toNat = 1 from rfl, pow_one] using value

private theorem mode_digit (mode : Usize) (a b d : U128)
    (aSmall : a.val < d.val) (bSmall : b.val < d.val) :
    ∃ output, (if (mode &&& 1#usize) != 0#usize then Ratio.add_mod a b d else ok a) = ok output ∧
      output.val = (a.val + (mode.val % 2) * b.val) % d.val ∧ output.val < d.val := by
  have digit : (mode &&& 1#usize).val = mode.val % 2 := by
    simp only [UScalar.val_and, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod]
  by_cases zero : (mode &&& 1#usize) = 0#usize
  · have even : mode.val % 2 = 0 := digit.symm.trans ((mode_zero_iff _).mp zero)
    refine ⟨a, by simp [zero], ?_, aSmall⟩
    simp only [even, zero_mul, add_zero, Nat.mod_eq_of_lt aSmall]
  · have odd : mode.val % 2 = 1 := by
      have nonzero : mode.val % 2 ≠ 0 :=
        fun h => zero ((mode_zero_iff _).mpr (digit.trans h))
      have bound := Nat.mod_lt mode.val (by decide : 0 < 2)
      omega
    obtain ⟨output, called, value, small⟩ := add_mod_returns a b d aSmall bSmall
    exact ⟨output, by simpa [zero] using called, by simpa only [odd, one_mul] using value, small⟩

private theorem mode_loop_spec (ratio : Ratio) (mode : Usize) (reduced : ratio.n.val < ratio.d.val) :
    Ratio.mode_loop ratio.d mode 0#u128 ratio.n ⦃ output =>
      output.val = (mode.val * ratio.n.val) % ratio.d.val ∧ output.val < ratio.d.val ⦄ := by
  unfold Ratio.mode_loop
  apply loop.spec_decr_nat
    (measure := fun (left, _, _) => left.val)
    (inv := fun (left, a, b) =>
      a.val < ratio.d.val ∧ b.val < ratio.d.val ∧
      (a.val + left.val * b.val) ≡ (mode.val * ratio.n.val) [MOD ratio.d.val])
    (body := fun (left, a, b) => Ratio.mode_loop.body ratio.d left a b)
    (x := (mode, 0#u128, ratio.n))
  · rintro ⟨left, a, b⟩ ⟨aSmall, bSmall, invariant⟩
    dsimp only at aSmall bSmall invariant ⊢
    by_cases finished : left = 0#usize
    · have stopped := (mode_zero_iff _).mp finished
      have value := invariant
      simp only [Nat.ModEq, stopped, zero_mul, add_zero, Nat.mod_eq_of_lt aSmall] at value
      simpa only [Ratio.mode_loop.body, finished, bne_self_eq_false, Bool.false_eq_true,
        if_false, spec_ok] using And.intro value aSmall
    · obtain ⟨next, take, takeValue, takeSmall⟩ := mode_digit left a b ratio.d aSmall bSmall
      obtain ⟨tail, shifted, shiftValue⟩ := mode_shift left
      have dec : tail.val < left.val := by
        have nonzero : left.val ≠ 0 := fun h => finished ((mode_zero_iff _).mpr h)
        rw [shiftValue]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero nonzero) (by decide)
      have reconstruct : a.val + left.val % 2 * b.val + tail.val * (b.val + b.val) =
          a.val + left.val * b.val := by
        calc
          _ = a.val + (2 * tail.val + left.val % 2) * b.val := by ring
          _ = _ := by rw [shiftValue, Nat.div_add_mod]
      have sumCong : next.val ≡ (a.val + left.val % 2 * b.val) [MOD ratio.d.val] := by
        rw [takeValue]
        exact Nat.mod_modEq _ _
      have samePhase (nextAddend : U128)
          (addendCong : tail.val * nextAddend.val ≡ tail.val * (b.val + b.val) [MOD ratio.d.val]) :
          (next.val + tail.val * nextAddend.val) ≡ (mode.val * ratio.n.val) [MOD ratio.d.val] := by
        have sum := sumCong.add addendCong
        rw [reconstruct] at sum
        exact sum.trans invariant
      unfold Ratio.mode_loop.body
      simp only [bne_iff_ne] at take
      simp only [bne_iff_ne, if_pos finished, lift, bind_tc_ok]
      rw [take, bind_tc_ok, shifted, bind_tc_ok]
      by_cases last : tail = 0#usize
      · have noTail : tail.val = 0 := (mode_zero_iff _).mp last
        have bound := samePhase b (by simp only [noTail, zero_mul, Nat.ModEq.refl])
        simp only [if_neg (not_not_intro last)]
        exact ⟨⟨takeSmall, bSmall, bound⟩, dec⟩
      · obtain ⟨nextAddend, double, doubleValue, doubleSmall⟩ :=
          add_mod_returns b b ratio.d bSmall bSmall
        have doubleCong : nextAddend.val ≡ (b.val + b.val) [MOD ratio.d.val] := by
          rw [doubleValue]
          exact Nat.mod_modEq _ _
        have bound := samePhase nextAddend (doubleCong.mul_left tail.val)
        simp only [if_pos last, double, bind_tc_ok]
        exact ⟨⟨takeSmall, doubleSmall, bound⟩, dec⟩
  · refine ⟨by simpa using Nat.zero_lt_of_lt reduced, reduced, ?_⟩
    change (0 + mode.val * ratio.n.val) ≡ mode.val * ratio.n.val [MOD ratio.d.val]
    rw [zero_add]

/-- The emitted mode loop terminates with the reduced numerator and unchanged
denominator. Its returned phase differs from the unreduced phase by exactly
the integer quotient, including the zero mode. -/
theorem mode_returns (ratio : Ratio) (mode : Usize) (reduced : ratio.n.val < ratio.d.val) :
    ∃ output : Ratio, Ratio.mode ratio mode = ok output ∧ output.d = ratio.d ∧
      output.n.val = (mode.val * ratio.n.val) % ratio.d.val ∧ output.n.val < output.d.val ∧
      (mode.val : ℝ) * ((ratio.n.val : ℝ) / (ratio.d.val : ℝ)) =
        (output.n.val : ℝ) / (output.d.val : ℝ) + ((mode.val * ratio.n.val / ratio.d.val : ℕ) : ℝ) := by
  obtain ⟨residue, called, value, small⟩ := spec_imp_exists (mode_loop_spec ratio mode reduced)
  refine ⟨{ ratio with n := residue }, by simp only [Ratio.mode, called, bind_tc_ok],
    rfl, value, small, ?_⟩
  have positive : (0 : ℝ) < (ratio.d.val : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt reduced
  have parts : mode.val * ratio.n.val =
      (mode.val * ratio.n.val / ratio.d.val) * ratio.d.val + residue.val := by
    rw [value, Nat.div_add_mod']
  have partsR : (mode.val : ℝ) * (ratio.n.val : ℝ) =
      ((mode.val * ratio.n.val / ratio.d.val : ℕ) : ℝ) * (ratio.d.val : ℝ) + (residue.val : ℝ) := by
    exact_mod_cast parts
  change (mode.val : ℝ) * ((ratio.n.val : ℝ) / (ratio.d.val : ℝ)) =
    (residue.val : ℝ) / (ratio.d.val : ℝ) + ((mode.val * ratio.n.val / ratio.d.val : ℕ) : ℝ)
  rw [← mul_div_assoc, partsR, add_div, mul_div_cancel_right₀ _ positive.ne', add_comm]

end Navier.PeriodicPatchTractionSource.RatioMode

/-- info: 'Navier.PeriodicPatchTractionSource.RatioMode.add_mod_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.RatioMode.add_mod_returns

/-- info: 'Navier.PeriodicPatchTractionSource.RatioMode.mode_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.RatioMode.mode_returns
