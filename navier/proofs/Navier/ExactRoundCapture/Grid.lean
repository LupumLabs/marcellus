import Navier.ExactRoundCapture.Pack

/-! The top nonzero word fixes the binade. Subnormals use the same
packing rule, with the scale clamped to the minimum spacing. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def leading (top : U64) (weight : ℤ) : ℤ := weight + Nat.log 2 top.val

structure Selection (e w : ℤ) (s : U64) (g : U32) : Prop where
  range : -1075 ≤ e ∧ e ≤ 1023
  scale : (s.val : ℤ) = max 0 (e + 1022)
  offset : (g.val : ℤ) = (s.val : ℤ) - w - 1011
  bounded : s.val ≤ 2045
  guardPos : 11 ≤ g.val ∧ g.val ≤ 127

def Selected (top : U64) (w : ℤ) (grid : rounding.Grid) : Prop :=
  match grid with
  | .Zero => leading top w < -1075
  | .Overflow => 1023 < leading top w
  | .Finite s g => Selection (leading top w) w s g

theorem clz (top : U64) (nz : 0 < top.val) :
    (core.num.U64.leading_zeros top).val = 63 - Nat.log 2 top.val := by
  have live : top.bv ≠ 0 := by
    intro h
    exact nz.ne' (congrArg BitVec.toNat h)
  change (BitVec.ofNat 32 (BitVec.leadingZeros top.bv)).toNat = _
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.leadingZeros, if_neg live]
  change (64 - Nat.log 2 top.val - 1) % 2^32 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem selected_scale (e : I64) (small : e.val ≤ 1023) :
    ∃ s : I64, (if e > (-1022)#i64 then e + 1022#i64 else ok 0#i64) = ok s ∧
      s.val = max 0 (e.val + 1022) := by
  split
  · obtain ⟨s, call, val⟩ := spec_imp_exists
      (I64.add_spec (x := e) (y := 1022#i64) (by scalar_tac) (by scalar_tac))
    exact ⟨s, call, by scalar_tac⟩
  · exact ⟨_, rfl, by scalar_tac⟩

private theorem index (s weight : I64) (small : 0 ≤ s.val ∧ s.val ≤ 2045)
    (range : -(2^31) ≤ weight.val ∧ weight.val ≤ 2^31) :
    ∃ bit start g, s - 1075#i64 = ok bit ∧ weight - 64#i64 = ok start ∧
      (bit : I64) - (start : I64) = ok g ∧ (g : I64).val = s.val - weight.val - 1011 := by
  obtain ⟨bit, spacing, hb⟩ := spec_imp_exists
    (I64.sub_spec (x := s) (y := 1075#i64) (by scalar_tac) (by scalar_tac))
  obtain ⟨start, base, hstart⟩ := spec_imp_exists
    (I64.sub_spec (x := weight) (y := 64#i64) (by scalar_tac) (by scalar_tac))
  change bit.val = s.val - 1075 at hb
  change start.val = weight.val - 64 at hstart
  obtain ⟨g, diff, hg⟩ := spec_imp_exists
    (I64.sub_spec (x := bit) (y := start) (by scalar_tac) (by scalar_tac))
  exact ⟨bit, start, g, spacing, base, diff, by omega⟩

private theorem cast_scale (s : I64) (range : 0 ≤ s.val ∧ s.val ≤ 2045) :
    ((IScalar.hcast .U64 s).val : ℤ) = s.val := by
  simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U64 s ⟨range.1, by scalar_tac⟩

private theorem cast_guard (g : I64) (range : 11 ≤ g.val ∧ g.val ≤ 127) :
    ((IScalar.hcast .U32 g).val : ℤ) = g.val := by
  simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U32 g ⟨by omega, by scalar_tac⟩

theorem grid_spec (top : U64) (weight : I64) (nz : 0 < top.val)
    (range : -(2^31) ≤ weight.val ∧ weight.val ≤ 2^31) :
    rounding.grid top weight ⦃ g => Selected top weight.val g ⦄ := by
  have width : Nat.log 2 top.val < 64 := Nat.log_lt_of_lt_pow nz.ne' top.hBounds
  have cast : (UScalar.hcast .I64 (core.num.U64.leading_zeros top)).val =
      (63 : ℤ) - Nat.log 2 top.val := by
    have h := UScalar.hcast_inBounds_spec .I64 (core.num.U64.leading_zeros top) (by scalar_tac)
    simp only [lift, spec_ok, clz top nz] at h
    omega
  obtain ⟨upper, add, upperEq⟩ := spec_imp_exists
    (I64.add_spec (x := weight) (y := 63#i64) (by scalar_tac) (by scalar_tac))
  obtain ⟨e, sub, eEq⟩ := spec_imp_exists
    (I64.sub_spec (x := upper) (y := UScalar.hcast .I64 (core.num.U64.leading_zeros top))
      (by scalar_tac) (by scalar_tac))
  change upper.val = weight.val + 63 at upperEq
  have he : e.val = leading top weight.val := by unfold leading; omega
  simp only [rounding.grid, lift, add, sub, bind_tc_ok]
  by_cases tiny : e < (-1075)#i64
  · rw [if_pos tiny, spec_ok]
    change leading top weight.val < -1075
    scalar_tac
  by_cases huge : e > 1023#i64
  · rw [if_neg tiny, if_pos huge, spec_ok]
    change 1023 < leading top weight.val
    scalar_tac
  have within : -1075 ≤ e.val ∧ e.val ≤ 1023 := by scalar_tac
  obtain ⟨s, scale, hs⟩ := selected_scale e within.2
  have bounded : 0 ≤ s.val ∧ s.val ≤ 2045 := by omega
  obtain ⟨bit, start, g, spacing, base, diff, hg⟩ := index s weight bounded range
  have pos : 11 ≤ g.val ∧ g.val ≤ 127 := by
    unfold leading at he
    omega
  have cs := cast_scale s bounded
  have cg := cast_guard g pos
  simp only [if_neg tiny, if_neg huge, scale, bind_tc_ok, spacing, base, diff,
    spec_ok, Selected]
  exact ⟨by rwa [← he], by omega, by omega, by omega, by omega⟩

/-- info: 'Navier.ExactRoundCapture.grid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_spec

end
end Navier.ExactRoundCapture
