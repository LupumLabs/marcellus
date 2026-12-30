import Navier.ExactRoundCapture.Pack

/-! The top two words contain the full significand and its guard bit.
The low part of the pair contributes to the sticky decision. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def pair (top next : U64) : ℕ := top.val * 2^64 + next.val

theorem pair_bounds (top next : U64) (live : 0 < top.val) :
    2^(Nat.log 2 top.val + 64) ≤ pair top next ∧
    pair top next < 2^(Nat.log 2 top.val + 65) := by
  have lo := Nat.mul_le_mul_right (2^64) (Nat.pow_log_le_self 2 live.ne')
  have step : top.val + 1 ≤ 2 ^ (Nat.log 2 top.val + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hi := Nat.mul_le_mul_right (2^64) step
  rw [Nat.add_mul, one_mul] at hi
  have digit : next.val < 2^64 := next.hBounds
  constructor
  · rw [pow_add]
    exact lo.trans (Nat.le_add_right _ _)
  · rw [show Nat.log 2 top.val + 65 = Nat.log 2 top.val + 1 + 64 by omega,
      pow_add 2 (Nat.log 2 top.val + 1) 64]
    exact lt_of_lt_of_le (by unfold pair; omega) hi

private theorem join (top next : U64) :
    ∃ upper, (core.convert.num.FromU128U64.from top <<< 64#i32 : Result U128) = ok upper ∧
      (upper ||| core.convert.num.FromU128U64.from next).val = pair top next := by
  obtain ⟨upper, call, eq, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec (core.convert.num.FromU128U64.from top) 64#i32
      (by decide) (by decide))
  change upper.val = (core.convert.num.FromU128U64.from top).val <<< 64 % U128.size at eq
  have width : top.val * 2^64 < U128.size := by scalar_tac
  refine ⟨upper, call, ?_⟩
  rw [UScalar.val_or, eq, core.convert.num.FromU128U64.from_val_eq,
    core.convert.num.FromU128U64.from_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt width,
    pair, Nat.mul_comm top.val, Nat.two_pow_add_eq_or_of_lt (show next.val < 2^64 from next.hBounds)]

structure Split (n g p : ℕ) (low : Bool) : Prop where
  width : p < 2^54
  lower : p * 2^g ≤ n
  upper : n < (p + 1) * 2^g
  discarded : low = true ↔ p * 2^g < n

theorem pair_spec (top next : U64) (g : U32) (nz : 0 < top.val)
    (fit : Nat.log 2 top.val + 11 ≤ g.val) (shift : g.val < 128) :
    rounding.leading_pair top next g ⦃ r => Split (pair top next) g.val r.1.val r.2 ⦄ := by
  obtain ⟨upper, wide, val⟩ := join top next
  let n := upper ||| core.convert.num.FromU128U64.from next
  change n.val = pair top next at val
  obtain ⟨p, right, hp, _⟩ := spec_imp_exists (U128.ShiftRight_spec n g shift)
  have size : p.val < 2^54 := by
    rw [hp, Nat.shiftRight_eq_div_pow, val, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add]
    exact (pair_bounds top next nz).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have cast : (UScalar.cast .U64 p).val = p.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have lower : p.val * 2^g.val ≤ n.val := by
    rw [hp, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  have upperBound : n.val < (p.val + 1) * 2^g.val := by
    rw [hp, Nat.shiftRight_eq_div_pow, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact Nat.lt_succ_self _
  obtain ⟨q, left, hq, _⟩ := spec_imp_exists (U128.ShiftLeft_spec p g shift)
  have back : q.val = p.val * 2^g.val := by
    have bound : n.val < U128.size := by scalar_tac
    rwa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (lower.trans_lt bound)] at hq
  dsimp only [n] at right
  simp only [rounding.leading_pair, lift, wide, bind_tc_ok, right, left, spec_ok, cast]
  rw [← val]
  refine ⟨size, lower, upperBound, ?_⟩
  simp only [bne_iff_ne]
  constructor
  · intro h
    exact lt_of_le_of_ne lower (fun eq => h (UScalar.eq_of_val_eq (eq.symm.trans back.symm)))
  · intro lt eq
    exact lt.ne (back.symm.trans (congrArg UScalar.val eq.symm))

theorem Split.prefix {n g p : ℕ} {low sticky : Bool} (h : Split n g p low)
    (x r : ℝ) (tail : 0 ≤ r ∧ r < 1) (mark : sticky = true ↔ 0 < r)
    (scale : 2 * x * 2^g = (n : ℝ) + r) :
    Prefix x p (low || sticky) := by
  have pos : (0 : ℝ) < 2^g := by positivity
  have lower : (p : ℝ) * 2^g ≤ n := by exact_mod_cast h.lower
  have upper : (n : ℝ) + 1 ≤ (p + 1 : ℝ) * 2^g := by exact_mod_cast h.upper
  refine ⟨(mul_le_mul_iff_left₀ pos).mp ?_, (mul_lt_mul_iff_left₀ pos).mp ?_, ?_⟩
  · linarith [tail.1]
  · linarith [tail.2]
  · rw [Bool.or_eq_true, ← mul_lt_mul_iff_left₀ pos, scale, h.discarded, mark]
    constructor
    · rintro (lt | lt)
      · have strict : (p : ℝ) * 2^g < n := by exact_mod_cast lt
        linarith [tail.1]
      · linarith
    · intro lt
      by_cases exact : p * 2^g < n
      · exact Or.inl exact
      · have eq : (p : ℝ) * 2^g = n := by exact_mod_cast h.lower.antisymm (le_of_not_gt exact)
        exact Or.inr (by linarith)

/-- info: 'Navier.ExactRoundCapture.pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_spec

/-- info: 'Navier.ExactRoundCapture.Split.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Split.prefix

end
end Navier.ExactRoundCapture
