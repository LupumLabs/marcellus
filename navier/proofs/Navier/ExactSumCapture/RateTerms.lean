import Navier.ExactSumCapture.Factors

/-! The finite input to Wide::weighted_total_3 is a normalized
binary64 significand and a separate exponent. The unsigned stage
weight multiplies the significand exactly. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.SourceProofs.Word (exponent fraction)
open Navier.ExactRoundCapture (signedBy)
open kulisch (Rate Term)

namespace Stage

/-- Wide::new normalizes nonzero finite values. Zero ignores its
sentinel exponent. -/
def NormalDigits (digits : U64) (power : I32) : Prop :=
  (exponent digits = 0 ∧ fraction digits = 0) ∨
  (exponent digits = 1023 ∧ -(2^20) ≤ power.val ∧ power.val ≤ 2^20)

def Normal (x : Rate) : Prop := NormalDigits x.digits x.power

def rate (x : Rate) : ℝ := realValue x.digits * 2^x.power.val

def weighted (x : Rate) : ℝ := x.weight.val * rate x

def units (t : Term) : ℤ := direction t.negative * (t.units.val : ℤ)

def value (t : Term) : ℝ := (units t : ℝ) * 2^(t.power.val - 52)

structure Bounded (t : Term) : Prop where
  small : t.units.val < 2^85
  power : if t.units.val = 0 then t.power.val = -(2^21)
    else -(2^20) ≤ t.power.val ∧ t.power.val ≤ 2^20

theorem Bounded.range {t : Term} (h : Bounded t) :
    -(2^21) ≤ t.power.val ∧ t.power.val ≤ 2^20 := by
  have := h.power
  split at this <;> omega

theorem Bounded.zero {t : Term} (h : Bounded t) :
    t.units.val = 0 ↔ t.power.val = -(2^21) := by
  have := h.power
  split at this <;> omega

private theorem unpack (x : Rate) (hx : Normal x) :
    ∃ m e, kulisch.unpack x.digits = ok (m, e) ∧ m.val < 2^53 ∧
      (m.val = 0 ∨ -(2^20) ≤ x.power.val ∧ x.power.val ≤ 2^20) ∧
      realValue x.digits = (direction (negative x.digits) : ℝ) * m.val * 2^(-52 : ℤ) := by
  have finite : exponent x.digits < 2047 := by rcases hx with h|h <;> omega
  obtain ⟨m, e, call, small, _, _, power, encoded⟩ := unpack_fields x.digits finite
  obtain ⟨_, _, read, exactEq⟩ := Report.factor_spec x.digits finite
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (call.symm.trans read))
  refine ⟨m, e, call, small, ?_⟩
  rcases hx with ⟨sub, zero⟩ | ⟨normal, band⟩
  · rw [Navier.SourceProofs.Word.magnitude, if_pos sub, zero] at encoded
    have empty := (Nat.mul_eq_zero.mp encoded).resolve_right (by positivity)
    exact ⟨Or.inl empty, by simp [exactEq.exact, empty, signedBy]⟩
  · rw [if_neg (by omega), normal] at power
    have offset : e.val = -52 := by omega
    refine ⟨Or.inr band, ?_⟩
    rw [exactEq.exact, offset]
    cases negative x.digits <;> simp [signedBy, direction]

private theorem multiply (m : U64) (w : U32) (small : m.val < 2^53) :
    ∃ n, (core.convert.num.FromU128U64.from m * core.convert.num.FromU128U32.from w :
      Result U128) = ok n ∧ n.val = m.val * w.val ∧ n.val < 2^85 := by
  have bound : m.val * w.val < 2^85 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (show w.val ≤ 2^32 from w.hBounds.le))
      (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos 32))
  obtain ⟨n, mul, eq⟩ := spec_imp_exists (U128.mul_spec
    (x := core.convert.num.FromU128U64.from m)
    (y := core.convert.num.FromU128U32.from w) (by
      rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U32.from_val_eq]
      scalar_tac))
  rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U32.from_val_eq] at eq
  exact ⟨n, mul, eq, eq.symm ▸ bound⟩

theorem weighted_spec (x : Rate) (hx : Normal x) :
    kulisch.weighted x ⦃ t => Bounded t ∧ value t = weighted x ⦄ := by
  obtain ⟨m, e, read, small, band, exactEq⟩ := unpack x hx
  obtain ⟨p, mul, eq, width⟩ := multiply m x.weight small
  obtain ⟨top, shift, sign⟩ := sign_bit x.digits
  have amount : weighted x =
      (direction (negative x.digits) : ℝ) * p.val * 2^(x.power.val - 52) := by
    rw [weighted, rate, exactEq, eq, Nat.cast_mul, sub_eq_add_neg,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  simp! only [kulisch.weighted, read, lift, mul, shift, sign, bind_tc_ok, amount]
  by_cases zero : p = 0#u128
  · subst p
    have run : (do let s ← 1#i32 <<< 21#i32; -. s : Result I32) = ok (-2097152)#i32 := by
      rfl
    simp! only [↓reduceIte, run, bind_tc_ok, spec_ok]
    exact ⟨⟨width, by rw [if_pos (by rfl)]; rfl⟩, by simp [value, units]⟩
  · have pos : p.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    have nz : m.val ≠ 0 := by intro z; simp [z] at eq; omega
    simp! only [if_neg zero, bind_tc_ok, spec_ok]
    exact ⟨⟨width, by simp only [if_neg pos]; exact band.resolve_left nz⟩, by simp [value, units]⟩

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.weighted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.weighted_spec

end
end Navier.ExactSumCapture
