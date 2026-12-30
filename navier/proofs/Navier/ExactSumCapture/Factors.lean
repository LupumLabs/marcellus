import Navier.ExactSumCapture.Precision
import Navier.ExactSumCapture.Total

/-! Unpack the two scale factors, preserving the sign of either zero and the exact signed power of two. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (signedBy amount magnitude value_eq spacing)
open Navier.SourceProofs.Word (exponent)

namespace Report

structure Factor (a m : U64) (e : I32) : Prop where
  bounds : -1074 ≤ e.val ∧ e.val ≤ 971
  exact : realValue a = signedBy (negative a) ((m.val : ℝ) * 2^e.val)

theorem factor_spec (a : U64) (ha : exponent a < 2047) :
    ∃ m e, kulisch.unpack a = ok (m, e) ∧ Factor a m e := by
  obtain ⟨m, e, call, _, lo, hi, value⟩ := unpack_spec a ha
  refine ⟨m, e, call, ⟨lo, hi⟩, ?_⟩
  rw [value_eq, ← value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, spacing,
    ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show e.val + 1074 + (↑(0 : ℕ) - 1074) = e.val by omega]

theorem Factor.zero {a m : U64} {e : I32} (h : Factor a m e) (zero : m = 0#u64) :
    realValue a = 0 := by
  simp [h.exact, zero, signedBy]

private theorem oriented (neg : Bool) (x : ℝ) :
    signedBy neg x = (direction neg : ℝ) * x := by
  cases neg <;> simp [signedBy, direction]

theorem combined {xs : Storage} {w : Window} {m : kulisch.SignedMagnitude}
    {a b ma mb : U64} {ea eb : I32} (h : Represents xs w m)
    (ha : Factor a ma ea) (hb : Factor b mb eb) (d : U32) :
    signedBy (Worker.neg w ^^ negative a ^^ negative b)
        ((magnitude m.words : ℝ) * ma.val * mb.val * 2^(m.base.val + ea.val + eb.val) / d.val) =
      (stored xs w : ℝ) / 2^4352 * realValue a * realValue b / d.val := by
  rw [← h.exact, h.sign, ha.exact, hb.exact, amount, add_zero]
  simp only [oriented, sign_product, Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem adjusted (base : I64) (ea eb : I32)
    (start : -4352 ≤ base.val ∧ base.val ≤ 4224)
    (ha : -1074 ≤ ea.val ∧ ea.val ≤ 971) (hb : -1074 ≤ eb.val ∧ eb.val ≤ 971) :
    ∃ x y z : I64, base + core.convert.num.FromI64I32.from ea = ok x ∧
      x + core.convert.num.FromI64I32.from eb = ok y ∧ y - 128#i64 = ok z ∧
      z.val = base.val + ea.val + eb.val - 128 ∧ -6628 ≤ z.val ∧ z.val ≤ 6038 := by
  have castA := core.convert.num.FromI64I32.from_val_eq ea
  have castB := core.convert.num.FromI64I32.from_val_eq eb
  obtain ⟨x, left, hx⟩ := spec_imp_exists (I64.add_spec
    (x := base) (y := core.convert.num.FromI64I32.from ea) (by scalar_tac) (by scalar_tac))
  obtain ⟨y, right, hy⟩ := spec_imp_exists (I64.add_spec
    (x := x) (y := core.convert.num.FromI64I32.from eb) (by scalar_tac) (by scalar_tac))
  obtain ⟨z, sub, hz⟩ := spec_imp_exists (I64.sub_spec
    (x := y) (y := 128#i64) (by scalar_tac) (by scalar_tac))
  change z.val = y.val - 128 at hz
  exact ⟨x, y, z, left, right, sub, by omega, by omega⟩

end Report

/-- info: 'Navier.ExactSumCapture.Report.factor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.factor_spec

/-- info: 'Navier.ExactSumCapture.Report.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.combined

end
end Navier.ExactSumCapture
