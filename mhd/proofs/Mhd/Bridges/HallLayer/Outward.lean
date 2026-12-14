import Mhd.Generated.HallPrimitive

/-! Directed division of two positive integrated bounds onto the reciprocal lattice. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallPrimitive.enclosure

structure Rounded (low high len : ℕ) (r : Band) : Prop where
  positive : 0 < r.lower.val
  floor : r.lower.val = low / len
  ceil : r.upper.val = (high - 1) / len + 1
  below : r.lower.val * len ≤ low
  above : high ≤ r.upper.val * len

theorem outward_spec (low high : U128) (len : U64) (hl : 0 < len.val)
    (hmin : len.val ≤ low.val) (hord : low.val ≤ high.val)
    (hmax : high.val ≤ (2^64 - 1) * len.val) :
    ∃ r, outward low high len = ok r ∧ Rounded low.val high.val len.val r := by
  let n := UScalar.cast .U128 len
  have vn : n.val = len.val := U64.cast_U128_val_eq _
  have hn : n.val ≠ 0 := by omega
  obtain ⟨a, ha, va⟩ := spec_imp_exists (U128.div_spec low hn)
  rw [vn] at va
  obtain ⟨b, hb, vb, _⟩ := spec_imp_exists (U128.sub_spec (x := high) (y := 1#u128)
    (by change 1 ≤ high.val; omega))
  change b.val = high.val - 1 at vb
  obtain ⟨c, hc, vc⟩ := spec_imp_exists (U128.div_spec b hn)
  rw [vn, vb] at vc
  have ca : a.val < 2 ^ 64 := by
    rw [va, Nat.div_lt_iff_lt_mul hl]
    omega
  have cc : c.val < 2 ^ 64 - 1 := by
    rw [vc, Nat.div_lt_iff_lt_mul hl]
    omega
  obtain ⟨d, hd, vd⟩ := spec_imp_exists (U128.add_spec (x := c) (y := 1#u128)
    (by rw [U128.max_eq]; change c.val + 1 ≤ 2 ^ 128 - 1; omega))
  change d.val = c.val + 1 at vd
  refine ⟨⟨UScalar.cast .U64 a, UScalar.cast .U64 d⟩, ?_, ?_⟩
  · simp only [outward, lift, bind_tc_ok, ← show n = UScalar.cast .U128 len from rfl,
      ha, hb, hc, hd]
  · have ea : (UScalar.cast .U64 a).val = low.val / len.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt ca, va]
    have ed : (UScalar.cast .U64 d).val = (high.val - 1) / len.val + 1 := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (show d.val < 2 ^ 64 by omega), vd, vc]
    refine ⟨?_, ea, ed, ?_, ?_⟩ <;> dsimp only
    · rw [ea]; exact Nat.div_pos hmin hl
    · rw [ea]; exact Nat.div_mul_le_self _ _
    · rw [ed]
      have : high.val - 1 < ((high.val - 1) / len.val + 1) * len.val :=
        (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
      omega

end Mhd.LayerCertificate.Primitive
