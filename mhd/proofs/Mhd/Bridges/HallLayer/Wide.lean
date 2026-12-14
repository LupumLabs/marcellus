import Aeneas

/-! Signed arithmetic shared by the Hall stencil and link mass completion. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result WP

theorem widen_u32 (x : U32) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have h : x.val < 2 ^ 32 := x.hmax
  rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
  apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega

namespace Wide

theorem product (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (hs : a * b < 2 ^ 127) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val ∧ |z.val| ≤ a * b := by
  have h : |x.val * y.val| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have ⟨h₁, h₂⟩ := abs_lt.mp (h.trans_lt hs)
  obtain ⟨z, ez, vz⟩ := spec_imp_exists (I128.mul_spec (x := x) (y := y)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  exact ⟨z, ez, vz, vz.symm ▸ h⟩

theorem difference (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (hs : a + b < 2 ^ 127) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val ∧ |z.val| ≤ a + b := by
  have h := (abs_sub x.val y.val).trans (add_le_add hx hy)
  have ⟨h₁, h₂⟩ := abs_lt.mp (h.trans_lt hs)
  obtain ⟨z, ez, vz⟩ := spec_imp_exists (I128.sub_spec (x := x) (y := y)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  exact ⟨z, ez, vz, vz.symm ▸ h⟩

theorem sum (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (hs : a + b < 2 ^ 127) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val ∧ |z.val| ≤ a + b := by
  have h := (abs_add_le x.val y.val).trans (add_le_add hx hy)
  have ⟨h₁, h₂⟩ := abs_lt.mp (h.trans_lt hs)
  obtain ⟨z, ez, vz⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  exact ⟨z, ez, vz, vz.symm ▸ h⟩

open core.convert.num

theorem i32_bound (x : I32) : |(FromI128I32.from x).val| ≤ 2 ^ 31 := by
  rw [FromI128I32.from_val_eq]
  exact abs_le.mpr ⟨x.hmin, le_of_lt x.hmax⟩

theorem u32_bound (x : U32) : |(UScalar.hcast .I128 x).val| ≤ 2 ^ 32 := by
  rw [widen_u32, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (show x.val ≤ 2 ^ 32 from x.hmax.le)

end Wide

end Mhd.LayerCertificate
