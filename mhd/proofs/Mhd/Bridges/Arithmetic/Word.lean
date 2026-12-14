import Aeneas
import Mathlib.Data.Real.Basic

/-! Signed word bounds and real values shared by exact certificate replays. -/

namespace Mhd.Certificates.Arithmetic

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false

/-- The bound concerns the machine value before any change of units. -/
structure Word (x : I128) (a : ℝ) (m : ℤ) : Prop where
  value : (x.val : ℝ) = a
  bound : |x.val| ≤ m

namespace Word

variable {x y : I128} {a b : ℝ} {m n : ℤ}

private theorem fit {v : ℤ} (hv : |v| ≤ m) (hm : m ≤ 2 ^ 127 - 1) :
    IScalar.min .I128 ≤ v ∧ v ≤ IScalar.max .I128 := by
  have hl := abs_le.mp (hv.trans hm)
  rw [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq]
  rw [I128.min_eq, I128.max_eq]
  exact ⟨le_trans (by decide) hl.1, hl.2⟩

theorem widen (hx : Word x a m) (h : m ≤ n) : Word x a n :=
  ⟨hx.value, hx.bound.trans h⟩

private theorem signed {ty : IScalarTy} (v : IScalar ty)
    (hv : |v.val| ≤ m) (hm : m ≤ 2 ^ 127 - 1) :
    Word (IScalar.cast .I128 v) v.val m := by
  have he : (IScalar.cast .I128 v).val = v.val :=
    IScalar.cast_inBounds_spec .I128 v (fit hv hm)
  exact ⟨by rw [he], by rw [he]; exact hv⟩

private theorem unsigned {ty : UScalarTy} (v : UScalar ty)
    (hv : (v.val : ℤ) ≤ m) (hm : m ≤ 2 ^ 127 - 1) :
    Word (UScalar.hcast .I128 v) v.val m := by
  have hb : |(v.val : ℤ)| ≤ m := by rw [abs_of_nonneg (by omega)]; exact hv
  have he : (UScalar.hcast .I128 v).val = v.val :=
    UScalar.hcast_inBounds_spec .I128 v (fit hb hm).2
  exact ⟨by rw [he, Int.cast_natCast], by rw [he]; exact hb⟩

theorem ofI16 (v : I16) : Word (IScalar.cast .I128 v) v.val 32768 :=
  signed v (by rw [abs_le]; scalar_tac) (by decide)

theorem ofI32 (v : I32) : Word (IScalar.cast .I128 v) v.val 2147483648 :=
  signed v (by rw [abs_le]; scalar_tac) (by decide)

theorem ofU8 (v : U8) : Word (UScalar.hcast .I128 v) v.val 255 :=
  unsigned v (by scalar_tac) (by decide)

theorem ofU16 (v : U16) : Word (UScalar.hcast .I128 v) v.val 65535 :=
  unsigned v (by scalar_tac) (by decide)

theorem ofU32 (v : U32) : Word (UScalar.hcast .I128 v) v.val 4294967295 :=
  unsigned v (by scalar_tac) (by decide)

theorem mul (hx : Word x a m) (hy : Word y b n) (hm : m * n ≤ 2 ^ 127 - 1) :
    ∃ z : I128, x * y = ok z ∧ Word z (a * b) (m * n) := by
  have hb : |x.val * y.val| ≤ m * n := by
    rw [abs_mul]
    exact mul_le_mul hx.bound hy.bound (abs_nonneg _) ((abs_nonneg _).trans hx.bound)
  obtain ⟨hl, hu⟩ := fit hb hm
  obtain ⟨z, he, hv⟩ := spec_imp_exists (IScalar.mul_spec (x := x) (y := y) hl hu)
  change z.val = x.val * y.val at hv
  exact ⟨z, he, by rw [hv, Int.cast_mul, hx.value, hy.value], hv.symm ▸ hb⟩

theorem add (hx : Word x a m) (hy : Word y b n) (hm : m + n ≤ 2 ^ 127 - 1) :
    ∃ z : I128, x + y = ok z ∧ Word z (a + b) (m + n) := by
  have hb := (abs_add_le x.val y.val).trans (add_le_add hx.bound hy.bound)
  obtain ⟨hl, hu⟩ := fit hb hm
  obtain ⟨z, he, hv⟩ := spec_imp_exists (IScalar.add_spec (x := x) (y := y) hl hu)
  change z.val = x.val + y.val at hv
  exact ⟨z, he, by rw [hv, Int.cast_add, hx.value, hy.value], hv.symm ▸ hb⟩

theorem sub (hx : Word x a m) (hy : Word y b n) (hm : m + n ≤ 2 ^ 127 - 1) :
    ∃ z : I128, x - y = ok z ∧ Word z (a - b) (m + n) := by
  have hb : |x.val - y.val| ≤ m + n :=
    (abs_sub _ _).trans (add_le_add hx.bound hy.bound)
  obtain ⟨hl, hu⟩ := fit hb hm
  obtain ⟨z, he, hv⟩ := spec_imp_exists (IScalar.sub_spec (x := x) (y := y) hl hu)
  change z.val = x.val - y.val at hv
  exact ⟨z, he, by rw [hv, Int.cast_sub, hx.value, hy.value], hv.symm ▸ hb⟩

end Word

end Mhd.Certificates.Arithmetic
