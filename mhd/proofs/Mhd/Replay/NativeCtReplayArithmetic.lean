import Mhd.Replay.HallReplayRows
import Mhd.Replay.HallReplayScan

/-! Word bounds for the native staggered stencil and its finite work sums. -/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result WP
open Mhd.HallReplayRows (Row component)
open scoped BigOperators

abbrev WordBound (b : ℤ) (r : Row I64) := ∀ j, |(component r j).val| ≤ b

def wordRow {α : Type} (x y z : α) : Row α :=
  Aeneas.Std.Array.make 3#usize [x, y, z] (by rfl)

@[simp] theorem wordRow_x {α : Type} (x y z : α) : component (wordRow x y z) 0 = x := rfl
@[simp] theorem wordRow_y {α : Type} (x y z : α) : component (wordRow x y z) 1 = y := rfl
@[simp] theorem wordRow_z {α : Type} (x y z : α) : component (wordRow x y z) 2 = z := rfl

theorem wordRow_bound {b : ℤ} {x y z : I64}
    (hx : |x.val| ≤ b) (hy : |y.val| ≤ b) (hz : |z.val| ≤ b) :
    WordBound b (wordRow x y z) := by
  intro j
  fin_cases j <;> assumption

theorem read_x {α : Type} (r : Row α) :
    r.index_usize 0#usize = ok (component r 0) :=
  HallReplayRows.read_component r _ _ rfl

theorem read_y {α : Type} (r : Row α) :
    r.index_usize 1#usize = ok (component r 1) :=
  HallReplayRows.read_component r _ _ rfl

theorem read_z {α : Type} (r : Row α) :
    r.index_usize 2#usize = ok (component r 2) :=
  HallReplayRows.read_component r _ _ rfl

theorem i64_fits {z : ℤ} (h : |z| ≤ 2 ^ 62) : I64.min ≤ z ∧ z ≤ I64.max := by
  rw [abs_le] at h
  rw [I64.min_eq, I64.max_eq]
  omega

theorem product_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

theorem addition_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b := (abs_add_le ..).trans (add_le_add hx hy)

theorem subtraction_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x - y| ≤ a + b := by
  rw [sub_eq_add_neg]
  exact addition_bound hx (by rwa [abs_neg])

theorem add_word (x y : I64) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a + b ≤ 2 ^ 62 := by norm_num) :
    ∃ z : I64, x + y = ok z ∧ z.val = x.val + y.val ∧ |z.val| ≤ a + b := by
  have bound := addition_bound hx hy
  have range := i64_fits (bound.trans fits)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I64.add_spec range.1 range.2)
  exact ⟨z, run, value, value ▸ bound⟩

theorem sub_word (x y : I64) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a + b ≤ 2 ^ 62 := by norm_num) :
    ∃ z : I64, x - y = ok z ∧ z.val = x.val - y.val ∧ |z.val| ≤ a + b := by
  have bound := subtraction_bound hx hy
  have range := i64_fits (bound.trans fits)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I64.sub_spec range.1 range.2)
  exact ⟨z, run, value, value ▸ bound⟩

theorem mul_word (x y : I64) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a * b ≤ 2 ^ 62 := by norm_num) :
    ∃ z : I64, x * y = ok z ∧ z.val = x.val * y.val ∧ |z.val| ≤ a * b := by
  have bound := product_bound hx hy
  have range := i64_fits (bound.trans fits)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I64.mul_spec range.1 range.2)
  exact ⟨z, run, value, value ▸ bound⟩

theorem neg_word (x : I64) {b : ℤ} (bound : |x.val| ≤ b)
    (fits : b ≤ 2 ^ 62 := by norm_num) :
    ∃ z : I64, (-. x) = ok z ∧ z.val = -x.val ∧ |z.val| ≤ b := by
  have low := (i64_fits (bound.trans fits)).1
  have hx : x.val ≠ IScalar.min .I64 := by
    rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
    have := (abs_le.mp (bound.trans fits)).1
    omega
  obtain ⟨z, run, value⟩ := spec_imp_exists (HNeg.hNeg.step x hx)
  exact ⟨z, run, value, by rwa [value, abs_neg]⟩

theorem widen16 (x : I16) : (IScalar.cast .I64 x).val = x.val :=
  HallReplayArithmetic.widen_input x

theorem widen128 (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

theorem i128_fits {z : ℤ} (h : |z| ≤ 2 ^ 126) : I128.min ≤ z ∧ z ≤ I128.max := by
  rw [abs_le] at h
  rw [I128.min_eq, I128.max_eq]
  omega

theorem add_wide (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a + b ≤ 2 ^ 126 := by norm_num) :
    ∃ z : I128, x + y = ok z ∧ z.val = x.val + y.val ∧ |z.val| ≤ a + b := by
  have bound := addition_bound hx hy
  have range := i128_fits (bound.trans fits)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.add_spec range.1 range.2)
  exact ⟨z, run, value, value ▸ bound⟩

theorem mul_wide (x y : I64) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a * b ≤ 2 ^ 126 := by norm_num) :
    ∃ z : I128, IScalar.cast .I128 x * IScalar.cast .I128 y = ok z ∧
      z.val = x.val * y.val ∧ |z.val| ≤ a * b := by
  have bound := product_bound hx hy
  have range := i128_fits (bound.trans fits)
  rw [← widen128 x, ← widen128 y] at range
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.mul_spec range.1 range.2)
  rw [widen128, widen128] at value
  exact ⟨z, run, value, value ▸ bound⟩

end Mhd.NativeCtReplay
