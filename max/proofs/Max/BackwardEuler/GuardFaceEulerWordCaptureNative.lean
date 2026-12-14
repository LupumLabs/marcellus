import Max.BackwardEuler.SwitchedQuadraticReadCaptureLoop

/-! Successful arithmetic and slice decoding used by the extracted Euler word verifier. -/

namespace Max.GuardFaceEulerWordCapture

open Aeneas Aeneas.Std Result

set_option autoImplicit false

def slot : Fin 3 → Usize := ![0#usize, 1#usize, 2#usize]

private theorem slot_lt : ∀ j, (slot j).val < (3#usize : Usize).val := by decide +kernel

def threeAt {α : Type} (v : Std.Array α 3#usize) (i : Fin 3) : α :=
  v.val[(slot i).val]'(by rw [v.property]; exact slot_lt i)

theorem index_three {α : Type} (v : Std.Array α 3#usize) (i : Fin 3) :
    v.index_usize (slot i) = ok (threeAt v i) := by
  obtain ⟨_, h, rfl⟩ := WP.spec_imp_exists
    (Std.Array.index_usize_spec v (slot i)
      (by rw [Std.Array.length, v.property]; exact slot_lt i))
  exact h

def numerator (v : Std.Array I64 3#usize) (i : Fin 3) : ℤ :=
  (threeAt v i).val

theorem widen_i64 (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

theorem widen_u32 (x : U32) : (UScalar.hcast .I128 x).val = (x.val : ℤ) :=
  UScalar.hcast_inBounds_spec .I128 x (by scalar_tac)

theorem positive_u32 {x : U32} (h : x ≠ 0#u32) : 0 < x.val := by
  exact Nat.pos_of_ne_zero (fun zero => h (UScalar.eq_of_val_eq zero))

theorem mul_int {x y z : I128} (h : x * y = ok z) : z.val = x.val * y.val := by
  have spec := IScalar.mul_equiv x y
  change IScalar.mul x y = ok z at h
  rw [h] at spec
  exact spec.2.2.1

theorem add_int {x y z : I128} (h : x + y = ok z) : z.val = x.val + y.val := by
  have spec := IScalar.add_equiv x y
  rw [h] at spec
  exact spec.2.1

theorem sub_int {x y z : I128} (h : x - y = ok z) : z.val = x.val - y.val := by
  have spec := IScalar.sub_equiv x y
  rw [h] at spec
  exact spec.2.1

theorem mul_nat {x y z : U64} (h : x * y = ok z) : z.val = x.val * y.val := by
  have spec := UScalar.mul_equiv x y
  change UScalar.mul x y = ok z at h
  rw [h] at spec
  exact spec.2.1

/-- A captured branch returning an error on a guard cannot pass with that guard true. -/
theorem passed_guard {α ε : Type} {P : Prop} [Decidable P] {error : ε}
    {next : Result (core.result.Result α ε)} {out : α}
    (h : (if P then ok (.Err error) else next) = ok (.Ok out)) :
    ¬ P ∧ next = ok (.Ok out) := by
  split at h <;> simp_all

end Max.GuardFaceEulerWordCapture
