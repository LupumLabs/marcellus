import Mhd.Bridges.HallLayer.Number

/-! A prepared face is checked in flux units, before dividing by its exact area. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.convert.num
open Mhd.Generated.HallBinding

private theorem next_true {r s : Result Bool} :
    (do let a ← r; if a then s else ok false) = ok true ↔ r = ok true ∧ s = ok true := by
  cases r with
  | ok a => cases a <;> simp
  | fail _ | div => simp

private theorem some_true {α : Type} {r : Result (Option α)}
    {f : Option α → Result Bool} (hn : f none = ok false) :
    (do let a ← r; f a) = ok true ↔ ∃ a, r = ok (some a) ∧ f (some a) = ok true := by
  cases r with
  | ok a => cases a <;> simp [hn]
  | fail _ | div => simp

theorem exact_spec {f x : number.Number} {i : I32}
    (h : Generated.HallBinding.exact f i x = ok true) : value x = value f * i.val := by
  simp (disch := rfl) only [Generated.HallBinding.exact, lift, integer, bind_tc_ok, ↓some_true, ↓next_true] at h
  obtain ⟨_, hm, hl, hr⟩ := h
  have he := le_antisymm (le_spec hl) (le_spec hr)
  rw [he, mul_spec hm]
  simp [value, show (0#i32).val = 0 by rfl]

private theorem bind_true {α : Type} {r : Result α} {f : α → Result Bool} :
    (do let a ← r; f a) = ok true ↔ ∃ a, r = ok a ∧ f a = ok true := by
  cases r <;> simp

private theorem checked_sub {x y z : I128} (h : x - y = ok z) :
    z.val = x.val - y.val := by
  have hs := IScalar.sub_equiv x y
  rw [h] at hs
  exact hs.2.1

private theorem checked_add {x y z : I128} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have hs := IScalar.add_equiv x y
  rw [h] at hs
  exact hs.2.1

private theorem checked_mul {x y z : I128} (h : x * y = ok z) :
    z.val = x.val * y.val := by
  change IScalar.mul x y = ok z at h
  have hs := IScalar.mul_equiv x y
  rw [h] at hs
  exact hs.2.2.1

/-- The allowance is spent on the endpoint alone. No input error is admitted. -/
theorem axis_spec {f a b : number.Number} {i t : I32} {w : U32}
    (h : axis f i t w a b = ok true) :
    value a = value f * i.val ∧
    |value b - value f * (2 * (t.val : ℝ) - i.val)| ≤ value f * w.val := by
  simp only [axis, lift, integer, bind_tc_ok] at h
  rw [next_true, bind_true] at h
  obtain ⟨he, _, hm, h⟩ := h
  rw [bind_true] at h
  obtain ⟨_, hd, h⟩ := h
  rw [bind_true] at h
  obtain ⟨_, hl, h⟩ := h
  rw [some_true rfl] at h
  obtain ⟨_, hlo, h⟩ := h
  dsimp only at h
  rw [bind_true] at h
  obtain ⟨_, hu, h⟩ := h
  simp (disch := rfl) only [↓some_true, ↓next_true] at h
  obtain ⟨_, hhi, l, u⟩ := h
  have width : (UScalar.hcast .I128 w).val = (w.val : ℤ) := by
    have hw : w.val < 2 ^ 32 := w.hmax
    rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
    apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega
  have low := le_spec l
  have high := le_spec u
  rw [mul_spec hlo] at low
  rw [mul_spec hhi] at high
  simp only [value, checked_sub hl, checked_add hu, checked_sub hd, checked_mul hm,
    width, FromI128I32.from_val_eq, show (2#i128).val = 2 by rfl,
    show (0#i32).val = 0 by rfl, zpow_zero, mul_one] at low high
  push_cast at low high
  refine ⟨exact_spec he, abs_le.mpr ?_⟩
  unfold value
  constructor <;> linarith only [low, high]

end Mhd.LayerCertificate
