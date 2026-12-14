import Mhd.Bridges.HallLayer.Binary

/-! Tight integer enclosures of a scaled reciprocal of the decoded Hall coefficient. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallBinding
open HallCtExactBalanceScalar (binary64ExponentField binary64Value)

/-- Coincident bounds certify equality. Otherwise both comparisons must be strict. -/
structure TightReciprocal (x : ℝ) (scale lower upper : U64) : Prop where
  positive : 0 < x
  scale_pos : 0 < scale.val
  ordered : lower.val ≤ upper.val
  lower_mul : (lower.val : ℝ) * x ≤ scale.val
  mul_upper : (scale.val : ℝ) ≤ (upper.val : ℝ) * x
  tight : lower.val = upper.val ∨ upper.val = lower.val + 1 ∧
    (lower.val : ℝ) * x < scale.val ∧ (scale.val : ℝ) < (upper.val : ℝ) * x

theorem TightReciprocal.enclosure {x : ℝ} {s l u : U64} (h : TightReciprocal x s l u) :
    (l.val : ℝ) ≤ s.val / x ∧ (s.val : ℝ) / x ≤ u.val :=
  ⟨(le_div_iff₀ h.positive).mpr h.lower_mul, (div_le_iff₀ h.positive).mpr h.mul_upper⟩

private theorem value_u64 (a : U64) :
    value ⟨UScalar.hcast .I128 a, 0#i32⟩ = (a.val : ℝ) := by
  have hw : (UScalar.hcast .I128 a).val = (a.val : ℤ) := by
    have ha : a.val < 2 ^ 64 := a.hmax
    rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
    apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega
  simp only [value, hw, Int.cast_natCast, show (0#i32).val = 0 by rfl, zpow_zero, mul_one]

private theorem guard_passed {p : Prop} [Decidable p] {r : Result Bool} :
    (if p then ok false else r) = ok true ↔ ¬p ∧ r = ok true := by
  split <;> simp_all

private theorem some_true {α : Type} {r : Result (Option α)}
    {f : Option α → Result Bool} (hn : f none = ok false) :
    (do let a ← r; f a) = ok true ↔ ∃ a, r = ok (some a) ∧ f (some a) = ok true := by
  cases r with
  | ok a => cases a <;> simp [hn]
  | fail _ | div => simp

private theorem both {r s : Result Bool} :
    (do let a ← r; if a then s else ok false) = ok true ↔ r = ok true ∧ s = ok true := by
  cases r with
  | ok a => cases a <;> simp
  | fail _ | div => simp

private theorem neither {r s : Result Bool} :
    (do let a ← r; if a then ok false else do let b ← s; ok (¬ b)) = ok true ↔
      r = ok false ∧ s = ok false := by
  cases r with
  | ok a => cases a <;> cases s <;> simp
  | fail _ | div => simp

theorem reciprocal_spec {x : number.Number} {s l u : U64}
    (h : reciprocal x s l u = ok true) : TightReciprocal (value x) s l u := by
  simp only [reciprocal, lift, integer, bind_tc_ok, IScalar.le_equiv, gt_iff_lt, UScalar.lt_equiv,
    UScalar.eq_equiv, show (0#i128).val = 0 by rfl, show (0#u64).val = 0 by rfl] at h
  simp (disch := rfl) only [↓guard_passed, not_le, not_lt, ↓some_true] at h
  obtain ⟨hx, hs, hlu, lo, hlo, h⟩ := h
  have hp : 0 < value x := mul_pos (by exact_mod_cast hx) (zpow_pos (by norm_num) _)
  have hl := mul_spec hlo
  rw [value_u64] at hl
  split at h
  · rename_i he
    obtain ⟨h₁, h₂⟩ := both.mp h
    refine ⟨hp, Nat.pos_of_ne_zero hs, hlu, ?_, ?_, Or.inl he⟩
    · simpa only [hl, value_u64] using le_spec h₁
    · simpa only [hl, value_u64, he] using le_spec h₂
  obtain ⟨d, hd, vd, _⟩ := spec_imp_exists (U64.sub_spec (x := u) (y := l) hlu)
  simp (disch := rfl) only [hd, bind_tc_ok, bne_iff_ne, UScalar.eq_equiv, show (1#u64).val = 1 by rfl,
    ↓guard_passed, not_not, ↓some_true] at h
  obtain ⟨hd1, hi, hhi, hr⟩ := h
  obtain ⟨h₁, h₂⟩ := neither.mp hr
  have low := le_false_spec h₁
  have high := le_false_spec h₂
  rw [hl, value_u64] at low
  rw [mul_spec hhi, value_u64, value_u64] at high
  exact ⟨hp, Nat.pos_of_ne_zero hs, hlu, low.le, high.le, Or.inr ⟨by omega, low, high⟩⟩

/-- The enclosure binds to the finite binary64 input before any rounded division. -/
theorem reciprocalWord_spec {w s l u : U64} {x : number.Number}
    (hw : readWord w = ok (some x)) (h : reciprocal x s l u = ok true) :
    binary64ExponentField w < 2047 ∧ TightReciprocal (binary64Value w) s l u := by
  obtain ⟨hf, hv⟩ := readWord_spec hw
  exact ⟨hf, hv ▸ reciprocal_spec h⟩

/-- The binary64 word for 1.6 lies above 8/5. Even at the harmonic
reference value, a successful enclosure must pay for both endpoints. -/
theorem rounded_harmonic {x : number.Number} {l u : U64}
    (hw : readWord 0x3ff999999999999a#u64 = ok (some x))
    (h : reciprocal x 8#u64 l u = ok true) :
    l.val = 4 ∧ u.val = 5 := by
  have ht := (reciprocalWord_spec hw h).2
  obtain ⟨a, b⟩ := ht.enclosure
  have eq : binary64Value 0x3ff999999999999a#u64 =
      ((7205759403792794 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by rfl
  rw [eq, show (8#u64).val = 8 by rfl] at a b
  have hl : l.val < 5 := by
    exact_mod_cast a.trans_lt (by norm_num : _ < (5 : ℝ))
  have hu : 4 < u.val := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (4 : ℝ) < _) b
  rcases ht.tight with e | ⟨e, _⟩ <;> omega

end Mhd.LayerCertificate
