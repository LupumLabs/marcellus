import Mhd.Bridges.HallLayer.Binary

/-! The checked rational witness encloses the reciprocal of the decoded material. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallBinding
open HallCtExactBalanceScalar (binary64ExponentField binary64Value)

/-- Both the exact fraction and the fallback below one unit fit the input
requirements of directed refinement on the fractional lattice. -/
structure ReciprocalRatio (x : ℝ) (s : U64) (low high den : U128) : Prop where
  positive : 0 < x
  scale_pos : 0 < s.val
  den_pos : 0 < den.val
  bound : den.val ≤ 2 ^ 96
  ordered : low.val ≤ high.val
  fits : high.val ≤ (2 ^ 64 - 1) * den.val
  lower : low.val / (den.val : ℝ) ≤ s.val / x
  upper : (s.val : ℝ) / x ≤ high.val / (den.val : ℝ)
  sharp : low.val = high.val ∨ low.val = 0 ∧ high.val * 2^32 < den.val

/-- Even the fallback is contained in every enclosing integer band. -/
theorem ReciprocalRatio.inside {x : ℝ} {s : U64} {low high den : U128}
    (r : ReciprocalRatio x s low high den) {a b : ℕ}
    (ha : (a : ℝ) ≤ s.val / x) (hb : (s.val : ℝ) / x ≤ b) :
    a * den.val ≤ low.val ∧ high.val ≤ b * den.val := by
  have hd : (0 : ℝ) < den.val := Nat.cast_pos.mpr r.den_pos
  rcases r.sharp with eq | ⟨zero, tiny⟩
  · have h₁ := (le_div_iff₀ hd).mp (ha.trans r.upper)
    have h₂ := (div_le_iff₀ hd).mp (r.lower.trans hb)
    rw [eq] at h₂ ⊢
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · have small : high.val < den.val := by omega
    have lt : high.val / (den.val : ℝ) < 1 := by
      rw [div_lt_iff₀ hd, one_mul]
      exact_mod_cast small
    have a0 : a < 1 := by exact_mod_cast (ha.trans r.upper).trans_lt lt
    have b1 : 0 < b := by
      exact_mod_cast (div_pos (Nat.cast_pos.mpr r.scale_pos) r.positive).trans_le hb
    exact ⟨by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a0), zero_mul, zero],
      small.le.trans (Nat.le_mul_of_pos_left _ b1)⟩

private theorem cast {a : U128} (ha : a.val < 2 ^ 127) :
    (UScalar.hcast .I128 a).val = (a.val : ℤ) := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
  apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega

private theorem guard_passed {p : Prop} [Decidable p] {r : Result Bool} :
    (if p then ok false else r) = ok true ↔ ¬p ∧ r = ok true := by
  split <;> simp_all

private theorem both {r s : Result Bool} :
    (do let a ← r; if a then s else ok false) = ok true ↔ r = ok true ∧ s = ok true := by
  cases r with
  | ok a => cases a <;> simp
  | fail _ | div => simp

private theorem limit : ratio.LIMIT = ok 79228162514264337593543950336#u128 := by
  unfold ratio.LIMIT
  rfl

private theorem value_scale (s : U64) :
    value ⟨UScalar.hcast .I128 s, 0#i32⟩ = (s.val : ℝ) := by
  have hs : s.val < 2 ^ 64 := s.hmax
  have h : (UScalar.hcast .I128 s).val = (s.val : ℤ) := by
    rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
    apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega
  simp only [value, h, Int.cast_natCast, show (0#i32).val = 0 by rfl, zpow_zero, mul_one]

theorem ratio_spec {x : number.Number} {s : U64} {low high den : U128}
    (h : ratio.check x s low high den = ok true) :
    ReciprocalRatio (value x) s low high den := by
  simp only [ratio.check, limit, lift, integer, bind_tc_ok, IScalar.le_equiv, gt_iff_lt,
    UScalar.lt_equiv, UScalar.eq_equiv, show (0#i128).val = 0 by rfl,
    show (0#u64).val = 0 by rfl, show (0#u128).val = 0 by rfl,
    show (79228162514264337593543950336#u128).val = 2 ^ 96 by rfl,
    show (IScalar.hcast .U128 core.num.I128.MAX).val = 2 ^ 127 - 1 by rfl] at h
  simp only [↓guard_passed, not_le, not_lt] at h
  obtain ⟨hx, hs, hd, size, hu, cap, h⟩ := h
  have hp : 0 < value x := mul_pos (by exact_mod_cast hx) (zpow_pos (by norm_num) _)
  have pos := Nat.pos_of_ne_zero hd
  obtain ⟨a, ea, va, _⟩ := spec_imp_exists (U128.sub_spec (x := high) (y := 1#u128)
    (Nat.pos_of_ne_zero hu))
  change a.val = high.val - 1 at va
  obtain ⟨q, eq, vq⟩ := spec_imp_exists (U128.div_spec a hd)
  simp only [ea, eq, bind_tc_ok, ge_iff_le, UScalar.le_equiv,
    show (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 by rfl,
    ↓guard_passed, not_le] at h
  obtain ⟨fit, h⟩ := h
  rw [vq, va, Nat.div_lt_iff_lt_mul pos] at fit
  have bound : high.val ≤ (2 ^ 64 - 1) * den.val := by omega
  have hd' : (0 : ℝ) < den.val := Nat.cast_pos.mpr pos
  have cd := cast (a := den) (by omega)
  have ch := cast (a := high) (by omega)
  split at h
  · simp only [bne_iff_ne, UScalar.eq_equiv, IScalar.eq_equiv, ↓guard_passed, not_not, both] at h
    obtain ⟨eq, coeff, a, b⟩ := h
    rw [cd] at coeff
    have target := le_antisymm (le_spec a) (le_spec b)
    rw [value_scale] at target
    have exactRatio : high.val / (den.val : ℝ) = s.val / value x := by
      rw [div_eq_div_iff hd'.ne' hp.ne']
      simp only [value, ch, Int.cast_natCast] at target
      rw [value, coeff, Int.cast_natCast, ← target, mul_comm (den.val : ℝ), ← mul_assoc]
    exact ⟨hp, Nat.pos_of_ne_zero hs, pos, size, eq.le, bound,
      eq.symm ▸ exactRatio.le, exactRatio.ge, Or.inl eq⟩
  · simp only [bne_iff_ne, UScalar.eq_equiv, U64.cast_U128_val_eq, ↓guard_passed, not_not] at h
    obtain ⟨height, h⟩ := h
    have divisor : value ⟨UScalar.hcast .I128 den, 0#i32⟩ = (den.val : ℝ) := by
      simp only [value, cd, Int.cast_natCast, show (0#i32).val = 0 by rfl, zpow_zero, mul_one]
    split at h
    · rename_i zero
      split at h
      · rename_i limit
        have hx' := le_spec h
        rw [divisor] at hx'
        have hs' : s.val < 2 ^ 64 := s.hmax
        refine ⟨hp, Nat.pos_of_ne_zero hs, pos, size, by omega, bound, ?_, ?_,
          Or.inr ⟨zero, by omega⟩⟩
        · rw [zero, Nat.cast_zero, zero_div]
          exact div_nonneg (Nat.cast_nonneg _) hp.le
        · rw [height]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd' hx'
      · cases h
    · split at h
      · rename_i eq
        obtain ⟨a, b⟩ := both.mp h
        have same := le_antisymm (le_spec a) (le_spec b)
        rw [divisor] at same
        refine ⟨hp, Nat.pos_of_ne_zero hs, pos, size, eq.le, bound, ?_, ?_, Or.inl eq⟩ <;>
          simp only [same, eq, height, le_rfl]
      · cases h

/-- The original finite binary64 word supplies the material in both bounds. -/
theorem ratioWord_spec {w s : U64} {low high den : U128} {x : number.Number}
    (hw : readWord w = ok (some x)) (h : ratio.check x s low high den = ok true) :
    binary64ExponentField w < 2047 ∧ ReciprocalRatio (binary64Value w) s low high den := by
  obtain ⟨hf, hv⟩ := readWord_spec hw
  exact ⟨hf, hv ▸ ratio_spec h⟩

end Mhd.LayerCertificate
