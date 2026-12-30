import Navier.StepSignificandCapture.Arithmetic

/-! Alignment, including arbitrarily large gaps between signed exponents. -/

namespace Navier.StepSignificandCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false

private theorem mono (m n : ℕ) (e : ℤ) : rate m e ≤ rate n e ↔ m ≤ n := by
  rw [rate, rate, mul_le_mul_iff_left₀ (zpow_pos (by norm_num : (0:ℝ) < 2) _)]
  exact Nat.cast_le

/-- In a binade at least as large as the one we started in,
there is no representable value strictly between `m` and `m+1`. -/
private theorem no_middle (m q : ℕ) (e k : ℤ) (lo : bit ≤ m) (hq : bit ≤ q)
    (hk : 0 ≤ k) (prev : preceding q (e+k) < rate (m+1) e) :
    preceding q (e+k) ≤ rate m e := by
  by_cases edge : k = 0 ∧ q = bit
  · rw [edge.1, add_zero, edge.2, preceding]
    exact (sub_le_self _ (zpow_pos (by norm_num) _).le).trans ((mono _ _ _).mpr lo)
  have grid : ∃ j, preceding q (e+k) = rate j e := by
    have nz : (2:ℝ) ≠ 0 := by norm_num
    have pow : (2:ℝ) ^ (e+k-52) = 2 ^ (e-52) * 2 ^ k := by
      rw [← zpow_add₀ nz, show e - 52 + k = e + k - 52 by omega]
    by_cases top : q = bit
    · have positive : 1 ≤ k := by omega
      refine ⟨(2*q - 1) * 2 ^ (k-1).toNat, ?_⟩
      rw [preceding, if_pos top, rate, rate, Nat.cast_mul,
        Nat.cast_sub (by unfold bit at hq; omega : 1 ≤ 2*q),
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k - 1),
        show e+k-52 = e+k-53 + 1 by omega, zpow_add₀ nz, zpow_one,
        show e+k-53 = e-52 + (k-1) by omega, zpow_add₀ nz]
      ring
    · refine ⟨(q-1) * 2 ^ k.toNat, ?_⟩
      rw [preceding, if_neg top, rate, rate, Nat.cast_mul,
        Nat.cast_sub (by unfold bit at hq; omega : 1 ≤ q), Nat.cast_one, Nat.cast_pow,
        Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hk, pow]
      ring
  obtain ⟨j, eq⟩ := grid
  rw [eq] at prev ⊢
  exact (mono _ _ _).mpr (Nat.le_of_lt_succ (lt_of_not_ge fun h => prev.not_ge ((mono _ _ _).mpr h)))

private theorem aligned (m n : ℕ) (e : ℤ) (g : ℕ) :
    rate m e + rate n (e - g) =
      ((m * 2 ^ g + n : ℕ) : ℝ) / (2 ^ g : ℕ) * 2 ^ (e - 52) := by
  rw [rate, rate, show e - g - 52 = e - 52 - g by omega, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0) (e - 52) (g:ℤ),
    zpow_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_div,
    mul_div_cancel_right₀ _ (by positivity)]
  ring

private theorem clamp (m n : ℕ) (e k : ℤ) (gap : ℕ) (s : U64) (hm : bit ≤ m)
    (pos : 0 < n) (hn : n < 2 * bit) (hk : 0 ≤ k)
    (result : Ceiling (rate m e + rate n (e - ↑(min gap 53))) s (e+k)) :
    Ceiling (rate m e + rate n (e - gap)) s (e+k) := by
  rcases le_total gap 53 with le | ge
  · rwa [min_eq_left le] at result
  rw [min_eq_right ge] at result
  obtain ⟨q, norm, bot, top⟩ := result
  have small : rate m e + rate n (e - ↑(53:ℕ)) < rate (m+1) e := by
    rw [aligned, rate, mul_lt_mul_iff_left₀ (zpow_pos (by norm_num : (0:ℝ) < 2) _),
      div_lt_iff₀ (by positivity)]
    exact_mod_cast (show m * 2 ^ 53 + n < (m + 1) * 2 ^ 53 by unfold bit at hn; omega)
  have below := no_middle m q e k hm norm.low hk (bot.trans small)
  refine ⟨q, norm, lt_of_le_of_lt below (lt_add_of_pos_right _ ?_), le_trans ?_ top⟩
  · unfold rate
    exact mul_pos (by exact_mod_cast pos) (zpow_pos (by norm_num) _)
  · apply add_le_add_right
    unfold rate
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)

private theorem prepare (gap : U32) :
    ∃ g scale,
      (if gap > 53#u32 then ok 53#u32 else ok gap) = (ok g : Result U32) ∧
      (1#u128 <<< g : Result U128) = ok scale ∧
      scale.val = 2 ^ (min gap.val 53) ∧ 0 < scale.val ∧ scale.val ≤ 2 ^ 53 := by
  let g := if gap > 53#u32 then 53#u32 else gap
  have val : g.val = min gap.val 53 := by
    unfold g
    split
    · rw [min_eq_right (by scalar_tac)]
      rfl
    · rw [min_eq_left (by scalar_tac)]
  obtain ⟨scale, sh, h, _⟩ := spec_imp_exists
    (U128.ShiftLeft_spec 1#u128 g (by omega))
  have small : (2:ℕ) ^ (min gap.val 53) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  have fits := lt_of_le_of_lt small (by scalar_tac : (2:ℕ)^53 < U128.size)
  change scale.val = (1:ℕ) <<< g.val % U128.size at h
  rw [Nat.shiftLeft_eq, one_mul, val, Nat.mod_eq_of_lt fits] at h
  refine ⟨g, scale, ?_, sh, h, by rw [h]; positivity, h.le.trans small⟩
  unfold g
  split <;> rfl

private theorem numerator (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n) (gap : U32) :
    ∃ scale num pivot : U128, scale.val = 2 ^ (min gap.val 53) ∧ 0 < scale.val ∧
      scale.val ≤ 2 ^ 53 ∧ num.val = m * scale.val + n ∧ pivot.val = 2 * bit * scale.val ∧
      significand.sum a b gap = (if num < pivot then significand.upper num scale 0#i32
        else do let d ← 2#u128 * scale; significand.upper num d 1#i32) := by
  obtain ⟨g, scale, select, shift, pow, pos, small⟩ := prepare gap
  obtain ⟨x, subx, hx⟩ := digits a m ha
  obtain ⟨y, suby, hy⟩ := digits b n hb
  have lim := Nat.mul_le_mul ha.high.le small
  obtain ⟨high, mul, hv⟩ := spec_imp_exists (U128.mul_spec
    (x := core.convert.num.FromU128U64.from x) (y := scale)
    (by rw [hx]; exact lim.trans (by unfold bit; scalar_tac)))
  rw [hx] at hv
  obtain ⟨num, add, nv⟩ := spec_imp_exists (U128.add_spec
    (x := high) (y := core.convert.num.FromU128U64.from y)
    (by rw [hv, hy]; exact (Nat.add_le_add lim hb.high.le).trans (by unfold bit; scalar_tac)))
  rw [hv, hy] at nv
  have unit : 1#u128 <<< 53#i32 = ok 9007199254740992#u128 := by rfl
  obtain ⟨pivot, threshold, pv⟩ := spec_imp_exists
    (U128.mul_spec (x := 9007199254740992#u128) (y := scale) (by scalar_tac))
  refine ⟨scale, num, pivot, pow, pos, small, nv, pv, ?_⟩
  simp only [significand.sum, select, shift, bias, subx, suby, lift, mul, add, unit, threshold,
    bind_tc_ok]
/-- All gaps representable by `i32::abs_diff`, including the two extreme
exponents. The high operand is selected by exponent alone. -/
theorem sum_spec (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n) (gap : U32) :
    significand.sum a b gap ⦃ p => 0 ≤ p.2.val ∧ p.2.val ≤ 2 ∧
      ∀ e : ℤ, Ceiling (rate m e + rate n (e - gap.val)) p.1 (e + p.2.val) ⦄ := by
  obtain ⟨scale, num, pivot, pow, pos, small, nv, pv, call⟩ := numerator a b m n ha hb gap
  have npos : 0 < n := lt_of_lt_of_le (by decide) hb.low
  by_cases lt : num < pivot
  · have min : bit * scale.val ≤ num.val := by
      rw [nv]
      exact (Nat.mul_le_mul_right _ ha.low).trans (Nat.le_add_right _ _)
    have max : num.val < 2 * bit * scale.val := by rw [← pv]; exact lt
    obtain ⟨p, run, lo, hi, up⟩ := spec_imp_exists
      (upper_spec num scale 0#i32 (by decide) pos min max)
    rw [call, if_pos lt, run, spec_ok]
    refine ⟨lo, hi.trans (by decide), fun e =>
      clamp m n e _ gap.val p.1 ha.low npos hb.high lo ?_⟩
    rw [aligned, ← pow, ← nv]
    simpa only [show (0#i32).val = 0 by rfl, add_zero] using up e
  · have ge : pivot.val ≤ num.val := le_of_not_gt lt
    have h := Nat.mul_lt_mul_of_pos_right ha.high pos
    have l := hb.high.trans_le (Nat.le_mul_of_pos_right _ pos)
    obtain ⟨d, twice, hd⟩ := spec_imp_exists
      (U128.mul_spec (x := 2#u128) (y := scale) (by scalar_tac))
    change d.val = 2 * scale.val at hd
    have min : bit * d.val ≤ num.val := by rw [hd, ← mul_assoc, mul_comm bit, ← pv]; exact ge
    have max : num.val < 2 * bit * d.val := by
      rw [hd, nv, ← mul_assoc (2 * bit), mul_comm (2 * bit) 2, mul_assoc, two_mul]
      exact Nat.add_lt_add h l
    obtain ⟨p, run, lo, hi, up⟩ := spec_imp_exists
      (upper_spec num d 1#i32 (by decide) (by omega) min max)
    have shift : 0 ≤ p.2.val := le_trans (by decide : (0:ℤ) ≤ 1) lo
    rw [call, if_neg lt, twice, bind_tc_ok, run, spec_ok]
    refine ⟨shift, hi, fun e => clamp m n e _ gap.val p.1 ha.low npos hb.high shift ?_⟩
    rw [aligned, ← pow, ← nv]
    specialize up e
    change Ceiling ((num.val / (d.val : ℝ)) * 2 ^ (e + 1 - 52)) p.1 (e + p.2.val) at up
    rw [hd, Nat.cast_mul, Nat.cast_ofNat, show e+1-52 = e-52+1 by omega,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at up
    convert up using 1
    ring
/-- info: 'Navier.StepSignificandCapture.sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_spec

end Navier.StepSignificandCapture
