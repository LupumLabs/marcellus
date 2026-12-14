import Mhd.Generated.HallBinding
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! Exact real interpretation of the captured signed dyadic operations. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallBinding

/-- Real value of an integer coefficient with a signed binary exponent. -/
noncomputable def value (x : number.Number) : ℝ :=
  (x.coefficient.val : ℝ) * (2 : ℝ) ^ x.exponent.val

private theorem rescale (c e : ℤ) :
    (c : ℝ) * (2 : ℝ) ^ (e + 1) = ((c * 2 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
  rw [zpow_add₀ (by norm_num), zpow_one, Int.cast_mul, Int.cast_ofNat, mul_comm _ (2 : ℝ)]
  rw [mul_assoc]

private theorem lower_exponent {a b : I32} (h : b < a) :
    ∃ e, a - 1#i32 = ok e ∧ e.val = a.val - 1 := by
  have h₁ : -2147483648 ≤ b.val := b.hmin
  have h₂ : a.val < 2147483648 := a.hmax
  have h₃ : b.val < a.val := h
  exact spec_imp_exists (I32.sub_spec (x := a) (y := 1#i32)
    (by rw [I32.min_eq]; change -2147483648 ≤ a.val - 1; omega)
    (by rw [I32.max_eq]; change a.val - 1 ≤ 2147483647; omega))

private theorem double_value {x : number.Number} {c : I128} {e : I32}
    (hc : I128.checked_mul x.coefficient 2#i128 = some c) (he : e.val = x.exponent.val - 1) :
    value ⟨c, e⟩ = value x := by
  have hs := I128.checked_mul_bv_spec x.coefficient 2#i128
  unfold I128.checked_mul at hc
  rw [hc] at hs
  have h : c.val = x.coefficient.val * 2 := hs.2.2.1
  change (c.val : ℝ) * (2 : ℝ) ^ e.val = (x.coefficient.val : ℝ) * (2 : ℝ) ^ x.exponent.val
  rw [h, ← rescale, he, sub_add_cancel]

private theorem overflow_order {x y : number.Number}
    (h : y.exponent < x.exponent) (hc : I128.checked_mul x.coefficient 2#i128 = none) :
    (x.coefficient < 0#i128 ∧ value x < value y) ∨
    (0#i128 < x.coefficient ∧ value y < value x) := by
  have hs := I128.checked_mul_bv_spec x.coefficient 2#i128
  unfold I128.checked_mul at hc
  rw [hc] at hs
  change ¬ (I128.min ≤ x.coefficient.val * 2 ∧ x.coefficient.val * 2 ≤ I128.max) at hs
  rw [I128.min_eq, I128.max_eq] at hs
  have h₁ : -(2 ^ 127) ≤ y.coefficient.val := y.coefficient.hmin
  have h₂ : y.coefficient.val < 2 ^ 127 := y.coefficient.hmax
  have he : y.exponent.val < x.exponent.val := h
  have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show y.exponent.val ≤ x.exponent.val - 1 by omega)
  have hy := zpow_pos (by norm_num : (0 : ℝ) < 2) y.exponent.val
  have hx : value x = ((x.coefficient.val * 2 : ℤ) : ℝ) * (2 : ℝ) ^ (x.exponent.val - 1) := by
    rw [← rescale, sub_add_cancel, value]
  by_cases hn : x.coefficient.val < 0
  · refine Or.inl ⟨hn, ?_⟩
    rw [hx, value]
    have hxy : x.coefficient.val * 2 < y.coefficient.val := by omega
    have hz : x.coefficient.val * 2 ≤ 0 := by omega
    exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left hp (by exact_mod_cast hz))
      (mul_lt_mul_of_pos_right (by exact_mod_cast hxy) hy)
  · have hz : 0 < x.coefficient.val := by omega
    refine Or.inr ⟨hz, ?_⟩
    rw [hx, value]
    have hxy : y.coefficient.val < x.coefficient.val * 2 := by omega
    have hz' : 0 ≤ x.coefficient.val * 2 := by omega
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast hxy) hy)
      (mul_le_mul_of_nonneg_left hp (by exact_mod_cast hz'))

private theorem normalize_loop_spec (x : number.Number) :
    number.normalize_loop x.coefficient x.exponent ⦃ fun st => value ⟨st.1, st.2⟩ = value x ⦄ := by
  unfold number.normalize_loop
  apply loop.spec_decr_nat (fun st => (2147483647 - st.2.val).toNat)
    (fun st => value ⟨st.1, st.2⟩ = value x)
  · rintro ⟨c, e⟩ hv
    unfold number.normalize_loop.body
    by_cases hlt : e < core.num.I32.MAX
    · obtain ⟨r, er, vr⟩ := spec_imp_exists (I128.rem_spec c (y := 2#i128) (by decide))
      simp only [if_pos hlt, er, bind_tc_ok, bne_iff_ne]
      by_cases hr : r ≠ 0#i128
      · simp only [if_pos hr, spec_ok]
        exact hv
      have h₁ : -2147483648 ≤ e.val := e.hmin
      have h₂ : e.val < 2147483647 := hlt
      obtain ⟨d, ed, vd⟩ := spec_imp_exists (I128.div_spec (x := c) (y := 2#i128)
        (by decide) (by intro h; exact (by decide : (2#i128).val ≠ -1) h.2))
      obtain ⟨f, ef, vf⟩ := spec_imp_exists (I32.add_spec (x := e) (y := 1#i32)
        (by rw [I32.min_eq]; change -2147483648 ≤ e.val + 1; omega)
        (by rw [I32.max_eq]; change e.val + 1 ≤ 2147483647; omega))
      change f.val = e.val + 1 at vf
      have hr0 : r.val = 0 := IScalar.val_eq_of_eq (not_ne_iff.mp hr)
      have hd := Int.tdiv_mul_add_tmod c.val (2#i128).val
      rw [← vd, ← vr, hr0, add_zero] at hd
      change d.val * 2 = c.val at hd
      simp only [if_neg hr, ed, ef, bind_tc_ok, spec_ok]
      refine ⟨?_, by omega⟩
      change (d.val : ℝ) * (2 : ℝ) ^ f.val = value x
      rw [vf, rescale, hd]
      exact hv
    · simp only [if_neg hlt, spec_ok]
      exact hv
  · rfl

theorem normalize_spec {x z : number.Number} (h : number.normalize x = ok z) :
    value z = value x := by
  unfold number.normalize at h
  split at h
  · rename_i hx
    cases h
    simp [value, hx]
  · obtain ⟨⟨c, e⟩, he, hv⟩ := spec_imp_exists (normalize_loop_spec x)
    simp only [he, bind_tc_ok] at h
    cases h
    exact hv

theorem mul_spec {x y z : number.Number} (h : number.mul x y = ok (some z)) :
    value z = value x * value y := by
  simp only [number.mul, lift, bind_tc_ok] at h
  split at h
  · cases h
  rename_i c hc
  split at h
  · cases h
  rename_i e he
  cases h
  have h₁ := I128.checked_mul_bv_spec x.coefficient y.coefficient
  have h₂ := I32.checked_add_bv_spec x.exponent y.exponent
  unfold I128.checked_mul at hc
  unfold I32.checked_add at he
  rw [hc] at h₁
  rw [he] at h₂
  simp only [value, h₁.2.2.1, h₂.2.2.1, Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact mul_mul_mul_comm _ _ _ _

private theorem le_loop_spec (x y : number.Number) :
    number.le_loop x.coefficient x.exponent y.coefficient y.exponent
      ⦃ fun b => b = true ↔ value x ≤ value y ⦄ := by
  unfold number.le_loop
  apply loop.spec_decr_nat (fun st => (st.2.1.val - st.2.2.2.val).natAbs)
    (fun st => value ⟨st.1, st.2.1⟩ = value x ∧ value ⟨st.2.2.1, st.2.2.2⟩ = value y)
  · rintro ⟨a, e, b, f⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    unfold number.le_loop.body
    by_cases hef : e > f
    · cases hc : I128.checked_mul a 2#i128 with
      | none =>
        simp only [if_pos hef, lift, bind_tc_ok, hc, spec_ok, decide_eq_true_eq, ← ha, ← hb]
        rcases overflow_order (x := ⟨a, e⟩) (y := ⟨b, f⟩) hef hc with ⟨hn, h⟩ | ⟨hp, h⟩
        · exact iff_of_true hn h.le
        · exact iff_of_false hp.not_gt h.not_ge
      | some c =>
        obtain ⟨g, eg, vg⟩ := lower_exponent hef
        have hlt : f.val < e.val := hef
        simp only [if_pos hef, lift, bind_tc_ok, hc, eg, spec_ok]
        exact ⟨⟨(double_value (x := ⟨a, e⟩) hc vg).trans ha, hb⟩, by omega⟩
    · by_cases hfe : f > e
      · cases hc : I128.checked_mul b 2#i128 with
        | none =>
          simp only [if_neg hef, if_pos hfe, lift, bind_tc_ok, hc, spec_ok, decide_eq_true_eq,
            ← ha, ← hb]
          rcases overflow_order (x := ⟨b, f⟩) (y := ⟨a, e⟩) hfe hc with ⟨hn, h⟩ | ⟨hp, h⟩
          · exact iff_of_false hn.not_gt h.not_ge
          · exact iff_of_true hp h.le
        | some c =>
          obtain ⟨g, eg, vg⟩ := lower_exponent hfe
          have hlt : e.val < f.val := hfe
          simp only [if_neg hef, if_pos hfe, lift, bind_tc_ok, hc, eg, spec_ok]
          exact ⟨⟨ha, (double_value (x := ⟨b, f⟩) hc vg).trans hb⟩, by omega⟩
      · have heq : e.val = f.val := le_antisymm (le_of_not_gt hef) (le_of_not_gt hfe)
        simp only [if_neg hef, if_neg hfe, spec_ok, decide_eq_true_eq, ← ha, ← hb]
        simp only [value, heq,
          IScalar.le_equiv, mul_le_mul_iff_left₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
          Int.cast_le]
  · exact ⟨rfl, rfl⟩

private theorem le_iff {x y : number.Number} {b : Bool} (h : number.le x y = ok b) :
    b = true ↔ value x ≤ value y := by
  unfold number.le at h
  split at h
  · rename_i hx
    cases h
    simp only [value, hx, show (0#i128).val = 0 from rfl, Int.cast_zero, zero_mul,
      decide_eq_true_eq, ge_iff_le, IScalar.le_equiv,
      mul_nonneg_iff_of_pos_right (zpow_pos (by norm_num : (0 : ℝ) < 2) _), Int.cast_nonneg_iff]
  split at h
  · rename_i hy
    cases h
    simp only [value, hy, show (0#i128).val = 0 from rfl, Int.cast_zero, zero_mul,
      decide_eq_true_eq, IScalar.le_equiv]
    rw [← zero_mul ((2 : ℝ) ^ x.exponent.val), mul_le_mul_iff_left₀ (zpow_pos (by norm_num) _),
      Int.cast_nonpos]
  obtain ⟨a, ea, va⟩ := spec_imp_exists (le_loop_spec x y)
  rwa [← Result.ok.inj (ea.symm.trans h)]

theorem le_spec {x y : number.Number} (h : number.le x y = ok true) : value x ≤ value y :=
  (le_iff h).mp rfl

theorem le_false_spec {x y : number.Number} (h : number.le x y = ok false) : value y < value x :=
  lt_of_not_ge fun he => Bool.false_ne_true ((le_iff h).mpr he)

end Mhd.LayerCertificate
