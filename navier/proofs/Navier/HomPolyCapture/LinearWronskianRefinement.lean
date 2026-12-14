import Mathlib.Analysis.Calculus.Deriv.Inv
import Navier.HomPolyCapture.MulDerivRefinement

/-!
# End-to-End Aeneas Refinement for `hom_add_aligned` and `hom_wronskian`

This module proves exact end-to-end Rust-to-real-mathematics refinement theorems for:
1. `hom_poly.kernel.hom_add_aligned` (exact scaled linear combination of two homogeneous
   polynomials of possibly different degrees over `ℝ`), and
2. `hom_poly.kernel.hom_wronskian` (exact real calculus Wronskian `W(f, g) = f' g - f g'`
   and its rational-function quotient-rule derivative `HasDerivAt (f / g) (W / g^2) u`
   over `ℝ`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.ElevateRefinement
open Navier.HomPolyCapture.I320ElevateEqualRefinement
open Navier.HomPolyCapture.MulDerivRefinement

namespace Navier.HomPolyCapture.LinearWronskianRefinement

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxHeartbeats 1200000

private theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem usize_add_one_spec (k : Usize) (hk : k.val + 1 ≤ Usize.max) :
    k + 1#usize ⦃ k' => k'.val = k.val + 1 ⦄ := by
  have h1 : (1#usize).val = 1 := rfl
  exact Usize.add_spec (x := k) (y := 1#usize) (by omega)

private theorem usize_sub_spec (a b : Usize) (h : b.val ≤ a.val) :
    a - b ⦃ r => r.val = a.val - b.val ⦄ :=
  spec_mono (Usize.sub_spec (x := a) (y := b) h) fun _ hr => hr.1

/-! ## 1. 9-Limb Unsigned Value and `i320_mul_i256` Refinement -/

/-- Little-endian unsigned value of a 9-limb `Array U64 9#usize`. -/
def mag9Val (a : Array U64 9#usize) : ℕ := prefixVal a 9

private theorem prefixVal_lt_pow {n : Usize} (a : Array U64 n) :
    ∀ k : ℕ, prefixVal a k < 2 ^ (64 * k) := by
  intro k
  induction k with
  | zero => simp [prefixVal]
  | succ k ih =>
    rw [prefixVal_succ]
    have hl : limbVal a k < 2 ^ 64 := by
      unfold limbVal
      cases h : a.val[k]? with
      | none => simp
      | some v =>
        simp only [Option.map_some, Option.getD_some]
        have := v.hBounds
        omega
    have hexp : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [hexp]
    have hpos : 0 < 2 ^ (64 * k) := Nat.pow_pos (by decide)
    have hle : limbVal a k + 1 ≤ 2 ^ 64 := hl
    nlinarith

private theorem mag9Val_set_add (a a' : Array U64 9#usize) {idx : ℕ} (v : U64)
    (hidx : idx < 9) (hset : a'.val = a.val.set idx v) :
    mag9Val a' + limbVal a idx * 2 ^ (64 * idx) = mag9Val a + v.val * 2 ^ (64 * idx) := by
  have hlen : a.val.length = 9 := by have := a.property; scalar_tac
  unfold mag9Val prefixVal
  have hmem : idx ∈ Finset.range 9 := Finset.mem_range.mpr hidx
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hsum_eq :
      ∑ k ∈ (Finset.range 9).erase idx, limbVal a' k * 2 ^ (64 * k) =
      ∑ k ∈ (Finset.range 9).erase idx, limbVal a k * 2 ^ (64 * k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : k ≠ idx := Finset.ne_of_mem_erase hk
    rw [limbVal_set_ne hne hset]
  rw [hsum_eq, limbVal_set_same (by omega) hset]
  ring

private theorem mul_mag5_by_mag4_row_loop0_spec
    (acc : Array U64 9#usize) (a_i : U64) (b : Array U64 4#usize) (i : Usize)
    (hi_lt5 : i.val < 5) :
    hom_poly.kernel.mul_mag5_by_mag4_row_loop0 acc a_i b i 0#u128 0#usize ⦃ p =>
      p.2.val < 2 ^ 64 ∧
      mag9Val p.1 + p.2.val * 2 ^ (64 * (i.val + 4)) =
        mag9Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val) ⦄ := by
  unfold hom_poly.kernel.mul_mag5_by_mag4_row_loop0
  have hlenb : b.val.length = 4 := by have := b.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, j) : Array U64 9#usize × U128 × Usize) => 4 - j.val)
    (inv := fun ((cur, carry, j) : Array U64 9#usize × U128 × Usize) =>
      j.val ≤ 4 ∧ carry.val < 2 ^ 64 ∧
      mag9Val cur + carry.val * 2 ^ (64 * (i.val + j.val)) =
        mag9Val acc + a_i.val * prefixVal b j.val * 2 ^ (64 * i.val))
    (post := fun (p : Array U64 9#usize × U128) =>
      p.2.val < 2 ^ 64 ∧
      mag9Val p.1 + p.2.val * 2 ^ (64 * (i.val + 4)) =
        mag9Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val))
    _ (acc, 0#u128, 0#usize) ?_ ?_
  · rintro ⟨cur, carry, j⟩ ⟨hj_le, hc_lt, hinv⟩
    unfold hom_poly.kernel.mul_mag5_by_mag4_row_loop0.body
    dsimp only
    have hlenc : cur.val.length = 9 := by have := cur.property; scalar_tac
    by_cases hlt : j < 4#usize
    · rw [if_pos hlt]
      have hj_lt : j.val < 4 := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨idx, hidx_call, hidx_val⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := j) (by scalar_tac))
      rw [hidx_call, bind_tc_ok]
      rw [array_index_usize_eq cur idx (by omega), bind_tc_ok, lift_ok, bind_tc_ok, lift_ok, bind_tc_ok]
      rw [array_index_usize_eq b j (by omega), bind_tc_ok, lift_ok, bind_tc_ok]
      set ci := cur.val[idx.val]'(by omega)
      set bj := b.val[j.val]'(by omega)
      have hci_eq : limbVal cur idx.val = ci.val := limbVal_eq_getElem cur (by omega)
      have hbj_eq : limbVal b j.val = bj.val := limbVal_eq_getElem b (by omega)
      have hcci : (UScalar.cast .U128 ci).val = ci.val := by
        simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ci (by decide)]
      have hca : (UScalar.cast .U128 a_i).val = a_i.val := by
        simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 a_i (by decide)]
      have hcbj : (UScalar.cast .U128 bj).val = bj.val := by
        simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 bj (by decide)]
      have hci_lt : ci.val < 2 ^ 64 := by have := ci.hBounds; omega
      have hai_lt : a_i.val < 2 ^ 64 := by have := a_i.hBounds; omega
      have hbj_lt : bj.val < 2 ^ 64 := by have := bj.hBounds; omega
      have hprod_le : a_i.val * bj.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (Nat.le_pred_of_lt hai_lt) (Nat.le_pred_of_lt hbj_lt)
      have hmax1 : (2 ^ 64 - 1) * (2 ^ 64 - 1) ≤ U128.max := by scalar_tac
      have hmax2 : (2 ^ 64 - 1) + (2 ^ 64 - 1) * (2 ^ 64 - 1) ≤ U128.max := by scalar_tac
      have hmax3 : (2 ^ 64 - 1) + (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) ≤ U128.max := by scalar_tac
      obtain ⟨pr, hpr_call, hpr_val⟩ := spec_imp_exists
        (U128.mul_spec (x := UScalar.cast .U128 a_i) (y := UScalar.cast .U128 bj)
          (by rw [hca, hcbj]; exact le_trans hprod_le hmax1))
      rw [hpr_call, bind_tc_ok]
      obtain ⟨s1, hs1_call, hs1_val⟩ := spec_imp_exists
        (U128.add_spec (x := UScalar.cast .U128 ci) (y := pr)
          (by rw [hcci, hpr_val, hca, hcbj]; omega))
      rw [hs1_call, bind_tc_ok]
      obtain ⟨curv, hcv_call, hcv_val⟩ := spec_imp_exists
        (U128.add_spec (x := s1) (y := carry)
          (by rw [hs1_val, hcci, hpr_val, hca, hcbj]; omega))
      rw [hcv_call, bind_tc_ok, lift_ok, bind_tc_ok]
      obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur idx (UScalar.cast .U64 curv) (by omega)
      rw [hupd_call, bind_tc_ok]
      obtain ⟨carry1, hshr_call, hshr_div, hc1_lt⟩ := spec_imp_exists (u128_shr64_eq_div curv)
      rw [hshr_call, bind_tc_ok]
      obtain ⟨j1, hj1_call, hj1_val⟩ := spec_imp_exists (usize_add_one_spec j (by scalar_tac))
      rw [hj1_call, bind_tc_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, hc1_lt, ?_⟩, by omega⟩
      have hcurv_eq : curv.val = ci.val + a_i.val * bj.val + carry.val := by
        rw [hcv_val, hs1_val, hcci, hpr_val, hca, hcbj]
      have hsplit : (UScalar.cast .U64 curv).val + carry1.val * 2 ^ 64 = curv.val := by
        have h := u128_split_64 curv
        rw [Nat.shiftRight_eq_div_pow] at h
        rw [hshr_div]; exact h
      have hupd_mag := mag9Val_set_add cur cur1 (UScalar.cast .U64 curv) (by omega) hupd_set
      rw [hci_eq] at hupd_mag
      have hexp1 : 2 ^ (64 * (i.val + (j.val + 1))) = 2 ^ 64 * 2 ^ (64 * (i.val + j.val)) := by
        have : 64 * (i.val + (j.val + 1)) = 64 + 64 * (i.val + j.val) := by omega
        rw [this, pow_add]
      have hexp2 : 2 ^ (64 * (i.val + j.val)) = 2 ^ (64 * j.val) * 2 ^ (64 * i.val) := by
        have : 64 * (i.val + j.val) = 64 * j.val + 64 * i.val := by omega
        rw [this, pow_add]
      rw [hj1_val, prefixVal_succ, hbj_eq, hexp1]
      rw [hidx_val] at hupd_mag
      have hstep :
          mag9Val cur1 + carry1.val * (2 ^ 64 * 2 ^ (64 * (i.val + j.val))) =
            mag9Val cur + carry.val * 2 ^ (64 * (i.val + j.val)) +
              a_i.val * bj.val * 2 ^ (64 * (i.val + j.val)) := by
        have h1 : (UScalar.cast .U64 curv).val * 2 ^ (64 * (i.val + j.val)) +
            carry1.val * (2 ^ 64 * 2 ^ (64 * (i.val + j.val))) =
            (ci.val + a_i.val * bj.val + carry.val) * 2 ^ (64 * (i.val + j.val)) := by
          rw [← hcurv_eq, ← hsplit]; ring
        linarith
      rw [hstep, hinv, hexp2]
      ring
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hj4 : j.val = 4 := by
        have : ¬ j.val < 4 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨hc_lt, ?_⟩
      rw [mag4Val_eq_prefixVal]
      simpa [hj4] using hinv
  · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩

private theorem mul_mag5_by_mag4_row_loop1_spec
    (acc : Array U64 9#usize) (carry : U128) (k : Usize)
    (hk_le : k.val ≤ 9) (hc_lt : carry.val < 2 ^ 64)
    (hbound : mag9Val acc + carry.val * 2 ^ (64 * k.val) < 2 ^ 576) :
    hom_poly.kernel.mul_mag5_by_mag4_row_loop1 acc carry k ⦃ out =>
      mag9Val out = mag9Val acc + carry.val * 2 ^ (64 * k.val) ⦄ := by
  unfold hom_poly.kernel.mul_mag5_by_mag4_row_loop1
  refine loop.spec_decr_nat
    (measure := fun ((_, _, kk) : Array U64 9#usize × U128 × Usize) => 9 - kk.val)
    (inv := fun ((cur, c, kk) : Array U64 9#usize × U128 × Usize) =>
      kk.val ≤ 9 ∧ c.val < 2 ^ 64 ∧
      mag9Val cur + c.val * 2 ^ (64 * kk.val) = mag9Val acc + carry.val * 2 ^ (64 * k.val))
    (post := fun (out : Array U64 9#usize) =>
      mag9Val out = mag9Val acc + carry.val * 2 ^ (64 * k.val))
    _ (acc, carry, k) ?_ ?_
  · rintro ⟨cur, c, kk⟩ ⟨hkk_le, hc_lt', hinv⟩
    unfold hom_poly.kernel.mul_mag5_by_mag4_row_loop1.body
    dsimp only
    have hlenc : cur.val.length = 9 := by have := cur.property; scalar_tac
    by_cases hcnz : c ≠ 0#u128
    · rw [if_pos (bne_iff_ne.mpr hcnz)]
      by_cases hlt : kk < 9#usize
      · rw [if_pos hlt]
        have hkk_lt : kk.val < 9 := (UScalar.lt_equiv _ _).mp hlt
        rw [array_index_usize_eq cur kk (by omega), bind_tc_ok, lift_ok, bind_tc_ok]
        set ck := cur.val[kk.val]'(by omega)
        have hck_eq : limbVal cur kk.val = ck.val := limbVal_eq_getElem cur (by omega)
        have hcck : (UScalar.cast .U128 ck).val = ck.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ck (by decide)]
        have hck_lt : ck.val < 2 ^ 64 := by have := ck.hBounds; omega
        have hmax_add : (2 ^ 64 - 1) + (2 ^ 64 - 1) ≤ U128.max := by scalar_tac
        obtain ⟨curv, hcv_call, hcv_val⟩ := spec_imp_exists
          (U128.add_spec (x := UScalar.cast .U128 ck) (y := c)
            (by rw [hcck]; omega))
        rw [hcv_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur kk (UScalar.cast .U64 curv) (by omega)
        rw [hupd_call, bind_tc_ok]
        obtain ⟨c1, hshr_call, hshr_div, hc1_lt⟩ := spec_imp_exists (u128_shr64_eq_div curv)
        rw [hshr_call, bind_tc_ok]
        obtain ⟨kk1, hkk1_call, hkk1_val⟩ := spec_imp_exists (usize_add_one_spec kk (by scalar_tac))
        rw [hkk1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        refine ⟨⟨by omega, hc1_lt, ?_⟩, by omega⟩
        have hsplit : (UScalar.cast .U64 curv).val + c1.val * 2 ^ 64 = curv.val := by
          have h := u128_split_64 curv
          rw [Nat.shiftRight_eq_div_pow] at h
          rw [hshr_div]; exact h
        have hupd_mag := mag9Val_set_add cur cur1 (UScalar.cast .U64 curv) (by omega) hupd_set
        rw [hck_eq] at hupd_mag
        have hexp : 2 ^ (64 * (kk.val + 1)) = 2 ^ 64 * 2 ^ (64 * kk.val) := by
          have : 64 * (kk.val + 1) = 64 + 64 * kk.val := by omega
          rw [this, pow_add]
        rw [hkk1_val, hexp]
        have hstep :
            mag9Val cur1 + c1.val * (2 ^ 64 * 2 ^ (64 * kk.val)) =
              mag9Val cur + c.val * 2 ^ (64 * kk.val) := by
          have h1 : (UScalar.cast .U64 curv).val * 2 ^ (64 * kk.val) +
              c1.val * (2 ^ 64 * 2 ^ (64 * kk.val)) =
              (ck.val + c.val) * 2 ^ (64 * kk.val) := by
            rw [← hcck, ← hcv_val, ← hsplit]; ring
          linarith
        rw [hstep, hinv]
      · rw [if_neg hlt, WP.spec_ok]
        have hkk9 : kk.val = 9 := by
          have : ¬ kk.val < 9 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
          omega
        have hc0 : c.val = 0 := by
          have hlt576 : mag9Val cur + c.val * 2 ^ (64 * 9) < 2 ^ 576 := by
            rw [← hkk9, hinv]; exact hbound
          have hpow : 64 * 9 = 576 := by decide
          rw [hpow] at hlt576
          by_contra hne
          have hge1 : 1 ≤ c.val := Nat.pos_of_ne_zero hne
          have : 2 ^ 576 ≤ c.val * 2 ^ 576 := by nlinarith
          omega
        simpa [hc0] using hinv
    · push Not at hcnz
      rw [if_neg (by rw [hcnz]; decide), WP.spec_ok]
      have hc0 : c.val = 0 := by rw [hcnz]; rfl
      simpa [hc0] using hinv
  · exact ⟨hk_le, hc_lt, rfl⟩

theorem mul_mag5_by_mag4_row_spec
    (acc : Array U64 9#usize) (a_i : U64) (b : Array U64 4#usize) (i : Usize)
    (hi_lt5 : i.val < 5)
    (hbound : mag9Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val) < 2 ^ 576) :
    hom_poly.kernel.mul_mag5_by_mag4_row acc a_i b i ⦃ out =>
      mag9Val out = mag9Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val) ⦄ := by
  unfold hom_poly.kernel.mul_mag5_by_mag4_row
  obtain ⟨⟨acc1, carry⟩, h0_call, hc_lt, h0_eq⟩ := spec_imp_exists
    (mul_mag5_by_mag4_row_loop0_spec acc a_i b i hi_lt5)
  dsimp only at hc_lt h0_eq
  rw [h0_call, bind_tc_ok]
  change (do let k ← i + 4#usize; hom_poly.kernel.mul_mag5_by_mag4_row_loop1 acc1 carry k) ⦃ _ ⦄
  obtain ⟨k, hk_call, hk_val⟩ := spec_imp_exists
    (Usize.add_spec (x := i) (y := 4#usize) (by scalar_tac))
  rw [hk_call, bind_tc_ok]
  have h4v : (4#usize).val = 4 := rfl
  refine spec_mono (mul_mag5_by_mag4_row_loop1_spec acc1 carry k (by omega) hc_lt
    (by rw [hk_val, h4v, h0_eq]; exact hbound)) fun out hout => ?_
  rw [hout, hk_val, h4v, h0_eq]

private theorem limbVal_mul_pow_le_mag9Val (a : Array U64 9#usize) {k : ℕ} (hk : k < 9) :
    limbVal a k * 2 ^ (64 * k) ≤ mag9Val a := by
  unfold mag9Val prefixVal
  exact Finset.single_le_sum (f := fun j => limbVal a j * 2 ^ (64 * j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

@[step]
theorem i320_mul_i256_spec (a : hom_poly.kernel.I320) (b : hom_poly.kernel.I256) :
    hom_poly.kernel.i320_mul_i256 a b ⦃ o =>
      match o with
      | none => 2 ^ 320 ≤ mag5Val a.limbs * mag4Val b.limbs
      | some r => i320Canonical r ∧ i320Val r = i320Val a * i256Val b ⦄ := by
  unfold hom_poly.kernel.i320_mul_i256
  obtain ⟨bz1, hbz1_call, hbz1_iff⟩ := spec_imp_exists (i320_is_zero_spec a)
  rw [hbz1_call, bind_tc_ok]
  cases bz1 with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    have ha0 : mag5Val a.limbs = 0 := hbz1_iff.mp rfl
    have hneg : hom_poly.kernel.I320_ZERO.negative = false := by
      unfold hom_poly.kernel.I320_ZERO; rfl
    refine ⟨(fun h => by rw [hneg] at h; cases h), ?_⟩
    unfold i320Val
    have hz : mag5Val hom_poly.kernel.I320_ZERO.limbs = 0 := by
      unfold hom_poly.kernel.I320_ZERO; exact prefixVal_repeat_zero 5
    simp [hz, hneg, ha0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ha_nz : mag5Val a.limbs ≠ 0 := fun h => Bool.false_ne_true (hbz1_iff.mpr h)
    obtain ⟨bz2, hbz2_call, hbz2_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec b)
    rw [hbz2_call, bind_tc_ok]
    cases bz2 with
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      have hb0 : mag4Val b.limbs = 0 := hbz2_iff.mp rfl
      have hneg : hom_poly.kernel.I320_ZERO.negative = false := by
        unfold hom_poly.kernel.I320_ZERO; rfl
      refine ⟨(fun h => by rw [hneg] at h; cases h), ?_⟩
      unfold i320Val i256Val
      have hz : mag5Val hom_poly.kernel.I320_ZERO.limbs = 0 := by
        unfold hom_poly.kernel.I320_ZERO; exact prefixVal_repeat_zero 5
      simp [hz, hneg, hb0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb_nz : mag4Val b.limbs ≠ 0 := fun h => Bool.false_ne_true (hbz2_iff.mpr h)
      have hlena : a.limbs.val.length = 5 := by have := a.limbs.property; scalar_tac
      have hloop :
          hom_poly.kernel.i320_mul_i256_loop a b (Array.repeat 9#usize 0#u64) 0#usize ⦃ p =>
            p.1 = a ∧ p.2.1 = b ∧ mag9Val p.2.2 = mag5Val a.limbs * mag4Val b.limbs ⦄ := by
        unfold hom_poly.kernel.i320_mul_i256_loop
        refine loop.spec_decr_nat
          (measure := fun ((_, i) : Array U64 9#usize × Usize) => 5 - i.val)
          (inv := fun ((acc, i) : Array U64 9#usize × Usize) =>
            i.val ≤ 5 ∧ mag9Val acc = prefixVal a.limbs i.val * mag4Val b.limbs)
          (post := fun (p : hom_poly.kernel.I320 × hom_poly.kernel.I256 × Array U64 9#usize) =>
            p.1 = a ∧ p.2.1 = b ∧ mag9Val p.2.2 = mag5Val a.limbs * mag4Val b.limbs)
          _ (Array.repeat 9#usize 0#u64, 0#usize) ?_ ?_
        · rintro ⟨acc, i⟩ ⟨hi_le, hinv⟩
          unfold hom_poly.kernel.i320_mul_i256_loop.body
          dsimp only
          by_cases hlt : i < 5#usize
          · rw [if_pos hlt]
            have hi_lt : i.val < 5 := (UScalar.lt_equiv _ _).mp hlt
            rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
            set ai := a.limbs.val[i.val]'(by omega)
            have hai_eq : limbVal a.limbs i.val = ai.val := limbVal_eq_getElem a.limbs (by omega)
            have hbound : mag9Val acc + ai.val * mag4Val b.limbs * 2 ^ (64 * i.val) < 2 ^ 576 := by
              have heq : mag9Val acc + ai.val * mag4Val b.limbs * 2 ^ (64 * i.val) =
                  prefixVal a.limbs (i.val + 1) * mag4Val b.limbs := by
                rw [hinv, prefixVal_succ, hai_eq]; ring
              rw [heq]
              have ha_lt : prefixVal a.limbs (i.val + 1) < 2 ^ 320 := by
                have h1 := prefixVal_lt_pow a.limbs (i.val + 1)
                have h2 : 2 ^ (64 * (i.val + 1)) ≤ 2 ^ 320 :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hb_lt : mag4Val b.limbs < 2 ^ 256 := by
                rw [mag4Val_eq_prefixVal]
                simpa using prefixVal_lt_pow b.limbs 4
              have hmul : prefixVal a.limbs (i.val + 1) * mag4Val b.limbs < 2 ^ 320 * 2 ^ 256 :=
                Nat.mul_lt_mul'' ha_lt hb_lt
              have hpow : 2 ^ 320 * 2 ^ 256 = 2 ^ 576 := by rw [← pow_add]
              omega
            obtain ⟨acc1, hrow_call, hrow_eq⟩ := spec_imp_exists
              (mul_mag5_by_mag4_row_spec acc ai b.limbs i hi_lt hbound)
            rw [hrow_call, bind_tc_ok]
            obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
            rw [hi1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            rw [hi1_val, hrow_eq, hinv, prefixVal_succ, hai_eq]; ring
          · rw [if_neg hlt, WP.spec_ok]
            dsimp only
            have hi5 : i.val = 5 := by
              have : ¬ i.val < 5 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
              omega
            refine ⟨rfl, rfl, ?_⟩
            unfold mag5Val
            simpa [hi5] using hinv
        · refine ⟨by scalar_tac, ?_⟩
          unfold mag9Val
          rw [prefixVal_repeat_zero 9]
          simp [prefixVal]
      obtain ⟨⟨a1, b3, acc1⟩, hcall, ha1_eq, hb3_eq, hacc_eq⟩ := spec_imp_exists hloop
      dsimp only at ha1_eq hb3_eq hacc_eq
      have hlen9 : acc1.val.length = 9 := by have := acc1.property; scalar_tac
      change (do
        let (a1, b3, acc1) ← hom_poly.kernel.i320_mul_i256_loop a b (Array.repeat 9#usize 0#u64) 0#usize
        let i ← Array.index_usize acc1 5#usize
        if i != 0#u64 then ok none
        else
          let i1 ← Array.index_usize acc1 6#usize
          if i1 != 0#u64 then ok none
          else
            let i2 ← Array.index_usize acc1 7#usize
            if i2 != 0#u64 then ok none
            else
              let i3 ← Array.index_usize acc1 8#usize
              if i3 != 0#u64 then ok none
              else
                let i4 ← Array.index_usize acc1 0#usize
                let i5 ← Array.index_usize acc1 1#usize
                let i6 ← Array.index_usize acc1 2#usize
                let i7 ← Array.index_usize acc1 3#usize
                let i8 ← Array.index_usize acc1 4#usize
                ok (some ({ negative := (a1.negative != b3.negative),
                            limbs := Array.make 5#usize [i4, i5, i6, i7, i8] } : hom_poly.kernel.I320))) ⦃ _ ⦄
      rw [hcall, bind_tc_ok]
      change (do
        let i ← Array.index_usize acc1 5#usize
        if i != 0#u64 then ok none
        else
          let i1 ← Array.index_usize acc1 6#usize
          if i1 != 0#u64 then ok none
          else
            let i2 ← Array.index_usize acc1 7#usize
            if i2 != 0#u64 then ok none
            else
              let i3 ← Array.index_usize acc1 8#usize
              if i3 != 0#u64 then ok none
              else
                let i4 ← Array.index_usize acc1 0#usize
                let i5 ← Array.index_usize acc1 1#usize
                let i6 ← Array.index_usize acc1 2#usize
                let i7 ← Array.index_usize acc1 3#usize
                let i8 ← Array.index_usize acc1 4#usize
                ok (some ({ negative := (a1.negative != b3.negative),
                            limbs := Array.make 5#usize [i4, i5, i6, i7, i8] } : hom_poly.kernel.I320))) ⦃ _ ⦄
      rw [array_index_usize_eq acc1 5#usize (by scalar_tac), bind_tc_ok]
      by_cases c5 : acc1.val[(5#usize).val]'(by scalar_tac) ≠ 0#u64
      · rw [if_pos (bne_iff_ne.mpr c5), WP.spec_ok]; dsimp only
        have hp : 1 ≤ limbVal acc1 5 := by
          rw [limbVal_eq_getElem acc1 (by omega)]
          have : (acc1.val[(5#usize).val]'(by scalar_tac)).val ≠ 0 :=
            fun h => c5 (UScalar.eq_of_val_eq (by simpa using h))
          change 1 ≤ (acc1.val[(5#usize).val]'(by scalar_tac)).val; omega
        rw [← hacc_eq]
        calc 2 ^ 320 = 1 * 2 ^ (64 * 5) := by norm_num
          _ ≤ limbVal acc1 5 * 2 ^ (64 * 5) := Nat.mul_le_mul_right _ hp
          _ ≤ mag9Val acc1 := limbVal_mul_pow_le_mag9Val acc1 (by decide)
      · push Not at c5
        rw [if_neg (by rw [c5]; decide)]
        rw [array_index_usize_eq acc1 6#usize (by scalar_tac), bind_tc_ok]
        by_cases c6 : acc1.val[(6#usize).val]'(by scalar_tac) ≠ 0#u64
        · rw [if_pos (bne_iff_ne.mpr c6), WP.spec_ok]; dsimp only
          have hp : 1 ≤ limbVal acc1 6 := by
            rw [limbVal_eq_getElem acc1 (by omega)]
            have : (acc1.val[(6#usize).val]'(by scalar_tac)).val ≠ 0 :=
              fun h => c6 (UScalar.eq_of_val_eq (by simpa using h))
            change 1 ≤ (acc1.val[(6#usize).val]'(by scalar_tac)).val; omega
          rw [← hacc_eq]
          calc 2 ^ 320 ≤ 1 * 2 ^ (64 * 6) := by norm_num
            _ ≤ limbVal acc1 6 * 2 ^ (64 * 6) := Nat.mul_le_mul_right _ hp
            _ ≤ mag9Val acc1 := limbVal_mul_pow_le_mag9Val acc1 (by decide)
        · push Not at c6
          rw [if_neg (by rw [c6]; decide)]
          rw [array_index_usize_eq acc1 7#usize (by scalar_tac), bind_tc_ok]
          by_cases c7 : acc1.val[(7#usize).val]'(by scalar_tac) ≠ 0#u64
          · rw [if_pos (bne_iff_ne.mpr c7), WP.spec_ok]; dsimp only
            have hp : 1 ≤ limbVal acc1 7 := by
              rw [limbVal_eq_getElem acc1 (by omega)]
              have : (acc1.val[(7#usize).val]'(by scalar_tac)).val ≠ 0 :=
                fun h => c7 (UScalar.eq_of_val_eq (by simpa using h))
              change 1 ≤ (acc1.val[(7#usize).val]'(by scalar_tac)).val; omega
            rw [← hacc_eq]
            calc 2 ^ 320 ≤ 1 * 2 ^ (64 * 7) := by norm_num
              _ ≤ limbVal acc1 7 * 2 ^ (64 * 7) := Nat.mul_le_mul_right _ hp
              _ ≤ mag9Val acc1 := limbVal_mul_pow_le_mag9Val acc1 (by decide)
          · push Not at c7
            rw [if_neg (by rw [c7]; decide)]
            rw [array_index_usize_eq acc1 8#usize (by scalar_tac), bind_tc_ok]
            by_cases c8 : acc1.val[(8#usize).val]'(by scalar_tac) ≠ 0#u64
            · rw [if_pos (bne_iff_ne.mpr c8), WP.spec_ok]; dsimp only
              have hp : 1 ≤ limbVal acc1 8 := by
                rw [limbVal_eq_getElem acc1 (by omega)]
                have : (acc1.val[(8#usize).val]'(by scalar_tac)).val ≠ 0 :=
                  fun h => c8 (UScalar.eq_of_val_eq (by simpa using h))
                change 1 ≤ (acc1.val[(8#usize).val]'(by scalar_tac)).val; omega
              rw [← hacc_eq]
              calc 2 ^ 320 ≤ 1 * 2 ^ (64 * 8) := by norm_num
                _ ≤ limbVal acc1 8 * 2 ^ (64 * 8) := Nat.mul_le_mul_right _ hp
                _ ≤ mag9Val acc1 := limbVal_mul_pow_le_mag9Val acc1 (by decide)
            · push Not at c8
              rw [if_neg (by rw [c8]; decide)]
              rw [array_index_usize_eq acc1 0#usize (by scalar_tac), bind_tc_ok]
              rw [array_index_usize_eq acc1 1#usize (by scalar_tac), bind_tc_ok]
              rw [array_index_usize_eq acc1 2#usize (by scalar_tac), bind_tc_ok]
              rw [array_index_usize_eq acc1 3#usize (by scalar_tac), bind_tc_ok]
              rw [array_index_usize_eq acc1 4#usize (by scalar_tac), bind_tc_ok, WP.spec_ok]
              dsimp only
              set l0 := acc1.val[(0#usize).val]'(by scalar_tac)
              set l1 := acc1.val[(1#usize).val]'(by scalar_tac)
              set l2 := acc1.val[(2#usize).val]'(by scalar_tac)
              set l3 := acc1.val[(3#usize).val]'(by scalar_tac)
              set l4 := acc1.val[(4#usize).val]'(by scalar_tac)
              set arr5 : Array U64 5#usize := Array.make 5#usize [l0, l1, l2, l3, l4]
              have hlen5 : arr5.val.length = 5 := by have := arr5.property; scalar_tac
              have hmag5_eq : mag5Val arr5 = mag9Val acc1 := by
                have ha0 : limbVal arr5 0 = l0.val := by rw [limbVal_eq_getElem arr5 (by omega)]; rfl
                have ha1 : limbVal arr5 1 = l1.val := by rw [limbVal_eq_getElem arr5 (by omega)]; rfl
                have ha2 : limbVal arr5 2 = l2.val := by rw [limbVal_eq_getElem arr5 (by omega)]; rfl
                have ha3 : limbVal arr5 3 = l3.val := by rw [limbVal_eq_getElem arr5 (by omega)]; rfl
                have ha4 : limbVal arr5 4 = l4.val := by rw [limbVal_eq_getElem arr5 (by omega)]; rfl
                have hb0 : limbVal acc1 0 = l0.val := limbVal_eq_getElem acc1 (by omega)
                have hb1 : limbVal acc1 1 = l1.val := limbVal_eq_getElem acc1 (by omega)
                have hb2 : limbVal acc1 2 = l2.val := limbVal_eq_getElem acc1 (by omega)
                have hb3 : limbVal acc1 3 = l3.val := limbVal_eq_getElem acc1 (by omega)
                have hb4 : limbVal acc1 4 = l4.val := limbVal_eq_getElem acc1 (by omega)
                have hb5 : limbVal acc1 5 = 0 := by
                  rw [limbVal_eq_getElem acc1 (by omega)]; change (acc1.val[(5#usize).val]'(by scalar_tac)).val = 0
                  rw [c5]; rfl
                have hb6 : limbVal acc1 6 = 0 := by
                  rw [limbVal_eq_getElem acc1 (by omega)]; change (acc1.val[(6#usize).val]'(by scalar_tac)).val = 0
                  rw [c6]; rfl
                have hb7 : limbVal acc1 7 = 0 := by
                  rw [limbVal_eq_getElem acc1 (by omega)]; change (acc1.val[(7#usize).val]'(by scalar_tac)).val = 0
                  rw [c7]; rfl
                have hb8 : limbVal acc1 8 = 0 := by
                  rw [limbVal_eq_getElem acc1 (by omega)]; change (acc1.val[(8#usize).val]'(by scalar_tac)).val = 0
                  rw [c8]; rfl
                unfold mag5Val mag9Val prefixVal
                simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
                rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
                ring
              have hmag5_nz : mag5Val arr5 ≠ 0 := by
                rw [hmag5_eq, hacc_eq]; exact Nat.mul_ne_zero ha_nz hb_nz
              refine ⟨fun _ => hmag5_nz, ?_⟩
              unfold i320Val i256Val
              dsimp only
              rw [ha1_eq, hb3_eq, hmag5_eq, hacc_eq]
              have hmul_z : ((mag5Val a.limbs * mag4Val b.limbs : ℕ) : ℤ) =
                  (mag5Val a.limbs : ℤ) * (mag4Val b.limbs : ℤ) := by push_cast; rfl
              rw [hmul_z]
              cases a.negative <;> cases b.negative <;> simp

/-! ## 2. Exact Refinement of `hom_add_aligned` -/

theorem hom_add_aligned_loop_spec
    (scale_a scale_b : hom_poly.kernel.I256) (target_deg : Usize)
    (ht_le : target_deg.val ≤ 32)
    (ea eb : Array hom_poly.kernel.I320 33#usize)
    (init : Array hom_poly.kernel.I256 33#usize)
    (hinit : ∀ j < 33, coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_add_aligned_loop scale_a scale_b target_deg ea eb init true 0#usize ⦃ out =>
      out.2 = true →
        (∀ k ≤ target_deg.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) =
            i320Val (i320At ea k) * i256Val scale_a +
              i320Val (i320At eb k) * i256Val scale_b) ∧
        (∀ k, target_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO) ⦄ := by
  unfold hom_poly.kernel.hom_add_aligned_loop
  have hlena : ea.val.length = 33 := by have := ea.property; scalar_tac
  have hlenb : eb.val.length = 33 := by have := eb.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, k) : Array hom_poly.kernel.I256 33#usize × Bool × Usize) =>
      target_deg.val + 1 - k.val)
    (inv := fun ((cur, ok1, k) : Array hom_poly.kernel.I256 33#usize × Bool × Usize) =>
      k.val ≤ target_deg.val + 1 ∧
      (ok1 = true →
        (∀ j < k.val,
          i256Canonical (coeffAt cur j) ∧
          i256Val (coeffAt cur j) =
            i320Val (i320At ea j) * i256Val scale_a +
              i320Val (i320At eb j) * i256Val scale_b) ∧
        (∀ j, k.val ≤ j → j < 33 → coeffAt cur j = hom_poly.kernel.I256_ZERO)))
    (post := fun (out : Array hom_poly.kernel.I256 33#usize × Bool) =>
      out.2 = true →
        (∀ k ≤ target_deg.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) =
            i320Val (i320At ea k) * i256Val scale_a +
              i320Val (i320At eb k) * i256Val scale_b) ∧
        (∀ k, target_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO))
    _ (init, true, 0#usize) ?_ ?_
  · rintro ⟨cur, ok1, k⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.hom_add_aligned_loop.body
    dsimp only
    have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
    by_cases hle : k ≤ target_deg
    · rw [if_pos hle]
      have hk_le_t : k.val ≤ target_deg.val := (UScalar.le_equiv _ _).mp hle
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hpref, htail⟩ := hinv rfl
        obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
        rw [array_index_usize_eq ea k (by omega), bind_tc_ok]
        set eak := ea.val[k.val]'(by omega)
        have heak_eq : i320At ea k.val = eak := i320At_eq_getElem ea (by omega)
        obtain ⟨opa, hopa_call, hopa_post⟩ := spec_imp_exists (i320_mul_i256_spec eak scale_a)
        rw [hopa_call, bind_tc_ok]
        rw [array_index_usize_eq eb k (by omega), bind_tc_ok]
        set ebk := eb.val[k.val]'(by omega)
        have hebk_eq : i320At eb k.val = ebk := i320At_eq_getElem eb (by omega)
        obtain ⟨opb, hopb_call, hopb_post⟩ := spec_imp_exists (i320_mul_i256_spec ebk scale_b)
        rw [hopb_call, bind_tc_ok]
        cases opa with
        | none =>
          dsimp only; rw [bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        | some pa =>
          dsimp only; dsimp only at hopa_post
          cases opb with
          | none =>
            dsimp only; rw [bind_tc_ok]
            change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
            rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | some pb =>
            dsimp only; dsimp only at hopb_post
            obtain ⟨om, hom_call, _⟩ := spec_imp_exists (add_mag5_spec pa.limbs pb.limbs)
            rw [hom_call, bind_tc_ok]
            cases om with
            | none =>
              dsimp only; rw [bind_tc_ok]
              change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
              rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
              exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
            | some _ =>
              dsimp only
              obtain ⟨os, hos_call, hos_post⟩ := spec_imp_exists (i320_add_spec pa pb)
              rw [hos_call, bind_tc_ok]
              cases os with
              | none =>
                dsimp only; rw [bind_tc_ok]
                change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
                rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
              | some sum =>
                dsimp only; dsimp only at hos_post
                obtain ⟨onw, honw_call, honw_post⟩ := spec_imp_exists (i320_to_i256_spec sum)
                rw [honw_call, bind_tc_ok]
                cases onw with
                | none =>
                  dsimp only; rw [bind_tc_ok]
                  change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
                  rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                  exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
                | some narrow =>
                  dsimp only; dsimp only at honw_post
                  obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur k narrow (by omega)
                  rw [hupd_call, bind_tc_ok, bind_tc_ok]
                  change (do let k1 ← k + 1#usize; ok (cont (cur1, true, k1))) ⦃ _ ⦄
                  rw [hk1_call, bind_tc_ok, WP.spec_ok]
                  dsimp only
                  refine ⟨⟨by omega, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
                  · intro j hj
                    by_cases hjk : j = k.val
                    · subst hjk
                      rw [coeffAt_set_same cur cur1 (by omega) hupd_set]
                      refine ⟨honw_post.1, ?_⟩
                      rw [honw_post.2, hos_post.2, hopa_post.2, hopb_post.2, heak_eq, hebk_eq]
                    · rw [coeffAt_set_ne cur cur1 hjk hupd_set]
                      exact hpref j (by omega)
                  · intro j hjk1 hj33
                    rw [coeffAt_set_ne cur cur1 (by omega) hupd_set]
                    exact htail j (by omega) hj33
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_eq : k.val = target_deg.val + 1 := by
        have : ¬ k.val ≤ target_deg.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hpref, htail⟩ := hinv hok
      exact ⟨fun j hj => hpref j (by omega), fun j hjt hj33 => htail j (by omega) hj33⟩
  · exact ⟨by scalar_tac, fun _ => ⟨fun j hj => by scalar_tac, fun j _ hj33 => hinit j hj33⟩⟩

/-- End-to-end Rust-to-real-mathematics refinement for `hom_poly.kernel.hom_add_aligned`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    `res.poly.degree = max a.degree b.degree ≤ 32`, every output coefficient is canonical,
    trailing slots above `res.poly.degree` are `I256_ZERO`, and `res.poly` evaluates to
    the EXACT scaled linear combination `scale_a * a(u) + scale_b * b(u)` at EVERY real `u : ℝ`. -/
theorem hom_add_aligned_sound_end_to_end
    (a : hom_poly.kernel.HomPoly) (scale_a : hom_poly.kernel.I256)
    (b : hom_poly.kernel.HomPoly) (scale_b : hom_poly.kernel.I256)
    (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_add_aligned a scale_a b scale_b = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    res.poly.degree.val = max a.degree.val b.degree.val ∧
    res.poly.degree.val ≤ 32 ∧
    (∀ k < 33, i256Canonical (polyCoeff res.poly k)) ∧
    (∀ k, res.poly.degree.val < k → k < 33 → polyCoeff res.poly k = hom_poly.kernel.I256_ZERO) ∧
    (∀ u : ℝ,
      homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u =
        (i256Val scale_a : ℝ) * homEval a.degree.val (fun k => (i256Val (polyCoeff a k) : ℝ)) u +
          (i256Val scale_b : ℝ) * homEval b.degree.val (fun k => (i256Val (polyCoeff b k) : ℝ)) u) := by
  unfold hom_poly.kernel.hom_add_aligned at hcall
  obtain ⟨sa, hsa_call, hsa_post⟩ := spec_imp_exists (validate_hom_poly_spec a)
  rw [hsa_call, bind_tc_ok, homStatus_ne_ok_spec sa, bind_tc_ok] at hcall
  cases hsa : sa with
  | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
    EqualityFailed | BracketFailed =>
    rw [hsa] at hcall
    simp only [isHomOk, Bool.not_false, ↓reduceIte] at hcall
    cases hcall; cases hok
  | Ok =>
    rw [hsa] at hcall
    simp only [isHomOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    have ha_deg : a.degree.val ≤ 32 := (hsa_post hsa).1
    obtain ⟨sb, hsb_call, hsb_post⟩ := spec_imp_exists (validate_hom_poly_spec b)
    rw [hsb_call, bind_tc_ok, homStatus_ne_ok_spec sb, bind_tc_ok] at hcall
    cases hsb : sb with
    | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
      EqualityFailed | BracketFailed =>
      rw [hsb] at hcall
      simp only [isHomOk, Bool.not_false, ↓reduceIte] at hcall
      cases hcall; cases hok
    | Ok =>
      rw [hsb] at hcall
      simp only [isHomOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      have hb_deg : b.degree.val ≤ 32 := (hsb_post hsb).1
      obtain ⟨b3, hb3_call, _⟩ := spec_imp_exists (i256_is_canonical_spec scale_a)
      rw [hb3_call, bind_tc_ok] at hcall
      cases hb3 : b3 with
      | false =>
        rw [hb3, if_neg (by decide)] at hcall; cases hcall; cases hok
      | true =>
        rw [hb3, if_pos rfl] at hcall
        obtain ⟨b4, hb4_call, _⟩ := spec_imp_exists (i256_is_canonical_spec scale_b)
        rw [hb4_call, bind_tc_ok] at hcall
        cases hb4 : b4 with
        | false =>
          rw [hb4, if_neg (by decide)] at hcall; cases hcall; cases hok
        | true =>
          rw [hb4, if_pos rfl] at hcall
          set target_deg : Usize := if a.degree ≥ b.degree then a.degree else b.degree
          have htd_call : (if a.degree ≥ b.degree then ok a.degree else ok b.degree) = ok target_deg := by
            by_cases h : a.degree ≥ b.degree <;> simp [target_deg, h]
          have htd_ge_a : a.degree.val ≤ target_deg.val := by
            by_cases h : a.degree ≥ b.degree
            · simp [target_deg, h]
            · simp only [target_deg, h, ↓reduceIte]
              have : ¬ b.degree.val ≤ a.degree.val := fun h' => h ((UScalar.le_equiv _ _).mpr h')
              omega
          have htd_ge_b : b.degree.val ≤ target_deg.val := by
            by_cases h : a.degree ≥ b.degree
            · simp only [target_deg, h, ↓reduceIte]
              exact (UScalar.le_equiv _ _).mp h
            · simp [target_deg, h]
          have htd_le32 : target_deg.val ≤ 32 := by
            by_cases h : a.degree ≥ b.degree <;> simp [target_deg, h, ha_deg, hb_deg]
          rw [htd_call, bind_tc_ok] at hcall
          obtain ⟨oea, hoea_call, hoea_post⟩ := spec_imp_exists
            (hom_elevate_wide_spec a target_deg htd_ge_a htd_le32)
          rw [hoea_call, bind_tc_ok] at hcall
          cases oea with
          | none => cases hcall; cases hok
          | some ea =>
            dsimp only at hoea_post hcall
            obtain ⟨oeb, hoeb_call, hoeb_post⟩ := spec_imp_exists
              (hom_elevate_wide_spec b target_deg htd_ge_b htd_le32)
            rw [hoeb_call, bind_tc_ok] at hcall
            cases oeb with
            | none => cases hcall; cases hok
            | some eb =>
              dsimp only at hoeb_post hcall
              have hzero_init : ∀ j < 33, coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs j =
                  hom_poly.kernel.I256_ZERO := by
                intro j hj33
                have hlen0 : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
                  have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
                rw [coeffAt_eq_getElem _ (by omega)]
                have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
                    List.replicate 33 hom_poly.kernel.I256_ZERO := by
                  unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
                simp only [hrep, List.getElem_replicate]
              obtain ⟨⟨out_arr, ok1⟩, hloop_call, hloop_post⟩ := spec_imp_exists
                (hom_add_aligned_loop_spec scale_a scale_b target_deg htd_le32 ea eb
                  hom_poly.kernel.HOM_POLY_ZERO.coeffs hzero_init)
              rw [hloop_call, bind_tc_ok] at hcall
              dsimp only at hloop_post
              change (if ok1 = true then
                ok { status := hom_poly.kernel.HomStatus.Ok, poly := { degree := target_deg, coeffs := out_arr } }
                else ok { status := hom_poly.kernel.HomStatus.WidthLimit, poly := hom_poly.kernel.HOM_POLY_ZERO }) = ok res at hcall
              cases ok1 with
              | false =>
                rw [if_neg (by decide)] at hcall; cases hcall; cases hok
              | true =>
                rw [if_pos rfl] at hcall
                cases hcall
                obtain ⟨hpref, htail⟩ := hloop_post rfl
                have htd_max : target_deg.val = max a.degree.val b.degree.val := by
                  by_cases h : a.degree ≥ b.degree
                  · have hge : b.degree.val ≤ a.degree.val := (UScalar.le_equiv _ _).mp h
                    simp [target_deg, h, max_eq_left hge]
                  · have hlt : a.degree.val < b.degree.val := by
                      have : ¬ b.degree.val ≤ a.degree.val := fun h' => h ((UScalar.le_equiv _ _).mpr h')
                      omega
                    simp [target_deg, h, max_eq_right (le_of_lt hlt)]
                refine ⟨htd_max, htd_le32, ?_, fun k hk hk33 => htail k hk hk33, ?_⟩
                · intro k hk33
                  change i256Canonical (coeffAt out_arr k)
                  by_cases hkt : k ≤ target_deg.val
                  · exact (hpref k hkt).1
                  · rw [htail k (by omega) hk33]
                    exact i256_zero_canonical
                · intro u
                  dsimp only
                  have hlin :
                      homEval target_deg.val
                        (fun k => (i256Val (polyCoeff { degree := target_deg, coeffs := out_arr } k) : ℝ)) u =
                      (i256Val scale_a : ℝ) *
                        homEval target_deg.val (fun k => (i320Val (i320At ea k) : ℝ)) u +
                      (i256Val scale_b : ℝ) *
                        homEval target_deg.val (fun k => (i320Val (i320At eb k) : ℝ)) u := by
                    unfold homEval
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have hkt : k ≤ target_deg.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                    have hc : (i256Val (polyCoeff { degree := target_deg, coeffs := out_arr } k) : ℝ) =
                        (i320Val (i320At ea k) : ℝ) * (i256Val scale_a : ℝ) +
                          (i320Val (i320At eb k) : ℝ) * (i256Val scale_b : ℝ) := by
                      change (i256Val (coeffAt out_arr k) : ℝ) = _
                      rw [(hpref k hkt).2]
                      push_cast; rfl
                    dsimp only
                    rw [hc]; ring
                  rw [hlin, hoea_post u, hoeb_post u]
                  rfl

/-! ## 3. Exact Refinement of `hom_wronskian` -/

/-- Pure integer derivative coefficient formula of a homogeneous polynomial `p` at index `k`. -/
def homDerivCoeffInt (p : hom_poly.kernel.HomPoly) (k : ℕ) : ℤ :=
  ((k + 1 : ℕ) : ℤ) * i256Val (polyCoeff p (k + 1)) -
    ((p.degree.val - k : ℕ) : ℤ) * i256Val (polyCoeff p k)

private theorem hom_deriv_wide_coeff_spec
    (p : hom_poly.kernel.HomPoly) (i : Usize)
    (hp_deg : p.degree.val ≤ 32) (hi_lt : i.val < p.degree.val) :
    hom_poly.kernel.hom_deriv_wide_coeff p i ⦃ o =>
      match o with
      | none => True
      | some r => i320Val r = homDerivCoeffInt p i.val ⦄ := by
  unfold hom_poly.kernel.hom_deriv_wide_coeff
  have hlenp : p.coeffs.val.length = 33 := by have := p.coeffs.property; scalar_tac
  obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
  rw [hi1_call, bind_tc_ok]
  rw [array_index_usize_eq p.coeffs i1 (by omega), bind_tc_ok]
  set pi1 := p.coeffs.val[i1.val]'(by omega)
  have hpi1_eq : polyCoeff p (i.val + 1) = pi1 := by
    change coeffAt p.coeffs (i.val + 1) = pi1
    rw [← hi1_val]; exact coeffAt_eq_getElem p.coeffs (by omega)
  obtain ⟨w1, hw1_call, hw1_val⟩ := spec_imp_exists (i256_to_i320_spec pi1)
  rw [hw1_call, bind_tc_ok, lift_ok, bind_tc_ok]
  have hci1 : (UScalar.cast .U64 i1).val = i.val + 1 := by
    have h := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 i1 (by simp [UScalarTy.numBits]; omega)
    rw [h, hi1_val]
  obtain ⟨ot1, hot1_call, hot1_post⟩ := spec_imp_exists (i320_mul_u64_spec w1 (UScalar.cast .U64 i1))
  rw [hot1_call, bind_tc_ok]
  cases ot1 with
  | none => rw [WP.spec_ok]; trivial
  | some t1 =>
    dsimp only; dsimp only at hot1_post
    rw [array_index_usize_eq p.coeffs i (by omega), bind_tc_ok]
    set pi := p.coeffs.val[i.val]'(by omega)
    have hpi_eq : polyCoeff p i.val = pi := coeffAt_eq_getElem p.coeffs (by omega)
    obtain ⟨w2, hw2_call, hw2_val⟩ := spec_imp_exists (i256_to_i320_spec pi)
    rw [hw2_call, bind_tc_ok]
    obtain ⟨mi, hmi_call, hmi_val⟩ := spec_imp_exists (usize_sub_spec p.degree i (by omega))
    rw [hmi_call, bind_tc_ok, lift_ok, bind_tc_ok]
    have hcmi : (UScalar.cast .U64 mi).val = p.degree.val - i.val := by
      have h := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 mi (by simp [UScalarTy.numBits]; omega)
      rw [h, hmi_val]
    obtain ⟨ot2, hot2_call, hot2_post⟩ := spec_imp_exists (i320_mul_u64_spec w2 (UScalar.cast .U64 mi))
    rw [hot2_call, bind_tc_ok]
    cases ot2 with
    | none => rw [WP.spec_ok]; trivial
    | some t2 =>
      dsimp only; dsimp only at hot2_post
      refine spec_mono (i320_sub_spec t1 t2) fun o ho => ?_
      cases o with
      | none => trivial
      | some r =>
        dsimp only
        unfold homDerivCoeffInt
        rw [ho, hot1_post, hot2_post, hw1_val, hw2_val, hci1, hcmi, hpi1_eq, hpi_eq]
        ring

theorem hom_deriv_prod_coeff_loop_spec
    (deriv_poly other : hom_poly.kernel.HomPoly) (k i_start i_end : Usize)
    (hd_deg : deriv_poly.degree.val ≤ 32)
    (his_le : i_start.val ≤ i_end.val + 1)
    (hie_lt_d : i_end.val < deriv_poly.degree.val)
    (hie_le_k : i_end.val ≤ k.val)
    (hk_sub_lt33 : k.val - i_start.val < 33) :
    hom_poly.kernel.hom_deriv_prod_coeff_loop deriv_poly.degree deriv_poly.coeffs other.coeffs
      k i_end hom_poly.kernel.I320_ZERO true i_start ⦃ out =>
        out.2 = true →
          i320Val out.1 =
            ∑ i ∈ Finset.Icc i_start.val i_end.val,
              homDerivCoeffInt deriv_poly i * i256Val (polyCoeff other (k.val - i)) ⦄ := by
  unfold hom_poly.kernel.hom_deriv_prod_coeff_loop
  have hleno : other.coeffs.val.length = 33 := by have := other.coeffs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, i) : hom_poly.kernel.I320 × Bool × Usize) => i_end.val + 1 - i.val)
    (inv := fun ((acc, ok1, i) : hom_poly.kernel.I320 × Bool × Usize) =>
      i_start.val ≤ i.val ∧ i.val ≤ i_end.val + 1 ∧
      (ok1 = true →
        i320Val acc =
          ∑ t ∈ Finset.Ico i_start.val i.val,
            homDerivCoeffInt deriv_poly t * i256Val (polyCoeff other (k.val - t))))
    (post := fun (out : hom_poly.kernel.I320 × Bool) =>
      out.2 = true →
        i320Val out.1 =
          ∑ i ∈ Finset.Icc i_start.val i_end.val,
            homDerivCoeffInt deriv_poly i * i256Val (polyCoeff other (k.val - i)))
    _ (hom_poly.kernel.I320_ZERO, true, i_start) ?_ ?_
  · rintro ⟨acc, ok1, i⟩ ⟨his_le', hi_le, hinv⟩
    unfold hom_poly.kernel.hom_deriv_prod_coeff_loop.body
    dsimp only
    by_cases hle : i ≤ i_end
    · rw [if_pos hle]
      have hi_le_end : i.val ≤ i_end.val := (UScalar.le_equiv _ _).mp hle
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        have hacc_eq := hinv rfl
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
        obtain ⟨j, hj_call, hj_val⟩ := spec_imp_exists (usize_sub_spec k i (by omega))
        rw [hj_call, bind_tc_ok]
        obtain ⟨odf, hodf_call, hodf_post⟩ := spec_imp_exists
          (hom_deriv_wide_coeff_spec deriv_poly i hd_deg (by omega))
        rw [hodf_call, bind_tc_ok]
        cases odf with
        | none =>
          dsimp only; rw [bind_tc_ok]
          change (do let i1 ← i + 1#usize; ok (cont (acc, false, i1))) ⦃ _ ⦄
          rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          exact ⟨⟨by omega, by omega, fun h => by cases h⟩, by omega⟩
        | some df_i =>
          dsimp only; dsimp only at hodf_post
          rw [array_index_usize_eq other.coeffs j (by omega), bind_tc_ok]
          set oj := other.coeffs.val[j.val]'(by omega)
          have hoj_eq : polyCoeff other (k.val - i.val) = oj := by
            change coeffAt other.coeffs (k.val - i.val) = oj
            rw [← hj_val]; exact coeffAt_eq_getElem other.coeffs (by omega)
          obtain ⟨op, hop_call, hop_post⟩ := spec_imp_exists (i320_mul_i256_spec df_i oj)
          rw [hop_call, bind_tc_ok]
          cases op with
          | none =>
            dsimp only; rw [bind_tc_ok]
            change (do let i1 ← i + 1#usize; ok (cont (acc, false, i1))) ⦃ _ ⦄
            rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            exact ⟨⟨by omega, by omega, fun h => by cases h⟩, by omega⟩
          | some t =>
            dsimp only; dsimp only at hop_post
            obtain ⟨os, hos_call, hos_post⟩ := spec_imp_exists (i320_add_spec acc t)
            rw [hos_call, bind_tc_ok]
            cases os with
            | none =>
              dsimp only; rw [bind_tc_ok]
              change (do let i1 ← i + 1#usize; ok (cont (acc, false, i1))) ⦃ _ ⦄
              rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
              exact ⟨⟨by omega, by omega, fun h => by cases h⟩, by omega⟩
            | some sum =>
              dsimp only; dsimp only at hos_post
              rw [bind_tc_ok]
              change (do let i1 ← i + 1#usize; ok (cont (sum, true, i1))) ⦃ _ ⦄
              rw [hi1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨by omega, by omega, fun _ => ?_⟩, by omega⟩
              rw [hi1_val, Finset.sum_Ico_succ_top his_le', hos_post.2, hacc_eq, hop_post.2, hodf_post, hoj_eq]
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hi_eq : i.val = i_end.val + 1 := by
        have : ¬ i.val ≤ i_end.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      have hico := hinv hok
      have hico_eq : Finset.Ico i_start.val (i_end.val + 1) = Finset.Icc i_start.val i_end.val := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hi_eq, hico_eq] at hico
      exact hico
  · refine ⟨le_refl _, his_le, fun _ => ?_⟩
    unfold i320Val hom_poly.kernel.I320_ZERO
    have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
    simp [hz]

private theorem hom_deriv_prod_coeff_spec
    (deriv_poly other : hom_poly.kernel.HomPoly) (k : Usize)
    (hd_deg : deriv_poly.degree.val ≤ 32) (ho_deg : other.degree.val ≤ 32)
    (hsum_pos : 0 < deriv_poly.degree.val + other.degree.val)
    (hsum_le : deriv_poly.degree.val + other.degree.val ≤ 33)
    (hk_le : k.val ≤ deriv_poly.degree.val + other.degree.val - 1) :
    hom_poly.kernel.hom_deriv_prod_coeff deriv_poly other k ⦃ o =>
      match o with
      | none => True
      | some acc =>
        i320Val acc =
          if deriv_poly.degree.val = 0 then 0
          else
            ∑ i ∈ Finset.Icc (k.val - other.degree.val) (min k.val (deriv_poly.degree.val - 1)),
              homDerivCoeffInt deriv_poly i * i256Val (polyCoeff other (k.val - i)) ⦄ := by
  unfold hom_poly.kernel.hom_deriv_prod_coeff
  by_cases hd0 : deriv_poly.degree = 0#usize
  · rw [if_pos hd0, WP.spec_ok]
    have h0 : deriv_poly.degree.val = 0 := by rw [hd0]; rfl
    rw [if_pos h0]
    unfold i320Val hom_poly.kernel.I320_ZERO
    have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
    simp [hz]
  · rw [if_neg hd0]
    have hd_ne0 : deriv_poly.degree.val ≠ 0 :=
      fun h => hd0 (UScalar.eq_of_val_eq (by simpa using h))
    obtain ⟨d_deg, hdd_call, hdd_val⟩ := spec_imp_exists
      (usize_sub_spec deriv_poly.degree 1#usize (by scalar_tac))
    have h1v : (1#usize).val = 1 := rfl
    have hdd_eq : d_deg.val = deriv_poly.degree.val - 1 := by omega
    rw [hdd_call, bind_tc_ok]
    have hi_start_exists : ∃ i_start : Usize,
        (if k > other.degree then k - other.degree else ok 0#usize) = ok i_start ∧
        i_start.val = k.val - other.degree.val := by
      by_cases hgt : k > other.degree
      · rw [if_pos hgt]
        have hgt_nat : other.degree.val < k.val := (UScalar.lt_equiv _ _).mp hgt
        obtain ⟨s, hs_call, hs_val⟩ := spec_imp_exists (usize_sub_spec k other.degree (by omega))
        exact ⟨s, hs_call, hs_val⟩
      · rw [if_neg hgt]
        have hle_nat : k.val ≤ other.degree.val := by
          have : ¬ other.degree.val < k.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
          omega
        refine ⟨0#usize, rfl, ?_⟩
        have h0v : (0#usize).val = 0 := rfl
        omega
    obtain ⟨i_start, his_call, his_val⟩ := hi_start_exists
    rw [his_call, bind_tc_ok]
    set i_end : Usize := if k < d_deg then k else d_deg
    have hie_call : (if k < d_deg then ok k else ok d_deg) = ok i_end := by
      by_cases h : k < d_deg <;> simp [i_end, h]
    have hie_val : i_end.val = min k.val d_deg.val := by
      by_cases h : k < d_deg
      · have hlt : k.val < d_deg.val := (UScalar.lt_equiv _ _).mp h
        simp [i_end, h, Nat.min_eq_left (Nat.le_of_lt hlt)]
      · have hge : d_deg.val ≤ k.val := by
          have : ¬ k.val < d_deg.val := fun h' => h ((UScalar.lt_equiv _ _).mpr h')
          omega
        simp [i_end, h, Nat.min_eq_right hge]
    rw [hie_call, bind_tc_ok]
    obtain ⟨⟨acc, ok1⟩, hloop_call, hloop_post⟩ := spec_imp_exists
      (hom_deriv_prod_coeff_loop_spec deriv_poly other k i_start i_end
        hd_deg (by omega) (by omega) (by omega) (by omega))
    rw [hloop_call, bind_tc_ok]
    dsimp only at hloop_post
    change (if ok1 then ok (some acc) else ok none) ⦃ _ ⦄
    cases ok1 with
    | false =>
      rw [if_neg (by decide), WP.spec_ok]; trivial
    | true =>
      rw [if_pos rfl, WP.spec_ok]
      dsimp only
      rw [if_neg hd_ne0, hloop_post rfl, his_val, hie_val, hdd_eq]

/-- Pure integer Wronskian coefficient of `(f, g)` at index `k`. -/
def homWronskianCoeffInt (f g : hom_poly.kernel.HomPoly) (k : ℕ) : ℤ :=
  (if f.degree.val = 0 then 0
   else ∑ i ∈ Finset.Icc (k - g.degree.val) (min k (f.degree.val - 1)),
     homDerivCoeffInt f i * i256Val (polyCoeff g (k - i))) -
  (if g.degree.val = 0 then 0
   else ∑ i ∈ Finset.Icc (k - f.degree.val) (min k (g.degree.val - 1)),
     homDerivCoeffInt g i * i256Val (polyCoeff f (k - i)))

private theorem hom_wronskian_coeff_spec
    (f g : hom_poly.kernel.HomPoly) (k : Usize)
    (hf_deg : f.degree.val ≤ 32) (hg_deg : g.degree.val ≤ 32)
    (hsum_pos : 0 < f.degree.val + g.degree.val)
    (hsum_le : f.degree.val + g.degree.val ≤ 33)
    (hk_le : k.val ≤ f.degree.val + g.degree.val - 1) :
    hom_poly.kernel.hom_wronskian_coeff f g k ⦃ o =>
      match o with
      | none => True
      | some c => i256Canonical c ∧ i256Val c = homWronskianCoeffInt f g k.val ⦄ := by
  unfold hom_poly.kernel.hom_wronskian_coeff
  obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists
    (hom_deriv_prod_coeff_spec f g k hf_deg hg_deg hsum_pos hsum_le hk_le)
  rw [ho1_call, bind_tc_ok]
  cases o1 with
  | none => rw [WP.spec_ok]; trivial
  | some v =>
    dsimp only; dsimp only at ho1_post
    obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists
      (hom_deriv_prod_coeff_spec g f k hg_deg hf_deg (by omega) (by omega) (by omega))
    rw [ho2_call, bind_tc_ok]
    cases o2 with
    | none => rw [WP.spec_ok]; trivial
    | some v1 =>
      dsimp only; dsimp only at ho2_post
      obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (i320_sub_spec v v1)
      rw [ho3_call, bind_tc_ok]
      cases o3 with
      | none => rw [WP.spec_ok]; trivial
      | some v2 =>
        dsimp only; dsimp only at ho3_post
        refine spec_mono (i320_to_i256_spec v2) fun o ho => ?_
        cases o with
        | none => trivial
        | some c =>
          refine ⟨ho.1, ?_⟩
          unfold homWronskianCoeffInt
          rw [ho.2, ho3_post, ho1_post, ho2_post]

private theorem hom_wronskian_loop0_spec
    (f g : hom_poly.kernel.HomPoly) (out_deg : Usize)
    (hf_deg : f.degree.val ≤ 32) (hg_deg : g.degree.val ≤ 32)
    (hsum_pos : 0 < f.degree.val + g.degree.val)
    (hsum_le : f.degree.val + g.degree.val ≤ 33)
    (hout_eq : out_deg.val = f.degree.val + g.degree.val - 1)
    (init : Array hom_poly.kernel.I256 33#usize)
    (hinit : ∀ j < 33, coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_wronskian_loop0 f.degree f.coeffs g.degree g.coeffs out_deg init
      hom_poly.kernel.HomStatus.Ok 0#usize true ⦃ out =>
        out.2 = hom_poly.kernel.HomStatus.Ok →
          (∀ k ≤ out_deg.val,
            i256Canonical (coeffAt out.1 k) ∧
            i256Val (coeffAt out.1 k) = homWronskianCoeffInt f g k) ∧
          (∀ k, out_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO) ⦄ := by
  unfold hom_poly.kernel.hom_wronskian_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, _, k, kg) :
      Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize × Bool) =>
      if kg then out_deg.val + 2 - k.val else 0)
    (inv := fun ((cur, st, k, kg) :
      Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize × Bool) =>
      k.val ≤ out_deg.val + 1 ∧
      (kg = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        (∀ j < k.val,
          i256Canonical (coeffAt cur j) ∧
          i256Val (coeffAt cur j) = homWronskianCoeffInt f g j) ∧
        (∀ j, k.val ≤ j → j < 33 → coeffAt cur j = hom_poly.kernel.I256_ZERO)))
    (post := fun (out : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus) =>
      out.2 = hom_poly.kernel.HomStatus.Ok →
        (∀ k ≤ out_deg.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) = homWronskianCoeffInt f g k) ∧
        (∀ k, out_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO))
    _ (init, hom_poly.kernel.HomStatus.Ok, 0#usize, true) ?_ ?_
  · rintro ⟨cur, st, k, kg⟩ ⟨hk_le, hkg_ne, hinv⟩
    unfold hom_poly.kernel.hom_wronskian_loop0.body
    dsimp only
    have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
    by_cases hle : k ≤ out_deg
    · rw [if_pos hle]
      have hk_le_o : k.val ≤ out_deg.val := (UScalar.le_equiv _ _).mp hle
      cases kg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro hok; exact False.elim (hkg_ne rfl hok)
      | true =>
        simp only [↓reduceIte]
        obtain ⟨oc, hoc_call, hoc_post⟩ := spec_imp_exists
          (hom_wronskian_coeff_spec f g k hf_deg hg_deg hsum_pos hsum_le (by omega))
        rw [hoc_call, bind_tc_ok]
        cases oc with
        | none =>
          dsimp only; rw [WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, ?_, ?_⟩, by simp; omega⟩
          · intro _ h; cases h
          · intro h; cases h
        | some c =>
          dsimp only; dsimp only at hoc_post
          obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur k c (by omega)
          rw [hupd_call, bind_tc_ok]
          obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_, fun hok => ?_⟩, by simp; omega⟩
          · intro h; cases h
          obtain ⟨hpref, htail⟩ := hinv hok
          refine ⟨?_, ?_⟩
          · intro j hj
            by_cases hjk : j = k.val
            · subst hjk
              rw [coeffAt_set_same cur cur1 (by omega) hupd_set]
              exact hoc_post
            · rw [coeffAt_set_ne cur cur1 hjk hupd_set]
              exact hpref j (by omega)
          · intro j hjk1 hj33
            rw [coeffAt_set_ne cur cur1 (by omega) hupd_set]
            exact htail j (by omega) hj33
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_eq : k.val = out_deg.val + 1 := by
        have : ¬ k.val ≤ out_deg.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hpref, htail⟩ := hinv hok
      exact ⟨fun j hj => hpref j (by omega), fun j hjo hj33 => htail j (by omega) hj33⟩
  · refine ⟨by scalar_tac, ?_, fun _ => ⟨fun j hj => by scalar_tac, fun j _ hj33 => hinit j hj33⟩⟩
    intro h; cases h

private theorem hom_wronskian_loop1_spec
    (f g : hom_poly.kernel.HomPoly) (out_deg : Usize)
    (hf_deg : f.degree.val ≤ 32) (hg_deg : g.degree.val ≤ 32)
    (hsum_pos : 0 < f.degree.val + g.degree.val)
    (hsum_le : f.degree.val + g.degree.val ≤ 33)
    (hout_eq : out_deg.val = f.degree.val + g.degree.val - 1)
    (init : Array hom_poly.kernel.I256 33#usize)
    (hinit : ∀ j < 33, coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_wronskian_loop1 f.degree f.coeffs g.degree g.coeffs out_deg init
      hom_poly.kernel.HomStatus.Ok 0#usize true ⦃ out =>
        out.2 = hom_poly.kernel.HomStatus.Ok →
          (∀ k ≤ out_deg.val,
            i256Canonical (coeffAt out.1 k) ∧
            i256Val (coeffAt out.1 k) = homWronskianCoeffInt f g k) ∧
          (∀ k, out_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO) ⦄ := by
  exact hom_wronskian_loop0_spec f g out_deg hf_deg hg_deg hsum_pos hsum_le hout_eq init hinit

private theorem homEval_wronskian_eq
    (f g : hom_poly.kernel.HomPoly) (out_deg : ℕ)
    (hsum_pos : 0 < f.degree.val + g.degree.val)
    (hout_eq : out_deg = f.degree.val + g.degree.val - 1) (u : ℝ) :
    ∃ f' g' : ℝ,
      HasDerivAt
        (fun t : ℝ => homEval f.degree.val (fun k => (i256Val (polyCoeff f k) : ℝ)) t) f' u ∧
      HasDerivAt
        (fun t : ℝ => homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) t) g' u ∧
      homEval out_deg (fun k => (homWronskianCoeffInt f g k : ℝ)) u =
        f' * homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) u -
        homEval f.degree.val (fun k => (i256Val (polyCoeff f k) : ℝ)) u * g' := by
  set F : ℕ → ℝ := fun k => (i256Val (polyCoeff f k) : ℝ)
  set G : ℕ → ℝ := fun k => (i256Val (polyCoeff g k) : ℝ)
  set dF : ℕ → ℝ := fun k => (homDerivCoeffInt f k : ℝ)
  set dG : ℕ → ℝ := fun k => (homDerivCoeffInt g k : ℝ)
  have hdF_eq : ∀ m : ℕ, f.degree.val = m + 1 →
      ∀ k, dF k = ((k + 1 : ℕ) : ℝ) * F (k + 1) - ((m + 1 - k : ℕ) : ℝ) * F k := by
    intro m hm k
    simp only [dF, F, homDerivCoeffInt, hm]
    push_cast; rfl
  have hdG_eq : ∀ n : ℕ, g.degree.val = n + 1 →
      ∀ k, dG k = ((k + 1 : ℕ) : ℝ) * G (k + 1) - ((n + 1 - k : ℕ) : ℝ) * G k := by
    intro n hn k
    simp only [dG, G, homDerivCoeffInt, hn]
    push_cast; rfl
  have hsplit_sum :
      homEval out_deg (fun k => (homWronskianCoeffInt f g k : ℝ)) u =
        homEval out_deg (fun k =>
          if f.degree.val = 0 then (0 : ℝ)
          else ∑ i ∈ Finset.Icc (k - g.degree.val) (min k (f.degree.val - 1)),
            dF i * G (k - i)) u -
        homEval out_deg (fun k =>
          if g.degree.val = 0 then (0 : ℝ)
          else ∑ i ∈ Finset.Icc (k - f.degree.val) (min k (g.degree.val - 1)),
            dG i * F (k - i)) u := by
    unfold homEval
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : (homWronskianCoeffInt f g k : ℝ) =
        (if f.degree.val = 0 then (0 : ℝ)
         else ∑ i ∈ Finset.Icc (k - g.degree.val) (min k (f.degree.val - 1)),
           dF i * G (k - i)) -
        (if g.degree.val = 0 then (0 : ℝ)
         else ∑ i ∈ Finset.Icc (k - f.degree.val) (min k (g.degree.val - 1)),
           dG i * F (k - i)) := by
      unfold homWronskianCoeffInt
      by_cases hf0 : f.degree.val = 0 <;> by_cases hg0 : g.degree.val = 0 <;>
        simp [hf0, hg0, dF, dG, F, G]
    dsimp only
    rw [hc]; ring
  by_cases hf0 : f.degree.val = 0
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g.degree.val ≠ 0)
    have hout_n : out_deg = n := by omega
    refine ⟨0, homEval n dG u, ?_, ?_, ?_⟩
    · have hconst : (fun t : ℝ => homEval f.degree.val F t) = fun _ => F 0 := by
        ext t; unfold homEval; rw [hf0]; simp
      rw [hconst]; exact hasDerivAt_const u (F 0)
    · rw [hn]
      have hdG_fn : dG = fun k => ((k + 1 : ℕ) : ℝ) * G (k + 1) - ((n + 1 - k : ℕ) : ℝ) * G k :=
        funext (hdG_eq n hn)
      rw [hdG_fn]; exact hasDerivAt_homEval n G u
    · rw [hsplit_sum]
      have ht1 : homEval out_deg (fun k =>
          if f.degree.val = 0 then (0 : ℝ)
          else ∑ i ∈ Finset.Icc (k - g.degree.val) (min k (f.degree.val - 1)),
            dF i * G (k - i)) u = 0 := by
        unfold homEval; simp [hf0]
      have ht2 : homEval out_deg (fun k =>
          if g.degree.val = 0 then (0 : ℝ)
          else ∑ i ∈ Finset.Icc (k - f.degree.val) (min k (g.degree.val - 1)),
            dG i * F (k - i)) u =
          homEval n dG u * homEval 0 F u := by
        have hmul := homEval_mul_eq n 0 dG F u
        have hn0 : n + 0 = out_deg := by omega
        rw [hn0] at hmul
        rw [← hmul]
        unfold homEval
        refine Finset.sum_congr rfl fun k _ => ?_
        have hgne : g.degree.val ≠ 0 := by omega
        have hgn1 : g.degree.val - 1 = n := by omega
        simp [hgne, hf0, hgn1]
      rw [ht1, ht2, hf0]; ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hf0
    by_cases hg0 : g.degree.val = 0
    · have hout_m : out_deg = m := by omega
      refine ⟨homEval m dF u, 0, ?_, ?_, ?_⟩
      · rw [hm]
        have hdF_fn : dF = fun k => ((k + 1 : ℕ) : ℝ) * F (k + 1) - ((m + 1 - k : ℕ) : ℝ) * F k :=
          funext (hdF_eq m hm)
        rw [hdF_fn]; exact hasDerivAt_homEval m F u
      · have hconst : (fun t : ℝ => homEval g.degree.val G t) = fun _ => G 0 := by
          ext t; unfold homEval; rw [hg0]; simp
        rw [hconst]; exact hasDerivAt_const u (G 0)
      · rw [hsplit_sum]
        have ht2 : homEval out_deg (fun k =>
            if g.degree.val = 0 then (0 : ℝ)
            else ∑ i ∈ Finset.Icc (k - f.degree.val) (min k (g.degree.val - 1)),
              dG i * F (k - i)) u = 0 := by
          unfold homEval; simp [hg0]
        have ht1 : homEval out_deg (fun k =>
            if f.degree.val = 0 then (0 : ℝ)
            else ∑ i ∈ Finset.Icc (k - g.degree.val) (min k (f.degree.val - 1)),
              dF i * G (k - i)) u =
            homEval m dF u * homEval 0 G u := by
          have hmul := homEval_mul_eq m 0 dF G u
          have hm0 : m + 0 = out_deg := by omega
          rw [hm0] at hmul
          rw [← hmul]
          unfold homEval
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfm1 : f.degree.val - 1 = m := by omega
          simp [hf0, hg0, hfm1]
        rw [ht1, ht2, hg0]; ring
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hg0
      refine ⟨homEval m dF u, homEval n dG u, ?_, ?_, ?_⟩
      · rw [hm]
        have hdF_fn : dF = fun k => ((k + 1 : ℕ) : ℝ) * F (k + 1) - ((m + 1 - k : ℕ) : ℝ) * F k :=
          funext (hdF_eq m hm)
        rw [hdF_fn]; exact hasDerivAt_homEval m F u
      · rw [hn]
        have hdG_fn : dG = fun k => ((k + 1 : ℕ) : ℝ) * G (k + 1) - ((n + 1 - k : ℕ) : ℝ) * G k :=
          funext (hdG_eq n hn)
        rw [hdG_fn]; exact hasDerivAt_homEval n G u
      · rw [hsplit_sum]
        have ht1 : homEval out_deg (fun k =>
            if f.degree.val = 0 then (0 : ℝ)
            else ∑ i ∈ Finset.Icc (k - g.degree.val) (min k (f.degree.val - 1)),
              dF i * G (k - i)) u =
            homEval m dF u * homEval g.degree.val G u := by
          have hmul := homEval_mul_eq m g.degree.val dF G u
          have hdeg : m + g.degree.val = out_deg := by omega
          rw [hdeg] at hmul
          rw [← hmul]
          unfold homEval
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfm1 : f.degree.val - 1 = m := by omega
          simp [hf0, hfm1]
        have ht2 : homEval out_deg (fun k =>
            if g.degree.val = 0 then (0 : ℝ)
            else ∑ i ∈ Finset.Icc (k - f.degree.val) (min k (g.degree.val - 1)),
              dG i * F (k - i)) u =
            homEval n dG u * homEval f.degree.val F u := by
          have hmul := homEval_mul_eq n f.degree.val dG F u
          have hdeg : n + f.degree.val = out_deg := by omega
          rw [hdeg] at hmul
          rw [← hmul]
          unfold homEval
          refine Finset.sum_congr rfl fun k _ => ?_
          have hgn1 : g.degree.val - 1 = n := by omega
          simp [hg0, hgn1]
        rw [ht1, ht2]; ring

/-- End-to-end Rust-to-real-calculus Wronskian theorem for `hom_poly.kernel.hom_wronskian`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    `res.poly.degree = if f.degree = 0 ∧ g.degree = 0 then 0 else f.degree + g.degree - 1`,
    `res.poly.degree ≤ 32`, every output coefficient is canonical, trailing slots above
    `res.poly.degree` are `I256_ZERO`, and at EVERY real point `u : ℝ`, `res.poly` evaluates
    to the EXACT Wronskian `f'(u) * g(u) - f(u) * g'(u)` with certified `HasDerivAt` real
    derivatives `f'(u)` and `g'(u)`. -/
theorem hom_wronskian_sound_end_to_end
    (f g : hom_poly.kernel.HomPoly) (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_wronskian f g = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    res.poly.degree.val =
      (if f.degree.val = 0 ∧ g.degree.val = 0 then 0 else f.degree.val + g.degree.val - 1) ∧
    res.poly.degree.val ≤ 32 ∧
    (∀ k < 33, i256Canonical (polyCoeff res.poly k)) ∧
    (∀ k, res.poly.degree.val < k → k < 33 → polyCoeff res.poly k = hom_poly.kernel.I256_ZERO) ∧
    (∀ u : ℝ,
      ∃ f' g' : ℝ,
        HasDerivAt
          (fun t : ℝ => homEval f.degree.val (fun k => (i256Val (polyCoeff f k) : ℝ)) t) f' u ∧
        HasDerivAt
          (fun t : ℝ => homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) t) g' u ∧
        homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u =
          f' * homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) u -
          homEval f.degree.val (fun k => (i256Val (polyCoeff f k) : ℝ)) u * g') := by
  unfold hom_poly.kernel.hom_wronskian at hcall
  obtain ⟨sf, hsf_call, hsf_post⟩ := spec_imp_exists (validate_hom_poly_spec f)
  rw [hsf_call, bind_tc_ok, homStatus_ne_ok_spec sf, bind_tc_ok] at hcall
  cases hsf : sf with
  | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
    EqualityFailed | BracketFailed =>
    rw [hsf] at hcall
    simp only [isHomOk, Bool.not_false, ↓reduceIte] at hcall
    cases hcall; cases hok
  | Ok =>
    rw [hsf] at hcall
    simp only [isHomOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    have hf_deg : f.degree.val ≤ 32 := (hsf_post hsf).1
    obtain ⟨sg, hsg_call, hsg_post⟩ := spec_imp_exists (validate_hom_poly_spec g)
    rw [hsg_call, bind_tc_ok, homStatus_ne_ok_spec sg, bind_tc_ok] at hcall
    cases hsg : sg with
    | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
      EqualityFailed | BracketFailed =>
      rw [hsg] at hcall
      simp only [isHomOk, Bool.not_false, ↓reduceIte] at hcall
      cases hcall; cases hok
    | Ok =>
      rw [hsg] at hcall
      simp only [isHomOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      have hg_deg : g.degree.val ≤ 32 := (hsg_post hsg).1
      have hzero_init : ∀ j < 33, coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs j =
          hom_poly.kernel.I256_ZERO := by
        intro j hj33
        have hlen0 : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
          have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
        rw [coeffAt_eq_getElem _ (by omega)]
        have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
            List.replicate 33 hom_poly.kernel.I256_ZERO := by
          unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
        simp only [hrep, List.getElem_replicate]
      have hmax_add : ∃ m33 : Usize,
          hom_poly.kernel.HOM_MAX_DEGREE + 1#usize = ok m33 ∧ m33.val = 33 := by
        have h32 : hom_poly.kernel.HOM_MAX_DEGREE.val = 32 := by
          unfold hom_poly.kernel.HOM_MAX_DEGREE; rfl
        obtain ⟨m33, hm_call, hm_val⟩ := spec_imp_exists
          (usize_add_one_spec hom_poly.kernel.HOM_MAX_DEGREE (by scalar_tac))
        exact ⟨m33, hm_call, by omega⟩
      by_cases hf0 : f.degree = 0#usize
      · rw [if_pos hf0] at hcall
        by_cases hg0 : g.degree = 0#usize
        · rw [if_pos hg0] at hcall
          cases hcall
          have hf0v : f.degree.val = 0 := by rw [hf0]; rfl
          have hg0v : g.degree.val = 0 := by rw [hg0]; rfl
          have hres0_deg : hom_poly.kernel.HOM_POLY_ZERO.degree.val = 0 := by
            unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
          refine ⟨by simp [hres0_deg, hf0v, hg0v], show hom_poly.kernel.HOM_POLY_ZERO.degree.val ≤ 32 by omega, ?_,
            fun k _ hk33 => hzero_init k hk33, ?_⟩
          · intro k hk33
            change i256Canonical (coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs k)
            rw [hzero_init k hk33]; exact i256_zero_canonical
          · intro u
            refine ⟨0, 0, ?_, ?_, ?_⟩
            · have hconst : (fun t : ℝ => homEval f.degree.val (fun k => (i256Val (polyCoeff f k) : ℝ)) t) =
                  fun _ => (i256Val (polyCoeff f 0) : ℝ) := by
                ext t; unfold homEval; rw [hf0v]; simp
              rw [hconst]; exact hasDerivAt_const u _
            · have hconst : (fun t : ℝ => homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) t) =
                  fun _ => (i256Val (polyCoeff g 0) : ℝ) := by
                ext t; unfold homEval; rw [hg0v]; simp
              rw [hconst]; exact hasDerivAt_const u _
            · dsimp only
              have hres0 : hom_poly.kernel.HOM_POLY_ZERO.degree.val = 0 := by
                unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
              have hc0 : polyCoeff hom_poly.kernel.HOM_POLY_ZERO 0 = hom_poly.kernel.I256_ZERO :=
                hzero_init 0 (by decide)
              have hi0 : i256Val hom_poly.kernel.I256_ZERO = 0 := by
                unfold i256Val hom_poly.kernel.I256_ZERO; decide
              unfold homEval; rw [hres0]; simp [hc0, hi0]
        · rw [if_neg hg0] at hcall
          have hg_pos : 0 < g.degree.val := by
            have : g.degree.val ≠ 0 := fun h => hg0 (UScalar.eq_of_val_eq (by simpa using h))
            omega
          obtain ⟨sum_deg, hsd_call, hsd_val⟩ := spec_imp_exists
            (Usize.add_spec (x := f.degree) (y := g.degree) (by scalar_tac))
          rw [hsd_call, bind_tc_ok] at hcall
          obtain ⟨m33, hm33_call, hm33_val⟩ := hmax_add
          rw [hm33_call, bind_tc_ok] at hcall
          by_cases hgt : sum_deg > m33
          · rw [if_pos hgt] at hcall; cases hcall; cases hok
          · rw [if_neg hgt] at hcall
            have hsum_le33 : f.degree.val + g.degree.val ≤ 33 := by
              have : ¬ m33.val < sum_deg.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
              omega
            obtain ⟨out_deg, hod_call, hod_val⟩ := spec_imp_exists
              (usize_sub_spec sum_deg 1#usize (by scalar_tac))
            have h1v : (1#usize).val = 1 := rfl
            have hout_eq : out_deg.val = f.degree.val + g.degree.val - 1 := by omega
            rw [hod_call, bind_tc_ok] at hcall
            obtain ⟨⟨a, st⟩, hloop_call, hloop_post⟩ := spec_imp_exists
              (hom_wronskian_loop0_spec f g out_deg hf_deg hg_deg (by omega) hsum_le33 hout_eq
                hom_poly.kernel.HOM_POLY_ZERO.coeffs hzero_init)
            rw [hloop_call, bind_tc_ok] at hcall
            dsimp only at hloop_post
            cases hst : st with
            | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
              EqualityFailed | BracketFailed =>
              rw [hst] at hcall; cases hcall; cases hok
            | Ok =>
              rw [hst] at hcall; cases hcall
              obtain ⟨hpref, htail⟩ := hloop_post hst
              have hdeg_f : out_deg.val =
                  (if f.degree.val = 0 ∧ g.degree.val = 0 then 0 else f.degree.val + g.degree.val - 1) := by
                have hne_g : g.degree.val ≠ 0 := by omega
                simp [hne_g, hout_eq]
              refine ⟨hdeg_f, show out_deg.val ≤ 32 by omega, ?_, fun k hk hk33 => htail k hk hk33, ?_⟩
              · intro k hk33
                change i256Canonical (coeffAt a k)
                by_cases hko : k ≤ out_deg.val
                · exact (hpref k hko).1
                · rw [htail k (by omega) hk33]; exact i256_zero_canonical
              · intro u
                dsimp only
                obtain ⟨f', g', hf', hg', hweq⟩ :=
                  homEval_wronskian_eq f g out_deg.val (by omega) hout_eq u
                refine ⟨f', g', hf', hg', ?_⟩
                rw [← hweq]
                unfold homEval
                refine Finset.sum_congr rfl fun k hk => ?_
                have hko : k ≤ out_deg.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                change (i256Val (coeffAt a k) : ℝ) * u ^ k * (1 - u) ^ (out_deg.val - k) = _
                rw [(hpref k hko).2]
      · rw [if_neg hf0] at hcall
        have hf_pos : 0 < f.degree.val := by
          have : f.degree.val ≠ 0 := fun h => hf0 (UScalar.eq_of_val_eq (by simpa using h))
          omega
        obtain ⟨sum_deg, hsd_call, hsd_val⟩ := spec_imp_exists
          (Usize.add_spec (x := f.degree) (y := g.degree) (by scalar_tac))
        rw [hsd_call, bind_tc_ok] at hcall
        obtain ⟨m33, hm33_call, hm33_val⟩ := hmax_add
        rw [hm33_call, bind_tc_ok] at hcall
        by_cases hgt : sum_deg > m33
        · rw [if_pos hgt] at hcall; cases hcall; cases hok
        · rw [if_neg hgt] at hcall
          have hsum_le33 : f.degree.val + g.degree.val ≤ 33 := by
            have : ¬ m33.val < sum_deg.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
            omega
          obtain ⟨out_deg, hod_call, hod_val⟩ := spec_imp_exists
            (usize_sub_spec sum_deg 1#usize (by scalar_tac))
          have h1v : (1#usize).val = 1 := rfl
          have hout_eq : out_deg.val = f.degree.val + g.degree.val - 1 := by omega
          rw [hod_call, bind_tc_ok] at hcall
          obtain ⟨⟨a, st⟩, hloop_call, hloop_post⟩ := spec_imp_exists
            (hom_wronskian_loop1_spec f g out_deg hf_deg hg_deg (by omega) hsum_le33 hout_eq
              hom_poly.kernel.HOM_POLY_ZERO.coeffs hzero_init)
          rw [hloop_call, bind_tc_ok] at hcall
          dsimp only at hloop_post
          cases hst : st with
          | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
            EqualityFailed | BracketFailed =>
            rw [hst] at hcall; cases hcall; cases hok
          | Ok =>
            rw [hst] at hcall; cases hcall
            obtain ⟨hpref, htail⟩ := hloop_post hst
            have hdeg_f : out_deg.val =
                (if f.degree.val = 0 ∧ g.degree.val = 0 then 0 else f.degree.val + g.degree.val - 1) := by
              have hne_f : f.degree.val ≠ 0 := by omega
              simp [hne_f, hout_eq]
            refine ⟨hdeg_f, show out_deg.val ≤ 32 by omega, ?_, fun k hk hk33 => htail k hk hk33, ?_⟩
            · intro k hk33
              change i256Canonical (coeffAt a k)
              by_cases hko : k ≤ out_deg.val
              · exact (hpref k hko).1
              · rw [htail k (by omega) hk33]; exact i256_zero_canonical
            · intro u
              dsimp only
              obtain ⟨f', g', hf', hg', hweq⟩ :=
                homEval_wronskian_eq f g out_deg.val (by omega) hout_eq u
              refine ⟨f', g', hf', hg', ?_⟩
              rw [← hweq]
              unfold homEval
              refine Finset.sum_congr rfl fun k hk => ?_
              have hko : k ≤ out_deg.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              change (i256Val (coeffAt a k) : ℝ) * u ^ k * (1 - u) ^ (out_deg.val - k) = _
              rw [(hpref k hko).2]

/-- Direct real-calculus quotient-rule corollary of `hom_wronskian_sound_end_to_end`:
    whenever `hom_poly.kernel.hom_wronskian f g` succeeds and `g(u) ≠ 0`,
    the rational function `t ↦ f(t) / g(t)` has exact real derivative
    `W(f, g)(u) / g(u)^2` at `u`. -/
theorem hom_wronskian_quotient_deriv_end_to_end
    (f g : hom_poly.kernel.HomPoly) (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_wronskian f g = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok)
    (u : ℝ)
    (hg_ne : homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) u ≠ 0) :
    HasDerivAt
      (fun t : ℝ =>
        homEval f.degree.val (fun k => (i256Val (polyCoeff f k) : ℝ)) t /
        homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) t)
      (homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u /
        (homEval g.degree.val (fun k => (i256Val (polyCoeff g k) : ℝ)) u) ^ 2)
      u := by
  obtain ⟨_, _, _, _, hw⟩ := hom_wronskian_sound_end_to_end f g res hcall hok
  obtain ⟨f', g', hf', hg', hweq⟩ := hw u
  rw [hweq]
  exact hf'.div hg' hg_ne

end Navier.HomPolyCapture.LinearWronskianRefinement
