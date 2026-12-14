import Mathlib.Tactic
import Aeneas
import Navier.HomPolyCapture.Types
import Navier.HomPolyCapture.Funs
import Navier.HomPolyCapture.Soundness
import Navier.HomPolyCapture.Refinement
import Navier.HomPolyCapture.ArithRefinement

/-!
# End-to-End Refinement of `u512_mul` and `check_mixed_dual_terminal_bound`

Extends `Navier.HomPolyCapture.ArithRefinement` with exact total weakest-precondition
refinement of full 512-bit x 512-bit checked multiplication (`u512_mul`) and the
end-to-end Rust-to-`ℚ` soundness theorem for `hom_poly.kernel.check_mixed_dual_terminal_bound`
(both the squared mixed-norm linear traction bound and the Agmon/H2 quadratic pressure
radius, plus their additive total witness `E_lin + E_p ≤ E_tot`).
-/

set_option exponentiation.threshold 520

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement

namespace Navier.HomPolyCapture.MixedDualRefinement

private theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem u128_shr64_eq_div (s : U128) :
    s >>> 64#i32 ⦃ c => c.val = s.val / 2 ^ 64 ∧ c.val < 2 ^ 64 ⦄ := by
  have hspec := U128.ShiftRight_IScalar_spec s 64#i32 (by scalar_tac) (by scalar_tac)
  refine spec_mono hspec fun z ⟨hz, _⟩ => ?_
  have hdiv : z.val = s.val / 2 ^ 64 := by
    rw [hz, Nat.shiftRight_eq_div_pow]
    rfl
  have hlt : s.val < 2 ^ 128 := by have := s.hBounds; omega
  refine ⟨hdiv, ?_⟩
  rw [hdiv]
  exact Nat.div_lt_of_lt_mul (by norm_num at hlt ⊢; omega)

private theorem u128_and_mask64_eq_mod (p : U128) :
    (p &&& 18446744073709551615#u128).val = p.val % 2 ^ 64 := by
  rw [UScalar.val_and]
  have hmask : (18446744073709551615#u128).val = 2 ^ 64 - 1 := by decide
  rw [hmask]
  exact Nat.and_two_pow_sub_one_eq_mod p.val 64

private theorem prefixVal_set_lt {n : Usize} {a a' : Array U64 n} {m idx : ℕ} {v : U64}
    (hidx : idx < m) (hidx_len : idx < a.val.length)
    (hset : a'.val = a.val.set idx v) :
    prefixVal a' m + limbVal a idx * 2 ^ (64 * idx) =
      prefixVal a m + v.val * 2 ^ (64 * idx) := by
  have hlen' : a'.val.length = a.val.length := by rw [hset, List.length_set]
  have hsame : limbVal a' idx = v.val := by
    unfold limbVal
    rw [List.getElem?_eq_getElem (by omega)]
    have : a'.val[idx]'(by omega) = v := by simp [hset]
    simp [this]
  have hother : ∀ k, k ≠ idx → limbVal a' k = limbVal a k := by
    intro k hne
    unfold limbVal
    rw [hset, List.getElem?_set_ne (by omega)]
  unfold prefixVal
  have hmem : idx ∈ Finset.range m := Finset.mem_range.mpr hidx
  rw [← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase (Finset.range m) (fun k => limbVal a k * 2 ^ (64 * k)) hmem]
  have hsum_eq :
      ∑ k ∈ (Finset.range m).erase idx, limbVal a' k * 2 ^ (64 * k) =
      ∑ k ∈ (Finset.range m).erase idx, limbVal a k * 2 ^ (64 * k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hother k (Finset.ne_of_mem_erase hk)]
  rw [hsum_eq, hsame]
  ring

/-! ## 1. Checked 512-Bit x 512-Bit Multiplication (`u512_mul`) -/

private theorem prefixVal_mono {n : Usize} (a : Array U64 n) {m1 m2 : ℕ} (h : m1 ≤ m2) :
    prefixVal a m1 ≤ prefixVal a m2 := by
  unfold prefixVal
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => Nat.zero_le _)

/-- Exact total refinement of `hom_poly.kernel.u512_mul`. -/
@[step]
theorem u512_mul_spec (a b : hom_poly.kernel.U512) :
    hom_poly.kernel.u512_mul a b ⦃ o =>
      match o with
      | none => 2 ^ 512 ≤ u512Val a.limbs * u512Val b.limbs
      | some r => u512Val r.limbs = u512Val a.limbs * u512Val b.limbs ⦄ := by
  unfold hom_poly.kernel.u512_mul
  have hlena : a.limbs.val.length = 8 := by have := a.limbs.property; scalar_tac
  have hlenb : b.limbs.val.length = 8 := by have := b.limbs.property; scalar_tac
  have husize_ge : 16 ≤ Usize.max := by scalar_tac
  have houter :
      hom_poly.kernel.u512_mul_loop0 a b (Array.repeat 8#usize 0#u64) true 0#usize ⦃ p =>
        (p.2 = true → u512Val p.1 = u512Val a.limbs * u512Val b.limbs)
        ∧ (p.2 = false → 2 ^ 512 ≤ u512Val a.limbs * u512Val b.limbs) ⦄ := by
    unfold hom_poly.kernel.u512_mul_loop0
    refine loop.spec_decr_nat
      (measure := fun ((_, _, _, i) : hom_poly.kernel.U512 × Array U64 8#usize × Bool × Usize) => 8 - i.val)
      (inv := fun ((bcur, out, ok1, i) : hom_poly.kernel.U512 × Array U64 8#usize × Bool × Usize) =>
        u512Val bcur.limbs = u512Val b.limbs ∧ i.val ≤ 8
        ∧ (ok1 = true → u512Val out = prefixVal a.limbs i.val * u512Val b.limbs)
        ∧ (ok1 = false → 2 ^ 512 ≤ u512Val a.limbs * u512Val b.limbs))
      (post := fun (p : Array U64 8#usize × Bool) =>
        (p.2 = true → u512Val p.1 = u512Val a.limbs * u512Val b.limbs)
        ∧ (p.2 = false → 2 ^ 512 ≤ u512Val a.limbs * u512Val b.limbs))
      _ (b, Array.repeat 8#usize 0#u64, true, 0#usize) ?_ ?_
    · rintro ⟨bcur, out, ok1, i⟩ ⟨hbcur, hi_le, hinv_out, hov_out⟩
      unfold hom_poly.kernel.u512_mul_loop0.body
      have hlenbcur : bcur.limbs.val.length = 8 := by have := bcur.limbs.property; scalar_tac
      dsimp only
      by_cases hilt : i < 8#usize
      · rw [if_pos hilt]
        have hi_lt : i.val < 8 := (UScalar.lt_equiv _ _).mp hilt
        rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
        set ai64 := a.limbs.val[i.val]'(by omega)
        have hai64_eq : limbVal a.limbs i.val = ai64.val := limbVal_eq_getElem a.limbs (by omega)
        have hai64_lt : ai64.val < 2 ^ 64 := by have := ai64.hBounds; omega
        rw [lift_ok, bind_tc_ok]
        set ai : U128 := UScalar.cast .U128 ai64
        have hai_val : ai.val = ai64.val := by
          simp [ai, UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ai64 (by decide)]
        have hnext_i := usize_add_one_spec i (by omega)
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext_i
        cases ok1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hi1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          exact ⟨⟨hbcur, by omega, (fun h => by cases h), fun _ => hov_out rfl⟩, by omega⟩
        | true =>
          simp only [↓reduceIte]
          have hval_out : u512Val out = prefixVal a.limbs i.val * u512Val b.limbs := hinv_out rfl
          have ha_succ_le : prefixVal a.limbs (i.val + 1) ≤ u512Val a.limbs :=
            prefixVal_mono a.limbs (by omega)
          by_cases hainz : ai ≠ 0#u128
          · have haib : (ai != 0#u128) = true := bne_iff_ne.mpr hainz
            rw [if_pos haib]
            have hinner :
                hom_poly.kernel.u512_mul_loop0_loop0 bcur out true i ai 0#u128 0#usize ⦃ q =>
                  u512Val q.1.limbs = u512Val b.limbs
                  ∧ (q.2.2.1 = true →
                      u512Val q.2.1 + q.2.2.2.val * 2 ^ (64 * (i.val + 8)) =
                        u512Val out + ai.val * u512Val b.limbs * 2 ^ (64 * i.val))
                  ∧ (q.2.2.1 = false → 2 ^ 512 ≤ u512Val a.limbs * u512Val b.limbs) ⦄ := by
              unfold hom_poly.kernel.u512_mul_loop0_loop0
              refine loop.spec_decr_nat
                (measure := fun ((_, _, _, j) : Array U64 8#usize × Bool × U128 × Usize) => 8 - j.val)
                (inv := fun ((cur_out, ok_in, carry, j) : Array U64 8#usize × Bool × U128 × Usize) =>
                  j.val ≤ 8 ∧ carry.val < 2 ^ 64
                  ∧ (ok_in = true →
                      u512Val cur_out + carry.val * 2 ^ (64 * (i.val + j.val)) =
                        u512Val out + ai.val * prefixVal bcur.limbs j.val * 2 ^ (64 * i.val))
                  ∧ (ok_in = false → 2 ^ 512 ≤ u512Val a.limbs * u512Val b.limbs))
                (post := fun (q : hom_poly.kernel.U512 × Array U64 8#usize × Bool × U128) =>
                  u512Val q.1.limbs = u512Val b.limbs
                  ∧ (q.2.2.1 = true →
                      u512Val q.2.1 + q.2.2.2.val * 2 ^ (64 * (i.val + 8)) =
                        u512Val out + ai.val * u512Val b.limbs * 2 ^ (64 * i.val))
                  ∧ (q.2.2.1 = false → 2 ^ 512 ≤ u512Val a.limbs * u512Val b.limbs))
                _ (out, true, 0#u128, 0#usize) ?_ ?_
              · rintro ⟨cur_out, ok_in, carry, j⟩ ⟨hj_le, hc_lt, hinv_in, hov_in⟩
                unfold hom_poly.kernel.u512_mul_loop0_loop0.body
                dsimp only
                have hlen_cur : cur_out.val.length = 8 := by have := cur_out.property; scalar_tac
                by_cases hjlt : j < 8#usize
                · rw [if_pos hjlt]
                  have hj_lt : j.val < 8 := (UScalar.lt_equiv _ _).mp hjlt
                  rw [array_index_usize_eq bcur.limbs j (by omega), bind_tc_ok]
                  set bj64 := bcur.limbs.val[j.val]'(by omega)
                  have hbj64_eq : limbVal bcur.limbs j.val = bj64.val := limbVal_eq_getElem bcur.limbs (by omega)
                  have hbj64_lt : bj64.val < 2 ^ 64 := by have := bj64.hBounds; omega
                  rw [lift_ok, bind_tc_ok]
                  set bj : U128 := UScalar.cast .U128 bj64
                  have hbj_val : bj.val = bj64.val := by
                    simp [bj, UScalar.cast_val_mod_pow_greater_numBits_eq .U128 bj64 (by decide)]
                  have hmac_prod : ai.val * bj.val + 0 + carry.val < (2 ^ 64) ^ 2 :=
                    mac_fits (2 ^ 64) ai.val bj.val 0 carry.val (by positivity)
                      (by omega) (by omega) (by positivity) hc_lt
                  have hmul := U128.mul_spec (x := ai) (y := bj) (by
                    have hpow : (2 ^ 64 : ℕ) ^ 2 = 2 ^ 128 := by norm_num
                    scalar_tac)
                  obtain ⟨i3, hi3_call, hi3_val⟩ := spec_imp_exists hmul
                  rw [hi3_call, bind_tc_ok]
                  have hadd_p := U128.add_spec (x := i3) (y := carry) (by
                    rw [hi3_val]
                    have hpow : (2 ^ 64 : ℕ) ^ 2 = 2 ^ 128 := by norm_num
                    scalar_tac)
                  obtain ⟨prod, hprod_call, hprod_val⟩ := spec_imp_exists hadd_p
                  rw [hprod_call, bind_tc_ok]
                  have hprod_eq : prod.val = ai.val * limbVal bcur.limbs j.val + carry.val := by
                    rw [hprod_val, hi3_val, hbj_val, hbj64_eq]
                  have hidx := Usize.add_spec (x := i) (y := j) (by omega)
                  obtain ⟨idx, hidx_call, hidx_val⟩ := spec_imp_exists hidx
                  rw [hidx_call, bind_tc_ok]
                  have hnext_j := usize_add_one_spec j (by omega)
                  obtain ⟨j1, hj1_call, hj1_val⟩ := spec_imp_exists hnext_j
                  by_cases hidx_lt : idx < 8#usize
                  · rw [if_pos hidx_lt]
                    have hidx_nat : idx.val < 8 := (UScalar.lt_equiv _ _).mp hidx_lt
                    rw [array_index_usize_eq cur_out idx (by omega), bind_tc_ok]
                    set o64 := cur_out.val[idx.val]'(by omega)
                    have ho64_eq : limbVal cur_out idx.val = o64.val := limbVal_eq_getElem cur_out (by omega)
                    have ho64_lt : o64.val < 2 ^ 64 := by have := o64.hBounds; omega
                    rw [lift_ok, bind_tc_ok, lift_ok, bind_tc_ok]
                    set o128 : U128 := UScalar.cast .U128 o64
                    have ho128_val : o128.val = o64.val := by
                      simp [o128, UScalar.cast_val_mod_pow_greater_numBits_eq .U128 o64 (by decide)]
                    set prod_lo : U128 := prod &&& 18446744073709551615#u128
                    have hplo_val : prod_lo.val = prod.val % 2 ^ 64 := u128_and_mask64_eq_mod prod
                    have hplo_lt : prod_lo.val < 2 ^ 64 := by rw [hplo_val]; exact Nat.mod_lt _ (by positivity)
                    have hsum_spec := U128.add_spec (x := o128) (y := prod_lo) (by
                      rw [ho128_val]; scalar_tac)
                    obtain ⟨sum, hsum_call, hsum_val⟩ := spec_imp_exists hsum_spec
                    rw [hsum_call, bind_tc_ok, lift_ok, bind_tc_ok]
                    obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq cur_out idx (UScalar.cast .U64 sum) (by omega)
                    rw [hupd_call, bind_tc_ok]
                    obtain ⟨p_hi, hphi_call, hphi_div, _⟩ := spec_imp_exists (u128_shr64_eq_div prod)
                    rw [hphi_call, bind_tc_ok]
                    obtain ⟨s_hi, hshi_call, hshi_div, _⟩ := spec_imp_exists (u128_shr64_eq_div sum)
                    rw [hshi_call, bind_tc_ok]
                    have hmac_full : ai.val * bj.val + o64.val + carry.val < (2 ^ 64) ^ 2 :=
                      mac_fits (2 ^ 64) ai.val bj.val o64.val carry.val (by positivity)
                        (by omega) (by omega) ho64_lt hc_lt
                    have hcarry2_lt : p_hi.val + s_hi.val < 2 ^ 64 := by
                      rw [hphi_div, hshi_div, hsum_val, ho128_val, hplo_val]
                      have htot_eq : prod.val + o64.val =
                          (prod.val / 2 ^ 64 + (o64.val + prod.val % 2 ^ 64) / 2 ^ 64) * 2 ^ 64 +
                          (o64.val + prod.val % 2 ^ 64) % 2 ^ 64 := by
                        have h1 := Nat.div_add_mod prod.val (2 ^ 64)
                        have h2 := Nat.div_add_mod (o64.val + prod.val % 2 ^ 64) (2 ^ 64)
                        omega
                      have htot_lt : prod.val + o64.val < 2 ^ 64 * 2 ^ 64 := by
                        rw [hprod_val, hi3_val]
                        have hsq : (2 ^ 64 : ℕ) ^ 2 = 2 ^ 64 * 2 ^ 64 := sq _
                        omega
                      have hmul_lt :
                          (prod.val / 2 ^ 64 + (o64.val + prod.val % 2 ^ 64) / 2 ^ 64) * 2 ^ 64 <
                            2 ^ 64 * 2 ^ 64 := by omega
                      exact Nat.lt_of_mul_lt_mul_right hmul_lt
                    have hc2_spec := U128.add_spec (x := p_hi) (y := s_hi) (by scalar_tac)
                    obtain ⟨carry2, hc2_call, hc2_val⟩ := spec_imp_exists hc2_spec
                    rw [hc2_call, bind_tc_ok, bind_tc_ok]
                    change (do let j2 ← j + 1#usize; ok (cont (out1, ok_in, carry2, j2))) ⦃ _ ⦄
                    rw [hj1_call, bind_tc_ok, WP.spec_ok]
                    dsimp only
                    refine ⟨⟨by omega, by omega, (fun hok => ?_), hov_in⟩, by omega⟩
                    have hinv_eq := hinv_in hok
                    have hupd_val := prefixVal_set_lt (m := 8) hidx_nat (by omega) hupd_set
                    have hsum_cast : (UScalar.cast .U64 sum).val = sum.val % 2 ^ 64 := by
                      simp [UScalarTy.numBits, UScalar.cast_val_eq]
                    have hlimb_comb :
                        (UScalar.cast .U64 sum).val + carry2.val * 2 ^ 64 =
                          limbVal cur_out idx.val + ai.val * limbVal bcur.limbs j.val + carry.val := by
                      rw [hsum_cast, hc2_val, hphi_div, hshi_div, hsum_val, ho128_val, hplo_val, ho64_eq]
                      have h1 := Nat.div_add_mod prod.val (2 ^ 64)
                      have h2 := Nat.div_add_mod (o64.val + prod.val % 2 ^ 64) (2 ^ 64)
                      linarith [h1, h2, hprod_eq]
                    have hexp1 : 2 ^ (64 * (i.val + (j.val + 1))) = 2 ^ 64 * 2 ^ (64 * idx.val) := by
                      rw [hidx_val]
                      have : 64 * (i.val + (j.val + 1)) = 64 + 64 * (i.val + j.val) := by ring
                      rw [this, pow_add]
                    have hexp2 : 2 ^ (64 * idx.val) = 2 ^ (64 * j.val) * 2 ^ (64 * i.val) := by
                      rw [hidx_val, mul_add, pow_add, mul_comm]
                    unfold u512Val at hinv_eq ⊢
                    rw [hj1_val, prefixVal_succ bcur.limbs j.val, hexp1]
                    have hstep :
                        (UScalar.cast .U64 sum).val * 2 ^ (64 * idx.val) +
                          carry2.val * (2 ^ 64 * 2 ^ (64 * idx.val)) =
                        (limbVal cur_out idx.val + ai.val * limbVal bcur.limbs j.val + carry.val) * 2 ^ (64 * idx.val) := by
                      rw [← hlimb_comb]; ring
                    have hdist :
                        ai.val * (prefixVal bcur.limbs j.val + limbVal bcur.limbs j.val * 2 ^ (64 * j.val)) * 2 ^ (64 * i.val) =
                        ai.val * prefixVal bcur.limbs j.val * 2 ^ (64 * i.val) +
                          ai.val * limbVal bcur.limbs j.val * 2 ^ (64 * idx.val) := by
                      rw [hexp2]; ring
                    rw [hdist]
                    rw [← hidx_val] at hinv_eq
                    linarith [hupd_val, hstep, hinv_eq]
                  · rw [if_neg hidx_lt]
                    by_cases hpnz : prod ≠ 0#u128
                    · have hpb : (prod != 0#u128) = true := bne_iff_ne.mpr hpnz
                      rw [if_pos hpb, bind_tc_ok]
                      change (do let j2 ← j + 1#usize; ok (cont (cur_out, false, 0#u128, j2))) ⦃ _ ⦄
                      rw [hj1_call, bind_tc_ok, WP.spec_ok]
                      dsimp only
                      refine ⟨⟨by omega, by scalar_tac, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
                      cases ok_in with
                      | false => exact hov_in rfl
                      | true =>
                        have hinv_eq := hinv_in rfl
                        have hidx_ge8 : 8 ≤ idx.val := by
                          have : ¬ idx.val < 8 := fun h => hidx_lt ((UScalar.lt_equiv _ _).mpr h)
                          omega
                        have hp_pos : 1 ≤ prod.val := by
                          have : prod.val ≠ 0 := fun h => hpnz (UScalar.eq_of_val_eq (by simpa using h))
                          omega
                        have hb_succ_le : prefixVal bcur.limbs (j.val + 1) ≤ u512Val b.limbs := by
                          rw [← hbcur]
                          exact prefixVal_mono bcur.limbs (by omega)
                        have hexp_ij : 2 ^ (64 * (i.val + j.val)) = 2 ^ (64 * j.val) * 2 ^ (64 * i.val) := by
                          rw [mul_add, pow_add, mul_comm]
                        have htot :
                            u512Val cur_out + prod.val * 2 ^ (64 * (i.val + j.val)) =
                              u512Val out + ai.val * prefixVal bcur.limbs (j.val + 1) * 2 ^ (64 * i.val) := by
                          rw [hprod_eq, prefixVal_succ bcur.limbs j.val, hexp_ij]
                          rw [hexp_ij] at hinv_eq
                          have hdist :
                              ai.val * (prefixVal bcur.limbs j.val + limbVal bcur.limbs j.val * 2 ^ (64 * j.val)) * 2 ^ (64 * i.val) =
                              ai.val * prefixVal bcur.limbs j.val * 2 ^ (64 * i.val) +
                                ai.val * limbVal bcur.limbs j.val * (2 ^ (64 * j.val) * 2 ^ (64 * i.val)) := by ring
                          have hstep :
                              (ai.val * limbVal bcur.limbs j.val + carry.val) * (2 ^ (64 * j.val) * 2 ^ (64 * i.val)) =
                              ai.val * limbVal bcur.limbs j.val * (2 ^ (64 * j.val) * 2 ^ (64 * i.val)) +
                                carry.val * (2 ^ (64 * j.val) * 2 ^ (64 * i.val)) := by ring
                          rw [hdist, hstep]
                          linarith
                        have hle_ab :
                            u512Val out + ai.val * prefixVal bcur.limbs (j.val + 1) * 2 ^ (64 * i.val) ≤
                              u512Val a.limbs * u512Val b.limbs := by
                          have h1 : ai.val * prefixVal bcur.limbs (j.val + 1) * 2 ^ (64 * i.val) ≤
                              ai.val * u512Val b.limbs * 2 ^ (64 * i.val) :=
                            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb_succ_le)
                          have h2 : u512Val out + ai.val * u512Val b.limbs * 2 ^ (64 * i.val) =
                              prefixVal a.limbs (i.val + 1) * u512Val b.limbs := by
                            rw [hval_out, prefixVal_succ a.limbs i.val, add_mul, hai_val, hai64_eq]
                            ring
                          have h3 : prefixVal a.limbs (i.val + 1) * u512Val b.limbs ≤
                              u512Val a.limbs * u512Val b.limbs :=
                            Nat.mul_le_mul_right _ ha_succ_le
                          omega
                        have h512_le : 2 ^ 512 ≤ prod.val * 2 ^ (64 * (i.val + j.val)) := by
                          have hpow : 2 ^ 512 ≤ 2 ^ (64 * (i.val + j.val)) :=
                            Nat.pow_le_pow_right (by norm_num) (by omega)
                          calc 2 ^ 512 ≤ 1 * 2 ^ (64 * (i.val + j.val)) := by simpa using hpow
                            _ ≤ prod.val * 2 ^ (64 * (i.val + j.val)) := Nat.mul_le_mul_right _ hp_pos
                        omega
                    · push Not at hpnz
                      have hpb : (prod != 0#u128) = false := by simp [hpnz]
                      rw [if_neg (by simp [hpb]), bind_tc_ok]
                      change (do let j2 ← j + 1#usize; ok (cont (cur_out, ok_in, carry, j2))) ⦃ _ ⦄
                      rw [hj1_call, bind_tc_ok, WP.spec_ok]
                      dsimp only
                      have hp0 : prod.val = 0 := by rw [hpnz]; rfl
                      have hc0 : carry.val = 0 := by omega
                      have hmul0 : ai.val * limbVal bcur.limbs j.val = 0 := by omega
                      refine ⟨⟨by omega, hc_lt, (fun hok => ?_), hov_in⟩, by omega⟩
                      have hinv_eq := hinv_in hok
                      rw [hc0, zero_mul, add_zero] at hinv_eq ⊢
                      rw [hj1_val, prefixVal_succ bcur.limbs j.val, mul_add, add_mul, ← mul_assoc,
                        hmul0, zero_mul, zero_mul, add_zero]
                      exact hinv_eq
                · rw [if_neg hjlt, WP.spec_ok]
                  dsimp only
                  have hj8 : j.val = 8 := by
                    have : ¬ j.val < 8 := fun h => hjlt ((UScalar.lt_equiv _ _).mpr h)
                    omega
                  refine ⟨hbcur, (fun hok => ?_), hov_in⟩
                  have h1 := hinv_in hok
                  rw [hj8] at h1
                  rw [← hbcur]
                  exact h1
              · exact ⟨by scalar_tac, by scalar_tac, (fun _ => by simp [prefixVal]), fun h => by cases h⟩
            obtain ⟨⟨b1, out1, ok2, carry⟩, hinner_call, hb1_eq, hinner_ok, hinner_ov⟩ := spec_imp_exists hinner
            dsimp only at hb1_eq hinner_ok hinner_ov
            rw [hinner_call, bind_tc_ok]
            change (do
              let ok3 ← if (carry != 0#u128) = true then ok false else ok ok2
              let i2 ← i + 1#usize
              ok (cont (b1, out1, ok3, i2))) ⦃ _ ⦄
            by_cases hcnz : carry ≠ 0#u128
            · have hcb : (carry != 0#u128) = true := bne_iff_ne.mpr hcnz
              rw [if_pos hcb, bind_tc_ok, hi1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨hb1_eq, by omega, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
              cases ok2 with
              | false => exact hinner_ov rfl
              | true =>
                have hrow := hinner_ok rfl
                have hc_pos : 1 ≤ carry.val := by
                  have : carry.val ≠ 0 := fun h => hcnz (UScalar.eq_of_val_eq (by simpa using h))
                  omega
                have h512_le : 2 ^ 512 ≤ carry.val * 2 ^ (64 * (i.val + 8)) := by
                  have hpow : 2 ^ 512 ≤ 2 ^ (64 * (i.val + 8)) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  calc 2 ^ 512 ≤ 1 * 2 ^ (64 * (i.val + 8)) := by simpa using hpow
                    _ ≤ carry.val * 2 ^ (64 * (i.val + 8)) := Nat.mul_le_mul_right _ hc_pos
                have h2 : u512Val out + ai.val * u512Val b.limbs * 2 ^ (64 * i.val) =
                    prefixVal a.limbs (i.val + 1) * u512Val b.limbs := by
                  rw [hval_out, prefixVal_succ a.limbs i.val, add_mul, hai_val, hai64_eq]
                  ring
                have h3 : prefixVal a.limbs (i.val + 1) * u512Val b.limbs ≤
                    u512Val a.limbs * u512Val b.limbs :=
                  Nat.mul_le_mul_right _ ha_succ_le
                omega
            · push Not at hcnz
              have hcb : (carry != 0#u128) = false := by simp [hcnz]
              rw [if_neg (by simp [hcb]), bind_tc_ok, hi1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨hb1_eq, by omega, (fun hok2 => ?_), hinner_ov⟩, by omega⟩
              have hrow := hinner_ok hok2
              have hc0v : carry.val = 0 := by rw [hcnz]; rfl
              rw [hc0v, zero_mul, add_zero] at hrow
              rw [hi1_val, prefixVal_succ a.limbs i.val, add_mul, hrow, hval_out, hai_val, hai64_eq]
              ring
          · push Not at hainz
            have haib : (ai != 0#u128) = false := by simp [hainz]
            rw [if_neg (by simp [haib]), hi1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            have hai0 : limbVal a.limbs i.val = 0 := by
              have : ai.val = 0 := by rw [hainz]; rfl
              omega
            refine ⟨⟨hbcur, by omega, (fun _ => ?_), fun h => by cases h⟩, by omega⟩
            rw [hi1_val, prefixVal_succ a.limbs i.val, hai0, zero_mul, add_zero]
            exact hval_out
      · rw [if_neg hilt, WP.spec_ok]
        dsimp only
        have hi8 : i.val = 8 := by
          have : ¬ i.val < 8 := fun h => hilt ((UScalar.lt_equiv _ _).mpr h)
          omega
        refine ⟨fun hok => ?_, hov_out⟩
        unfold u512Val
        have h1 := hinv_out hok
        unfold u512Val at h1
        simpa [hi8] using h1
    · refine ⟨rfl, by scalar_tac, (fun _ => ?_), fun h => by cases h⟩
      rw [u512Val, prefixVal_repeat_zero]; simp [prefixVal]
  obtain ⟨⟨out1, ok1⟩, hcall, hpost_ok, hpost_ov⟩ := spec_imp_exists houter
  dsimp only at hpost_ok hpost_ov
  simp only []
  rw [hcall, bind_tc_ok]
  change (if ok1 = true then ok (some ({ limbs := out1 } : hom_poly.kernel.U512)) else ok none) ⦃ _ ⦄
  cases ok1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact hpost_ov rfl
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    exact hpost_ok rfl

/-! ## 2. End-to-End Rust-to-`ℚ` Soundness of `check_mixed_dual_terminal_bound` -/

/-- Exact refinement of `hom_poly.kernel.mixed_dual_check_linear`. -/
theorem mixed_dual_check_linear_sound
    (input : hom_poly.kernel.MixedDualBoundInput)
    (h_ok : hom_poly.kernel.mixed_dual_check_linear input = ok hom_poly.kernel.HomStatus.Ok) :
    (input.alpha0.val * input.r0.val ^ 2 + input.alpha1.val * input.r1.val ^ 2 +
      input.alpha2.val * input.r2.val ^ 2) * input.dual_sq_num.val ≤
      input.e_lin.val ^ 2 * input.dual_sq_den.val := by
  unfold hom_poly.kernel.mixed_dual_check_linear at h_ok
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.r0)
  rw [hu_call, bind_tc_ok] at h_ok
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_mul_u128_spec u input.r0)
  rw [ho_call, bind_tc_ok] at h_ok
  cases o with
  | none => simp at h_ok
  | some v =>
    dsimp only at h_ok
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.r1)
    rw [hu1_call, bind_tc_ok] at h_ok
    obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.r1)
    rw [ho1_call, bind_tc_ok] at h_ok
    cases o1 with
    | none => simp at h_ok
    | some v1 =>
      dsimp only at h_ok
      obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.r2)
      rw [hu2_call, bind_tc_ok] at h_ok
      obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_mul_u128_spec u2 input.r2)
      rw [ho2_call, bind_tc_ok] at h_ok
      cases o2 with
      | none => simp at h_ok
      | some v2 =>
        dsimp only at h_ok
        obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_mul_u64_spec v input.alpha0)
        rw [ho3_call, bind_tc_ok] at h_ok
        cases o3 with
        | none => simp at h_ok
        | some v3 =>
          dsimp only at h_ok
          obtain ⟨o4, ho4_call, ho4_post⟩ := spec_imp_exists (u512_mul_u64_spec v1 input.alpha1)
          rw [ho4_call, bind_tc_ok] at h_ok
          cases o4 with
          | none => simp at h_ok
          | some v4 =>
            dsimp only at h_ok
            obtain ⟨o5, ho5_call, ho5_post⟩ := spec_imp_exists (u512_mul_u64_spec v2 input.alpha2)
            rw [ho5_call, bind_tc_ok] at h_ok
            cases o5 with
            | none => simp at h_ok
            | some v5 =>
              dsimp only at h_ok
              obtain ⟨o6, ho6_call, ho6_post⟩ := spec_imp_exists (u512_add_spec v3 v4)
              rw [ho6_call, bind_tc_ok] at h_ok
              cases o6 with
              | none => simp at h_ok
              | some v6 =>
                dsimp only at h_ok
                obtain ⟨o7, ho7_call, ho7_post⟩ := spec_imp_exists (u512_add_spec v6 v5)
                rw [ho7_call, bind_tc_ok] at h_ok
                cases o7 with
                | none => simp at h_ok
                | some v7 =>
                  dsimp only at h_ok
                  obtain ⟨o8, ho8_call, ho8_post⟩ := spec_imp_exists (u512_mul_u128_spec v7 input.dual_sq_num)
                  rw [ho8_call, bind_tc_ok] at h_ok
                  cases o8 with
                  | none => simp at h_ok
                  | some v8 =>
                    dsimp only at h_ok
                    obtain ⟨u3, hu3_call, hu3_val⟩ := spec_imp_exists (u512_from_u128_spec input.e_lin)
                    rw [hu3_call, bind_tc_ok] at h_ok
                    obtain ⟨o9, ho9_call, ho9_post⟩ := spec_imp_exists (u512_mul_u128_spec u3 input.e_lin)
                    rw [ho9_call, bind_tc_ok] at h_ok
                    cases o9 with
                    | none => simp at h_ok
                    | some v9 =>
                      dsimp only at h_ok
                      obtain ⟨o10, ho10_call, ho10_post⟩ := spec_imp_exists (u512_mul_u128_spec v9 input.dual_sq_den)
                      rw [ho10_call, bind_tc_ok] at h_ok
                      cases o10 with
                      | none => simp at h_ok
                      | some v10 =>
                        dsimp only at h_ok
                        obtain ⟨c, hc_call, hc_lt, _, _⟩ := spec_imp_exists (u512_cmp_spec v10 v8)
                        rw [hc_call, bind_tc_ok] at h_ok
                        by_cases hlt : c < 0#i8
                        · simp [hlt] at h_ok
                        · have hle : u512Val v8.limbs ≤ u512Val v10.limbs := by
                            by_contra h
                            have hlt_nat : u512Val v10.limbs < u512Val v8.limbs := by omega
                            have hm1 : c.val = -1 := hc_lt.mpr hlt_nat
                            exact hlt ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
                          have hv8 :
                              u512Val v8.limbs =
                                (input.alpha0.val * input.r0.val ^ 2 +
                                  input.alpha1.val * input.r1.val ^ 2 +
                                  input.alpha2.val * input.r2.val ^ 2) * input.dual_sq_num.val := by
                            rw [ho8_post, ho7_post, ho6_post,
                              ho3_post, ho4_post, ho5_post,
                              ho_post, ho1_post, ho2_post,
                              hu_val, hu1_val, hu2_val]
                            ring
                          have hv10 : u512Val v10.limbs = input.e_lin.val ^ 2 * input.dual_sq_den.val := by
                            rw [ho10_post, ho9_post, hu3_val]
                            ring
                          rw [← hv8, ← hv10]
                          exact hle

/-- Shared helper for both Agmon (`r1 * r2`) and H2 (`r2 * r2`) pressure branches. -/
private theorem mixed_dual_pressure_branch_sound
    (input : hom_poly.kernel.MixedDualBoundInput)
    (hgrid : input.grid_shift.val ≤ 64)
    (v : hom_poly.kernel.U512) (rProd : ℕ) (hv : u512Val v.limbs = rProd)
    (h_ok :
      (do
        let u1 ← hom_poly.kernel.u512_from_u128 input.area_g_num
        let o1 ← hom_poly.kernel.u512_mul_u128 u1 input.p_coeff_num
        match o1 with
        | none => ok hom_poly.kernel.HomStatus.WidthLimit
        | some v1 =>
          let o2 ← hom_poly.kernel.u512_mul v1 v
          match o2 with
          | none => ok hom_poly.kernel.HomStatus.WidthLimit
          | some v2 =>
            let u2 ← hom_poly.kernel.u512_from_u128 input.area_g_den
            let o3 ← hom_poly.kernel.u512_mul_u128 u2 input.p_coeff_den
            match o3 with
            | none => ok hom_poly.kernel.HomStatus.WidthLimit
            | some v3 =>
              let o4 ← hom_poly.kernel.u512_mul_u128 v3 input.e_p
              match o4 with
              | none => ok hom_poly.kernel.HomStatus.WidthLimit
              | some v4 =>
                let i ← input.grid_shift + 1#u32
                let o5 ← hom_poly.kernel.u512_shl v4 i
                match o5 with
                | none => ok hom_poly.kernel.HomStatus.WidthLimit
                | some v5 =>
                  let i1 ← hom_poly.kernel.u512_cmp v5 v2
                  if i1 < 0#i8 then ok hom_poly.kernel.HomStatus.BracketFailed
                  else ok hom_poly.kernel.HomStatus.Ok) =
      ok hom_poly.kernel.HomStatus.Ok) :
    input.area_g_num.val * input.p_coeff_num.val * rProd ≤
      2 ^ (input.grid_shift.val + 1) * input.e_p.val * (input.area_g_den.val * input.p_coeff_den.val) := by
  obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.area_g_num)
  rw [hu1_call, bind_tc_ok] at h_ok
  obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.p_coeff_num)
  rw [ho1_call, bind_tc_ok] at h_ok
  cases o1 with
  | none => simp at h_ok
  | some v1 =>
    dsimp only at h_ok
    obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_mul_spec v1 v)
    rw [ho2_call, bind_tc_ok] at h_ok
    cases o2 with
    | none => simp at h_ok
    | some v2 =>
      dsimp only at h_ok
      obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.area_g_den)
      rw [hu2_call, bind_tc_ok] at h_ok
      obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_mul_u128_spec u2 input.p_coeff_den)
      rw [ho3_call, bind_tc_ok] at h_ok
      cases o3 with
      | none => simp at h_ok
      | some v3 =>
        dsimp only at h_ok
        obtain ⟨o4, ho4_call, ho4_post⟩ := spec_imp_exists (u512_mul_u128_spec v3 input.e_p)
        rw [ho4_call, bind_tc_ok] at h_ok
        cases o4 with
        | none => simp at h_ok
        | some v4 =>
          dsimp only at h_ok
          have hsh := U32.add_spec (x := input.grid_shift) (y := 1#u32) (by scalar_tac)
          obtain ⟨sh1, hsh1_call, hsh1_val⟩ := spec_imp_exists hsh
          have hsh1_eq : sh1.val = input.grid_shift.val + 1 := by
            have h1v : (1#u32).val = 1 := rfl
            rw [hsh1_val, h1v]
          rw [hsh1_call, bind_tc_ok] at h_ok
          obtain ⟨o5, ho5_call, ho5_post⟩ := spec_imp_exists (u512_shl_spec v4 sh1)
          rw [ho5_call, bind_tc_ok] at h_ok
          cases o5 with
          | none => simp at h_ok
          | some v5 =>
            dsimp only at h_ok
            obtain ⟨c, hc_call, hc_lt, _, _⟩ := spec_imp_exists (u512_cmp_spec v5 v2)
            rw [hc_call, bind_tc_ok] at h_ok
            by_cases hlt : c < 0#i8
            · simp [hlt] at h_ok
            · have hle : u512Val v2.limbs ≤ u512Val v5.limbs := by
                by_contra h
                have hlt_nat : u512Val v5.limbs < u512Val v2.limbs := by omega
                have hm1 : c.val = -1 := hc_lt.mpr hlt_nat
                exact hlt ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
              have hv2 : u512Val v2.limbs = input.area_g_num.val * input.p_coeff_num.val * rProd := by
                dsimp only at ho2_post ho1_post
                rw [ho2_post, ho1_post, hu1_val, hv]
              have hv5 :
                  u512Val v5.limbs =
                    2 ^ (input.grid_shift.val + 1) * input.e_p.val *
                      (input.area_g_den.val * input.p_coeff_den.val) := by
                rw [ho5_post, ho4_post, ho3_post, hu2_val, hsh1_eq]
                ring
              rw [← hv2, ← hv5]
              exact hle

/-- Exact refinement of `hom_poly.kernel.mixed_dual_check_pressure`. -/
theorem mixed_dual_check_pressure_sound
    (input : hom_poly.kernel.MixedDualBoundInput)
    (hgrid : input.grid_shift.val ≤ 64)
    (h_ok : hom_poly.kernel.mixed_dual_check_pressure input = ok hom_poly.kernel.HomStatus.Ok) :
    let rProd : ℕ :=
      if input.use_agmon_branch then input.r1.val * input.r2.val else input.r2.val * input.r2.val
    input.area_g_num.val * input.p_coeff_num.val * rProd ≤
      2 ^ (input.grid_shift.val + 1) * input.e_p.val * (input.area_g_den.val * input.p_coeff_den.val) := by
  intro rProd
  unfold hom_poly.kernel.mixed_dual_check_pressure at h_ok
  cases hbr : input.use_agmon_branch with
  | true =>
    simp only [hbr, ↓reduceIte] at h_ok
    obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.r1)
    rw [hu_call, bind_tc_ok] at h_ok
    obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_mul_u128_spec u input.r2)
    rw [ho_call, bind_tc_ok] at h_ok
    cases o with
    | none => simp at h_ok
    | some v =>
      dsimp only at h_ok
      have hv : u512Val v.limbs = rProd := by
        simp only [rProd, hbr, ↓reduceIte]
        rw [ho_post, hu_val]
      exact mixed_dual_pressure_branch_sound input hgrid v rProd hv h_ok
  | false =>
    simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h_ok
    obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.r2)
    rw [hu_call, bind_tc_ok] at h_ok
    obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_mul_u128_spec u input.r2)
    rw [ho_call, bind_tc_ok] at h_ok
    cases o with
    | none => simp at h_ok
    | some v =>
      dsimp only at h_ok
      have hv : u512Val v.limbs = rProd := by
        simp only [rProd, hbr, Bool.false_eq_true, ↓reduceIte]
        rw [ho_post, hu_val]
      exact mixed_dual_pressure_branch_sound input hgrid v rProd hv h_ok

/-- **End-to-end Rust-to-`ℚ` mixed-dual terminal bound theorem:** whenever the
Aeneas-extracted `hom_poly.kernel.check_mixed_dual_terminal_bound input` returns
`ok HomStatus.Ok`, all three rational denominators are positive, `grid_shift ≤ 64`,
and the dyadic witnesses certify the squared mixed-norm linear traction bound, the
Agmon/H2 quadratic pressure radius, and `E_lin + E_p ≤ E_tot` over `ℚ`. -/
theorem check_mixed_dual_terminal_bound_sound_end_to_end
    (input : hom_poly.kernel.MixedDualBoundInput)
    (h_ok : hom_poly.kernel.check_mixed_dual_terminal_bound input = ok hom_poly.kernel.HomStatus.Ok) :
    let scale : ℚ := (2 ^ input.grid_shift.val : ℚ)
    let R0 : ℚ := (input.r0.val : ℚ) / scale
    let R1 : ℚ := (input.r1.val : ℚ) / scale
    let R2 : ℚ := (input.r2.val : ℚ) / scale
    let D2 : ℚ := (input.dual_sq_num.val : ℚ) / (input.dual_sq_den.val : ℚ)
    let Elin : ℚ := (input.e_lin.val : ℚ) / scale
    let Ep : ℚ := (input.e_p.val : ℚ) / scale
    let Etot : ℚ := (input.e_tot.val : ℚ) / scale
    let rProd : ℕ :=
      if input.use_agmon_branch then input.r1.val * input.r2.val else input.r2.val * input.r2.val
    0 < input.dual_sq_den.val
    ∧ 0 < input.area_g_den.val
    ∧ 0 < input.p_coeff_den.val
    ∧ input.grid_shift.val ≤ 64
    ∧ (D2 * ((input.alpha0.val : ℚ) * R0 ^ 2 + (input.alpha1.val : ℚ) * R1 ^ 2 +
        (input.alpha2.val : ℚ) * R2 ^ 2) ≤ Elin ^ 2)
    ∧ ((1 / 2 : ℚ) * ((input.area_g_num.val : ℚ) / (input.area_g_den.val : ℚ)) *
        ((input.p_coeff_num.val : ℚ) / (input.p_coeff_den.val : ℚ)) *
        ((rProd : ℚ) / scale ^ 2) ≤ Ep)
    ∧ (Elin + Ep ≤ Etot) := by
  intro scale R0 R1 R2 D2 Elin Ep Etot rProd
  unfold hom_poly.kernel.check_mixed_dual_terminal_bound at h_ok
  by_cases hd0 : input.dual_sq_den = 0#u128
  · simp [hd0] at h_ok
  · rw [if_neg hd0] at h_ok
    have hd_pos : 0 < input.dual_sq_den.val := by
      have : input.dual_sq_den.val ≠ 0 := fun h => hd0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    by_cases ha0 : input.area_g_den = 0#u128
    · simp [ha0] at h_ok
    · rw [if_neg ha0] at h_ok
      have ha_pos : 0 < input.area_g_den.val := by
        have : input.area_g_den.val ≠ 0 := fun h => ha0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      by_cases hp0 : input.p_coeff_den = 0#u128
      · simp [hp0] at h_ok
      · rw [if_neg hp0] at h_ok
        have hp_pos : 0 < input.p_coeff_den.val := by
          have : input.p_coeff_den.val ≠ 0 := fun h => hp0 (UScalar.eq_of_val_eq (by simpa using h))
          omega
        by_cases hgt64 : input.grid_shift > 64#u32
        · simp [hgt64] at h_ok
        · rw [if_neg hgt64] at h_ok
          have hgrid : input.grid_shift.val ≤ 64 := by
            have : ¬ 64 < input.grid_shift.val := fun h => hgt64 ((UScalar.lt_equiv _ _).mpr h)
            omega
          cases hsl : hom_poly.kernel.mixed_dual_check_linear input with
          | fail e => simp [hsl] at h_ok
          | div => simp [hsl] at h_ok
          | ok s_lin =>
            rw [hsl, bind_tc_ok, homStatus_ne_ok_spec s_lin, bind_tc_ok] at h_ok
            cases hlin_ok : isHomOk s_lin with
            | false =>
              simp only [hlin_ok, Bool.not_false, ↓reduceIte] at h_ok
              injection h_ok with hs_eq
              rw [hs_eq] at hlin_ok
              simp [isHomOk] at hlin_ok
            | true =>
              simp only [hlin_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_ok
              have hsl_ok : s_lin = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff s_lin).mp hlin_ok
              rw [hsl_ok] at hsl
              have hlin := mixed_dual_check_linear_sound input hsl
              cases hsp : hom_poly.kernel.mixed_dual_check_pressure input with
              | fail e => simp [hsp] at h_ok
              | div => simp [hsp] at h_ok
              | ok s_p =>
                rw [hsp, bind_tc_ok, homStatus_ne_ok_spec s_p, bind_tc_ok] at h_ok
                cases hp_ok : isHomOk s_p with
                | false =>
                  simp only [hp_ok, Bool.not_false, ↓reduceIte] at h_ok
                  injection h_ok with hs_eq
                  rw [hs_eq] at hp_ok
                  simp [isHomOk] at hp_ok
                | true =>
                  simp only [hp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_ok
                  have hsp_ok : s_p = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff s_p).mp hp_ok
                  rw [hsp_ok] at hsp
                  have hpress := mixed_dual_check_pressure_sound input hgrid hsp
                  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.e_lin)
                  rw [hu_call, bind_tc_ok] at h_ok
                  obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.e_p)
                  rw [hu1_call, bind_tc_ok] at h_ok
                  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_add_spec u u1)
                  rw [ho_call, bind_tc_ok] at h_ok
                  cases o with
                  | none => simp at h_ok
                  | some v =>
                    dsimp only at h_ok
                    obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.e_tot)
                    rw [hu2_call, bind_tc_ok] at h_ok
                    obtain ⟨c, hc_call, hc_lt, _, _⟩ := spec_imp_exists (u512_cmp_spec u2 v)
                    rw [hc_call, bind_tc_ok] at h_ok
                    by_cases hlt : c < 0#i8
                    · simp [hlt] at h_ok
                    · have htot : input.e_lin.val + input.e_p.val ≤ input.e_tot.val := by
                        have hv_eq : u512Val v.limbs = input.e_lin.val + input.e_p.val := by
                          rw [ho_post, hu_val, hu1_val]
                        rw [← hv_eq, ← hu2_val]
                        by_contra h
                        have hlt_nat : u512Val u2.limbs < u512Val v.limbs := by omega
                        have hm1 : c.val = -1 := hc_lt.mpr hlt_nat
                        exact hlt ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
                      have hmd := mixed_dual_terminal_bound_sound hd_pos ha_pos hp_pos hlin hpress htot
                      exact ⟨hd_pos, ha_pos, hp_pos, hgrid, hmd.1, hmd.2.1, hmd.2.2⟩

end Navier.HomPolyCapture.MixedDualRefinement
