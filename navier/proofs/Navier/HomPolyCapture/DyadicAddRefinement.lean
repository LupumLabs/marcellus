/-
  Navier.HomPolyCapture.DyadicAddRefinement

  End-to-end refinement of the Charon/Aeneas-extracted dyadic-shifted aligned
  homogeneous addition kernel (`hom_poly.kernel.hom_add_dyadic_aligned`), proving:
  - `i320_shl_spec`: exact power-of-two shift and optional sign flip on 320-bit signed
    integers (`i320Val r = (if negate then -1 else 1) * i320Val a * 2 ^ shift.val`).
  - `hom_add_dyadic_aligned_sound_end_to_end`: whenever the extracted Rust kernel
    returns `HomStatus.Ok`, every output coefficient is canonical and `res.poly`
    evaluates to the exact dyadic linear combination
      `2 ^ shift_a * a(u) + (if subtract_b then -(2 ^ shift_b) else 2 ^ shift_b) * b(u)`
    at every real `u : ℝ`.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.DeCasteljauRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.ElevateRefinement
open Navier.HomPolyCapture.I320ElevateEqualRefinement
open Navier.HomPolyCapture.MulDerivRefinement
open Navier.HomPolyCapture.LinearWronskianRefinement

namespace Navier.HomPolyCapture.DyadicAddRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520
set_option maxHeartbeats 1200000

private theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem usize_add_one_spec (k : Usize) (hk : k.val + 1 ≤ Usize.max) :
    k + 1#usize ⦃ k' => k'.val = k.val + 1 ⦄ := by
  have h1 : (1#usize).val = 1 := rfl
  exact Usize.add_spec (x := k) (y := 1#usize) (by omega)

/-! ## 1. Bitwise OR-as-Addition and Shift Decomposition Lemmas -/

private theorem nat_lor_eq_add_of_disjoint : ∀ a b : ℕ,
    (∀ k : ℕ, a.testBit k = true → b.testBit k = false) →
    a ||| b = a + b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b h
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hdiv_lt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by decide)
      have hsub : ∀ k : ℕ, (a / 2).testBit k = true → (b / 2).testBit k = false := by
        intro k hk
        have h1 : a.testBit (k + 1) = true := by simpa [Nat.testBit_succ] using hk
        have h2 := h (k + 1) h1
        simpa [Nat.testBit_succ] using h2
      have hrec := ih (a / 2) hdiv_lt (b / 2) hsub
      have hbit0 : (a % 2) ||| (b % 2) = a % 2 + b % 2 := by
        have h0 := h 0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
        · simp [ha2, hb2]
        · simp [ha2, hb2]
        · simp [ha2, hb2]
        · exfalso
          have hta : a.testBit 0 = true := by simp [Nat.testBit_zero, ha2]
          have htb : b.testBit 0 = true := by simp [Nat.testBit_zero, hb2]
          have hfb := h0 hta
          rw [htb] at hfb; cases hfb
      have hdm : a ||| b = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := (Nat.div_add_mod _ 2).symm
      have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_or, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_or]
      have hmod_or : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
        have htb : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at htb
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab2 | hab2 <;>
        simp_all
      rw [hdm, hdiv_or, hmod_or, hrec, hbit0]
      omega

private theorem nat_lor_shift_eq_add {x y s : ℕ} (hx : x < 2 ^ s) :
    x ||| (y * 2 ^ s) = x + y * 2 ^ s := by
  apply nat_lor_eq_add_of_disjoint
  intro k hxk
  have hks : k < s := by
    by_contra hge
    have hle : s ≤ k := Nat.le_of_not_lt hge
    have hlt : x < 2 ^ k := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle)
    have hfalse : x.testBit k = false := Nat.testBit_lt_two_pow hlt
    rw [hfalse] at hxk
    cases hxk
  rw [← Nat.shiftLeft_eq]
  simp [Nat.testBit_shiftLeft, Nat.not_le.mpr hks]

private theorem u64_lor_val_add {a b : U64}
    (h : a.val ||| b.val = a.val + b.val) :
    (a ||| b).val = a.val + b.val := by
  have hbv : (a ||| b).val = a.val ||| b.val := by
    change (a.bv ||| b.bv).toNat = a.bv.toNat ||| b.bv.toNat
    simp
  rw [hbv, h]

private theorem u64_shl_shr_split (limb : U64) (s : U32) (hs_pos : 0 < s.val) (hs_lt : s.val < 64) :
    ∃ (lo hi : U64) (d : U32),
      limb <<< s = ok lo ∧
      64#u32 - s = ok d ∧
      limb >>> d = ok hi ∧
      lo.val = (limb.val * 2 ^ s.val) % 2 ^ 64 ∧
      hi.val = limb.val / 2 ^ (64 - s.val) ∧
      hi.val < 2 ^ s.val ∧
      2 ^ s.val ∣ lo.val ∧
      lo.val + hi.val * 2 ^ 64 = limb.val * 2 ^ s.val := by
  have hlt64 : s.val < U64.numBits := by simp [U64.numBits, UScalarTy.numBits]; omega
  obtain ⟨lo, hlo_call, hlo_val, _⟩ := spec_imp_exists
    (U64.ShiftLeft_spec (x := limb) (y := s) (by simp [U64.numBits, UScalarTy.numBits] at hlt64; exact hlt64))
  have h64v : (64#u32).val = 64 := rfl
  obtain ⟨d, hd_call, hd_val, _⟩ := spec_imp_exists
    (U32.sub_spec (x := 64#u32) (y := s) (by omega))
  have hd_eq : d.val = 64 - s.val := by omega
  have hd_lt64 : d.val < U64.numBits := by simp [U64.numBits, UScalarTy.numBits]; omega
  obtain ⟨hi, hhi_call, hhi_val, _⟩ := spec_imp_exists
    (U64.ShiftRight_spec (x := limb) (y := d) (by simp [U64.numBits, UScalarTy.numBits] at hd_lt64; exact hd_lt64))
  have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits, UScalarTy.numBits]
  have hlo_eq : lo.val = (limb.val * 2 ^ s.val) % 2 ^ 64 := by
    rw [hlo_val, hsz, Nat.shiftLeft_eq]
  have hhi_eq : hi.val = limb.val / 2 ^ (64 - s.val) := by
    rw [hhi_val, hd_eq, Nat.shiftRight_eq_div_pow]
  have hlimb_lt : limb.val < 2 ^ 64 := by have := limb.hBounds; omega
  have hhi_lt : hi.val < 2 ^ s.val := by
    rw [hhi_eq]
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    have hpow : 2 ^ s.val * 2 ^ (64 - s.val) = 2 ^ 64 := by
      rw [← pow_add]; congr 1; omega
    omega
  have hdiv : 2 ^ s.val ∣ lo.val := by
    rw [hlo_eq]
    have hpow : 2 ^ 64 = 2 ^ s.val * 2 ^ (64 - s.val) := by
      rw [← pow_add]; congr 1; omega
    have h1 : 2 ^ s.val ∣ limb.val * 2 ^ s.val := dvd_mul_left _ _
    have h2 : 2 ^ s.val ∣ 2 ^ 64 := by rw [hpow]; exact dvd_mul_right _ _
    exact (Nat.dvd_mod_iff h2).mpr h1
  have hsplit : lo.val + hi.val * 2 ^ 64 = limb.val * 2 ^ s.val := by
    rw [hlo_eq, hhi_eq]
    have hpow : 2 ^ 64 = 2 ^ (64 - s.val) * 2 ^ s.val := by
      rw [← pow_add]; congr 1; omega
    have hquot : (limb.val * 2 ^ s.val) / 2 ^ 64 = limb.val / 2 ^ (64 - s.val) := by
      rw [hpow, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
    have hdm := Nat.mod_add_div (limb.val * 2 ^ s.val) (2 ^ 64)
    rw [hquot] at hdm
    linarith
  exact ⟨lo, hi, d, hlo_call, hd_call, hhi_call, hlo_eq, hhi_eq, hhi_lt, hdiv, hsplit⟩

private theorem mag5Val_set_add (a a' : Array U64 5#usize) {idx : ℕ} (v : U64)
    (hidx : idx < 5) (hset : a'.val = a.val.set idx v) :
    mag5Val a' + limbVal a idx * 2 ^ (64 * idx) = mag5Val a + v.val * 2 ^ (64 * idx) := by
  have hlen : a.val.length = 5 := by have := a.property; scalar_tac
  unfold mag5Val prefixVal
  have hmem : idx ∈ Finset.range 5 := Finset.mem_range.mpr hidx
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hsum_eq :
      ∑ k ∈ (Finset.range 5).erase idx, limbVal a' k * 2 ^ (64 * k) =
      ∑ k ∈ (Finset.range 5).erase idx, limbVal a k * 2 ^ (64 * k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : k ≠ idx := Finset.ne_of_mem_erase hk
    rw [limbVal_set_ne hne hset]
  rw [hsum_eq, limbVal_set_same (by omega) hset]
  ring

private theorem limbVal_mul_pow_le_mag5Val (a : Array U64 5#usize) {k : ℕ} (hk : k < 5) :
    limbVal a k * 2 ^ (64 * k) ≤ mag5Val a := by
  unfold mag5Val prefixVal
  exact Finset.single_le_sum (f := fun j => limbVal a j * 2 ^ (64 * j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

/-! ## 2. Exact Refinement of `i320_shl` -/

private theorem i320_shl_loop0_spec
    (a : Array U64 5#usize) (word_shift : Usize) (bit_shift : U32)
    (hws : word_shift.val < 5) (hbs : bit_shift.val < 64) :
    hom_poly.kernel.i320_shl_loop0 a word_shift bit_shift (Array.repeat 5#usize 0#u64) true 0#usize ⦃ p =>
      (p.2 = true → mag5Val p.1 = mag5Val a * 2 ^ (64 * word_shift.val + bit_shift.val))
      ∧ (p.2 = false → 2 ^ 320 ≤ mag5Val a * 2 ^ (64 * word_shift.val + bit_shift.val)) ⦄ := by
  unfold hom_poly.kernel.i320_shl_loop0
  have hlena : a.val.length = 5 := by have := a.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, i) : Array U64 5#usize × Bool × Usize) => 5 - i.val)
    (inv := fun ((out, ok1, i) : Array U64 5#usize × Bool × Usize) =>
      i.val ≤ 5 ∧
      (ok1 = true →
        mag5Val out = prefixVal a i.val * 2 ^ (64 * word_shift.val + bit_shift.val) ∧
        (∀ k, i.val + word_shift.val < k → k < 5 → limbVal out k = 0) ∧
        (i.val + word_shift.val < 5 → limbVal out (i.val + word_shift.val) < 2 ^ bit_shift.val)) ∧
      (ok1 = false → 2 ^ 320 ≤ mag5Val a * 2 ^ (64 * word_shift.val + bit_shift.val)))
    (post := fun (p : Array U64 5#usize × Bool) =>
      (p.2 = true → mag5Val p.1 = mag5Val a * 2 ^ (64 * word_shift.val + bit_shift.val))
      ∧ (p.2 = false → 2 ^ 320 ≤ mag5Val a * 2 ^ (64 * word_shift.val + bit_shift.val)))
    _ (Array.repeat 5#usize 0#u64, true, 0#usize) ?_ ?_
  · rintro ⟨out, ok1, i⟩ ⟨hi_le, hinv, hov⟩
    unfold hom_poly.kernel.i320_shl_loop0.body
    dsimp only
    have hleno : out.val.length = 5 := by have := out.property; scalar_tac
    by_cases hlt : i < 5#usize
    · rw [if_pos hlt]
      have hi_lt : i.val < 5 := (UScalar.lt_equiv _ _).mp hlt
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨(fun h => by cases h), fun _ => hov rfl⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hmag, hzero_above, hcur_lt⟩ := hinv rfl
        rw [array_index_usize_eq a i (by omega), bind_tc_ok]
        set limb := a.val[i.val]'(by omega)
        have hlimb_eq : limbVal a i.val = limb.val := limbVal_eq_getElem a (by omega)
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
        by_cases hnz : limb ≠ 0#u64
        · rw [if_pos (bne_iff_ne.mpr hnz)]
          have hlimb_pos : 1 ≤ limb.val := by
            have : limb.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
            omega
          have hterm_le : limb.val * 2 ^ (64 * i.val) ≤ mag5Val a := by
            rw [← hlimb_eq]; exact limbVal_mul_pow_le_mag5Val a hi_lt
          obtain ⟨dst, hdst_call, hdst_val⟩ := spec_imp_exists
            (Usize.add_spec (x := i) (y := word_shift) (by scalar_tac))
          rw [hdst_call, bind_tc_ok]
          by_cases hge5 : dst ≥ 5#usize
          · rw [if_pos hge5, bind_tc_ok]
            change (do let i1 ← i + 1#usize; ok (cont (out, false, i1))) ⦃ _ ⦄
            rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
            have hdst_ge5 : 5 ≤ dst.val := (UScalar.le_equiv _ _).mp hge5
            have hexp_ge : 320 ≤ 64 * i.val + (64 * word_shift.val + bit_shift.val) := by omega
            calc 2 ^ 320 ≤ 2 ^ (64 * i.val + (64 * word_shift.val + bit_shift.val)) :=
                  Nat.pow_le_pow_right (by norm_num) hexp_ge
              _ = 1 * 2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val + bit_shift.val) := by
                  rw [pow_add, one_mul]
              _ ≤ limb.val * 2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val + bit_shift.val) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlimb_pos)
              _ ≤ mag5Val a * 2 ^ (64 * word_shift.val + bit_shift.val) :=
                  Nat.mul_le_mul_right _ hterm_le
          · rw [if_neg hge5]
            have hdst_lt5 : dst.val < 5 := by
              have : ¬ 5 ≤ dst.val := fun h => hge5 ((UScalar.le_equiv _ _).mpr h)
              omega
            by_cases hbs0 : bit_shift = 0#u32
            · rw [if_pos hbs0]
              have hbs0_val : bit_shift.val = 0 := by rw [hbs0]; rfl
              rw [array_index_usize_eq out dst (by omega), bind_tc_ok, lift_ok, bind_tc_ok]
              set od := out.val[dst.val]'(by omega)
              have hod_eq : limbVal out dst.val = od.val := limbVal_eq_getElem out (by omega)
              have hod0 : od.val = 0 := by
                have := hcur_lt (by omega)
                rw [← hdst_val, hod_eq, hbs0_val] at this
                omega
              have hor_val : (od ||| limb).val = limb.val := by
                have hbv : (od ||| limb).val = od.val ||| limb.val := by
                  change (od.bv ||| limb.bv).toNat = od.bv.toNat ||| limb.bv.toNat
                  simp
                rw [hbv, hod0, Nat.zero_or]
              obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out dst (od ||| limb) (by omega)
              rw [hupd_call, bind_tc_ok, bind_tc_ok]
              change (do let i1 ← i + 1#usize; ok (cont (out1, true, i1))) ⦃ _ ⦄
              rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
              refine ⟨⟨by omega, (fun _ => ⟨?_, ?_, ?_⟩), fun h => by cases h⟩, by omega⟩
              · have hupd_mag := mag5Val_set_add out out1 (od ||| limb) hdst_lt5 hupd_set
                rw [hod_eq, hod0, hor_val, zero_mul, add_zero] at hupd_mag
                rw [hi1_val, hupd_mag, hmag, prefixVal_succ, hlimb_eq, hbs0_val, add_zero, hdst_val]
                have hexp : 2 ^ (64 * (i.val + word_shift.val)) =
                    2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val) := by
                  rw [mul_add, pow_add]
                rw [hexp]; ring
              · intro k hk1 hk5
                have hne : k ≠ dst.val := by omega
                rw [limbVal_set_ne hne hupd_set]
                exact hzero_above k (by omega) hk5
              · intro hlt5
                have hne : i1.val + word_shift.val ≠ dst.val := by omega
                rw [limbVal_set_ne hne hupd_set]
                rw [hzero_above (i1.val + word_shift.val) (by omega) hlt5]
                exact Nat.pow_pos (by decide)
            · rw [if_neg hbs0]
              have hbs_pos : 0 < bit_shift.val := by
                have : bit_shift.val ≠ 0 := fun h => hbs0 (UScalar.eq_of_val_eq (by simpa using h))
                omega
              obtain ⟨lo, hi, d, hlo_call, hd_call, hhi_call, hlo_eq, hhi_eq, hhi_lt, hlo_div, hsplit⟩ :=
                u64_shl_shr_split limb bit_shift hbs_pos hbs
              rw [hlo_call, bind_tc_ok]
              rw [array_index_usize_eq out dst (by omega), bind_tc_ok, lift_ok, bind_tc_ok]
              set od := out.val[dst.val]'(by omega)
              have hod_eq : limbVal out dst.val = od.val := limbVal_eq_getElem out (by omega)
              have hod_lt : od.val < 2 ^ bit_shift.val := by
                have := hcur_lt (by omega)
                rw [← hdst_val, hod_eq] at this
                exact this
              obtain ⟨m, hm_eq⟩ := hlo_div
              have hlor_nat : od.val ||| lo.val = od.val + lo.val := by
                rw [hm_eq, mul_comm]
                exact nat_lor_shift_eq_add hod_lt
              have hor1_val : (od ||| lo).val = od.val + lo.val := u64_lor_val_add hlor_nat
              obtain ⟨⟨_, back_fn⟩, hidx_mut, _, hback_eq⟩ := spec_imp_exists
                (Array.index_mut_usize_spec out dst (by scalar_tac))
              rw [hidx_mut, bind_tc_ok]
              set out2 : Array U64 5#usize := back_fn (od ||| lo)
              have hupd2_set : out2.val = out.val.set dst.val (od ||| lo) := by
                change (back_fn (od ||| lo)).val = _
                rw [hback_eq]
                simp
              have hmag2 : mag5Val out2 = mag5Val out + lo.val * 2 ^ (64 * dst.val) := by
                have h := mag5Val_set_add out out2 (od ||| lo) hdst_lt5 hupd2_set
                rw [hod_eq, hor1_val] at h
                linarith
              change (do
                let (out1, ok2) ←
                  (do
                    let i4 ← 64#u32 - bit_shift
                    let hi ← limb >>> i4
                    if hi != 0#u64 then
                      let i5 ← dst + 1#usize
                      if i5 >= 5#usize then ok (out2, false)
                      else
                        let i6 ← Array.index_usize out2 i5
                        let i7 ← lift (i6 ||| hi)
                        let a1 ← Array.update out2 i5 i7
                        ok (a1, true)
                    else ok (out2, true))
                let i1 ← i + 1#usize
                ok (cont (out1, ok2, i1))) ⦃ _ ⦄
              rw [hd_call, bind_tc_ok, hhi_call, bind_tc_ok]
              by_cases hhinz : hi ≠ 0#u64
              · rw [if_pos (bne_iff_ne.mpr hhinz)]
                obtain ⟨dst1, hdst1_call, hdst1_val⟩ := spec_imp_exists
                  (usize_add_one_spec dst (by scalar_tac))
                rw [hdst1_call, bind_tc_ok]
                by_cases hge5' : dst1 ≥ 5#usize
                · rw [if_pos hge5', bind_tc_ok]
                  change (do let i1 ← i + 1#usize; ok (cont (out2, false, i1))) ⦃ _ ⦄
                  rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                  refine ⟨⟨by omega, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
                  have hhi_pos : 1 ≤ hi.val := by
                    have : hi.val ≠ 0 := fun h => hhinz (UScalar.eq_of_val_eq (by simpa using h))
                    omega
                  have hdst4 : dst.val = 4 := by
                    have : 5 ≤ dst1.val := (UScalar.le_equiv _ _).mp hge5'
                    omega
                  have hmul_bs : 2 ^ 64 ≤ limb.val * 2 ^ bit_shift.val := by
                    have h1 : 2 ^ 64 ≤ hi.val * 2 ^ 64 := Nat.le_mul_of_pos_left _ hhi_pos
                    omega
                  have hexp2 : 2 ^ (64 * dst.val) * 2 ^ bit_shift.val =
                      2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val + bit_shift.val) := by
                    have : 64 * dst.val + bit_shift.val =
                        64 * i.val + (64 * word_shift.val + bit_shift.val) := by omega
                    rw [← pow_add, ← pow_add, this]
                  calc 2 ^ 320 = 2 ^ 64 * 2 ^ (64 * dst.val) := by rw [hdst4]; norm_num
                    _ ≤ (limb.val * 2 ^ bit_shift.val) * 2 ^ (64 * dst.val) :=
                        Nat.mul_le_mul_right _ hmul_bs
                    _ = limb.val * (2 ^ (64 * dst.val) * 2 ^ bit_shift.val) := by ring
                    _ = limb.val * (2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val + bit_shift.val)) := by
                        rw [hexp2]
                    _ = limb.val * 2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val + bit_shift.val) := by
                        ring
                    _ ≤ mag5Val a * 2 ^ (64 * word_shift.val + bit_shift.val) :=
                        Nat.mul_le_mul_right _ hterm_le
                · rw [if_neg hge5']
                  have hdst1_lt5 : dst1.val < 5 := by
                    have : ¬ 5 ≤ dst1.val := fun h => hge5' ((UScalar.le_equiv _ _).mpr h)
                    omega
                  have hlen2 : out2.val.length = 5 := by have := out2.property; scalar_tac
                  rw [array_index_usize_eq out2 dst1 (by omega), bind_tc_ok, lift_ok, bind_tc_ok]
                  set od1 := out2.val[dst1.val]'(by omega)
                  have hod1_eq : limbVal out2 dst1.val = od1.val := limbVal_eq_getElem out2 (by omega)
                  have hod1_zero : od1.val = 0 := by
                    rw [← hod1_eq, limbVal_set_ne (by omega) hupd2_set]
                    exact hzero_above dst1.val (by omega) hdst1_lt5
                  have hor2_val : (od1 ||| hi).val = hi.val := by
                    have hbv : (od1 ||| hi).val = od1.val ||| hi.val := by
                      change (od1.bv ||| hi.bv).toNat = od1.bv.toNat ||| hi.bv.toNat
                      simp
                    rw [hbv, hod1_zero, Nat.zero_or]
                  obtain ⟨out3, hupd3_call, hupd3_set⟩ := array_update_eq out2 dst1 (od1 ||| hi) (by omega)
                  rw [hupd3_call, bind_tc_ok, bind_tc_ok]
                  change (do let i1 ← i + 1#usize; ok (cont (out3, true, i1))) ⦃ _ ⦄
                  rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                  refine ⟨⟨by omega, (fun _ => ⟨?_, ?_, ?_⟩), fun h => by cases h⟩, by omega⟩
                  · have hmag3 := mag5Val_set_add out2 out3 (od1 ||| hi) hdst1_lt5 hupd3_set
                    rw [hod1_eq, hod1_zero, hor2_val, zero_mul, add_zero] at hmag3
                    have hexp1 : 2 ^ (64 * dst1.val) = 2 ^ 64 * 2 ^ (64 * dst.val) := by
                      have : 64 * dst1.val = 64 + 64 * dst.val := by omega
                      rw [this, pow_add]
                    have hexp2 : 2 ^ (64 * dst.val) * 2 ^ bit_shift.val =
                        2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val + bit_shift.val) := by
                      have : 64 * dst.val + bit_shift.val =
                          64 * i.val + (64 * word_shift.val + bit_shift.val) := by omega
                      rw [← pow_add, ← pow_add, this]
                    rw [hi1_val, hmag3, hmag2, hmag, prefixVal_succ, hlimb_eq, hexp1]
                    have hcomb :
                        lo.val * 2 ^ (64 * dst.val) + hi.val * (2 ^ 64 * 2 ^ (64 * dst.val)) =
                          limb.val * (2 ^ (64 * dst.val) * 2 ^ bit_shift.val) := by
                      have : lo.val * 2 ^ (64 * dst.val) + hi.val * (2 ^ 64 * 2 ^ (64 * dst.val)) =
                          (lo.val + hi.val * 2 ^ 64) * 2 ^ (64 * dst.val) := by ring
                      rw [this, hsplit]; ring
                    rw [add_assoc, hcomb, hexp2]; ring
                  · intro k hk1 hk5
                    rw [limbVal_set_ne (by omega) hupd3_set, limbVal_set_ne (by omega) hupd2_set]
                    exact hzero_above k (by omega) hk5
                  · intro hlt5
                    have heq : i1.val + word_shift.val = dst1.val := by omega
                    rw [heq, limbVal_set_same (by omega) hupd3_set, hor2_val]
                    exact hhi_lt
              · push Not at hhinz
                rw [if_neg (by rw [hhinz]; decide), bind_tc_ok]
                change (do let i1 ← i + 1#usize; ok (cont (out2, true, i1))) ⦃ _ ⦄
                rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                have hhi0 : hi.val = 0 := by rw [hhinz]; rfl
                refine ⟨⟨by omega, (fun _ => ⟨?_, ?_, ?_⟩), fun h => by cases h⟩, by omega⟩
                · have hexp2 : 2 ^ (64 * dst.val) * 2 ^ bit_shift.val =
                      2 ^ (64 * i.val) * 2 ^ (64 * word_shift.val + bit_shift.val) := by
                    have : 64 * dst.val + bit_shift.val =
                        64 * i.val + (64 * word_shift.val + bit_shift.val) := by omega
                    rw [← pow_add, ← pow_add, this]
                  have hlo_exact : lo.val = limb.val * 2 ^ bit_shift.val := by
                    simpa [hhi0] using hsplit
                  rw [hi1_val, hmag2, hmag, prefixVal_succ, hlimb_eq, hlo_exact]
                  have : limb.val * 2 ^ bit_shift.val * 2 ^ (64 * dst.val) =
                      limb.val * (2 ^ (64 * dst.val) * 2 ^ bit_shift.val) := by ring
                  rw [this, hexp2]; ring
                · intro k hk1 hk5
                  rw [limbVal_set_ne (by omega) hupd2_set]
                  exact hzero_above k (by omega) hk5
                · intro hlt5
                  rw [limbVal_set_ne (by omega) hupd2_set]
                  rw [hzero_above (i1.val + word_shift.val) (by omega) hlt5]
                  exact Nat.pow_pos (by decide)
        · push Not at hnz
          rw [if_neg (by rw [hnz]; decide), bind_tc_ok]
          change (do let i1 ← i + 1#usize; ok (cont (out, true, i1))) ⦃ _ ⦄
          rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          have hlimb0 : limb.val = 0 := by rw [hnz]; rfl
          refine ⟨⟨by omega, (fun _ => ⟨?_, ?_, ?_⟩), fun h => by cases h⟩, by omega⟩
          · rw [hi1_val, prefixVal_succ, hlimb_eq, hlimb0]; simpa using hmag
          · intro k hk1 hk5; exact hzero_above k (by omega) hk5
          · intro hlt5
            rw [hzero_above (i1.val + word_shift.val) (by omega) hlt5]
            exact Nat.pow_pos (by decide)
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hi5 : i.val = 5 := by
        have : ¬ i.val < 5 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨fun hok => ?_, hov⟩
      have hres := (hinv hok).1
      rw [hi5] at hres
      exact hres
  · refine ⟨by scalar_tac, (fun _ => ⟨?_, ?_, ?_⟩), fun h => by cases h⟩
    · unfold mag5Val; rw [prefixVal_repeat_zero 5]; simp [prefixVal]
    · intro k _ hk5
      have h0 : limbVal (Array.repeat 5#usize 0#u64) k = 0 := by
        unfold limbVal
        match k, hk5 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      exact h0
    · intro hlt5
      have h0 : limbVal (Array.repeat 5#usize 0#u64) ((0#usize).val + word_shift.val) = 0 := by
        have hlt : word_shift.val < 5 := hws
        have hsum : (0#usize).val + word_shift.val = word_shift.val := by scalar_tac
        rw [hsum]
        unfold limbVal
        match word_shift.val, hlt with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      rw [h0]; exact Nat.pow_pos (by decide)

private theorem i320_shl_nonzero_branch_spec
    (a : hom_poly.kernel.I320) (shift : U32) (negate : Bool)
    (ha_pos : 1 ≤ mag5Val a.limbs) :
    (if shift >= 320#u32 then ok none
     else do
       let q ← shift / 64#u32
       let word_shift ← lift (UScalar.cast .Usize q)
       let bit_shift ← shift % 64#u32
       let out := Array.repeat 5#usize 0#u64
       let (out1, ok1) ← hom_poly.kernel.i320_shl_loop0 a.limbs word_shift bit_shift out true 0#usize
       if ok1 then
         if negate then ok (some ({ negative := (¬ a.negative), limbs := out1 } : hom_poly.kernel.I320))
         else ok (some ({ a with limbs := out1 } : hom_poly.kernel.I320))
       else ok none) ⦃ o =>
      match o with
      | none => 2 ^ 320 ≤ mag5Val a.limbs * 2 ^ shift.val
      | some r =>
        i320Canonical r ∧
        i320Val r = (if negate then (-1 : ℤ) else 1) * i320Val a * ((2 ^ shift.val : ℕ) : ℤ) ⦄ := by
  by_cases hge : shift >= 320#u32
  · rw [if_pos hge, WP.spec_ok]
    dsimp only
    have hsh_ge : 320 ≤ shift.val := (UScalar.le_equiv _ _).mp hge
    have hpow : 2 ^ 320 ≤ 2 ^ shift.val := Nat.pow_le_pow_right (by norm_num) hsh_ge
    calc 2 ^ 320 ≤ 1 * 2 ^ shift.val := by simpa using hpow
      _ ≤ mag5Val a.limbs * 2 ^ shift.val := Nat.mul_le_mul_right _ ha_pos
  · rw [if_neg hge]
    have hlt320 : shift.val < 320 := by
      have : ¬ 320 ≤ shift.val := fun h => hge ((UScalar.le_equiv _ _).mpr h)
      omega
    obtain ⟨q, hq_call, hq_val⟩ := spec_imp_exists (U32.div_spec (x := shift) (y := 64#u32) (by decide))
    rw [hq_call, bind_tc_ok, lift_ok, bind_tc_ok]
    have h64v : (64#u32).val = 64 := rfl
    have hq_lt5 : q.val < 5 := by rw [hq_val, h64v]; omega
    have hws_val : (UScalar.cast .Usize q).val = shift.val / 64 := by
      have h := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize q (by scalar_tac)
      rw [h, hq_val, h64v]
    obtain ⟨bs, hbs_call, hbs_val⟩ := spec_imp_exists (U32.rem_spec (x := shift) (y := 64#u32) (by decide))
    rw [hbs_call, bind_tc_ok]
    have hbs_lt64 : bs.val < 64 := by rw [hbs_val, h64v]; exact Nat.mod_lt _ (by decide)
    have hshift_eq : 64 * (UScalar.cast .Usize q).val + bs.val = shift.val := by
      rw [hws_val, hbs_val, h64v]; exact Nat.div_add_mod shift.val 64
    obtain ⟨⟨out1, ok1⟩, hloop_call, hloop_ok, hloop_ov⟩ := spec_imp_exists
      (i320_shl_loop0_spec a.limbs (UScalar.cast .Usize q) bs (by omega) hbs_lt64)
    dsimp only at hloop_ok hloop_ov
    change (do
      let (out1, ok1) ← hom_poly.kernel.i320_shl_loop0 a.limbs (UScalar.cast .Usize q) bs
        (Array.repeat 5#usize 0#u64) true 0#usize
      if ok1 then
        if negate then ok (some ({ negative := (¬ a.negative), limbs := out1 } : hom_poly.kernel.I320))
        else ok (some ({ a with limbs := out1 } : hom_poly.kernel.I320))
      else ok none) ⦃ _ ⦄
    rw [hloop_call, bind_tc_ok]
    change (if ok1 then
        if negate then ok (some ({ negative := (¬ a.negative), limbs := out1 } : hom_poly.kernel.I320))
        else ok (some ({ a with limbs := out1 } : hom_poly.kernel.I320))
      else ok none) ⦃ _ ⦄
    cases ok1 with
    | false =>
      rw [if_neg (by decide), WP.spec_ok]
      dsimp only
      rw [← hshift_eq]; exact hloop_ov rfl
    | true =>
      rw [if_pos rfl]
      have hmag_eq : mag5Val out1 = mag5Val a.limbs * 2 ^ shift.val := by
        rw [← hshift_eq]; exact hloop_ok rfl
      have hmag_nz : mag5Val out1 ≠ 0 := by
        rw [hmag_eq]; exact Nat.mul_ne_zero (by omega) (by positivity)
      by_cases hneg : negate = true
      · rw [if_pos hneg, WP.spec_ok]
        dsimp only
        refine ⟨fun _ => hmag_nz, ?_⟩
        simp only [hneg, ↓reduceIte]
        unfold i320Val; dsimp only; rw [hmag_eq]
        have hmul_z : ((mag5Val a.limbs * 2 ^ shift.val : ℕ) : ℤ) =
            (mag5Val a.limbs : ℤ) * ((2 ^ shift.val : ℕ) : ℤ) := by push_cast; rfl
        rw [hmul_z]
        cases a.negative <;> simp
      · rw [if_neg hneg, WP.spec_ok]
        dsimp only
        refine ⟨fun _ => hmag_nz, ?_⟩
        simp only [hneg]
        unfold i320Val; dsimp only; rw [hmag_eq]
        have hmul_z : ((mag5Val a.limbs * 2 ^ shift.val : ℕ) : ℤ) =
            (mag5Val a.limbs : ℤ) * ((2 ^ shift.val : ℕ) : ℤ) := by push_cast; rfl
        rw [hmul_z]
        cases a.negative <;> simp

@[step]
theorem i320_shl_spec (a : hom_poly.kernel.I320) (shift : U32) (negate : Bool) :
    hom_poly.kernel.i320_shl a shift negate ⦃ o =>
      match o with
      | none => 2 ^ 320 ≤ mag5Val a.limbs * 2 ^ shift.val
      | some r =>
        i320Canonical r ∧
        i320Val r = (if negate then (-1 : ℤ) else 1) * i320Val a * ((2 ^ shift.val : ℕ) : ℤ) ⦄ := by
  unfold hom_poly.kernel.i320_shl
  have hlena : a.limbs.val.length = 5 := by have := a.limbs.property; scalar_tac
  rw [array_index_usize_eq a.limbs 0#usize (by scalar_tac), bind_tc_ok]
  by_cases c0 : a.limbs.val[(0#usize).val]'(by scalar_tac) = 0#u64
  · rw [if_pos c0, array_index_usize_eq a.limbs 1#usize (by scalar_tac), bind_tc_ok]
    by_cases c1 : a.limbs.val[(1#usize).val]'(by scalar_tac) = 0#u64
    · rw [if_pos c1, array_index_usize_eq a.limbs 2#usize (by scalar_tac), bind_tc_ok]
      by_cases c2 : a.limbs.val[(2#usize).val]'(by scalar_tac) = 0#u64
      · rw [if_pos c2, array_index_usize_eq a.limbs 3#usize (by scalar_tac), bind_tc_ok]
        by_cases c3 : a.limbs.val[(3#usize).val]'(by scalar_tac) = 0#u64
        · rw [if_pos c3, array_index_usize_eq a.limbs 4#usize (by scalar_tac), bind_tc_ok]
          by_cases c4 : a.limbs.val[(4#usize).val]'(by scalar_tac) = 0#u64
          · rw [if_pos c4, WP.spec_ok]
            have ha0 : mag5Val a.limbs = 0 := by
              have h0 : limbVal a.limbs 0 = 0 := by
                rw [limbVal_eq_getElem a.limbs (by omega)]
                change (a.limbs.val[(0#usize).val]'(by scalar_tac)).val = 0; rw [c0]; rfl
              have h1 : limbVal a.limbs 1 = 0 := by
                rw [limbVal_eq_getElem a.limbs (by omega)]
                change (a.limbs.val[(1#usize).val]'(by scalar_tac)).val = 0; rw [c1]; rfl
              have h2 : limbVal a.limbs 2 = 0 := by
                rw [limbVal_eq_getElem a.limbs (by omega)]
                change (a.limbs.val[(2#usize).val]'(by scalar_tac)).val = 0; rw [c2]; rfl
              have h3 : limbVal a.limbs 3 = 0 := by
                rw [limbVal_eq_getElem a.limbs (by omega)]
                change (a.limbs.val[(3#usize).val]'(by scalar_tac)).val = 0; rw [c3]; rfl
              have h4 : limbVal a.limbs 4 = 0 := by
                rw [limbVal_eq_getElem a.limbs (by omega)]
                change (a.limbs.val[(4#usize).val]'(by scalar_tac)).val = 0; rw [c4]; rfl
              unfold mag5Val prefixVal
              simp [Finset.sum_range_succ, h0, h1, h2, h3, h4]
            dsimp only
            have hneg : hom_poly.kernel.I320_ZERO.negative = false := by
              unfold hom_poly.kernel.I320_ZERO; rfl
            refine ⟨(fun h => by rw [hneg] at h; cases h), ?_⟩
            unfold i320Val
            have hz : mag5Val hom_poly.kernel.I320_ZERO.limbs = 0 := by
              unfold hom_poly.kernel.I320_ZERO; exact prefixVal_repeat_zero 5
            simp [hz, hneg, ha0]
          · rw [if_neg c4]
            have hp : 1 ≤ mag5Val a.limbs := by
              have h4p : 1 ≤ limbVal a.limbs 4 := by
                rw [limbVal_eq_getElem a.limbs (by omega)]
                have : (a.limbs.val[(4#usize).val]'(by scalar_tac)).val ≠ 0 :=
                  fun h => c4 (UScalar.eq_of_val_eq (by simpa using h))
                change 1 ≤ (a.limbs.val[(4#usize).val]'(by scalar_tac)).val; omega
              have hle := limbVal_mul_pow_le_mag5Val a.limbs (k := 4) (by decide)
              have : 1 ≤ limbVal a.limbs 4 * 2 ^ (64 * 4) := Nat.mul_pos h4p (by positivity)
              omega
            exact i320_shl_nonzero_branch_spec a shift negate hp
        · rw [if_neg c3]
          have hp : 1 ≤ mag5Val a.limbs := by
            have h3p : 1 ≤ limbVal a.limbs 3 := by
              rw [limbVal_eq_getElem a.limbs (by omega)]
              have : (a.limbs.val[(3#usize).val]'(by scalar_tac)).val ≠ 0 :=
                fun h => c3 (UScalar.eq_of_val_eq (by simpa using h))
              change 1 ≤ (a.limbs.val[(3#usize).val]'(by scalar_tac)).val; omega
            have hle := limbVal_mul_pow_le_mag5Val a.limbs (k := 3) (by decide)
            have : 1 ≤ limbVal a.limbs 3 * 2 ^ (64 * 3) := Nat.mul_pos h3p (by positivity)
            omega
          exact i320_shl_nonzero_branch_spec a shift negate hp
      · rw [if_neg c2]
        have hp : 1 ≤ mag5Val a.limbs := by
          have h2p : 1 ≤ limbVal a.limbs 2 := by
            rw [limbVal_eq_getElem a.limbs (by omega)]
            have : (a.limbs.val[(2#usize).val]'(by scalar_tac)).val ≠ 0 :=
              fun h => c2 (UScalar.eq_of_val_eq (by simpa using h))
            change 1 ≤ (a.limbs.val[(2#usize).val]'(by scalar_tac)).val; omega
          have hle := limbVal_mul_pow_le_mag5Val a.limbs (k := 2) (by decide)
          have : 1 ≤ limbVal a.limbs 2 * 2 ^ (64 * 2) := Nat.mul_pos h2p (by positivity)
          omega
        exact i320_shl_nonzero_branch_spec a shift negate hp
    · rw [if_neg c1]
      have hp : 1 ≤ mag5Val a.limbs := by
        have h1p : 1 ≤ limbVal a.limbs 1 := by
          rw [limbVal_eq_getElem a.limbs (by omega)]
          have : (a.limbs.val[(1#usize).val]'(by scalar_tac)).val ≠ 0 :=
            fun h => c1 (UScalar.eq_of_val_eq (by simpa using h))
          change 1 ≤ (a.limbs.val[(1#usize).val]'(by scalar_tac)).val; omega
        have hle := limbVal_mul_pow_le_mag5Val a.limbs (k := 1) (by decide)
        have : 1 ≤ limbVal a.limbs 1 * 2 ^ (64 * 1) := Nat.mul_pos h1p (by positivity)
        omega
      exact i320_shl_nonzero_branch_spec a shift negate hp
  · rw [if_neg c0]
    have hp : 1 ≤ mag5Val a.limbs := by
      have h0p : 1 ≤ limbVal a.limbs 0 := by
        rw [limbVal_eq_getElem a.limbs (by omega)]
        have : (a.limbs.val[(0#usize).val]'(by scalar_tac)).val ≠ 0 :=
          fun h => c0 (UScalar.eq_of_val_eq (by simpa using h))
        change 1 ≤ (a.limbs.val[(0#usize).val]'(by scalar_tac)).val; omega
      have hle := limbVal_mul_pow_le_mag5Val a.limbs (k := 0) (by decide)
      simp only [Nat.mul_zero, Nat.pow_zero, mul_one] at hle
      omega
    exact i320_shl_nonzero_branch_spec a shift negate hp

/-! ## 3. Exact Refinement of `hom_add_dyadic_aligned` -/

theorem hom_add_dyadic_aligned_loop_spec
    (shift_a shift_b : U32) (subtract_b : Bool) (target_deg : Usize)
    (ht_le : target_deg.val ≤ 32)
    (ea eb : Array hom_poly.kernel.I320 33#usize)
    (init : Array hom_poly.kernel.I256 33#usize)
    (hinit : ∀ j < 33, coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_add_dyadic_aligned_loop shift_a shift_b subtract_b target_deg ea eb
      init true 0#usize ⦃ out =>
        out.2 = true →
          (∀ k ≤ target_deg.val,
            i256Canonical (coeffAt out.1 k) ∧
            i256Val (coeffAt out.1 k) =
              i320Val (i320At ea k) * ((2 ^ shift_a.val : ℕ) : ℤ) +
                (if subtract_b then (-1 : ℤ) else 1) *
                  i320Val (i320At eb k) * ((2 ^ shift_b.val : ℕ) : ℤ)) ∧
          (∀ k, target_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO) ⦄ := by
  unfold hom_poly.kernel.hom_add_dyadic_aligned_loop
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
            i320Val (i320At ea j) * ((2 ^ shift_a.val : ℕ) : ℤ) +
              (if subtract_b then (-1 : ℤ) else 1) *
                i320Val (i320At eb j) * ((2 ^ shift_b.val : ℕ) : ℤ)) ∧
        (∀ j, k.val ≤ j → j < 33 → coeffAt cur j = hom_poly.kernel.I256_ZERO)))
    (post := fun (out : Array hom_poly.kernel.I256 33#usize × Bool) =>
      out.2 = true →
        (∀ k ≤ target_deg.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) =
            i320Val (i320At ea k) * ((2 ^ shift_a.val : ℕ) : ℤ) +
              (if subtract_b then (-1 : ℤ) else 1) *
                i320Val (i320At eb k) * ((2 ^ shift_b.val : ℕ) : ℤ)) ∧
        (∀ k, target_deg.val < k → k < 33 → coeffAt out.1 k = hom_poly.kernel.I256_ZERO))
    _ (init, true, 0#usize) ?_ ?_
  · rintro ⟨cur, ok1, k⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.hom_add_dyadic_aligned_loop.body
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
        obtain ⟨opa, hopa_call, hopa_post⟩ := spec_imp_exists (i320_shl_spec eak shift_a false)
        rw [hopa_call, bind_tc_ok]
        rw [array_index_usize_eq eb k (by omega), bind_tc_ok]
        set ebk := eb.val[k.val]'(by omega)
        have hebk_eq : i320At eb k.val = ebk := i320At_eq_getElem eb (by omega)
        obtain ⟨opb, hopb_call, hopb_post⟩ := spec_imp_exists (i320_shl_spec ebk shift_b subtract_b)
        rw [hopb_call, bind_tc_ok]
        cases opa with
        | none =>
          dsimp only; rw [bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩; intro h; cases h
        | some pa =>
          dsimp only; dsimp only at hopa_post
          cases opb with
          | none =>
            dsimp only; rw [bind_tc_ok]
            change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
            rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩; intro h; cases h
          | some pb =>
            dsimp only; dsimp only at hopb_post
            obtain ⟨om, hom_call, _⟩ := spec_imp_exists (add_mag5_spec pa.limbs pb.limbs)
            rw [hom_call, bind_tc_ok]
            cases om with
            | none =>
              dsimp only; rw [bind_tc_ok]
              change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
              rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
              refine ⟨⟨by omega, ?_⟩, by omega⟩; intro h; cases h
            | some _ =>
              dsimp only
              obtain ⟨os, hos_call, hos_post⟩ := spec_imp_exists (i320_add_spec pa pb)
              rw [hos_call, bind_tc_ok]
              cases os with
              | none =>
                dsimp only; rw [bind_tc_ok]
                change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
                rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                refine ⟨⟨by omega, ?_⟩, by omega⟩; intro h; cases h
              | some sum =>
                dsimp only; dsimp only at hos_post
                obtain ⟨onw, honw_call, honw_post⟩ := spec_imp_exists (i320_to_i256_spec sum)
                rw [honw_call, bind_tc_ok]
                cases onw with
                | none =>
                  dsimp only; rw [bind_tc_ok]
                  change (do let k1 ← k + 1#usize; ok (cont (cur, false, k1))) ⦃ _ ⦄
                  rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                  refine ⟨⟨by omega, ?_⟩, by omega⟩; intro h; cases h
                | some narrow =>
                  dsimp only; dsimp only at honw_post
                  obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur k narrow (by omega)
                  rw [hupd_call, bind_tc_ok, bind_tc_ok]
                  change (do let k1 ← k + 1#usize; ok (cont (cur1, true, k1))) ⦃ _ ⦄
                  rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
                  refine ⟨⟨by omega, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
                  · intro j hj
                    by_cases hjk : j = k.val
                    · subst hjk
                      rw [coeffAt_set_same cur cur1 (by omega) hupd_set]
                      refine ⟨honw_post.1, ?_⟩
                      rw [honw_post.2, hos_post.2, hopa_post.2, hopb_post.2, heak_eq, hebk_eq]
                      simp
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

/-- End-to-end Rust-to-real-mathematics refinement for
    `hom_poly.kernel.hom_add_dyadic_aligned`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    `res.poly.degree = max a.degree b.degree ≤ 32`, every output coefficient is canonical,
    trailing slots above `res.poly.degree` are `I256_ZERO`, and `res.poly` evaluates to the EXACT
    dyadic linear combination
    `2 ^ shift_a * a(u) + (if subtract_b then -(2 ^ shift_b) else 2 ^ shift_b) * b(u)`
    at EVERY real `u : ℝ`. -/
theorem hom_add_dyadic_aligned_sound_end_to_end
    (a : hom_poly.kernel.HomPoly) (shift_a : U32)
    (b : hom_poly.kernel.HomPoly) (shift_b : U32) (subtract_b : Bool)
    (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_add_dyadic_aligned a shift_a b shift_b subtract_b = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    res.poly.degree.val = max a.degree.val b.degree.val ∧
    res.poly.degree.val ≤ 32 ∧
    (∀ k < 33, i256Canonical (polyCoeff res.poly k)) ∧
    (∀ k, res.poly.degree.val < k → k < 33 → polyCoeff res.poly k = hom_poly.kernel.I256_ZERO) ∧
    (∀ u : ℝ,
      homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u =
        (2 : ℝ) ^ shift_a.val *
          homEval a.degree.val (fun k => (i256Val (polyCoeff a k) : ℝ)) u +
        (if subtract_b then -((2 : ℝ) ^ shift_b.val) else (2 : ℝ) ^ shift_b.val) *
          homEval b.degree.val (fun k => (i256Val (polyCoeff b k) : ℝ)) u) := by
  unfold hom_poly.kernel.hom_add_dyadic_aligned at hcall
  obtain ⟨sa, hsa_call, hsa_post⟩ := spec_imp_exists (validate_hom_poly_spec a)
  rw [hsa_call, bind_tc_ok, homStatus_ne_ok_spec sa, bind_tc_ok] at hcall
  cases hsa : sa with
  | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
    EqualityFailed | BracketFailed =>
    rw [hsa] at hcall; simp only [isHomOk, Bool.not_false, ↓reduceIte] at hcall
    cases hcall; cases hok
  | Ok =>
    rw [hsa] at hcall; simp only [isHomOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    have ha_deg : a.degree.val ≤ 32 := (hsa_post hsa).1
    obtain ⟨sb, hsb_call, hsb_post⟩ := spec_imp_exists (validate_hom_poly_spec b)
    rw [hsb_call, bind_tc_ok, homStatus_ne_ok_spec sb, bind_tc_ok] at hcall
    cases hsb : sb with
    | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
      EqualityFailed | BracketFailed =>
      rw [hsb] at hcall; simp only [isHomOk, Bool.not_false, ↓reduceIte] at hcall
      cases hcall; cases hok
    | Ok =>
      rw [hsb] at hcall; simp only [isHomOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      have hb_deg : b.degree.val ≤ 32 := (hsb_post hsb).1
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
        · simp only [target_deg, h, ↓reduceIte]; exact (UScalar.le_equiv _ _).mp h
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
            (hom_add_dyadic_aligned_loop_spec shift_a shift_b subtract_b target_deg htd_le32
              ea eb hom_poly.kernel.HOM_POLY_ZERO.coeffs hzero_init)
          rw [hloop_call, bind_tc_ok] at hcall
          dsimp only at hloop_post
          change (if ok1 = true then
            ok { status := hom_poly.kernel.HomStatus.Ok, poly := { degree := target_deg, coeffs := out_arr } }
            else ok { status := hom_poly.kernel.HomStatus.WidthLimit, poly := hom_poly.kernel.HOM_POLY_ZERO }) = ok res at hcall
          cases ok1 with
          | false => rw [if_neg (by decide)] at hcall; cases hcall; cases hok
          | true =>
            rw [if_pos rfl] at hcall; cases hcall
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
              · rw [htail k (by omega) hk33]; exact i256_zero_canonical
            · intro u
              dsimp only
              have hlin :
                  homEval target_deg.val
                    (fun k => (i256Val (polyCoeff { degree := target_deg, coeffs := out_arr } k) : ℝ)) u =
                  (2 : ℝ) ^ shift_a.val *
                    homEval target_deg.val (fun k => (i320Val (i320At ea k) : ℝ)) u +
                  (if subtract_b then -((2 : ℝ) ^ shift_b.val) else (2 : ℝ) ^ shift_b.val) *
                    homEval target_deg.val (fun k => (i320Val (i320At eb k) : ℝ)) u := by
                unfold homEval
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkt : k ≤ target_deg.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hc : (i256Val (polyCoeff { degree := target_deg, coeffs := out_arr } k) : ℝ) =
                    (i320Val (i320At ea k) : ℝ) * (2 : ℝ) ^ shift_a.val +
                    (if subtract_b then -((2 : ℝ) ^ shift_b.val) else (2 : ℝ) ^ shift_b.val) *
                      (i320Val (i320At eb k) : ℝ) := by
                  change (i256Val (coeffAt out_arr k) : ℝ) = _
                  rw [(hpref k hkt).2]
                  cases subtract_b <;> simp <;> ring
                dsimp only
                rw [hc]; ring
              rw [hlin, hoea_post u, hoeb_post u]
              rfl

end Navier.HomPolyCapture.DyadicAddRefinement
