import Mhd.Generated.GyroscopicKypPeanoSplineCert
import Mhd.Frontiers.GyroscopicKypPeanoSplineFrontiers

/-!
# End-to-End Aeneas/Charon Refinement & Real-Analytic Soundness Bridge for Gyroscopic KYP & Sharp Peano Compactness

Connects the live Charon `0.1.232` + Aeneas `daa85d7e` extracted Lean definitions in
`Mhd.Generated.GyroscopicKypPeanoSplineCert` (generated with zero external axioms from
`src/gyroscopic_kyp_peano_spline_cert/kernel/` and `src/exact_limbs.rs`) directly to the
real-analytic `W^{4,inf}` theorems in `Mhd.GyroscopicKypPeanoSplineFrontiers`:

1. **Section 1 (`exact_limbs` Bit-Precise `U256` Semantics)**:
   - `u256_le_exact_spec`: extracted `exact_limbs.u256_le a b = ok (decide (u256Val a ≤ u256Val b))`.
   - `u256_lt_exact_spec`: extracted `exact_limbs.u256_lt a b = ok (decide (u256Val a < u256Val b))`.
   - `u256_mul_u128_exact_spec`: for ALL `a b : U128`, extracted `exact_limbs.u256_mul_u128_exact a b`
     terminates cleanly without overflow and produces `out` with `u256Val out = a.val * b.val`.

2. **Section 2 (Extracted `verify_sharp_peano_compactness` Totality & `W^{4,inf}` Soundness)**:
   - `verify_sharp_peano_compactness_total_and_exact`: for EVERY `SharpPeanoCompactnessParams`
     satisfying the documented domain caps (`1 ≤ m_num, m_den ≤ 1000`,
     `1 ≤ delta_num ≤ delta_den ≤ 1000`, `1 ≤ min_speedup_num, min_speedup_den ≤ 1000`), the
     extracted Rust kernel NEVER panics, NEVER overflows, NEVER returns `Err Domain`, and NEVER
     returns `Err MarginFailed`: it always returns `ok (.Ok audit)` whose exact rational fields
     match `6 + M / 120`, `12 + M / 10`,
     `delta * lipschitzFromCeilings (6 + M / 120) (12 + M / 10)`, and
     `delta * lipschitzFromCeilings (6 + 19 * M / 480) (12 + 13 * M / 80)`.
   - `verify_sharp_peano_compactness_sound_for_all_W4inf_profiles`: combining the extracted Rust
     refinement with `sharp_peano_constants_simultaneous_attainment_and_lipschitz_tightening`,
     whenever extracted Rust returns `ok (.Ok audit)`, EVERY centered even zero-endpoint
     zero-integral `W^{4,inf}` perturbation `f` on `[0, 1/2]` (`f3 x = ∫_0^x u`, `|u| ≤ M` a.e.)
     obeys `6 + |f'(x)| ≤ b1_sharp` and `12 + |f''(x)| ≤ e2_sharp`, and `rem_sharp < rem_baseline`.
-/

namespace Mhd.GyroscopicPeanoAeneasBridge

open Aeneas Aeneas.Std Result WP ControlFlow
open Mhd.Generated.GyroscopicPeano
open Mhd.Generated.GyroscopicPeano.gyroscopic_kyp_peano_spline_cert.kernel
open Mhd.Generated.GyroscopicPeano.gyroscopic_kyp_peano_spline_cert.kernel.sharp_peano_compactness
open Mhd.GyroscopicKypPeanoSplineFrontiers

set_option autoImplicit false

/-! ## Helper Arithmetic Lemmas for Aeneas Scalars & Fixed-Length Arrays -/

private theorem u64_to_u128_val (x : U64) : (UScalar.cast .U128 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)

private theorem u128_add_exact (x y : U128) (h : x.val + y.val ≤ U128.max) :
    ∃ out : U128, x + y = ok out ∧ out.val = x.val + y.val :=
  spec_imp_exists (U128.add_spec (x := x) (y := y) h)

private theorem u128_mul_exact (x y : U128) (h : x.val * y.val ≤ U128.max) :
    ∃ out : U128, x * y = ok out ∧ out.val = x.val * y.val :=
  spec_imp_exists (U128.mul_spec (x := x) (y := y) h)

private theorem u128_mul_const_exact (c : U128) (cn : ℕ) (hc : c.val = cn) (y : U128)
    (h : cn * y.val ≤ U128.max) :
    ∃ out : U128, c * y = ok out ∧ out.val = cn * y.val := by
  obtain ⟨out, hrun, hval⟩ := spec_imp_exists (U128.mul_spec (x := c) (y := y) (by rwa [hc]))
  exact ⟨out, hrun, by rwa [hc] at hval⟩

private theorem u128_val_cast_u64 (z : U128) : (UScalar.cast .U64 z).val = z.val % 2 ^ 64 := by
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits]
  simp [BitVec.toNat_setWidth]

private theorem u128_shr64_exact (z : U128) :
    ∃ hi : U128, z >>> 64#i32 = ok hi ∧ hi.val = z.val / 2 ^ 64 := by
  have hspec := UScalar.ShiftRight_IScalar_spec (x := z) (y := 64#i32) (by decide) (by decide)
  obtain ⟨hi, hrun, hval⟩ := spec_imp_exists hspec
  refine ⟨hi, hrun, ?_⟩
  simpa [Nat.shiftRight_eq_div_pow] using hval.1

private theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := x.hmax

private theorem usize_max_ge_4 : 4 ≤ Usize.max := by
  have h := Usize.cMax_bound.1
  change 4294967295 ≤ Usize.max at h
  omega

/-! ## Section 1: Bit-Precise `U256` Semantics for Extracted `exact_limbs` -/

/-- Total little-endian limb accessor for 4-limb `U256` arrays. -/
def limb4 (a : Array U64 4#usize) (k : ℕ) : U64 :=
  a.val[k]?.getD 0#u64

/-- Total little-endian limb accessor for 2-limb `U128` split arrays. -/
def limb2 (a : Array U64 2#usize) (k : ℕ) : U64 :=
  a.val[k]?.getD 0#u64

/-- Exact natural-number value of a 4-limb little-endian base-`2^64` unsigned 256-bit integer. -/
def u256Val (a : Array U64 4#usize) : ℕ :=
  (limb4 a 0).val + 2 ^ 64 * (limb4 a 1).val +
    2 ^ 128 * (limb4 a 2).val + 2 ^ 192 * (limb4 a 3).val

private theorem array4_len (a : Array U64 4#usize) : a.val.length = 4 := a.property
private theorem array2_len (a : Array U64 2#usize) : a.val.length = 2 := a.property

private theorem array4_read (a : Array U64 4#usize) (i : Usize) (hi : i.val < 4) :
    a.index_usize i = ok (limb4 a i.val) := by
  have hlen : i.val < a.val.length := by rw [array4_len]; exact hi
  obtain ⟨v, hrun, hval⟩ := spec_imp_exists (Array.index_usize_spec a i (by simpa [array4_len] using hi))
  rw [hrun]; congr 1
  simpa [limb4, List.getElem?_eq_getElem hlen, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] using hval

private theorem array2_read (a : Array U64 2#usize) (i : Usize) (hi : i.val < 2) :
    a.index_usize i = ok (limb2 a i.val) := by
  have hlen : i.val < a.val.length := by rw [array2_len]; exact hi
  obtain ⟨v, hrun, hval⟩ := spec_imp_exists (Array.index_usize_spec a i (by simpa [array2_len] using hi))
  rw [hrun]; congr 1
  simpa [limb2, List.getElem?_eq_getElem hlen, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] using hval

private theorem array4_write (a : Array U64 4#usize) (i : Usize) (v : U64) (hi : i.val < 4) :
    ∃ a' : Array U64 4#usize, a.update i v = ok a' ∧
      ∀ k : ℕ, k < 4 → limb4 a' k = if k = i.val then v else limb4 a k := by
  obtain ⟨a', hrun, ha'⟩ := spec_imp_exists (Array.update_spec a i v (by simpa [array4_len] using hi))
  refine ⟨a', hrun, ?_⟩
  intro k hk
  rw [ha']
  by_cases heq : k = i.val
  · subst heq
    have hlen : i.val < a.val.length := by rw [array4_len]; exact hi
    simp [limb4, List.getElem?_set_self hlen]
  · simp [limb4, heq, List.getElem?_set_ne (Ne.symm heq)]

/-- Exact specification of extracted `exact_limbs.u256_le`: returns `ok (decide (u256Val a ≤ u256Val b))`. -/
theorem u256_le_exact_spec (a b : Array U64 4#usize) :
    exact_limbs.u256_le a b = ok (decide (u256Val a ≤ u256Val b)) := by
  have h0a := u64_val_lt (limb4 a 0)
  have h1a := u64_val_lt (limb4 a 1)
  have h2a := u64_val_lt (limb4 a 2)
  have h3a := u64_val_lt (limb4 a 3)
  have h0b := u64_val_lt (limb4 b 0)
  have h1b := u64_val_lt (limb4 b 1)
  have h2b := u64_val_lt (limb4 b 2)
  have h3b := u64_val_lt (limb4 b 3)
  let Inv : Usize → Prop := fun i =>
    i.val ≤ 4 ∧ ∀ k, i.val ≤ k → k < 4 → (limb4 a k).val = (limb4 b k).val
  have hspec :
      exact_limbs.u256_le a b ⦃ fun r => r = decide (u256Val a ≤ u256Val b) ⦄ := by
    change loop (fun i1 => exact_limbs.u256_le_loop.body a b i1) 4#usize ⦃ _ ⦄
    apply loop.spec_decr_nat (fun i : Usize => i.val) Inv
    · intro i ⟨hi4, heq⟩
      unfold exact_limbs.u256_le_loop.body
      by_cases hpos : i > 0#usize
      · have hi_pos : 0 < i.val := by simpa [show (0#usize : Usize).val = 0 from rfl] using hpos
        obtain ⟨i1, hsub, hi1v⟩ := spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize)
          (by change 1 ≤ i.val; omega))
        have hi1_val : i1.val = i.val - 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using hi1v.1
        have hi1_lt4 : i1.val < 4 := by omega
        have hra := array4_read a i1 hi1_lt4
        have hrb := array4_read b i1 hi1_lt4
        simp only [hpos, ↓reduceIte, hsub, bind_tc_ok, hra, hrb]
        by_cases hlt : limb4 a i1.val < limb4 b i1.val
        · simp only [hlt, ↓reduceIte, spec_ok]
          have hlt' : (limb4 a i1.val).val < (limb4 b i1.val).val := hlt
          have hle_val : u256Val a ≤ u256Val b := by
            unfold u256Val
            have : i1.val = 0 ∨ i1.val = 1 ∨ i1.val = 2 ∨ i1.val = 3 := by omega
            rcases this with h0 | h1 | h2 | h3
            · have e1 := heq 1 (by omega) (by omega)
              have e2 := heq 2 (by omega) (by omega)
              have e3 := heq 3 (by omega) (by omega)
              rw [h0] at hlt'; omega
            · have e2 := heq 2 (by omega) (by omega)
              have e3 := heq 3 (by omega) (by omega)
              rw [h1] at hlt'; omega
            · have e3 := heq 3 (by omega) (by omega)
              rw [h2] at hlt'; omega
            · rw [h3] at hlt'; omega
          simp [hle_val]
        · simp only [hlt, ↓reduceIte]
          by_cases hgt : limb4 a i1.val > limb4 b i1.val
          · simp only [hgt, ↓reduceIte, spec_ok]
            have hgt' : (limb4 b i1.val).val < (limb4 a i1.val).val := hgt
            have hnotle : ¬ (u256Val a ≤ u256Val b) := by
              unfold u256Val
              have : i1.val = 0 ∨ i1.val = 1 ∨ i1.val = 2 ∨ i1.val = 3 := by omega
              rcases this with h0 | h1 | h2 | h3
              · have e1 := heq 1 (by omega) (by omega)
                have e2 := heq 2 (by omega) (by omega)
                have e3 := heq 3 (by omega) (by omega)
                rw [h0] at hgt'; omega
              · have e2 := heq 2 (by omega) (by omega)
                have e3 := heq 3 (by omega) (by omega)
                rw [h1] at hgt'; omega
              · have e3 := heq 3 (by omega) (by omega)
                rw [h2] at hgt'; omega
              · rw [h3] at hgt'; omega
            simp [hnotle]
          · simp only [hgt, ↓reduceIte, spec_ok]
            have h1 : ¬ ((limb4 a i1.val).val < (limb4 b i1.val).val) := hlt
            have h2 : ¬ ((limb4 b i1.val).val < (limb4 a i1.val).val) := hgt
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro k hk1 hk4
            by_cases hk_eq : k = i1.val
            · subst hk_eq; omega
            · exact heq k (by omega) hk4
      · simp only [hpos, ↓reduceIte, spec_ok]
        have hi0 : i.val = 0 := by
          have : ¬ (i.val > 0) := by simpa [show (0#usize : Usize).val = 0 from rfl] using hpos
          omega
        have hle_val : u256Val a ≤ u256Val b := by
          unfold u256Val
          have e0 := heq 0 (by omega) (by omega)
          have e1 := heq 1 (by omega) (by omega)
          have e2 := heq 2 (by omega) (by omega)
          have e3 := heq 3 (by omega) (by omega)
          omega
        simp [hle_val]
    · exact ⟨by change 4 ≤ 4; omega, fun k hk1 hk4 => by change 4 ≤ k at hk1; omega⟩
  obtain ⟨r, hrun, hr⟩ := spec_imp_exists hspec
  rw [hrun, hr]

/-- Exact specification of extracted `exact_limbs.u256_lt`: returns `ok (decide (u256Val a < u256Val b))`. -/
theorem u256_lt_exact_spec (a b : Array U64 4#usize) :
    exact_limbs.u256_lt a b = ok (decide (u256Val a < u256Val b)) := by
  unfold exact_limbs.u256_lt
  rw [u256_le_exact_spec b a, bind_tc_ok]
  congr 1
  by_cases h : u256Val a < u256Val b
  · have h2 : ¬ (u256Val b ≤ u256Val a) := by omega
    simp [h, h2]
  · have h2 : u256Val b ≤ u256Val a := by omega
    simp [h, h2]

/-- Exact specification of extracted `exact_limbs.u256_mul_u128_exact`: for EVERY `a b : U128`,
it terminates without overflow and returns 4 little-endian `U64` limbs representing `a.val * b.val`. -/
theorem u256_mul_u128_exact_spec (a b : U128) :
    ∃ out : Array U64 4#usize,
      exact_limbs.u256_mul_u128_exact a b = ok out ∧
      u256Val out = a.val * b.val := by
  obtain ⟨ahi_u, hahi, vahi⟩ := u128_shr64_exact a
  obtain ⟨bhi_u, hbhi, vbhi⟩ := u128_shr64_exact b
  set a0 : U64 := UScalar.cast .U64 a
  set a1 : U64 := UScalar.cast .U64 ahi_u
  set b0 : U64 := UScalar.cast .U64 b
  set b1 : U64 := UScalar.cast .U64 bhi_u
  have ha0v : a0.val = a.val % 2 ^ 64 := u128_val_cast_u64 a
  have ha1v : a1.val = a.val / 2 ^ 64 := by
    have hlt : a.val / 2 ^ 64 < 2 ^ 64 := by
      have ha := a.hmax
      exact Nat.div_lt_of_lt_mul (by change a.val < 2 ^ 128 at ha; omega)
    rw [u128_val_cast_u64 ahi_u, vahi, Nat.mod_eq_of_lt hlt]
  have hb0v : b0.val = b.val % 2 ^ 64 := u128_val_cast_u64 b
  have hb1v : b1.val = b.val / 2 ^ 64 := by
    have hlt : b.val / 2 ^ 64 < 2 ^ 64 := by
      have hb := b.hmax
      exact Nat.div_lt_of_lt_mul (by change b.val < 2 ^ 128 at hb; omega)
    rw [u128_val_cast_u64 bhi_u, vbhi, Nat.mod_eq_of_lt hlt]
  set aa : Array U64 2#usize := Array.make 2#usize [a0, a1]
  set bb : Array U64 2#usize := Array.make 2#usize [b0, b1]
  have haa0 : limb2 aa 0 = a0 := rfl
  have haa1 : limb2 aa 1 = a1 := rfl
  have hbb0 : limb2 bb 0 = b0 := rfl
  have hbb1 : limb2 bb 1 = b1 := rfl
  have hu128 : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  have hinner :
      ∀ (i : Usize) (out : Array U64 4#usize), i.val < 2 →
        (limb4 out (i.val + 2)).val = 0 →
        (∀ k, i.val + 2 < k → k < 4 → (limb4 out k).val = 0) →
        ∃ out1 : Array U64 4#usize, ∃ carry : U128,
          exact_limbs.u256_mul_u128_exact_loop0_loop0 aa bb out i 0#u128 0#usize = ok (out1, carry) ∧
          carry.val < 2 ^ 64 ∧
          (limb4 out1 (i.val + 2)).val = 0 ∧
          (∀ k, i.val + 2 < k → k < 4 → (limb4 out1 k).val = 0) ∧
          u256Val out1 + 2 ^ (64 * (i.val + 2)) * carry.val =
            u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * b.val := by
    intro i out hi hzero_i2 hzero_hi
    let partialB : ℕ → ℕ := fun j =>
      if j = 0 then 0 else if j = 1 then b0.val else b0.val + 2 ^ 64 * b1.val
    let Inv : (Array U64 4#usize × U128 × Usize) → Prop := fun st =>
      st.2.2.val ≤ 2 ∧
      st.2.1.val < 2 ^ 64 ∧
      (limb4 st.1 (i.val + 2)).val = 0 ∧
      (∀ k, i.val + 2 < k → k < 4 → (limb4 st.1 k).val = 0) ∧
      u256Val st.1 + 2 ^ (64 * (i.val + st.2.2.val)) * st.2.1.val =
        u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * partialB st.2.2.val
    have hspec :
        exact_limbs.u256_mul_u128_exact_loop0_loop0 aa bb out i 0#u128 0#usize ⦃
          fun res =>
            res.2.val < 2 ^ 64 ∧
            (limb4 res.1 (i.val + 2)).val = 0 ∧
            (∀ k, i.val + 2 < k → k < 4 → (limb4 res.1 k).val = 0) ∧
            u256Val res.1 + 2 ^ (64 * (i.val + 2)) * res.2.val =
              u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * b.val ⦄ := by
      change loop (fun (out1, carry1, j1) =>
        exact_limbs.u256_mul_u128_exact_loop0_loop0.body aa bb i out1 carry1 j1) (out, 0#u128, 0#usize) ⦃ _ ⦄
      apply loop.spec_decr_nat (fun st => 2 - st.2.2.val) Inv
      · rintro ⟨out1, carry1, j1⟩ ⟨hj2, hcarry_lt, hz2, hzhi, hval⟩
        dsimp only at hj2 hcarry_lt hz2 hzhi hval
        unfold exact_limbs.u256_mul_u128_exact_loop0_loop0.body
        by_cases hjlt : j1 < 2#usize
        · have hj_lt2 : j1.val < 2 := by simpa [show (2#usize : Usize).val = 2 from rfl] using hjlt
          have hra := array2_read aa i hi
          have hrb := array2_read bb j1 hj_lt2
          have ha_lt := u64_val_lt (limb2 aa i.val)
          have hb_lt := u64_val_lt (limb2 bb j1.val)
          have hprod_fit : (UScalar.cast .U128 (limb2 aa i.val)).val * (UScalar.cast .U128 (limb2 bb j1.val)).val ≤ U128.max := by
            rw [u64_to_u128_val, u64_to_u128_val, hu128]
            have h1 : (limb2 aa i.val).val ≤ 2 ^ 64 - 1 := by omega
            have h2 : (limb2 bb j1.val).val ≤ 2 ^ 64 - 1 := by omega
            calc (limb2 aa i.val).val * (limb2 bb j1.val).val
                ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul h1 h2
              _ ≤ 2 ^ 128 - 1 := by norm_num
          obtain ⟨prod, hprod, vprod⟩ := u128_mul_exact _ _ hprod_fit
          have vprod' : prod.val = (limb2 aa i.val).val * (limb2 bb j1.val).val := by
            simpa [u64_to_u128_val] using vprod
          have husize4 : 4 ≤ Usize.max := usize_max_ge_4
          obtain ⟨ij, hij, vij⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := j1) (by omega))
          have hij_lt4 : ij.val < 4 := by omega
          have hro := array4_read out1 ij hij_lt4
          have ho_lt := u64_val_lt (limb4 out1 ij.val)
          have hsum1_fit : prod.val + (UScalar.cast .U128 (limb4 out1 ij.val)).val ≤ U128.max := by
            rw [vprod', u64_to_u128_val, hu128]
            have h1 : (limb2 aa i.val).val ≤ 2 ^ 64 - 1 := by omega
            have h2 : (limb2 bb j1.val).val ≤ 2 ^ 64 - 1 := by omega
            have hm := Nat.mul_le_mul h1 h2
            omega
          obtain ⟨sum1, hsum1, vsum1⟩ := u128_add_exact prod _ hsum1_fit
          have vsum1' : sum1.val = (limb2 aa i.val).val * (limb2 bb j1.val).val + (limb4 out1 ij.val).val := by
            simpa [vprod', u64_to_u128_val] using vsum1
          have hz_fit : sum1.val + carry1.val ≤ U128.max := by
            rw [vsum1', hu128]
            have h1 : (limb2 aa i.val).val ≤ 2 ^ 64 - 1 := by omega
            have h2 : (limb2 bb j1.val).val ≤ 2 ^ 64 - 1 := by omega
            have hm := Nat.mul_le_mul h1 h2
            omega
          obtain ⟨z, hz, vz⟩ := u128_add_exact sum1 carry1 hz_fit
          have vz' : z.val = (limb2 aa i.val).val * (limb2 bb j1.val).val + (limb4 out1 ij.val).val + carry1.val := by
            omega
          obtain ⟨out2, hupd, hlimbs⟩ := array4_write out1 ij (UScalar.cast .U64 z) hij_lt4
          obtain ⟨carry2, hshr, vcarry2⟩ := u128_shr64_exact z
          obtain ⟨j2, hjnext, vj2⟩ := spec_imp_exists (Usize.add_spec (x := j1) (y := 1#usize)
            (by change j1.val + 1 ≤ Usize.max; omega))
          have vj2' : j2.val = j1.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using vj2
          simp only [hjlt, ↓reduceIte, hra, hrb, lift, bind_tc_ok, hprod, hij, hro, hsum1, hz,
            hupd, hshr, hjnext, spec_ok]
          have hcarry2_lt : carry2.val < 2 ^ 64 := by
            rw [vcarry2]
            exact Nat.div_lt_of_lt_mul (by have := z.hmax; change z.val < 2 ^ 128 at this; omega)
          have hdivmod : (UScalar.cast .U64 z).val + 2 ^ 64 * carry2.val = z.val := by
            rw [u128_val_cast_u64, vcarry2]; omega
          have hnew_zero2 : (limb4 out2 (i.val + 2)).val = 0 := by
            rw [hlimbs (i.val + 2) (by omega)]
            have hne : i.val + 2 ≠ ij.val := by omega
            simp [hne, hz2]
          have hnew_zerohi : ∀ k, i.val + 2 < k → k < 4 → (limb4 out2 k).val = 0 := by
            intro k hk1 hk4
            rw [hlimbs k hk4]
            have hne : k ≠ ij.val := by omega
            simp [hne, hzhi k hk1 hk4]
          have hval_step :
              u256Val out2 + 2 ^ (64 * (i.val + j2.val)) * carry2.val =
                u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * partialB j2.val := by
            have hmod_step :
                u256Val out2 + 2 ^ (64 * ij.val) * (limb4 out1 ij.val).val +
                  2 ^ (64 * (ij.val + 1)) * carry2.val =
                u256Val out1 + 2 ^ (64 * ij.val) * z.val := by
              have hL0 := hlimbs 0 (by omega)
              have hL1 := hlimbs 1 (by omega)
              have hL2 := hlimbs 2 (by omega)
              have hL3 := hlimbs 3 (by omega)
              unfold u256Val
              have : ij.val = 0 ∨ ij.val = 1 ∨ ij.val = 2 := by omega
              rcases this with h0 | h1 | h2
              · rw [h0] at hL0 hL1 hL2 hL3 ⊢; simp at hL0 hL1 hL2 hL3; rw [hL0, hL1, hL2, hL3]; norm_num only; linarith
              · rw [h1] at hL0 hL1 hL2 hL3 ⊢; simp at hL0 hL1 hL2 hL3; rw [hL0, hL1, hL2, hL3]; norm_num only; linarith
              · rw [h2] at hL0 hL1 hL2 hL3 ⊢; simp at hL0 hL1 hL2 hL3; rw [hL0, hL1, hL2, hL3]; norm_num only; linarith
            have hj_cases : j1.val = 0 ∨ j1.val = 1 := by omega
            rcases hj_cases with hj0 | hj1
            · have hb_eq : limb2 bb j1.val = b0 := by rw [hj0]; exact hbb0
              have hp0 : partialB j1.val = 0 := by simp [partialB, hj0]
              have hp1 : partialB j2.val = b0.val := by simp [partialB, vj2', hj0]
              rw [hp0, hj0] at hval; rw [hp1, vj2', hj0]
              rw [hb_eq] at vz'
              have hij_eq : ij.val = i.val := by omega
              rw [hij_eq] at hmod_step
              have hpow0 : 2 ^ (64 * (i.val + 0)) = 2 ^ (64 * i.val) := by simp
              rw [hpow0] at hval
              have hstep_pow : i.val + (0 + 1) = i.val + 1 := by omega
              rw [hstep_pow]
              have hadd_cancel :
                  u256Val out2 + 2 ^ (64 * (i.val + 1)) * carry2.val +
                    2 ^ (64 * i.val) * (limb4 out1 i.val).val =
                  u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * b0.val +
                    2 ^ (64 * i.val) * (limb4 out1 i.val).val := by
                calc u256Val out2 + 2 ^ (64 * (i.val + 1)) * carry2.val +
                        2 ^ (64 * i.val) * (limb4 out1 i.val).val
                    = u256Val out2 + 2 ^ (64 * i.val) * (limb4 out1 i.val).val +
                        2 ^ (64 * (i.val + 1)) * carry2.val := by ring
                  _ = u256Val out1 + 2 ^ (64 * i.val) * z.val := hmod_step
                  _ = (u256Val out1 + 2 ^ (64 * i.val) * carry1.val) +
                        2 ^ (64 * i.val) * (limb2 aa i.val).val * b0.val +
                        2 ^ (64 * i.val) * (limb4 out1 i.val).val := by rw [vz', hij_eq]; ring
                  _ = (u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * 0) +
                        2 ^ (64 * i.val) * (limb2 aa i.val).val * b0.val +
                        2 ^ (64 * i.val) * (limb4 out1 i.val).val := by rw [hval]
                  _ = u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * b0.val +
                        2 ^ (64 * i.val) * (limb4 out1 i.val).val := by ring
              exact Nat.add_right_cancel hadd_cancel
            · have hb_eq : limb2 bb j1.val = b1 := by rw [hj1]; exact hbb1
              have hp1 : partialB j1.val = b0.val := by simp [partialB, hj1]
              have hp2 : partialB j2.val = b0.val + 2 ^ 64 * b1.val := by simp [partialB, vj2', hj1]
              rw [hp1, hj1] at hval; rw [hp2, vj2', hj1]
              rw [hb_eq] at vz'
              have hij_eq : ij.val = i.val + 1 := by omega
              rw [hij_eq] at hmod_step
              have hpow1 : 2 ^ (64 * (i.val + 1)) = 2 ^ (64 * i.val) * 2 ^ 64 := by
                rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
              have hstep_pow : i.val + (1 + 1) = i.val + 1 + 1 := by omega
              rw [hstep_pow]
              have hadd_cancel :
                  u256Val out2 + 2 ^ (64 * (i.val + 1 + 1)) * carry2.val +
                    2 ^ (64 * (i.val + 1)) * (limb4 out1 (i.val + 1)).val =
                  u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * (b0.val + 2 ^ 64 * b1.val) +
                    2 ^ (64 * (i.val + 1)) * (limb4 out1 (i.val + 1)).val := by
                calc u256Val out2 + 2 ^ (64 * (i.val + 1 + 1)) * carry2.val +
                        2 ^ (64 * (i.val + 1)) * (limb4 out1 (i.val + 1)).val
                    = u256Val out2 + 2 ^ (64 * (i.val + 1)) * (limb4 out1 (i.val + 1)).val +
                        2 ^ (64 * (i.val + 1 + 1)) * carry2.val := by ring
                  _ = u256Val out1 + 2 ^ (64 * (i.val + 1)) * z.val := hmod_step
                  _ = (u256Val out1 + 2 ^ (64 * (i.val + 1)) * carry1.val) +
                        2 ^ (64 * (i.val + 1)) * ((limb2 aa i.val).val * b1.val) +
                        2 ^ (64 * (i.val + 1)) * (limb4 out1 (i.val + 1)).val := by rw [vz', hij_eq]; ring
                  _ = (u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * b0.val) +
                        (2 ^ (64 * i.val) * 2 ^ 64) * ((limb2 aa i.val).val * b1.val) +
                        2 ^ (64 * (i.val + 1)) * (limb4 out1 (i.val + 1)).val := by rw [hval, hpow1]
                  _ = u256Val out + 2 ^ (64 * i.val) * (limb2 aa i.val).val * (b0.val + 2 ^ 64 * b1.val) +
                        2 ^ (64 * (i.val + 1)) * (limb4 out1 (i.val + 1)).val := by ring
              exact Nat.add_right_cancel hadd_cancel
          dsimp only [Inv]
          exact ⟨⟨by omega, hcarry2_lt, hnew_zero2, hnew_zerohi, hval_step⟩, by omega⟩
        · simp only [hjlt, ↓reduceIte, spec_ok]
          have hj_eq2 : j1.val = 2 := by
            have : ¬ (j1.val < 2) := by simpa [show (2#usize : Usize).val = 2 from rfl] using hjlt
            omega
          have hpb2 : partialB j1.val = b.val := by
            simp only [partialB, hj_eq2, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rw [hb0v, hb1v]; omega
          rw [hpb2, hj_eq2] at hval
          exact ⟨hcarry_lt, hz2, hzhi, hval⟩
      · refine ⟨by change 0 ≤ 2; omega, by change 0 < 2 ^ 64; norm_num, hzero_i2, hzero_hi, ?_⟩
        simp [partialB, show (0#u128 : U128).val = 0 from rfl]
    obtain ⟨⟨out1, carry⟩, hrun, h1, h2, h3, h4⟩ := spec_imp_exists hspec
    exact ⟨out1, carry, hrun, h1, h2, h3, h4⟩
  -- Outer loop over i = 0, 1:
  let partialA : ℕ → ℕ := fun i =>
    if i = 0 then 0 else if i = 1 then a0.val else a0.val + 2 ^ 64 * a1.val
  let Inv0 : (Array U64 4#usize × Usize) → Prop := fun st =>
    st.2.val ≤ 2 ∧
    (∀ k, st.2.val + 2 ≤ k → k < 4 → (limb4 st.1 k).val = 0) ∧
    u256Val st.1 = partialA st.2.val * b.val
  have houter :
      exact_limbs.u256_mul_u128_exact_loop0 aa bb (Array.repeat 4#usize 0#u64) 0#usize ⦃
        fun out => u256Val out = a.val * b.val ⦄ := by
    change loop (fun (out1, i1) =>
      exact_limbs.u256_mul_u128_exact_loop0.body aa bb out1 i1) (Array.repeat 4#usize 0#u64, 0#usize) ⦃ _ ⦄
    apply loop.spec_decr_nat (fun st => 2 - st.2.val) Inv0
    · rintro ⟨out1, i1⟩ ⟨hi2, hzero, hval⟩
      dsimp only at hi2 hzero hval
      by_cases hilt : i1 < 2#usize
      · have hi_lt2 : i1.val < 2 := by simpa [show (2#usize : Usize).val = 2 from rfl] using hilt
        obtain ⟨out2, carry, hrun_in, hcarry_lt, hz2, hzhi, hval_in⟩ :=
          hinner i1 out1 hi_lt2 (hzero (i1.val + 2) le_rfl (by omega)) (fun k hk1 hk4 => hzero k (by omega) hk4)
        have husize4 : 4 ≤ Usize.max := usize_max_ge_4
        obtain ⟨idx, hidx, vidx⟩ := spec_imp_exists (Usize.add_spec (x := i1) (y := 2#usize)
          (by change i1.val + 2 ≤ Usize.max; omega))
        have vidx' : idx.val = i1.val + 2 := by simpa [show (2#usize : Usize).val = 2 from rfl] using vidx
        obtain ⟨out3, hupd, hlimbs⟩ := array4_write out2 idx (UScalar.cast .U64 carry) (by omega)
        obtain ⟨i2, hinext, vi2⟩ := spec_imp_exists (Usize.add_spec (x := i1) (y := 1#usize)
          (by change i1.val + 1 ≤ Usize.max; omega))
        have vi2' : i2.val = i1.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using vi2
        have hbody : exact_limbs.u256_mul_u128_exact_loop0.body aa bb out1 i1 = ok (cont (out3, i2)) := by
          unfold exact_limbs.u256_mul_u128_exact_loop0.body
          rw [if_pos hilt, hrun_in, bind_tc_ok]
          change (do
            let i1' ← i1 + 2#usize
            let i2' ← lift (UScalar.cast .U64 carry)
            let a ← Array.update out2 i1' i2'
            let i3' ← i1 + 1#usize
            ok (cont (a, i3'))) = ok (cont (out3, i2))
          rw [hidx, bind_tc_ok, lift, bind_tc_ok, hupd, bind_tc_ok, hinext, bind_tc_ok]
        change exact_limbs.u256_mul_u128_exact_loop0.body aa bb out1 i1 ⦃ _ ⦄
        rw [hbody, spec_ok]
        have hcarry_cast : (UScalar.cast .U64 carry).val = carry.val := by
          rw [u128_val_cast_u64, Nat.mod_eq_of_lt hcarry_lt]
        have hu256_out3 : u256Val out3 = u256Val out2 + 2 ^ (64 * (i1.val + 2)) * carry.val := by
          have hL0 := hlimbs 0 (by omega)
          have hL1 := hlimbs 1 (by omega)
          have hL2 := hlimbs 2 (by omega)
          have hL3 := hlimbs 3 (by omega)
          unfold u256Val
          have : i1.val = 0 ∨ i1.val = 1 := by omega
          rcases this with h0 | h1
          · rw [vidx', h0] at hL0 hL1 hL2 hL3; rw [h0] at hz2 ⊢
            simp at hL0 hL1 hL2 hL3 hz2; rw [hL0, hL1, hL2, hL3, hcarry_cast, hz2]; ring
          · rw [vidx', h1] at hL0 hL1 hL2 hL3; rw [h1] at hz2 ⊢
            simp at hL0 hL1 hL2 hL3 hz2; rw [hL0, hL1, hL2, hL3, hcarry_cast, hz2]; ring
        dsimp only [Inv0]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk1 hk4
          rw [hlimbs k hk4]
          have hne : k ≠ idx.val := by omega
          simp [hne, hzhi k (by omega) hk4]
        · rw [hu256_out3, hval_in, hval]
          have : i1.val = 0 ∨ i1.val = 1 := by omega
          rcases this with h0 | h1
          · simp [partialA, vi2', h0, haa0]
          · simp [partialA, vi2', h1, haa1]; ring
      · change exact_limbs.u256_mul_u128_exact_loop0.body aa bb out1 i1 ⦃ _ ⦄
        unfold exact_limbs.u256_mul_u128_exact_loop0.body
        simp only [hilt, ↓reduceIte, spec_ok]
        have hi_eq2 : i1.val = 2 := by
          have : ¬ (i1.val < 2) := by simpa [show (2#usize : Usize).val = 2 from rfl] using hilt
          omega
        have hpa2 : partialA i1.val = a.val := by
          simp only [partialA, hi_eq2, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
          rw [ha0v, ha1v]; omega
        rw [hval, hpa2]
    · refine ⟨by change 0 ≤ 2; omega, ?_, ?_⟩
      · intro k _ hk4
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      · unfold u256Val; simp [partialA]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨out, hrun, hval⟩ := spec_imp_exists houter
  refine ⟨out, ?_, hval⟩
  unfold exact_limbs.u256_mul_u128_exact
  simp only [lift, bind_tc_ok, hahi, hbhi]
  exact hrun

/-! ## Section 2: Extracted `verify_sharp_peano_compactness` Totality & `W^{4,inf}` Soundness -/

/-- Documented valid domain predicate for `SharpPeanoCompactnessParams`. -/
def ValidSharpPeanoParams (p : SharpPeanoCompactnessParams) : Prop :=
  1 ≤ p.m_num.val ∧ p.m_num.val ≤ 1000 ∧
  1 ≤ p.m_den.val ∧ p.m_den.val ≤ 1000 ∧
  1 ≤ p.delta_num.val ∧ p.delta_num.val ≤ p.delta_den.val ∧ p.delta_den.val ≤ 1000 ∧
  1 ≤ p.min_speedup_num.val ∧ p.min_speedup_num.val ≤ 1000 ∧
  1 ≤ p.min_speedup_den.val ∧ p.min_speedup_den.val ≤ 1000

private theorem i64_bounds (z : I64) : I64.min ≤ z.val ∧ z.val ≤ I64.max := by
  have h1 := z.hmin
  have h2 := z.hmax
  rw [I64.min_eq, I64.max_eq]
  change -(2 ^ 63 : ℤ) ≤ z.val at h1
  change z.val < (2 ^ 63 : ℤ) at h2
  omega

private theorem u64_bound (z : U64) : z.val ≤ U64.max := by
  have h := z.hmax
  rw [U64.max_eq]
  change z.val < 2 ^ 64 at h
  omega

private theorem i64_add_lit (x y z : I64) (h : x.val + y.val = z.val) : x + y = ok z := by
  have hb := i64_bounds z
  obtain ⟨r, hrun, hr⟩ := spec_imp_exists (I64.add_spec (x := x) (y := y) (by omega) (by omega))
  rw [hrun]; congr 1
  exact IScalar.eq_of_val_eq (by omega)

private theorem i64_sub_lit (x y z : I64) (h : x.val - y.val = z.val) : x - y = ok z := by
  have hb := i64_bounds z
  obtain ⟨r, hrun, hr⟩ := spec_imp_exists (I64.sub_spec (x := x) (y := y) (by omega) (by omega))
  rw [hrun]; congr 1
  exact IScalar.eq_of_val_eq (by omega)

private theorem i64_mul_lit (x y z : I64) (h : x.val * y.val = z.val) : x * y = ok z := by
  have hb := i64_bounds z
  obtain ⟨r, hrun, hr⟩ := spec_imp_exists (I64.mul_spec (x := x) (y := y) (by omega) (by omega))
  rw [hrun]; congr 1
  exact IScalar.eq_of_val_eq (by omega)

private theorem u64_mul_lit (x y z : U64) (h : x.val * y.val = z.val) : x * y = ok z := by
  have hb := u64_bound z
  obtain ⟨r, hrun, hr⟩ := spec_imp_exists (U64.mul_spec (x := x) (y := y) (by omega))
  rw [hrun]; congr 1
  exact UScalar.eq_of_val_eq (by omega)

private theorem abs_u64_neg1 : abs_u64 (-1)#i64 = ok 1#u64 := rfl

private theorem abs_u64_neg10 : abs_u64 (-10)#i64 = ok 10#u64 := rfl

private theorem i64_preamble_arith :
    (0#i64 : I64) + (-1)#i64 = ok (-1)#i64 ∧
    (-1)#i64 + 6#i64 = ok 5#i64 ∧
    (5#i64 : I64) + (-10)#i64 = ok (-5)#i64 ∧
    (-5)#i64 + 5#i64 = ok 0#i64 ∧
    (12#i64 : I64) * 5#i64 = ok 60#i64 ∧
    (15#i64 : I64) * (-10)#i64 = ok (-150)#i64 ∧
    (60#i64 : I64) + (-150)#i64 = ok (-90)#i64 ∧
    (20#i64 : I64) * 6#i64 = ok 120#i64 ∧
    (-90)#i64 + 120#i64 = ok 30#i64 ∧
    (30#i64 : I64) * (-1)#i64 = ok (-30)#i64 ∧
    (30#i64 : I64) + (-30)#i64 = ok 0#i64 ∧
    (60#i64 : I64) * 0#i64 = ok 0#i64 ∧
    (0#i64 : I64) + 0#i64 = ok 0#i64 ∧
    (2#i64 : I64) * (-10)#i64 = ok (-20)#i64 ∧
    (5#i64 : I64) + (-20)#i64 = ok (-15)#i64 ∧
    (4#i64 : I64) * 6#i64 = ok 24#i64 ∧
    (-15)#i64 + 24#i64 = ok 9#i64 ∧
    (8#i64 : I64) * (-1)#i64 = ok (-8)#i64 ∧
    (9#i64 : I64) + (-8)#i64 = ok 1#i64 ∧
    (16#i64 : I64) * 0#i64 = ok 0#i64 ∧
    (1#i64 : I64) + 0#i64 = ok 1#i64 ∧
    (-2)#i64 * 5#i64 = ok (-10)#i64 ∧
    (5#i64 : I64) - 6#i64 = ok (-1)#i64 ∧
    (2#i64 : I64) * 6#i64 = ok 12#i64 ∧
    (6#u64 : U64) * 10#u64 = ok 60#u64 ∧
    (24#i64 : I64) * 5#i64 = ok 120#i64 :=
  ⟨i64_add_lit _ _ _ rfl, i64_add_lit _ _ _ rfl, i64_add_lit _ _ _ rfl, i64_add_lit _ _ _ rfl,
   i64_mul_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl, i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl,
   i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl, i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl,
   i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl, i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl,
   i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl, i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl,
   i64_add_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl, i64_sub_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl,
   u64_mul_lit _ _ _ rfl, i64_mul_lit _ _ _ rfl⟩

private theorem sharp_lipschitz_poly_eq (mn md : ℝ) (hmd : md ≠ 0) :
    (((120 * md) + (720 * md + mn)) *
      ((9 * (120 * md) + 14 * (720 * md + mn)) * ((120 * md) + (720 * md + mn)) +
       (3 * (120 * md) + 4 * (720 * md + mn)) * (12 * (120 * md + mn)))) /
      ((120 * md) ^ 3) =
    lipschitzFromCeilings (6 + (mn / md) / 120) (12 + (mn / md) / 10) := by
  unfold lipschitzFromCeilings
  field_simp [hmd]
  ring

private theorem baseline_lipschitz_poly_eq (mn md : ℝ) (hmd : md ≠ 0) :
    (((480 * md) + (2880 * md + 19 * mn)) *
      ((9 * (480 * md) + 14 * (2880 * md + 19 * mn)) * ((480 * md) + (2880 * md + 19 * mn)) +
       (3 * (480 * md) + 4 * (2880 * md + 19 * mn)) * (6 * (960 * md + 13 * mn)))) /
      (64 * ((120 * md) ^ 3)) =
    lipschitzFromCeilings (6 + 19 * (mn / md) / 480) (12 + 13 * (mn / md) / 80) := by
  unfold lipschitzFromCeilings
  field_simp [hmd]
  ring

private theorem speedup_ratio_iff (lm_s lm_r dn dd sn sd den3 : ℝ)
    (hdn : 0 < dn) (hdd : 0 < dd) (hsd : 0 < sd) (hden3 : 0 < den3) :
    64 * lm_s * sn ≤ lm_r * sd ↔
      (sn / sd) * (lm_s * dn / (den3 * dd)) ≤ lm_r * dn / (64 * den3 * dd) := by
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac : 0 < dn * den3 * dd := by positivity
  constructor <;> intro h <;> nlinarith

/-- **Extracted Rust Totality & Exact Real Refinement Theorem**:
For EVERY `params : SharpPeanoCompactnessParams` in `ValidSharpPeanoParams`:
1. The live Charon/Aeneas extracted Rust kernel `verify_sharp_peano_compactness params` NEVER panics,
   NEVER overflows, NEVER returns `Err Domain`, and NEVER returns `Err MarginFailed`: it always
   returns `ok (core.result.Result.Ok audit)`.
2. Every rational output of `audit` matches the exact real-valued constants of
   `Mhd.GyroscopicKypPeanoSplineFrontiers`:
   - `b1_sharp = 6 + M / 120`, `e2_sharp = 12 + M / 10`;
   - `rem_sharp = delta * lipschitzFromCeilings (6 + M / 120) (12 + M / 10)`;
   - `rem_baseline = delta * lipschitzFromCeilings (6 + 19 * M / 480) (12 + 13 * M / 80)`;
   - `rem_sharp < rem_baseline` strictly;
   - `audit.degree_4_simultaneous_attainment_verified = true`;
   - `audit.speedup_claim_verified = true ↔ (min_speedup_num / min_speedup_den) * rem_sharp ≤ rem_baseline`. -/
theorem verify_sharp_peano_compactness_total_and_exact
    (params : SharpPeanoCompactnessParams) (hdom : ValidSharpPeanoParams params) :
    ∃ audit : SharpPeanoCompactnessAudit,
      verify_sharp_peano_compactness params = ok (core.result.Result.Ok audit) ∧
      (0 < audit.b1_sharp_den.val ∧ 0 < audit.e2_sharp_den.val ∧
       0 < audit.rem_sharp_den.val ∧ 0 < audit.rem_baseline_den.val) ∧
      (let M : ℝ := (params.m_num.val : ℝ) / (params.m_den.val : ℝ)
       let delta : ℝ := (params.delta_num.val : ℝ) / (params.delta_den.val : ℝ)
       (audit.b1_sharp_num.val : ℝ) / (audit.b1_sharp_den.val : ℝ) = 6 + M / 120 ∧
       (audit.e2_sharp_num.val : ℝ) / (audit.e2_sharp_den.val : ℝ) = 12 + M / 10 ∧
       (audit.rem_sharp_num.val : ℝ) / (audit.rem_sharp_den.val : ℝ) =
         delta * lipschitzFromCeilings (6 + M / 120) (12 + M / 10) ∧
       (audit.rem_baseline_num.val : ℝ) / (audit.rem_baseline_den.val : ℝ) =
         delta * lipschitzFromCeilings (6 + 19 * M / 480) (12 + 13 * M / 80) ∧
       (audit.rem_sharp_num.val : ℝ) / (audit.rem_sharp_den.val : ℝ) <
         (audit.rem_baseline_num.val : ℝ) / (audit.rem_baseline_den.val : ℝ) ∧
       audit.degree_4_simultaneous_attainment_verified = true ∧
       (audit.speedup_claim_verified = true ↔
         ((params.min_speedup_num.val : ℝ) / (params.min_speedup_den.val : ℝ)) *
           ((audit.rem_sharp_num.val : ℝ) / (audit.rem_sharp_den.val : ℝ)) ≤
           (audit.rem_baseline_num.val : ℝ) / (audit.rem_baseline_den.val : ℝ))) := by
  rcases hdom with ⟨hmn1, hmn1000, hmd1, hmd1000, hdn1, hdnd, hdd1000, hsn1, hsn1000, hsd1, hsd1000⟩
  have h0u64 : (0#u64 : U64).val = 0 := rfl
  have hmax : MAX_PEANO_PARAM = 1000#u64 := by unfold MAX_PEANO_PARAM; rfl
  have h1000u64 : (1000#u64 : U64).val = 1000 := rfl
  have hc1 : ¬ (params.m_num = 0#u64) := fun h => by have := congrArg UScalar.val h; omega
  have hc2 : ¬ (params.m_den = 0#u64) := fun h => by have := congrArg UScalar.val h; omega
  have hc3 : ¬ (params.m_num > MAX_PEANO_PARAM) := by rw [hmax]; intro h; have : params.m_num.val > 1000 := h; omega
  have hc4 : ¬ (params.m_den > MAX_PEANO_PARAM) := by rw [hmax]; intro h; have : params.m_den.val > 1000 := h; omega
  have hc5 : ¬ (params.delta_num = 0#u64) := fun h => by have := congrArg UScalar.val h; omega
  have hc6 : ¬ (params.delta_den = 0#u64) := fun h => by have := congrArg UScalar.val h; omega
  have hc7 : ¬ (params.delta_den > MAX_PEANO_PARAM) := by rw [hmax]; intro h; have : params.delta_den.val > 1000 := h; omega
  have hc8 : ¬ (params.delta_num > params.delta_den) := by intro h; have : params.delta_num.val > params.delta_den.val := h; omega
  have hc9 : ¬ (params.min_speedup_num = 0#u64) := fun h => by have := congrArg UScalar.val h; omega
  have hc10 : ¬ (params.min_speedup_den = 0#u64) := fun h => by have := congrArg UScalar.val h; omega
  have hc11 : ¬ (params.min_speedup_num > MAX_PEANO_PARAM) := by rw [hmax]; intro h; have : params.min_speedup_num.val > 1000 := h; omega
  have hc12 : ¬ (params.min_speedup_den > MAX_PEANO_PARAM) := by rw [hmax]; intro h; have : params.min_speedup_den.val > 1000 := h; omega
  set mn : U128 := UScalar.cast .U128 params.m_num
  set md : U128 := UScalar.cast .U128 params.m_den
  set dn : U128 := UScalar.cast .U128 params.delta_num
  set dd : U128 := UScalar.cast .U128 params.delta_den
  set sn : U128 := UScalar.cast .U128 params.min_speedup_num
  set sd : U128 := UScalar.cast .U128 params.min_speedup_den
  have hmn_v : mn.val = params.m_num.val := u64_to_u128_val params.m_num
  have hmd_v : md.val = params.m_den.val := u64_to_u128_val params.m_den
  have hdn_v : dn.val = params.delta_num.val := u64_to_u128_val params.delta_num
  have hdd_v : dd.val = params.delta_den.val := u64_to_u128_val params.delta_den
  have hsn_v : sn.val = params.min_speedup_num.val := u64_to_u128_val params.min_speedup_num
  have hsd_v : sd.val = params.min_speedup_den.val := u64_to_u128_val params.min_speedup_den
  have hu128 : (10 ^ 36 : ℕ) ≤ U128.max := by rw [U128.max_eq]; norm_num
  -- Sharp branch:
  obtain ⟨i25, hi25, vi25⟩ := u128_mul_const_exact 720#u128 720 rfl md (by omega)
  obtain ⟨b1_s_num, hb1sn, vb1sn⟩ := u128_add_exact i25 mn (by omega)
  obtain ⟨b1_s_den, hb1sd, vb1sd⟩ := u128_mul_const_exact 120#u128 120 rfl md (by omega)
  obtain ⟨e2_s_num, he2sn, ve2sn⟩ := u128_add_exact b1_s_den mn (by omega)
  obtain ⟨e2_s_den, he2sd, ve2sd⟩ := u128_mul_const_exact 10#u128 10 rfl md (by omega)
  obtain ⟨one_p_b1_s, hop1s, vop1s⟩ := u128_add_exact b1_s_den b1_s_num (by omega)
  obtain ⟨i26, hi26, vi26⟩ := u128_mul_const_exact 9#u128 9 rfl b1_s_den (by omega)
  obtain ⟨i27, hi27, vi27⟩ := u128_mul_const_exact 14#u128 14 rfl b1_s_num (by omega)
  obtain ⟨f1_s, hf1s, vf1s⟩ := u128_add_exact i26 i27 (by omega)
  obtain ⟨i28, hi28, vi28⟩ := u128_mul_const_exact 3#u128 3 rfl b1_s_den (by omega)
  obtain ⟨i29, hi29, vi29⟩ := u128_mul_const_exact 4#u128 4 rfl b1_s_num (by omega)
  obtain ⟨f2_s, hf2s, vf2s⟩ := u128_add_exact i28 i29 (by omega)
  obtain ⟨e2_s_scaled, he2sc, ve2sc⟩ := u128_mul_const_exact 12#u128 12 rfl e2_s_num (by omega)
  have hf1s_le : f1_s.val ≤ 2 * 10 ^ 7 := by omega
  have hvop1s_le : one_p_b1_s.val ≤ 10 ^ 6 := by omega
  have hf2s_le : f2_s.val ≤ 4 * 10 ^ 6 := by omega
  have ve2sc_le : e2_s_scaled.val ≤ 2 * 10 ^ 6 := by omega
  obtain ⟨i30, hi30, vi30⟩ := u128_mul_exact f1_s one_p_b1_s (by
    calc f1_s.val * one_p_b1_s.val ≤ (2 * 10 ^ 7) * 10 ^ 6 := Nat.mul_le_mul hf1s_le hvop1s_le
      _ ≤ U128.max := by omega)
  obtain ⟨i31, hi31, vi31⟩ := u128_mul_exact f2_s e2_s_scaled (by
    calc f2_s.val * e2_s_scaled.val ≤ (4 * 10 ^ 6) * (2 * 10 ^ 6) := Nat.mul_le_mul hf2s_le ve2sc_le
      _ ≤ U128.max := by omega)
  have hi30_le : i30.val ≤ 2 * 10 ^ 13 := by
    calc i30.val = f1_s.val * one_p_b1_s.val := vi30
      _ ≤ (2 * 10 ^ 7) * 10 ^ 6 := Nat.mul_le_mul hf1s_le hvop1s_le
      _ = 2 * 10 ^ 13 := by norm_num
  have hi31_le : i31.val ≤ 8 * 10 ^ 12 := by
    calc i31.val = f2_s.val * e2_s_scaled.val := vi31
      _ ≤ (4 * 10 ^ 6) * (2 * 10 ^ 6) := Nat.mul_le_mul hf2s_le ve2sc_le
      _ = 8 * 10 ^ 12 := by norm_num
  obtain ⟨i32, hi32, vi32⟩ := u128_add_exact i30 i31 (by omega)
  have hi32_le : i32.val ≤ 3 * 10 ^ 13 := by omega
  obtain ⟨lm_s_num, hlms, vlms⟩ := u128_mul_exact one_p_b1_s i32 (by
    calc one_p_b1_s.val * i32.val ≤ 10 ^ 6 * (3 * 10 ^ 13) := Nat.mul_le_mul hvop1s_le hi32_le
      _ ≤ U128.max := by omega)
  have hlms_le : lm_s_num.val ≤ 3 * 10 ^ 19 := by
    calc lm_s_num.val = one_p_b1_s.val * i32.val := vlms
      _ ≤ 10 ^ 6 * (3 * 10 ^ 13) := Nat.mul_le_mul hvop1s_le hi32_le
      _ = 3 * 10 ^ 19 := by norm_num
  have hb1sd_le : b1_s_den.val ≤ 2 * 10 ^ 5 := by omega
  obtain ⟨i33, hi33, vi33⟩ := u128_mul_exact b1_s_den b1_s_den (by
    calc b1_s_den.val * b1_s_den.val ≤ (2 * 10 ^ 5) * (2 * 10 ^ 5) := Nat.mul_le_mul hb1sd_le hb1sd_le
      _ ≤ U128.max := by omega)
  have hi33_le : i33.val ≤ 4 * 10 ^ 10 := by
    calc i33.val = b1_s_den.val * b1_s_den.val := vi33
      _ ≤ (2 * 10 ^ 5) * (2 * 10 ^ 5) := Nat.mul_le_mul hb1sd_le hb1sd_le
      _ = 4 * 10 ^ 10 := by norm_num
  obtain ⟨b1_s_den3, hb1sd3, vb1sd3⟩ := u128_mul_exact i33 b1_s_den (by
    calc i33.val * b1_s_den.val ≤ (4 * 10 ^ 10) * (2 * 10 ^ 5) := Nat.mul_le_mul hi33_le hb1sd_le
      _ ≤ U128.max := by omega)
  have hb1sd3_le : b1_s_den3.val ≤ 8 * 10 ^ 15 := by
    calc b1_s_den3.val = i33.val * b1_s_den.val := vb1sd3
      _ ≤ (4 * 10 ^ 10) * (2 * 10 ^ 5) := Nat.mul_le_mul hi33_le hb1sd_le
      _ = 8 * 10 ^ 15 := by norm_num
  have hdn_le : dn.val ≤ 1000 := by omega
  have hdd_le : dd.val ≤ 1000 := by omega
  obtain ⟨rem_sharp_num, hrsn, vrsn⟩ := u128_mul_exact lm_s_num dn (by
    calc lm_s_num.val * dn.val ≤ (3 * 10 ^ 19) * 1000 := Nat.mul_le_mul hlms_le hdn_le
      _ ≤ U128.max := by omega)
  obtain ⟨rem_sharp_den, hrsd, vrsd⟩ := u128_mul_exact b1_s_den3 dd (by
    calc b1_s_den3.val * dd.val ≤ (8 * 10 ^ 15) * 1000 := Nat.mul_le_mul hb1sd3_le hdd_le
      _ ≤ U128.max := by omega)
  have hrsd_le : rem_sharp_den.val ≤ 8 * 10 ^ 18 := by
    calc rem_sharp_den.val = b1_s_den3.val * dd.val := vrsd
      _ ≤ (8 * 10 ^ 15) * 1000 := Nat.mul_le_mul hb1sd3_le hdd_le
      _ = 8 * 10 ^ 18 := by norm_num
  -- Baseline branch:
  obtain ⟨i34, hi34, vi34⟩ := u128_mul_const_exact 2880#u128 2880 rfl md (by omega)
  obtain ⟨i35, hi35, vi35⟩ := u128_mul_const_exact 19#u128 19 rfl mn (by omega)
  obtain ⟨b1_r_num, hb1rn, vb1rn⟩ := u128_add_exact i34 i35 (by omega)
  obtain ⟨b1_r_den, hb1rd, vb1rd⟩ := u128_mul_const_exact 480#u128 480 rfl md (by omega)
  obtain ⟨i36, hi36, vi36⟩ := u128_mul_const_exact 960#u128 960 rfl md (by omega)
  obtain ⟨i37, hi37, vi37⟩ := u128_mul_const_exact 13#u128 13 rfl mn (by omega)
  obtain ⟨e2_r_num, he2rn, ve2rn⟩ := u128_add_exact i36 i37 (by omega)
  obtain ⟨one_p_b1_r, hop1r, vop1r⟩ := u128_add_exact b1_r_den b1_r_num (by omega)
  obtain ⟨i38, hi38, vi38⟩ := u128_mul_const_exact 9#u128 9 rfl b1_r_den (by omega)
  obtain ⟨i39, hi39, vi39⟩ := u128_mul_const_exact 14#u128 14 rfl b1_r_num (by omega)
  obtain ⟨f1_r, hf1r, vf1r⟩ := u128_add_exact i38 i39 (by omega)
  obtain ⟨i40, hi40, vi40⟩ := u128_mul_const_exact 3#u128 3 rfl b1_r_den (by omega)
  obtain ⟨i41, hi41, vi41⟩ := u128_mul_const_exact 4#u128 4 rfl b1_r_num (by omega)
  obtain ⟨f2_r, hf2r, vf2r⟩ := u128_add_exact i40 i41 (by omega)
  obtain ⟨e2_r_scaled, he2rc, ve2rc⟩ := u128_mul_const_exact 6#u128 6 rfl e2_r_num (by omega)
  have hf1r_le : f1_r.val ≤ 6 * 10 ^ 7 := by omega
  have hvop1r_le : one_p_b1_r.val ≤ 4 * 10 ^ 6 := by omega
  have hf2r_le : f2_r.val ≤ 2 * 10 ^ 7 := by omega
  have ve2rc_le : e2_r_scaled.val ≤ 6 * 10 ^ 6 := by omega
  obtain ⟨i42, hi42, vi42⟩ := u128_mul_exact f1_r one_p_b1_r (by
    calc f1_r.val * one_p_b1_r.val ≤ (6 * 10 ^ 7) * (4 * 10 ^ 6) := Nat.mul_le_mul hf1r_le hvop1r_le
      _ ≤ U128.max := by omega)
  obtain ⟨i43, hi43, vi43⟩ := u128_mul_exact f2_r e2_r_scaled (by
    calc f2_r.val * e2_r_scaled.val ≤ (2 * 10 ^ 7) * (6 * 10 ^ 6) := Nat.mul_le_mul hf2r_le ve2rc_le
      _ ≤ U128.max := by omega)
  have hi42_le : i42.val ≤ 24 * 10 ^ 13 := by
    calc i42.val = f1_r.val * one_p_b1_r.val := vi42
      _ ≤ (6 * 10 ^ 7) * (4 * 10 ^ 6) := Nat.mul_le_mul hf1r_le hvop1r_le
      _ = 24 * 10 ^ 13 := by norm_num
  have hi43_le : i43.val ≤ 12 * 10 ^ 13 := by
    calc i43.val = f2_r.val * e2_r_scaled.val := vi43
      _ ≤ (2 * 10 ^ 7) * (6 * 10 ^ 6) := Nat.mul_le_mul hf2r_le ve2rc_le
      _ = 12 * 10 ^ 13 := by norm_num
  obtain ⟨i44, hi44, vi44⟩ := u128_add_exact i42 i43 (by omega)
  have hi44_le : i44.val ≤ 36 * 10 ^ 13 := by omega
  obtain ⟨lm_r_num, hlmr, vlmr⟩ := u128_mul_exact one_p_b1_r i44 (by
    calc one_p_b1_r.val * i44.val ≤ (4 * 10 ^ 6) * (36 * 10 ^ 13) := Nat.mul_le_mul hvop1r_le hi44_le
      _ ≤ U128.max := by omega)
  have hlmr_le : lm_r_num.val ≤ 144 * 10 ^ 19 := by
    calc lm_r_num.val = one_p_b1_r.val * i44.val := vlmr
      _ ≤ (4 * 10 ^ 6) * (36 * 10 ^ 13) := Nat.mul_le_mul hvop1r_le hi44_le
      _ = 144 * 10 ^ 19 := by norm_num
  obtain ⟨rem_baseline_num, hrrn, vrrn⟩ := u128_mul_exact lm_r_num dn (by
    calc lm_r_num.val * dn.val ≤ (144 * 10 ^ 19) * 1000 := Nat.mul_le_mul hlmr_le hdn_le
      _ ≤ U128.max := by omega)
  obtain ⟨rem_baseline_den, hrrd, vrrd⟩ := u128_mul_const_exact 64#u128 64 rfl rem_sharp_den (by omega)
  obtain ⟨i45, hi45, vi45⟩ := u128_mul_const_exact 64#u128 64 rfl lm_s_num (by omega)
  -- Express exact Nat polynomial values in ℝ to compare with lipschitzFromCeilings!
  set M : ℝ := (params.m_num.val : ℝ) / (params.m_den.val : ℝ)
  set delta : ℝ := (params.delta_num.val : ℝ) / (params.delta_den.val : ℝ)
  have hmn_pos : (0 : ℝ) < (params.m_num.val : ℝ) := by exact_mod_cast (by omega : 0 < params.m_num.val)
  have hmd_pos : (0 : ℝ) < (params.m_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.m_den.val)
  have hdn_pos : (0 : ℝ) < (params.delta_num.val : ℝ) := by exact_mod_cast (by omega : 0 < params.delta_num.val)
  have hdd_pos : (0 : ℝ) < (params.delta_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.delta_den.val)
  have hM_pos : 0 < M := div_pos hmn_pos hmd_pos
  have hdelta_pos : 0 < delta := div_pos hdn_pos hdd_pos
  have hb1s_eq : (b1_s_num.val : ℝ) / (b1_s_den.val : ℝ) = 6 + M / 120 := by
    have h1 : (b1_s_num.val : ℝ) = 720 * (params.m_den.val : ℝ) + (params.m_num.val : ℝ) := by
      have : b1_s_num.val = 720 * params.m_den.val + params.m_num.val := by omega
      exact_mod_cast this
    have h2 : (b1_s_den.val : ℝ) = 120 * (params.m_den.val : ℝ) := by
      have : b1_s_den.val = 120 * params.m_den.val := by omega
      exact_mod_cast this
    rw [h1, h2]; simp only [M]; field_simp [hmd_pos.ne']; ring
  have he2s_eq : (e2_s_num.val : ℝ) / (e2_s_den.val : ℝ) = 12 + M / 10 := by
    have h1 : (e2_s_num.val : ℝ) = 120 * (params.m_den.val : ℝ) + (params.m_num.val : ℝ) := by
      have : e2_s_num.val = 120 * params.m_den.val + params.m_num.val := by omega
      exact_mod_cast this
    have h2 : (e2_s_den.val : ℝ) = 10 * (params.m_den.val : ℝ) := by
      have : e2_s_den.val = 10 * params.m_den.val := by omega
      exact_mod_cast this
    rw [h1, h2]; simp only [M]; field_simp [hmd_pos.ne']; ring
  have hlms_eq : (lm_s_num.val : ℝ) / (b1_s_den3.val : ℝ) =
      lipschitzFromCeilings (6 + M / 120) (12 + M / 10) := by
    have hnat_s :
        (lm_s_num.val : ℝ) =
        ((120 * (params.m_den.val : ℝ)) + (720 * (params.m_den.val : ℝ) + (params.m_num.val : ℝ))) *
          ((9 * (120 * (params.m_den.val : ℝ)) + 14 * (720 * (params.m_den.val : ℝ) + (params.m_num.val : ℝ))) *
            ((120 * (params.m_den.val : ℝ)) + (720 * (params.m_den.val : ℝ) + (params.m_num.val : ℝ))) +
           (3 * (120 * (params.m_den.val : ℝ)) + 4 * (720 * (params.m_den.val : ℝ) + (params.m_num.val : ℝ))) *
            (12 * (120 * (params.m_den.val : ℝ) + (params.m_num.val : ℝ)))) := by
      push_cast [vlms, vi32, vi30, vi31, vf1s, vf2s, vi26, vi27, vi28, vi29, vop1s, ve2sc, ve2sn,
        vb1sn, vi25, vb1sd, hmn_v, hmd_v]
      ring
    have hnat_d : (b1_s_den3.val : ℝ) = (120 * (params.m_den.val : ℝ)) ^ 3 := by
      push_cast [vb1sd3, vi33, vb1sd, hmd_v]; ring
    rw [hnat_s, hnat_d]
    exact sharp_lipschitz_poly_eq (params.m_num.val : ℝ) (params.m_den.val : ℝ) hmd_pos.ne'
  have hlmr_eq : (lm_r_num.val : ℝ) / (64 * (b1_s_den3.val : ℝ)) =
      lipschitzFromCeilings (6 + 19 * M / 480) (12 + 13 * M / 80) := by
    have hnat_r :
        (lm_r_num.val : ℝ) =
        ((480 * (params.m_den.val : ℝ)) + (2880 * (params.m_den.val : ℝ) + 19 * (params.m_num.val : ℝ))) *
          ((9 * (480 * (params.m_den.val : ℝ)) + 14 * (2880 * (params.m_den.val : ℝ) + 19 * (params.m_num.val : ℝ))) *
            ((480 * (params.m_den.val : ℝ)) + (2880 * (params.m_den.val : ℝ) + 19 * (params.m_num.val : ℝ))) +
           (3 * (480 * (params.m_den.val : ℝ)) + 4 * (2880 * (params.m_den.val : ℝ) + 19 * (params.m_num.val : ℝ))) *
            (6 * (960 * (params.m_den.val : ℝ) + 13 * (params.m_num.val : ℝ)))) := by
      push_cast [vlmr, vi44, vi42, vi43, vf1r, vf2r, vi38, vi39, vi40, vi41, vop1r, ve2rc, ve2rn,
        vi36, vi37, vb1rn, vi34, vi35, vb1rd, hmn_v, hmd_v]
      ring
    have hnat_d : (b1_s_den3.val : ℝ) = (120 * (params.m_den.val : ℝ)) ^ 3 := by
      push_cast [vb1sd3, vi33, vb1sd, hmd_v]; ring
    rw [hnat_r, hnat_d]
    exact baseline_lipschitz_poly_eq (params.m_num.val : ℝ) (params.m_den.val : ℝ) hmd_pos.ne'
  have hstrict_real :=
    (sharp_peano_constants_simultaneous_attainment_and_lipschitz_tightening).2.2.1 M hM_pos
  have hb1sd3_pos_nat : 0 < b1_s_den3.val := by
    have h1 : 0 < b1_s_den.val := by omega
    rw [vb1sd3, vi33]; positivity
  have hb1sd3_pos : (0 : ℝ) < (b1_s_den3.val : ℝ) := by exact_mod_cast hb1sd3_pos_nat
  have hlm_gt : i45.val < lm_r_num.val := by
    have hreal_lt : (lm_s_num.val : ℝ) / (b1_s_den3.val : ℝ) <
        (lm_r_num.val : ℝ) / (64 * (b1_s_den3.val : ℝ)) := by
      rwa [hlms_eq, hlmr_eq]
    have h64_lt : 64 * (lm_s_num.val : ℝ) < (lm_r_num.val : ℝ) := by
      rw [div_lt_div_iff₀ hb1sd3_pos (by positivity)] at hreal_lt
      nlinarith
    have h64_nat : 64 * lm_s_num.val < lm_r_num.val := by exact_mod_cast h64_lt
    omega
  have hnot_le : ¬ (lm_r_num ≤ i45) := by
    intro h; have : lm_r_num.val ≤ i45.val := h; omega
  have hsn_le : sn.val ≤ 1000 := by omega
  have hsd_le : sd.val ≤ 1000 := by omega
  have hi45_le : i45.val ≤ 64 * (3 * 10 ^ 19) := by omega
  obtain ⟨i47, hi47, vi47⟩ := u128_mul_exact lm_r_num sd (by
    calc lm_r_num.val * sd.val ≤ (144 * 10 ^ 19) * 1000 := Nat.mul_le_mul hlmr_le hsd_le
      _ ≤ U128.max := by omega)
  obtain ⟨i49, hi49, vi49⟩ := u128_mul_exact i45 sn (by
    calc i45.val * sn.val ≤ (64 * (3 * 10 ^ 19)) * 1000 := Nat.mul_le_mul hi45_le hsn_le
      _ ≤ U128.max := by omega)
  refine ⟨{
    b1_sharp_num := b1_s_num,
    b1_sharp_den := b1_s_den,
    e2_sharp_num := e2_s_num,
    e2_sharp_den := e2_s_den,
    rem_sharp_num := rem_sharp_num,
    rem_sharp_den := rem_sharp_den,
    rem_baseline_num := rem_baseline_num,
    rem_baseline_den := rem_baseline_den,
    degree_4_simultaneous_attainment_verified := true,
    speedup_claim_verified := (i47 >= i49)
  }, ?_, ?_, ?_⟩
  · unfold verify_sharp_peano_compactness
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, ↓reduceIte]
    rcases i64_preamble_arith with
      ⟨hpre1, hpre2, hpre3, hpre4, hpre5, hpre6, hpre7, hpre8, hpre9, hpre10,
       hpre11, hpre12, hpre13, hpre14, hpre15, hpre16, hpre17, hpre18, hpre19, hpre20,
       hpre21, hpre22, hpre23, hpre24, hpre25, hpre26⟩
    rw [hpre1, bind_tc_ok, hpre2, bind_tc_ok, hpre3, bind_tc_ok, hpre4, bind_tc_ok,
      hpre5, bind_tc_ok, hpre6, bind_tc_ok, hpre7, bind_tc_ok, hpre8, bind_tc_ok,
      hpre9, bind_tc_ok, hpre10, bind_tc_ok, hpre11, bind_tc_ok, hpre12, bind_tc_ok,
      hpre13, bind_tc_ok, hpre14, bind_tc_ok, hpre15, bind_tc_ok, hpre16, bind_tc_ok,
      hpre17, bind_tc_ok, hpre18, bind_tc_ok, hpre19, bind_tc_ok, hpre20, bind_tc_ok,
      hpre21, bind_tc_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hpre22, bind_tc_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hpre23, bind_tc_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [abs_u64_neg1, bind_tc_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hpre24, bind_tc_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [abs_u64_neg10, bind_tc_ok, hpre25, bind_tc_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hpre26, bind_tc_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [show lift (UScalar.cast .U128 params.m_num) = ok mn from rfl, bind_tc_ok,
      show lift (UScalar.cast .U128 params.m_den) = ok md from rfl, bind_tc_ok,
      show lift (UScalar.cast .U128 params.delta_num) = ok dn from rfl, bind_tc_ok,
      show lift (UScalar.cast .U128 params.delta_den) = ok dd from rfl, bind_tc_ok,
      hi25, bind_tc_ok, hb1sn, bind_tc_ok, hb1sd, bind_tc_ok, he2sn, bind_tc_ok, he2sd, bind_tc_ok,
      hop1s, bind_tc_ok, hi26, bind_tc_ok, hi27, bind_tc_ok, hf1s, bind_tc_ok,
      hi28, bind_tc_ok, hi29, bind_tc_ok, hf2s, bind_tc_ok, he2sc, bind_tc_ok,
      hi30, bind_tc_ok, hi31, bind_tc_ok, hi32, bind_tc_ok, hlms, bind_tc_ok,
      hi33, bind_tc_ok, hb1sd3, bind_tc_ok, hrsn, bind_tc_ok, hrsd, bind_tc_ok,
      hi34, bind_tc_ok, hi35, bind_tc_ok, hb1rn, bind_tc_ok, hb1rd, bind_tc_ok,
      hi36, bind_tc_ok, hi37, bind_tc_ok, he2rn, bind_tc_ok, hop1r, bind_tc_ok,
      hi38, bind_tc_ok, hi39, bind_tc_ok, hf1r, bind_tc_ok, hi40, bind_tc_ok,
      hi41, bind_tc_ok, hf2r, bind_tc_ok, he2rc, bind_tc_ok, hi42, bind_tc_ok,
      hi43, bind_tc_ok, hi44, bind_tc_ok, hlmr, bind_tc_ok, hrrn, bind_tc_ok,
      hrrd, bind_tc_ok, hi45, bind_tc_ok, if_neg hnot_le,
      show lift (UScalar.cast .U128 params.min_speedup_den) = ok sd from rfl, bind_tc_ok,
      hi47, bind_tc_ok,
      show lift (UScalar.cast .U128 params.min_speedup_num) = ok sn from rfl, bind_tc_ok,
      hi49, bind_tc_ok]
  · refine ⟨by rw [vb1sd, hmd_v]; omega, by rw [ve2sd, hmd_v]; omega, ?_, ?_⟩
    · rw [vrsd]; exact Nat.mul_pos hb1sd3_pos_nat (by omega)
    · rw [vrrd, vrsd]; exact Nat.mul_pos (by decide) (Nat.mul_pos hb1sd3_pos_nat (by omega))
  · dsimp only
    have hrem_s : (rem_sharp_num.val : ℝ) / (rem_sharp_den.val : ℝ) =
        delta * lipschitzFromCeilings (6 + M / 120) (12 + M / 10) := by
      have h1 : (rem_sharp_num.val : ℝ) = (lm_s_num.val : ℝ) * (params.delta_num.val : ℝ) := by
        rw [vrsn, Nat.cast_mul, hdn_v]
      have h2 : (rem_sharp_den.val : ℝ) = (b1_s_den3.val : ℝ) * (params.delta_den.val : ℝ) := by
        rw [vrsd, Nat.cast_mul, hdd_v]
      rw [h1, h2, ← hlms_eq]; simp only [delta]; field_simp [hb1sd3_pos.ne', hdd_pos.ne']
    have hrem_r : (rem_baseline_num.val : ℝ) / (rem_baseline_den.val : ℝ) =
        delta * lipschitzFromCeilings (6 + 19 * M / 480) (12 + 13 * M / 80) := by
      have h1 : (rem_baseline_num.val : ℝ) = (lm_r_num.val : ℝ) * (params.delta_num.val : ℝ) := by
        rw [vrrn, Nat.cast_mul, hdn_v]
      have h2 : (rem_baseline_den.val : ℝ) = 64 * ((b1_s_den3.val : ℝ) * (params.delta_den.val : ℝ)) := by
        have hnat : rem_baseline_den.val = 64 * (b1_s_den3.val * params.delta_den.val) := by
          rw [vrrd, vrsd, hdd_v]
        exact_mod_cast hnat
      rw [h1, h2, ← hlmr_eq]; simp only [delta]; field_simp [hb1sd3_pos.ne', hdd_pos.ne']
    refine ⟨hb1s_eq, he2s_eq, hrem_s, hrem_r, ?_, rfl, ?_⟩
    · rw [hrem_s, hrem_r]
      exact mul_lt_mul_of_pos_left hstrict_real hdelta_pos
    · simp only [decide_eq_true_eq]
      have hsd_pos : (0 : ℝ) < (params.min_speedup_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.min_speedup_den.val)
      have hi47_r : (i47.val : ℝ) = (lm_r_num.val : ℝ) * (params.min_speedup_den.val : ℝ) := by
        rw [vi47, Nat.cast_mul, hsd_v]
      have hi49_r : (i49.val : ℝ) = 64 * (lm_s_num.val : ℝ) * (params.min_speedup_num.val : ℝ) := by
        have hnat : i49.val = 64 * lm_s_num.val * params.min_speedup_num.val := by
          rw [vi49, vi45, hsn_v]
        exact_mod_cast hnat
      have hrem_s' : (rem_sharp_num.val : ℝ) / (rem_sharp_den.val : ℝ) =
          (lm_s_num.val : ℝ) * (params.delta_num.val : ℝ) / ((b1_s_den3.val : ℝ) * (params.delta_den.val : ℝ)) := by
        rw [vrsn, vrsd, Nat.cast_mul, Nat.cast_mul, hdn_v, hdd_v]
      have hrem_r' : (rem_baseline_num.val : ℝ) / (rem_baseline_den.val : ℝ) =
          (lm_r_num.val : ℝ) * (params.delta_num.val : ℝ) / (64 * (b1_s_den3.val : ℝ) * (params.delta_den.val : ℝ)) := by
        have hnat : rem_baseline_den.val = 64 * b1_s_den3.val * params.delta_den.val := by
          rw [vrrd, vrsd, hdd_v]; ring
        rw [vrrn, Nat.cast_mul, hdn_v,
          show (rem_baseline_den.val : ℝ) = 64 * (b1_s_den3.val : ℝ) * (params.delta_den.val : ℝ) by exact_mod_cast hnat]
      rw [hrem_s', hrem_r', ← speedup_ratio_iff (lm_s_num.val : ℝ) (lm_r_num.val : ℝ)
        (params.delta_num.val : ℝ) (params.delta_den.val : ℝ) (params.min_speedup_num.val : ℝ)
        (params.min_speedup_den.val : ℝ) (b1_s_den3.val : ℝ) hdn_pos hdd_pos hsd_pos hb1sd3_pos,
        ← hi49_r, ← hi47_r]
      constructor
      · intro hge; exact_mod_cast (show i49.val ≤ i47.val from hge)
      · intro hle; exact (show i49.val ≤ i47.val by exact_mod_cast hle)

/-- **End-to-End Real-Analytic `W^{4,inf}` Soundness of Extracted Rust `verify_sharp_peano_compactness`**:
Whenever the extracted Rust kernel `verify_sharp_peano_compactness params` accepts (`ok (.Ok audit)`)
on any `ValidSharpPeanoParams`, EVERY centered even zero-endpoint zero-integral `W^{4,inf}`
perturbation `f` on `[0, 1/2]` (`f3 x = f3 0 + ∫_0^x u`, `IntervalIntegrable u`, `|u| ≤ M` a.e.)
obeys the exact Rust-emitted ceilings `6 + |f'(x)| ≤ b1_sharp_num / b1_sharp_den` and
`12 + |f''(x)| ≤ e2_sharp_num / e2_sharp_den` for every `x ∈ [0, 1/2]`, and the Rust-emitted
sharp remainder strictly improves on the baseline remainder. -/
theorem verify_sharp_peano_compactness_sound_for_all_W4inf_profiles
    (params : SharpPeanoCompactnessParams) (audit : SharpPeanoCompactnessAudit)
    (hdom : ValidSharpPeanoParams params)
    (hrun : verify_sharp_peano_compactness params = ok (core.result.Result.Ok audit))
    (f f1 f2 f3 u : ℝ → ℝ)
    (hf1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f (f1 x) (Set.Icc (0 : ℝ) (1 / 2)) x)
    (hf2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f1 (f2 x) (Set.Icc (0 : ℝ) (1 / 2)) x)
    (hf3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f2 (f3 x) (Set.Icc (0 : ℝ) (1 / 2)) x)
    (hf3_ac : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), f3 x = f3 0 + ∫ t in (0 : ℝ)..x, u t)
    (hu : IntervalIntegrable u MeasureTheory.volume 0 (1 / 2))
    (h10 : f1 0 = 0) (h30 : f3 0 = 0) (hfend : f (1 / 2) = 0)
    (hfint : (∫ x in (0 : ℝ)..(1 / 2), f x) = 0)
    (hub : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (1 / 2)),
      |u t| ≤ (params.m_num.val : ℝ) / (params.m_den.val : ℝ)) :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      6 + |f1 x| ≤ (audit.b1_sharp_num.val : ℝ) / (audit.b1_sharp_den.val : ℝ) ∧
      12 + |f2 x| ≤ (audit.e2_sharp_num.val : ℝ) / (audit.e2_sharp_den.val : ℝ)) ∧
    (audit.rem_sharp_num.val : ℝ) / (audit.rem_sharp_den.val : ℝ) <
      (audit.rem_baseline_num.val : ℝ) / (audit.rem_baseline_den.val : ℝ) := by
  obtain ⟨audit', hrun', _, hb1, he2, _, _, hlt, _, _⟩ :=
    verify_sharp_peano_compactness_total_and_exact params hdom
  rw [hrun] at hrun'
  injection hrun' with hok
  injection hok with haud
  subst haud
  have hM_nn : 0 ≤ (params.m_num.val : ℝ) / (params.m_den.val : ℝ) := by positivity
  have hpeano := (sharp_peano_constants_simultaneous_attainment_and_lipschitz_tightening).1
    f f1 f2 f3 u ((params.m_num.val : ℝ) / (params.m_den.val : ℝ))
    hM_nn hf1 hf2 hf3 hf3_ac hu h10 h30 hfend hfint hub
  refine ⟨?_, hlt⟩
  intro x hx
  have hx' := hpeano x hx
  rw [hb1, he2]
  exact ⟨by linarith [hx'.2.1], by linarith [hx'.2.2.1]⟩

end Mhd.GyroscopicPeanoAeneasBridge
