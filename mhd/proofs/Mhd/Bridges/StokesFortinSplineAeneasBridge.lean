import Mhd.Generated.StokesFortinSplineCert
import Mhd.Frontiers.CriticalEndpointKypStokesBoxFrontiers

/-!
# End-to-End Aeneas/Charon Refinement & Real-Analytic Soundness Bridge for Stokes Fortin & Spline Exclusions
Connects the live Charon `0.1.232` + Aeneas `daa85d7e` extracted Lean definitions in
`Mhd.Generated.StokesFortinSplineCert` (generated with zero external axioms from
`src/stokes_fortin_spline_cert/kernel/` and `src/exact_limbs.rs`) directly to real-analytic
cubic spline exclusion over `[w_lo, w_hi]`:

1. **Section 1 (`exact_limbs` Bit-Precise `U256` Semantics)**:
   - `u256_le_exact_spec`, `u256_lt_exact_spec`, and `u256_mul_u128_exact_spec` for the extracted
     `Mhd.Generated.StokesFortinSpline.exact_limbs` routines.

2. **Section 2 (Extracted `verify_spline_cubic_interval_exclusion` Unconditional Soundness)**:
   - `cubic_box_lt_one_exact_spec`: bit-precise overflow-free specification of `cubic_box_lt_one`.
   - `verify_spline_cubic_interval_exclusion_sound`: WITHOUT ANY external domain hypothesis on
     `params`, whenever the live Charon/Aeneas extracted Rust kernel
     `verify_spline_cubic_interval_exclusion params` returns `ok (core.result.Result.Ok audit)`,
     EVERY real peak height `W ∈ [w_lo_num / w_den, w_hi_num / w_den]` satisfies the strict
     cubic exclusion inequality
     `W - 2 * (lb_num / lb_den) * W ^ 3 < 1`
     (covering all four branches: interval-box, global peak `2 < 27 * lb`, monotone decreasing on
     `[w_lo, w_hi]`, and monotone increasing on `[w_lo, w_hi]`).
-/

namespace Mhd.StokesFortinSplineAeneasBridge

open Aeneas Aeneas.Std Result WP ControlFlow
open Mhd.Generated.StokesFortinSpline
open Mhd.Generated.StokesFortinSpline.stokes_fortin_spline_cert.kernel
open Mhd.Generated.StokesFortinSpline.stokes_fortin_spline_cert.kernel.conducting_box_spline_infimum

set_option autoImplicit false

/-! ## Helper Arithmetic Lemmas for Aeneas Scalars & Fixed-Length Arrays -/

private theorem u64_to_u128_val (x : U64) : (UScalar.cast .U128 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)

private theorem u128_add_exact (x y : U128) (h : x.val + y.val ≤ U128.max) :
    ∃ out : U128, x + y = ok out ∧ out.val = x.val + y.val :=
  spec_imp_exists (U128.add_spec (x := x) (y := y) h)

private theorem u128_sub_exact (x y : U128) (h : y.val ≤ x.val) :
    ∃ out : U128, x - y = ok out ∧ out.val = x.val - y.val := by
  obtain ⟨out, hrun, hval⟩ := spec_imp_exists (U128.sub_spec (x := x) (y := y) h)
  exact ⟨out, hrun, hval.1⟩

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

/-! ## Section 2: Unconditional Real-Analytic Soundness of Extracted `verify_spline_cubic_interval_exclusion` -/

/-- Pure real-algebraic soundness of all four cubic exclusion criteria on `[w_lo, w_hi]`. -/
private theorem real_cubic_exclusion_sound (w_lo w_hi lb W : ℝ)
    (hwlo : 0 < w_lo) (hW_lo : w_lo ≤ W) (hW_hi : W ≤ w_hi) (hlb : 0 < lb)
    (hcrit :
      w_hi - 2 * lb * w_lo ^ 3 < 1 ∨
      2 < 27 * lb ∨
      (1 ≤ 6 * lb * w_lo ^ 2 ∧ w_lo - 2 * lb * w_lo ^ 3 < 1) ∨
      (6 * lb * w_hi ^ 2 ≤ 1 ∧ w_hi - 2 * lb * w_hi ^ 3 < 1)) :
    W - 2 * lb * W ^ 3 < 1 := by
  have hW_pos : 0 < W := lt_of_lt_of_le hwlo hW_lo
  rcases hcrit with hbox | hglob | ⟨hdec, hlo⟩ | ⟨hinc, hhi⟩
  · have hpow : w_lo ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hwlo.le hW_lo 3
    nlinarith
  · have hfac : 4 * W ^ 3 - 27 * W + 27 = (2 * W - 3) ^ 2 * (W + 3) := by ring
    have hnn : 0 ≤ (2 * W - 3) ^ 2 * (W + 3) := by positivity
    have hW3_pos : 0 < W ^ 3 := pow_pos hW_pos 3
    have h1 : 4 * W ^ 3 < 54 * lb * W ^ 3 := by nlinarith
    linarith
  · have hdiff : (W - 2 * lb * W ^ 3) - (w_lo - 2 * lb * w_lo ^ 3) =
        (W - w_lo) * (1 - 2 * lb * (W ^ 2 + W * w_lo + w_lo ^ 2)) := by ring
    have hquad : 3 * w_lo ^ 2 ≤ W ^ 2 + W * w_lo + w_lo ^ 2 := by nlinarith
    have hslope : 1 - 2 * lb * (W ^ 2 + W * w_lo + w_lo ^ 2) ≤ 0 := by nlinarith
    have hprod : (W - w_lo) * (1 - 2 * lb * (W ^ 2 + W * w_lo + w_lo ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hslope
    linarith
  · have hdiff : (w_hi - 2 * lb * w_hi ^ 3) - (W - 2 * lb * W ^ 3) =
        (w_hi - W) * (1 - 2 * lb * (w_hi ^ 2 + w_hi * W + W ^ 2)) := by ring
    have hquad : w_hi ^ 2 + w_hi * W + W ^ 2 ≤ 3 * w_hi ^ 2 := by nlinarith
    have hslope : 0 ≤ 1 - 2 * lb * (w_hi ^ 2 + w_hi * W + W ^ 2) := by nlinarith
    have hprod : 0 ≤ (w_hi - W) * (1 - 2 * lb * (w_hi ^ 2 + w_hi * W + W ^ 2)) :=
      mul_nonneg (by linarith) hslope
    linarith

/-- Exact overflow-free specification of extracted `cubic_box_lt_one`. -/
theorem cubic_box_lt_one_exact_spec (w_lo w_hi w_den lb_num lb_den : U128)
    (hwden_pos : 1 ≤ w_den.val) (hwden_cap : w_den.val ≤ 10 ^ 9)
    (hwlo_gt : w_den.val < w_lo.val) (hwhi_ge : w_lo.val ≤ w_hi.val) (hwhi_cap : w_hi.val ≤ 10 * w_den.val)
    (hlbn_cap : lb_num.val ≤ 10 ^ 9) (hlbd_cap : lb_den.val ≤ 10 ^ 9) :
    cubic_box_lt_one w_lo w_hi w_den lb_num lb_den =
      ok (decide ((w_hi.val - w_den.val) * lb_den.val * (w_den.val * w_den.val) <
        2 * lb_num.val * w_lo.val * (w_lo.val * w_lo.val))) := by
  have hu128 : (10 ^ 36 : ℕ) ≤ U128.max := by rw [U128.max_eq]; norm_num
  have hdiff_le : w_hi.val - w_den.val ≤ 10 ^ 10 := by omega
  have hwlo_le : w_lo.val ≤ 10 ^ 10 := by omega
  obtain ⟨d, hd, vd⟩ := u128_sub_exact w_hi w_den (by omega)
  obtain ⟨lhs_a, hlhsa, vlhsa⟩ := u128_mul_exact d lb_den (by
    calc d.val * lb_den.val ≤ 10 ^ 10 * 10 ^ 9 := Nat.mul_le_mul (by omega) hlbd_cap
      _ ≤ U128.max := by omega)
  obtain ⟨lhs_b, hlhsb, vlhsb⟩ := u128_mul_exact w_den w_den (by
    calc w_den.val * w_den.val ≤ 10 ^ 9 * 10 ^ 9 := Nat.mul_le_mul hwden_cap hwden_cap
      _ ≤ U128.max := by omega)
  obtain ⟨lhs, hlhs, vlhs⟩ := u256_mul_u128_exact_spec lhs_a lhs_b
  obtain ⟨i1, hi1, vi1⟩ := u128_mul_const_exact 2#u128 2 rfl lb_num (by omega)
  obtain ⟨rhs_a, hrhsa, vrhsa⟩ := u128_mul_exact i1 w_lo (by
    calc i1.val * w_lo.val ≤ (2 * 10 ^ 9) * 10 ^ 10 := Nat.mul_le_mul (by omega) hwlo_le
      _ ≤ U128.max := by omega)
  obtain ⟨rhs_b, hrhsb, vrhsb⟩ := u128_mul_exact w_lo w_lo (by
    calc w_lo.val * w_lo.val ≤ 10 ^ 10 * 10 ^ 10 := Nat.mul_le_mul hwlo_le hwlo_le
      _ ≤ U128.max := by omega)
  obtain ⟨rhs, hrhs, vrhs⟩ := u256_mul_u128_exact_spec rhs_a rhs_b
  unfold cubic_box_lt_one
  rw [hd, bind_tc_ok, hlhsa, bind_tc_ok, hlhsb, bind_tc_ok, hlhs, bind_tc_ok,
    hi1, bind_tc_ok, hrhsa, bind_tc_ok, hrhsb, bind_tc_ok, hrhs, bind_tc_ok,
    u256_lt_exact_spec, vlhs, vrhs, vlhsa, vlhsb, vrhsa, vrhsb, vd, vi1]

private theorem cubic_box_real_of_nat (w_lo w_hi w_den lb_num lb_den : ℕ)
    (hwden : 0 < w_den) (hwhi_ge : w_den ≤ w_hi) (hlbd : 0 < lb_den)
    (hnat : (w_hi - w_den) * lb_den * (w_den * w_den) < 2 * lb_num * w_lo * (w_lo * w_lo)) :
    (w_hi : ℝ) / (w_den : ℝ) -
      2 * ((lb_num : ℝ) / (lb_den : ℝ)) * ((w_lo : ℝ) / (w_den : ℝ)) ^ 3 < 1 := by
  have hwden_r : (0 : ℝ) < (w_den : ℝ) := by exact_mod_cast hwden
  have hlbd_r : (0 : ℝ) < (lb_den : ℝ) := by exact_mod_cast hlbd
  have hreal : ((w_hi : ℝ) - (w_den : ℝ)) * (lb_den : ℝ) * ((w_den : ℝ) * (w_den : ℝ)) <
      2 * (lb_num : ℝ) * (w_lo : ℝ) * ((w_lo : ℝ) * (w_lo : ℝ)) := by
    have hcast : (((w_hi - w_den) * lb_den * (w_den * w_den) : ℕ) : ℝ) <
        ((2 * lb_num * w_lo * (w_lo * w_lo) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub hwhi_ge] at hcast
    exact hcast
  have hpos_den : 0 < (lb_den : ℝ) * (w_den : ℝ) ^ 3 := by positivity
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add']
  have hsub : (w_hi : ℝ) / (w_den : ℝ) - 1 = ((w_hi : ℝ) - (w_den : ℝ)) / (w_den : ℝ) := by
    field_simp [hwden_r.ne']
  rw [hsub]
  have hrhs : 2 * ((lb_num : ℝ) / (lb_den : ℝ)) * ((w_lo : ℝ) / (w_den : ℝ)) ^ 3 =
      (2 * (lb_num : ℝ) * (w_lo : ℝ) * ((w_lo : ℝ) * (w_lo : ℝ))) / ((lb_den : ℝ) * (w_den : ℝ) ^ 3) := by
    field_simp [hwden_r.ne', hlbd_r.ne']
  rw [hrhs, div_lt_div_iff₀ hwden_r hpos_den]
  nlinarith

/-- **End-to-End Unconditional Real-Analytic Soundness of Extracted Rust `verify_spline_cubic_interval_exclusion`**:
For EVERY `params : SplineIntervalExclusionParams` and EVERY `audit : SplineIntervalExclusionAudit`
(with NO external domain preconditions), whenever the live Charon/Aeneas extracted Rust kernel
`verify_spline_cubic_interval_exclusion params` returns `ok (core.result.Result.Ok audit)`:
1. `0 < w_den`, `w_den < w_lo_num <= w_hi_num <= 10 * w_den`, `0 < lb_num`, `0 < lb_den`; and
2. For EVERY real peak height `W ∈ [w_lo_num / w_den, w_hi_num / w_den]`:
   `W - 2 * (lb_num / lb_den) * W ^ 3 < 1`. -/
theorem verify_spline_cubic_interval_exclusion_sound
    (params : SplineIntervalExclusionParams) (audit : SplineIntervalExclusionAudit)
    (hrun : verify_spline_cubic_interval_exclusion params = ok (core.result.Result.Ok audit)) :
    (0 < params.w_den.val ∧ params.w_den.val < params.w_lo_num.val ∧
     params.w_lo_num.val ≤ params.w_hi_num.val ∧ params.w_hi_num.val ≤ 10 * params.w_den.val ∧
     0 < params.lb_num.val ∧ 0 < params.lb_den.val) ∧
    (∀ W : ℝ,
      (params.w_lo_num.val : ℝ) / (params.w_den.val : ℝ) ≤ W →
      W ≤ (params.w_hi_num.val : ℝ) / (params.w_den.val : ℝ) →
      W - 2 * ((params.lb_num.val : ℝ) / (params.lb_den.val : ℝ)) * W ^ 3 < 1) := by
  have hmax : MAX_SPLINE_INTERVAL_PARAM = 1000000000#u64 := by
    unfold MAX_SPLINE_INTERVAL_PARAM; rfl
  unfold verify_spline_cubic_interval_exclusion at hrun
  by_cases h1 : params.w_den = 0#u64
  · simp [h1] at hrun
  by_cases h2 : params.w_den > MAX_SPLINE_INTERVAL_PARAM
  · simp [h1, h2] at hrun
  by_cases h3 : params.lb_num = 0#u64
  · simp [h1, h2, h3] at hrun
  by_cases h4 : params.lb_num > MAX_SPLINE_INTERVAL_PARAM
  · simp [h1, h2, h3, h4] at hrun
  by_cases h5 : params.lb_den = 0#u64
  · simp [h1, h2, h3, h4, h5] at hrun
  by_cases h6 : params.lb_den > MAX_SPLINE_INTERVAL_PARAM
  · simp [h1, h2, h3, h4, h5, h6] at hrun
  by_cases h7 : params.w_lo_num <= params.w_den
  · simp [h1, h2, h3, h4, h5, h6, h7] at hrun
  by_cases h8 : params.w_lo_num > params.w_hi_num
  · simp [h1, h2, h3, h4, h5, h6, h7, h8] at hrun
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] at hrun
  have hwden_pos : 1 ≤ params.w_den.val := by
    by_contra h; apply h1; apply UScalar.eq_of_val_eq; change params.w_den.val = 0; omega
  have hwden_cap : params.w_den.val ≤ 10 ^ 9 := by
    rw [hmax] at h2; have : ¬ (params.w_den.val > 1000000000) := h2; omega
  have hlbn_pos : 1 ≤ params.lb_num.val := by
    by_contra h; apply h3; apply UScalar.eq_of_val_eq; change params.lb_num.val = 0; omega
  have hlbn_cap : params.lb_num.val ≤ 10 ^ 9 := by
    rw [hmax] at h4; have : ¬ (params.lb_num.val > 1000000000) := h4; omega
  have hlbd_pos : 1 ≤ params.lb_den.val := by
    by_contra h; apply h5; apply UScalar.eq_of_val_eq; change params.lb_den.val = 0; omega
  have hlbd_cap : params.lb_den.val ≤ 10 ^ 9 := by
    rw [hmax] at h6; have : ¬ (params.lb_den.val > 1000000000) := h6; omega
  have hwlo_gt : params.w_den.val < params.w_lo_num.val := by
    have : ¬ (params.w_lo_num.val ≤ params.w_den.val) := h7; omega
  have hwhi_ge : params.w_lo_num.val ≤ params.w_hi_num.val := by
    have : ¬ (params.w_lo_num.val > params.w_hi_num.val) := h8; omega
  set w_den : U128 := UScalar.cast .U128 params.w_den
  set w_lo : U128 := UScalar.cast .U128 params.w_lo_num
  set w_hi : U128 := UScalar.cast .U128 params.w_hi_num
  set lb_num : U128 := UScalar.cast .U128 params.lb_num
  set lb_den : U128 := UScalar.cast .U128 params.lb_den
  have hwd_v : w_den.val = params.w_den.val := u64_to_u128_val params.w_den
  have hwlo_v : w_lo.val = params.w_lo_num.val := u64_to_u128_val params.w_lo_num
  have hwhi_v : w_hi.val = params.w_hi_num.val := u64_to_u128_val params.w_hi_num
  have hlbn_v : lb_num.val = params.lb_num.val := u64_to_u128_val params.lb_num
  have hlbd_v : lb_den.val = params.lb_den.val := u64_to_u128_val params.lb_den
  have hu128 : (10 ^ 36 : ℕ) ≤ U128.max := by rw [U128.max_eq]; norm_num
  obtain ⟨ten_wd, hten_wd, vten_wd⟩ := u128_mul_const_exact 10#u128 10 rfl w_den (by omega)
  rw [show lift (UScalar.cast .U128 params.w_den) = ok w_den from rfl, bind_tc_ok,
    show lift (UScalar.cast .U128 params.w_lo_num) = ok w_lo from rfl, bind_tc_ok,
    show lift (UScalar.cast .U128 params.w_hi_num) = ok w_hi from rfl, bind_tc_ok,
    hten_wd, bind_tc_ok] at hrun
  by_cases h9 : w_hi > ten_wd
  · simp [h9] at hrun
  rw [if_neg h9] at hrun
  have hwhi_cap : params.w_hi_num.val ≤ 10 * params.w_den.val := by
    have : ¬ (w_hi.val > ten_wd.val) := h9; omega
  have hbox := cubic_box_lt_one_exact_spec w_lo w_hi w_den lb_num lb_den
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlo := cubic_box_lt_one_exact_spec w_lo w_lo w_den lb_num lb_den
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhi := cubic_box_lt_one_exact_spec w_hi w_hi w_den lb_num lb_den
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨i1, hi1, vi1⟩ := u128_mul_const_exact 6#u128 6 rfl lb_num (by omega)
  obtain ⟨i2, hi2, vi2⟩ := u128_mul_exact w_lo w_lo (by
    calc w_lo.val * w_lo.val ≤ 10 ^ 10 * 10 ^ 10 := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ U128.max := by omega)
  obtain ⟨s6lo, hs6lo, vs6lo⟩ := u256_mul_u128_exact_spec i1 i2
  obtain ⟨i3, hi3, vi3⟩ := u128_mul_exact w_hi w_hi (by
    calc w_hi.val * w_hi.val ≤ 10 ^ 10 * 10 ^ 10 := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ U128.max := by omega)
  obtain ⟨s6hi, hs6hi, vs6hi⟩ := u256_mul_u128_exact_spec i1 i3
  obtain ⟨i4, hi4, vi4⟩ := u128_mul_exact w_den w_den (by
    calc w_den.val * w_den.val ≤ 10 ^ 9 * 10 ^ 9 := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ U128.max := by omega)
  obtain ⟨ldw2, hldw2, vldw2⟩ := u256_mul_u128_exact_spec lb_den i4
  obtain ⟨i5, hi5, vi5⟩ := u128_mul_const_exact 2#u128 2 rfl lb_den (by omega)
  obtain ⟨i6, hi6, vi6⟩ := u128_mul_const_exact 27#u128 27 rfl lb_num (by omega)
  rw [show lift (UScalar.cast .U128 params.lb_num) = ok lb_num from rfl, bind_tc_ok,
    show lift (UScalar.cast .U128 params.lb_den) = ok lb_den from rfl, bind_tc_ok,
    hbox, bind_tc_ok, hi1, bind_tc_ok, hi2, bind_tc_ok, hs6lo, bind_tc_ok,
    hi3, bind_tc_ok, hs6hi, bind_tc_ok, hi4, bind_tc_ok, hldw2, bind_tc_ok,
    u256_lt_exact_spec, bind_tc_ok, u256_lt_exact_spec, bind_tc_ok,
    hi5, bind_tc_ok, hi6, bind_tc_ok, hlo, bind_tc_ok, hhi, bind_tc_ok] at hrun
  refine ⟨⟨by omega, hwlo_gt, hwhi_ge, hwhi_cap, by omega, by omega⟩, ?_⟩
  intro W hW_lo hW_hi
  have hwden_r : (0 : ℝ) < (params.w_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.w_den.val)
  have hwlo_r_pos : (0 : ℝ) < (params.w_lo_num.val : ℝ) / (params.w_den.val : ℝ) := by
    have : (0 : ℝ) < (params.w_lo_num.val : ℝ) := by exact_mod_cast (by omega : 0 < params.w_lo_num.val)
    exact div_pos this hwden_r
  have hlb_r_pos : (0 : ℝ) < (params.lb_num.val : ℝ) / (params.lb_den.val : ℝ) := by
    have h1' : (0 : ℝ) < (params.lb_num.val : ℝ) := by exact_mod_cast (by omega : 0 < params.lb_num.val)
    have h2' : (0 : ℝ) < (params.lb_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.lb_den.val)
    exact div_pos h1' h2'
  apply real_cubic_exclusion_sound
    ((params.w_lo_num.val : ℝ) / (params.w_den.val : ℝ))
    ((params.w_hi_num.val : ℝ) / (params.w_den.val : ℝ))
    ((params.lb_num.val : ℝ) / (params.lb_den.val : ℝ))
    W hwlo_r_pos hW_lo hW_hi hlb_r_pos
  -- Extract which of the 4 criteria succeeded from hrun:
  by_cases hcbox :
      (w_hi.val - w_den.val) * lb_den.val * (w_den.val * w_den.val) <
        2 * lb_num.val * w_lo.val * (w_lo.val * w_lo.val)
  · left
    rw [hwd_v, hwlo_v, hwhi_v, hlbn_v, hlbd_v] at hcbox
    exact cubic_box_real_of_nat params.w_lo_num.val params.w_hi_num.val params.w_den.val
      params.lb_num.val params.lb_den.val (by omega) (by omega) (by omega) hcbox
  · by_cases hglob : i5 < i6
    · right; left
      have hnat : 2 * params.lb_den.val < 27 * params.lb_num.val := by
        have : i5.val < i6.val := hglob; omega
      have hreal : 2 * (params.lb_den.val : ℝ) < 27 * (params.lb_num.val : ℝ) := by exact_mod_cast hnat
      have hlbd_r : (0 : ℝ) < (params.lb_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.lb_den.val)
      rw [mul_div_assoc', lt_div_iff₀ hlbd_r]; linarith
    · simp only [if_neg hglob] at hrun
      by_cases hdec_flag : u256Val s6lo < u256Val ldw2
      · by_cases hinc_flag : u256Val ldw2 < u256Val s6hi
        · simp [hcbox, hdec_flag, hinc_flag] at hrun
        · by_cases hchi :
              (w_hi.val - w_den.val) * lb_den.val * (w_den.val * w_den.val) <
                2 * lb_num.val * w_hi.val * (w_hi.val * w_hi.val)
          · right; right; right
            refine ⟨?_, ?_⟩
            · have hnat : 6 * params.lb_num.val * (params.w_hi_num.val * params.w_hi_num.val) ≤
                  params.lb_den.val * (params.w_den.val * params.w_den.val) := by
                have : ¬ (u256Val ldw2 < u256Val s6hi) := hinc_flag
                rw [vldw2, vs6hi, vi4, vi1, vi3, hwd_v, hwhi_v, hlbn_v, hlbd_v] at this
                omega
              have hreal : 6 * (params.lb_num.val : ℝ) * ((params.w_hi_num.val : ℝ) * (params.w_hi_num.val : ℝ)) ≤
                  (params.lb_den.val : ℝ) * ((params.w_den.val : ℝ) * (params.w_den.val : ℝ)) := by
                exact_mod_cast hnat
              have hlbd_r : (0 : ℝ) < (params.lb_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.lb_den.val)
              have hpos : 0 < (params.lb_den.val : ℝ) * (params.w_den.val : ℝ) ^ 2 := by positivity
              have heq : 6 * ((params.lb_num.val : ℝ) / (params.lb_den.val : ℝ)) *
                  ((params.w_hi_num.val : ℝ) / (params.w_den.val : ℝ)) ^ 2 =
                  (6 * (params.lb_num.val : ℝ) * ((params.w_hi_num.val : ℝ) * (params.w_hi_num.val : ℝ))) /
                    ((params.lb_den.val : ℝ) * (params.w_den.val : ℝ) ^ 2) := by
                field_simp [hlbd_r.ne', hwden_r.ne']
              rw [heq, div_le_one hpos]; nlinarith
            · rw [hwd_v, hwhi_v, hlbn_v, hlbd_v] at hchi
              exact cubic_box_real_of_nat params.w_hi_num.val params.w_hi_num.val params.w_den.val
                params.lb_num.val params.lb_den.val (by omega) (by omega) (by omega) hchi
          · simp [hcbox, hdec_flag, hinc_flag, hchi] at hrun
      · by_cases hclo :
            (w_lo.val - w_den.val) * lb_den.val * (w_den.val * w_den.val) <
              2 * lb_num.val * w_lo.val * (w_lo.val * w_lo.val)
        · right; right; left
          refine ⟨?_, ?_⟩
          · have hnat : params.lb_den.val * (params.w_den.val * params.w_den.val) ≤
                6 * params.lb_num.val * (params.w_lo_num.val * params.w_lo_num.val) := by
              have : ¬ (u256Val s6lo < u256Val ldw2) := hdec_flag
              rw [vs6lo, vldw2, vi1, vi2, vi4, hwd_v, hwlo_v, hlbn_v, hlbd_v] at this
              omega
            have hreal : (params.lb_den.val : ℝ) * ((params.w_den.val : ℝ) * (params.w_den.val : ℝ)) ≤
                6 * (params.lb_num.val : ℝ) * ((params.w_lo_num.val : ℝ) * (params.w_lo_num.val : ℝ)) := by
              exact_mod_cast hnat
            have hlbd_r : (0 : ℝ) < (params.lb_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.lb_den.val)
            have hpos : 0 < (params.lb_den.val : ℝ) * (params.w_den.val : ℝ) ^ 2 := by positivity
            have heq : 6 * ((params.lb_num.val : ℝ) / (params.lb_den.val : ℝ)) *
                ((params.w_lo_num.val : ℝ) / (params.w_den.val : ℝ)) ^ 2 =
                (6 * (params.lb_num.val : ℝ) * ((params.w_lo_num.val : ℝ) * (params.w_lo_num.val : ℝ))) /
                  ((params.lb_den.val : ℝ) * (params.w_den.val : ℝ) ^ 2) := by
              field_simp [hlbd_r.ne', hwden_r.ne']
            rw [heq, one_le_div hpos]; nlinarith
          · rw [hwd_v, hwlo_v, hlbn_v, hlbd_v] at hclo
            exact cubic_box_real_of_nat params.w_lo_num.val params.w_lo_num.val params.w_den.val
              params.lb_num.val params.lb_den.val (by omega) (by omega) (by omega) hclo
        · by_cases hinc_flag : u256Val ldw2 < u256Val s6hi
          · simp [hcbox, hdec_flag, hclo, hinc_flag] at hrun
          · by_cases hchi :
                (w_hi.val - w_den.val) * lb_den.val * (w_den.val * w_den.val) <
                  2 * lb_num.val * w_hi.val * (w_hi.val * w_hi.val)
            · right; right; right
              refine ⟨?_, ?_⟩
              · have hnat : 6 * params.lb_num.val * (params.w_hi_num.val * params.w_hi_num.val) ≤
                    params.lb_den.val * (params.w_den.val * params.w_den.val) := by
                  have : ¬ (u256Val ldw2 < u256Val s6hi) := hinc_flag
                  rw [vldw2, vs6hi, vi4, vi1, vi3, hwd_v, hwhi_v, hlbn_v, hlbd_v] at this
                  omega
                have hreal : 6 * (params.lb_num.val : ℝ) * ((params.w_hi_num.val : ℝ) * (params.w_hi_num.val : ℝ)) ≤
                    (params.lb_den.val : ℝ) * ((params.w_den.val : ℝ) * (params.w_den.val : ℝ)) := by
                  exact_mod_cast hnat
                have hlbd_r : (0 : ℝ) < (params.lb_den.val : ℝ) := by exact_mod_cast (by omega : 0 < params.lb_den.val)
                have hpos : 0 < (params.lb_den.val : ℝ) * (params.w_den.val : ℝ) ^ 2 := by positivity
                have heq : 6 * ((params.lb_num.val : ℝ) / (params.lb_den.val : ℝ)) *
                    ((params.w_hi_num.val : ℝ) / (params.w_den.val : ℝ)) ^ 2 =
                    (6 * (params.lb_num.val : ℝ) * ((params.w_hi_num.val : ℝ) * (params.w_hi_num.val : ℝ))) /
                      ((params.lb_den.val : ℝ) * (params.w_den.val : ℝ) ^ 2) := by
                  field_simp [hlbd_r.ne', hwden_r.ne']
                rw [heq, div_le_one hpos]; nlinarith
              · rw [hwd_v, hwhi_v, hlbn_v, hlbd_v] at hchi
                exact cubic_box_real_of_nat params.w_hi_num.val params.w_hi_num.val params.w_den.val
                  params.lb_num.val params.lb_den.val (by omega) (by omega) (by omega) hchi
            · simp [hcbox, hdec_flag, hclo, hinc_flag, hchi] at hrun

end Mhd.StokesFortinSplineAeneasBridge
