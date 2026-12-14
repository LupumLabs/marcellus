import Mhd.Generated.PeriodicSteinKypTw2Cert
import Mhd.Frontiers.PeriodicSteinKypTw2AndBoxSplineFrontiers

/-!
# End-to-End Aeneas/Charon Refinement & Real-Analytic Soundness Bridge for Periodic Stein, Finite-Band KYP, Treewidth-2, Stokes Thin-Layer, and Conducting-Box Verifiers

Connects the live Charon `0.1.232` (`nightly-2026-06-01`) + Aeneas `daa85d7e` extracted Lean
definitions in `Mhd.Generated.PeriodicSteinKypTw2Cert` (generated with zero external axioms and
zero opaque functions for five `#![no_std]` kernel entry points:
`verify_finite_w_crossing_impossibility_dual`, `verify_shock_descriptor_and_sonic`,
`verify_stokes_thin_layer_dichotomy`, `verify_spline_nonconvexity_and_repair`, and
`verify_treewidth2_total_collapse_d4`, together with `exact_limbs`) to the real-analytic theorems
in `Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers`:

1. **Section 1 (`exact_limbs` Bit-Precise `U256` Semantics)**:
   - `u256_le_exact_spec`, `u256_lt_exact_spec`, `u256_add_exact_spec`, `u256_mul_u64_exact_spec`,
     and `u256_mul_u128_exact_spec`.

2. **Section 2 (Extracted `verify_finite_w_crossing_impossibility_dual` Unconditional Soundness)**:
   - Whenever the live-extracted Rust kernel returns `ok (core.result.Result.Ok audit)`, WITHOUT ANY
     external hypothesis on `params`, the rational frequency `W = w_num / w_den` satisfies:
     - `0 < W`, exact branch polynomial positivity (`2368 W^4 + 1045 W^2 < 3800` on `W ≤ 1` or
       `1637440 W^2 + 18375 < 25952256 W^6 + 17326080 W^4` on `W > 1`),
     - For EVERY real `(c1, c2, g)`, the two Schur KYP blocks `K(W)` and `K((7/5) W)` at `t = 4/3`
       CANNOT both be positive semidefinite (`kyp_all_finite_W_impossibility_at_seven_fifths`), and
     - There exists a strict positive margin `δ > 0` such that for ALL `t ≤ 4/3 + δ` (including
       `t ≤ 1`) and EVERY real `(c1, c2, g)`, the full `6 × 6` gyroscopic KYP blocks at `W` and
       `(7/5) W` CANNOT both be PSD (`full_kyp6_all_finite_W_strict_gap_above_four_thirds`).

3. **Section 3 (Extracted `verify_stokes_thin_layer_dichotomy` Soundness)**:
   - Without external hypotheses on `params`, whenever `verify_stokes_thin_layer_dichotomy` returns
     `ok (Result.Ok audit)`:
     - If `audit.twostage_target_met = true`, then the strict `(T2-G2)` two-stage Fortin inequality
       `((1 + C_b) * C_0)^2 + C_b^2 < target_glob^2` holds (via exact `U256` limb semantics; `Ok`
       with `twostage_target_met = false` does not enforce strict inequality),
     - If `audit.lmax_mk_sylvester_positive = true`, then `lmax_mk • thinLayerM1 - thinLayerK1` is strictly
       positive definite on the named `3 × 3` frontier matrices, and
     - If `audit.conforming_q4_q2_uniform_one_eighteenth_verified = true`, then `lmax_mk_sylvester_positive = true`,
       the uniform ceiling `4 * (25/9) * (1 + lmax_mk / 6) + 4 * (16/3)^2 < 18^2` holds, and the
       concrete conforming 2-cell `Q_4 / Q_2^{disc}` uniform physical inf-sup guarantee
       `β_h ≥ 1/18` holds (`conforming_q4_q2_uniform_infsup_one_eighteenth`).

4. **Section 4 (Extracted `verify_spline_nonconvexity_and_repair` Soundness)**:
   - Unconditional canonical Flow-2 witness bounds (`625/64 ≤ cap_p/d_nc`, `805/64 ≤ cap_m/d_nc`,
     `mid_val/d_nc ≤ 45/4`), exact lower-bound rational gap identity
     `(cap_p + cap_m) / (2 d_nc) + double_gap_num / (2 d_nc) = mid_val / d_nc` with
     `0 < double_gap_num / (2 d_nc) ≤ 5/64`, direct composition with
     `flow2_exact_nonconvexity_five_sixty_fourths` proving that `double_gap_num / (2 d_nc)`
     lower-bounds the actual `flow2Observable` midpoint non-convexity gap of the canonical
     admissible Flow-2 masks `(w_+, w_-, w_0)`, and conditional strict bracket arithmetic
     `10 < lo_num / lo_den ≤ 10583/1000 < 1323/125 ≤ hi_num / hi_den` whenever
     `bracket_above_ten_strict = true`.

The remaining two extracted kernels (`verify_shock_descriptor_and_sonic` and
`verify_treewidth2_total_collapse_d4`) are translated cleanly with zero opaque functions in
`Mhd.Generated.PeriodicSteinKypTw2Cert`. Dedicated Aeneas refinement bridges for those two entry
points remain future follow-up work: for `verify_shock_descriptor_and_sonic`, the companion
real-analytic descriptor/sonic theorems are proved in `Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers`; for
`verify_treewidth2_total_collapse_d4`, `spd_missing_edge_lyapunov_infeasibility` in
`Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers` covers the canonical matrix `tw2W4` with cutoff `24`, while
machine-checked soundness for general caller-supplied unimodular matrices `W_4` remains open.
The two multi-loop kernels in `periodic_stein_kyp_tw2_cert::kernel`
(`verify_periodic_transient_stein` and `verify_asymmetric_kyp_band_and_impossibility`) are
intentionally excluded from this extraction slice pending helper decomposition and remain verified
by Rust tests and `Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers`.
-/

namespace Mhd.PeriodicSteinKypTw2AeneasBridge

open Aeneas Aeneas.Std Result WP ControlFlow
open Mhd.Generated.PeriodicSteinKypTw2
open Mhd.Generated.PeriodicSteinKypTw2.periodic_stein_kyp_tw2_cert.kernel
open Mhd.Generated.PeriodicSteinKypTw2.periodic_stein_kyp_tw2_cert.kernel.asymmetric_kyp_psd
open Mhd.Generated.PeriodicSteinKypTw2.periodic_stein_kyp_tw2_cert.kernel.descriptor_stokes_nonconvex

set_option autoImplicit false

/-! ## Helper Arithmetic Lemmas for Aeneas Scalars & Fixed-Length Arrays -/

private theorem u64_to_u128_val (x : U64) : (UScalar.cast .U128 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)

private theorem u64_to_i128_val (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have h : x.val < 2 ^ 127 := by
    have hx := x.hmax
    change x.val < 2 ^ 64 at hx
    omega
  simp only [UScalar.hcast, IScalar.val, UScalar.val, IScalarTy.numBits, UScalarTy.numBits]
  have hbv : x.bv.toNat < 2 ^ 127 := h
  rw [BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.setWidth 128 x.bv).toNat = x.bv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  simp only [show 2 * x.bv.toNat < 2 ^ 128 by omega, ↓reduceIte]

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

private theorem u128_val_cast_u64 (z : U128) : (UScalar.cast .U64 z).val = z.val % 2 ^ 64 := by
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits]
  simp [BitVec.toNat_setWidth]

private theorem u128_shr64_exact (z : U128) :
    ∃ hi : U128, z >>> 64#i32 = ok hi ∧ hi.val = z.val / 2 ^ 64 := by
  have hspec := UScalar.ShiftRight_IScalar_spec (x := z) (y := 64#i32) (by decide) (by decide)
  obtain ⟨hi, hrun, hval⟩ := spec_imp_exists hspec
  refine ⟨hi, hrun, ?_⟩
  simpa [Nat.shiftRight_eq_div_pow] using hval.1

private theorem i128_add_exact (x y : I128) (hlo : I128.min ≤ x.val + y.val)
    (hhi : x.val + y.val ≤ I128.max) :
    ∃ out : I128, x + y = ok out ∧ out.val = x.val + y.val :=
  spec_imp_exists (I128.add_spec (x := x) (y := y) hlo hhi)

private theorem i128_sub_exact (x y : I128) (hlo : I128.min ≤ x.val - y.val)
    (hhi : x.val - y.val ≤ I128.max) :
    ∃ out : I128, x - y = ok out ∧ out.val = x.val - y.val :=
  spec_imp_exists (I128.sub_spec (x := x) (y := y) hlo hhi)

private theorem i128_mul_exact (x y : I128) (hlo : I128.min ≤ x.val * y.val)
    (hhi : x.val * y.val ≤ I128.max) :
    ∃ out : I128, x * y = ok out ∧ out.val = x.val * y.val :=
  spec_imp_exists (I128.mul_spec (x := x) (y := y) hlo hhi)

private theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := x.hmax

private theorem usize_max_ge_4 : 4 ≤ Usize.max := by
  have h := Usize.cMax_bound.1
  change 4294967295 ≤ Usize.max at h
  omega

private theorem u128_max_val : U128.max = 2 ^ 128 - 1 := by
  rw [U128.max_eq]; norm_num

private theorem i128_bounds : I128.min = -(2 ^ 127) ∧ I128.max = 2 ^ 127 - 1 := by
  constructor
  · rw [I128.min_eq]; norm_num
  · rw [I128.max_eq]; norm_num

private theorem nat_mul_le_u128_max {x y M N : ℕ} (hx : x ≤ M) (hy : y ≤ N)
    (hMN : M * N ≤ 2 ^ 128 - 1) : x * y ≤ U128.max := by
  rw [u128_max_val]
  exact le_trans (Nat.mul_le_mul hx hy) hMN

private theorem int_mul_in_i128 {x y B : ℤ}
    (hx1 : -B ≤ x) (hx2 : x ≤ B) (hy1 : -B ≤ y) (hy2 : y ≤ B)
    (hB : B * B ≤ 2 ^ 126) : I128.min ≤ x * y ∧ x * y ≤ I128.max := by
  have ⟨himin, himax⟩ := i128_bounds
  have h1 : -(B * B) ≤ x * y := by nlinarith
  have h2 : x * y ≤ B * B := by nlinarith
  have hpow : (2 : ℤ) ^ 126 ≤ 2 ^ 127 - 1 := by norm_num
  constructor <;> linarith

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

private theorem u256Val_lt (a : Array U64 4#usize) : u256Val a < 2 ^ 256 := by
  have h0 := u64_val_lt (limb4 a 0)
  have h1 := u64_val_lt (limb4 a 1)
  have h2 := u64_val_lt (limb4 a 2)
  have h3 := u64_val_lt (limb4 a 3)
  unfold u256Val
  omega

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

/-- Prefix value of the first `i` limbs of a 4-limb `U256`. -/
private def u256Prefix (a : Array U64 4#usize) (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i = 1 then (limb4 a 0).val
  else if i = 2 then (limb4 a 0).val + 2 ^ 64 * (limb4 a 1).val
  else if i = 3 then (limb4 a 0).val + 2 ^ 64 * (limb4 a 1).val + 2 ^ 128 * (limb4 a 2).val
  else u256Val a

/-- Exact specification of extracted `exact_limbs.u256_add`: always succeeds and returns `some out`
if and only if `u256Val a + u256Val b < 2^256`, with `u256Val out = u256Val a + u256Val b`. -/
theorem u256_add_exact_spec (a b : Array U64 4#usize) :
    ∃ res : Option (Array U64 4#usize),
      exact_limbs.u256_add a b = ok res ∧
      ((∃ out, res = some out) ↔ u256Val a + u256Val b < 2 ^ 256) ∧
      (∀ out, res = some out → u256Val out = u256Val a + u256Val b) := by
  have hu128 := u128_max_val
  let Inv : (Array U64 4#usize × U128 × Usize) → Prop := fun st =>
    st.2.2.val ≤ 4 ∧
    st.2.1.val ≤ 1 ∧
    (∀ k, st.2.2.val ≤ k → k < 4 → (limb4 st.1 k).val = 0) ∧
    u256Val st.1 + 2 ^ (64 * st.2.2.val) * st.2.1.val =
      u256Prefix a st.2.2.val + u256Prefix b st.2.2.val
  have hloop :
      exact_limbs.u256_add_loop a b (Array.repeat 4#usize 0#u64) 0#u128 0#usize ⦃
        fun res =>
          u256Val res.1 + 2 ^ 256 * res.2.val = u256Val a + u256Val b ⦄ := by
    change loop (fun (out1, carry1, i1) =>
      exact_limbs.u256_add_loop.body a b out1 carry1 i1)
      (Array.repeat 4#usize 0#u64, 0#u128, 0#usize) ⦃ _ ⦄
    apply loop.spec_decr_nat (fun st => 4 - st.2.2.val) Inv
    · rintro ⟨out1, carry1, i1⟩ ⟨hi4, hcarry1, hzero, hval⟩
      dsimp only at hi4 hcarry1 hzero hval
      unfold exact_limbs.u256_add_loop.body
      by_cases hilt : i1 < 4#usize
      · have hi_lt4 : i1.val < 4 := by simpa [show (4#usize : Usize).val = 4 from rfl] using hilt
        have hra := array4_read a i1 hi_lt4
        have hrb := array4_read b i1 hi_lt4
        have ha_lt := u64_val_lt (limb4 a i1.val)
        have hb_lt := u64_val_lt (limb4 b i1.val)
        obtain ⟨s1, hs1, vs1⟩ := u128_add_exact (UScalar.cast .U128 (limb4 a i1.val))
          (UScalar.cast .U128 (limb4 b i1.val)) (by rw [u64_to_u128_val, u64_to_u128_val, hu128]; omega)
        have vs1' : s1.val = (limb4 a i1.val).val + (limb4 b i1.val).val := by
          simpa [u64_to_u128_val] using vs1
        obtain ⟨sum, hsum, vsum⟩ := u128_add_exact s1 carry1 (by rw [vs1', hu128]; omega)
        have vsum' : sum.val = (limb4 a i1.val).val + (limb4 b i1.val).val + carry1.val := by omega
        obtain ⟨out2, hupd, hlimbs⟩ := array4_write out1 i1 (UScalar.cast .U64 sum) hi_lt4
        obtain ⟨carry2, hshr, vcarry2⟩ := u128_shr64_exact sum
        have husize4 := usize_max_ge_4
        obtain ⟨i2, hinext, vi2⟩ := spec_imp_exists (Usize.add_spec (x := i1) (y := 1#usize)
          (by change i1.val + 1 ≤ Usize.max; omega))
        have vi2' : i2.val = i1.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using vi2
        simp only [hilt, ↓reduceIte, hra, hrb, lift, bind_tc_ok, hs1, hsum, hupd, hshr, hinext, spec_ok]
        have hcarry2_le : carry2.val ≤ 1 := by rw [vcarry2]; omega
        have hdivmod : (UScalar.cast .U64 sum).val + 2 ^ 64 * carry2.val = sum.val := by
          rw [u128_val_cast_u64, vcarry2]; omega
        have hzero2 : ∀ k, i2.val ≤ k → k < 4 → (limb4 out2 k).val = 0 := by
          intro k hk1 hk4
          rw [hlimbs k hk4]
          have hne : k ≠ i1.val := by omega
          simp [hne, hzero k (by omega) hk4]
        have hval2 :
            u256Val out2 + 2 ^ (64 * i2.val) * carry2.val =
              u256Prefix a i2.val + u256Prefix b i2.val := by
          have hL0 := hlimbs 0 (by omega)
          have hL1 := hlimbs 1 (by omega)
          have hL2 := hlimbs 2 (by omega)
          have hL3 := hlimbs 3 (by omega)
          have hz_i := hzero i1.val le_rfl hi_lt4
          have hcases : i1.val = 0 ∨ i1.val = 1 ∨ i1.val = 2 ∨ i1.val = 3 := by omega
          rcases hcases with h0 | h1 | h2 | h3
          · rw [h0] at hL0 hL1 hL2 hL3 hz_i hval vsum'; rw [vi2', h0]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h0z : (limb4 out1 0).val = 0 := hz_i
            omega
          · rw [h1] at hL0 hL1 hL2 hL3 hz_i hval vsum'; rw [vi2', h1]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, one_ne_zero, ↓reduceIte, Nat.reduceAdd,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h1z : (limb4 out1 1).val = 0 := hz_i
            omega
          · rw [h2] at hL0 hL1 hL2 hL3 hz_i hval vsum'; rw [vi2', h2]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, ↓reduceIte, Nat.reduceAdd,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h2z : (limb4 out1 2).val = 0 := hz_i
            omega
          · rw [h3] at hL0 hL1 hL2 hL3 hz_i hval vsum'; rw [vi2', h3]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, ↓reduceIte, Nat.reduceAdd,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h3z : (limb4 out1 3).val = 0 := hz_i
            omega
        dsimp only [Inv]
        exact ⟨⟨by omega, hcarry2_le, hzero2, hval2⟩, by omega⟩
      · simp only [hilt, ↓reduceIte, spec_ok]
        have hi_eq4 : i1.val = 4 := by
          have : ¬ (i1.val < 4) := by simpa [show (4#usize : Usize).val = 4 from rfl] using hilt
          omega
        rw [hi_eq4] at hval
        simpa [u256Prefix] using hval
    · refine ⟨by change 0 ≤ 4; omega, by change 0 ≤ 1; omega, ?_, ?_⟩
      · intro k _ hk4
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      · unfold u256Val u256Prefix; simp; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨out1, carry⟩, hrun, hval⟩ := spec_imp_exists hloop
  dsimp only at hval
  have hout1_lt := u256Val_lt out1
  by_cases hc : carry = 0#u128
  · have hc0 : carry.val = 0 := by rw [hc]; rfl
    have hsum_eq : u256Val out1 = u256Val a + u256Val b := by rw [hc0] at hval; omega
    refine ⟨some out1, ?_, ?_, ?_⟩
    · simp only [exact_limbs.u256_add, hrun, bind_tc_ok, hc]; rfl
    · exact ⟨fun _ => by omega, fun _ => ⟨out1, rfl⟩⟩
    · intro out hout; cases hout; exact hsum_eq
  · have hc_pos : 0 < carry.val := by
      by_contra h
      have h0 : carry.val = (0#u128 : U128).val := by
        change carry.val = 0; omega
      exact hc (UScalar.eq_of_val_eq h0)
    refine ⟨none, ?_, ?_, ?_⟩
    · simp only [exact_limbs.u256_add, hrun, bind_tc_ok]
      simp
      intro h0
      exact hc (UScalar.eq_of_val_eq h0)
    · constructor
      · rintro ⟨_, h⟩; cases h
      · intro hlt; omega
    · intro out h; cases h

/-- Exact specification of extracted `exact_limbs.u256_mul_u64`: always succeeds and returns
`some out` if and only if `u256Val a * b.val < 2^256`, with `u256Val out = u256Val a * b.val`. -/
theorem u256_mul_u64_exact_spec (a : Array U64 4#usize) (b : U64) :
    ∃ res : Option (Array U64 4#usize),
      exact_limbs.u256_mul_u64 a b = ok res ∧
      ((∃ out, res = some out) ↔ u256Val a * b.val < 2 ^ 256) ∧
      (∀ out, res = some out → u256Val out = u256Val a * b.val) := by
  have hu128 := u128_max_val
  have hb_lt := u64_val_lt b
  let Inv : (Array U64 4#usize × U128 × Usize) → Prop := fun st =>
    st.2.2.val ≤ 4 ∧
    st.2.1.val < 2 ^ 64 ∧
    (∀ k, st.2.2.val ≤ k → k < 4 → (limb4 st.1 k).val = 0) ∧
    u256Val st.1 + 2 ^ (64 * st.2.2.val) * st.2.1.val = u256Prefix a st.2.2.val * b.val
  have hloop :
      exact_limbs.u256_mul_u64_loop a b (Array.repeat 4#usize 0#u64) 0#u128 0#usize ⦃
        fun res =>
          u256Val res.1 + 2 ^ 256 * res.2.val = u256Val a * b.val ⦄ := by
    change loop (fun (out1, carry1, i1) =>
      exact_limbs.u256_mul_u64_loop.body a b out1 carry1 i1)
      (Array.repeat 4#usize 0#u64, 0#u128, 0#usize) ⦃ _ ⦄
    apply loop.spec_decr_nat (fun st => 4 - st.2.2.val) Inv
    · rintro ⟨out1, carry1, i1⟩ ⟨hi4, hcarry1, hzero, hval⟩
      dsimp only at hi4 hcarry1 hzero hval
      unfold exact_limbs.u256_mul_u64_loop.body
      by_cases hilt : i1 < 4#usize
      · have hi_lt4 : i1.val < 4 := by simpa [show (4#usize : Usize).val = 4 from rfl] using hilt
        have hra := array4_read a i1 hi_lt4
        have ha_lt := u64_val_lt (limb4 a i1.val)
        have hmul_fit : (UScalar.cast .U128 (limb4 a i1.val)).val * (UScalar.cast .U128 b).val ≤ U128.max := by
          rw [u64_to_u128_val, u64_to_u128_val, hu128]
          have h1 : (limb4 a i1.val).val ≤ 2 ^ 64 - 1 := by omega
          have h2 : b.val ≤ 2 ^ 64 - 1 := by omega
          calc (limb4 a i1.val).val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul h1 h2
            _ ≤ 2 ^ 128 - 1 := by norm_num
        obtain ⟨m1, hm1, vm1⟩ := u128_mul_exact _ _ hmul_fit
        have vm1' : m1.val = (limb4 a i1.val).val * b.val := by simpa [u64_to_u128_val] using vm1
        have hadd_fit : m1.val + carry1.val ≤ U128.max := by
          rw [vm1', hu128]
          have h1 : (limb4 a i1.val).val ≤ 2 ^ 64 - 1 := by omega
          have h2 : b.val ≤ 2 ^ 64 - 1 := by omega
          have hm := Nat.mul_le_mul h1 h2
          omega
        obtain ⟨prod, hprod, vprod⟩ := u128_add_exact m1 carry1 hadd_fit
        have vprod' : prod.val = (limb4 a i1.val).val * b.val + carry1.val := by omega
        obtain ⟨out2, hupd, hlimbs⟩ := array4_write out1 i1 (UScalar.cast .U64 prod) hi_lt4
        obtain ⟨carry2, hshr, vcarry2⟩ := u128_shr64_exact prod
        have husize4 := usize_max_ge_4
        obtain ⟨i2, hinext, vi2⟩ := spec_imp_exists (Usize.add_spec (x := i1) (y := 1#usize)
          (by change i1.val + 1 ≤ Usize.max; omega))
        have vi2' : i2.val = i1.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using vi2
        simp only [hilt, ↓reduceIte, hra, lift, bind_tc_ok, hm1, hprod, hupd, hshr, hinext, spec_ok]
        have hcarry2_lt : carry2.val < 2 ^ 64 := by
          rw [vcarry2]
          exact Nat.div_lt_of_lt_mul (by have := prod.hmax; change prod.val < 2 ^ 128 at this; omega)
        have hdivmod : (UScalar.cast .U64 prod).val + 2 ^ 64 * carry2.val = prod.val := by
          rw [u128_val_cast_u64, vcarry2]; omega
        have hzero2 : ∀ k, i2.val ≤ k → k < 4 → (limb4 out2 k).val = 0 := by
          intro k hk1 hk4
          rw [hlimbs k hk4]
          have hne : k ≠ i1.val := by omega
          simp [hne, hzero k (by omega) hk4]
        have hval2 :
            u256Val out2 + 2 ^ (64 * i2.val) * carry2.val = u256Prefix a i2.val * b.val := by
          have hL0 := hlimbs 0 (by omega)
          have hL1 := hlimbs 1 (by omega)
          have hL2 := hlimbs 2 (by omega)
          have hL3 := hlimbs 3 (by omega)
          have hz_i := hzero i1.val le_rfl hi_lt4
          have hcases : i1.val = 0 ∨ i1.val = 1 ∨ i1.val = 2 ∨ i1.val = 3 := by omega
          rcases hcases with h0 | h1 | h2 | h3
          · rw [h0] at hL0 hL1 hL2 hL3 hz_i hval vprod'; rw [vi2', h0]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h0z : (limb4 out1 0).val = 0 := hz_i
            ring_nf at hval ⊢; linarith
          · rw [h1] at hL0 hL1 hL2 hL3 hz_i hval vprod'; rw [vi2', h1]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, one_ne_zero, ↓reduceIte, Nat.reduceAdd,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h1z : (limb4 out1 1).val = 0 := hz_i
            ring_nf at hval ⊢; linarith
          · rw [h2] at hL0 hL1 hL2 hL3 hz_i hval vprod'; rw [vi2', h2]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, ↓reduceIte, Nat.reduceAdd,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h2z : (limb4 out1 2).val = 0 := hz_i
            ring_nf at hval ⊢; linarith
          · rw [h3] at hL0 hL1 hL2 hL3 hz_i hval vprod'; rw [vi2', h3]
            simp at hL0 hL1 hL2 hL3
            simp only [u256Prefix, ↓reduceIte, Nat.reduceAdd,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide] at hval ⊢
            unfold u256Val at hval ⊢
            rw [hL0, hL1, hL2, hL3]
            have h3z : (limb4 out1 3).val = 0 := hz_i
            ring_nf at hval ⊢; linarith
        dsimp only [Inv]
        exact ⟨⟨by omega, hcarry2_lt, hzero2, hval2⟩, by omega⟩
      · simp only [hilt, ↓reduceIte, spec_ok]
        have hi_eq4 : i1.val = 4 := by
          have : ¬ (i1.val < 4) := by simpa [show (4#usize : Usize).val = 4 from rfl] using hilt
          omega
        rw [hi_eq4] at hval
        simpa [u256Prefix] using hval
    · refine ⟨by change 0 ≤ 4; omega, by change 0 < 2 ^ 64; norm_num, ?_, ?_⟩
      · intro k _ hk4
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      · unfold u256Val u256Prefix; simp; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨out1, carry⟩, hrun, hval⟩ := spec_imp_exists hloop
  dsimp only at hval
  have hout1_lt := u256Val_lt out1
  by_cases hc : carry = 0#u128
  · have hc0 : carry.val = 0 := by rw [hc]; rfl
    have hprod_eq : u256Val out1 = u256Val a * b.val := by rw [hc0] at hval; omega
    refine ⟨some out1, ?_, ?_, ?_⟩
    · simp only [exact_limbs.u256_mul_u64, hrun, bind_tc_ok, hc]; rfl
    · exact ⟨fun _ => by omega, fun _ => ⟨out1, rfl⟩⟩
    · intro out hout; cases hout; exact hprod_eq
  · have hc_pos : 0 < carry.val := by
      by_contra h
      have h0 : carry.val = (0#u128 : U128).val := by
        change carry.val = 0; omega
      exact hc (UScalar.eq_of_val_eq h0)
    refine ⟨none, ?_, ?_, ?_⟩
    · simp only [exact_limbs.u256_mul_u64, hrun, bind_tc_ok]
      simp
      intro h0
      exact hc (UScalar.eq_of_val_eq h0)
    · constructor
      · rintro ⟨_, h⟩; cases h
      · intro hlt; omega
    · intro out h; cases h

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
  have hu128 := u128_max_val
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
          have husize4 := usize_max_ge_4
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
        have husize4 := usize_max_ge_4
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

/-! ## Section 2: Unconditional Soundness of Extracted `verify_finite_w_crossing_impossibility_dual` -/

/-- **End-to-End Soundness Bridge (Live Charon/Aeneas Rust Kernel -> Lean Real Analysis)**:
WITHOUT ANY external assumption on `params`, whenever the live-extracted Rust kernel
`verify_finite_w_crossing_impossibility_dual params` returns `ok (core.result.Result.Ok audit)`:
1. `0 < params.w_num.val`, `0 < params.w_den.val`, and both lie in `1..=10_000`,
2. The exact branch polynomial inequality verified in `u128` / `U256` arithmetic holds over `ℕ`,
3. For `W = (params.w_num.val : ℝ) / (params.w_den.val : ℝ)` and EVERY real `(c1, c2, g)`, the two
   Schur KYP blocks `K(W)` and `K((7/5) W)` at `t = 4/3` CANNOT both be positive semidefinite, and
4. There exists a strict positive margin `δ > 0` such that for ALL `t ≤ 4/3 + δ` (including `t ≤ 1`)
   and EVERY real `(c1, c2, g)`, the full `6 × 6` gyroscopic KYP blocks `gyroKypBlock6` at `W` and
   `(7/5) W` CANNOT both be positive semidefinite. -/
theorem verify_finite_w_crossing_impossibility_dual_sound
    (params : CrossingImpossibilityParams)
    (audit : CrossingImpossibilityAudit)
    (hok : verify_finite_w_crossing_impossibility_dual params = ok (core.result.Result.Ok audit)) :
    0 < params.w_num.val ∧ 0 < params.w_den.val ∧
    params.w_num.val ≤ 10000 ∧ params.w_den.val ≤ 10000 ∧
    audit.used_small_w_branch = decide (params.w_num.val ≤ params.w_den.val) ∧
    audit.finite_w_impossibility_certified = true ∧
    (if params.w_num.val ≤ params.w_den.val then
      2368 * params.w_num.val ^ 4 + 1045 * params.w_num.val ^ 2 * params.w_den.val ^ 2 <
        3800 * params.w_den.val ^ 4
    else
      1637440 * params.w_num.val ^ 2 * params.w_den.val ^ 4 + 18375 * params.w_den.val ^ 6 <
        25952256 * params.w_num.val ^ 6 + 17326080 * params.w_num.val ^ 4 * params.w_den.val ^ 2) ∧
    (∀ c1 c2 g : ℝ,
      let W : ℝ := (params.w_num.val : ℝ) / (params.w_den.val : ℝ)
      ¬ ((∀ u0 u1 : ℝ, 0 ≤ Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2
            (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds c1 c2 g W) u0 u1) ∧
         (∀ v0 v1 : ℝ, 0 ≤ Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2
            (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1))) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≤ 4 / 3 + δ → ∀ c1 c2 g : ℝ,
      let W : ℝ := (params.w_num.val : ℝ) / (params.w_den.val : ℝ)
      ¬ ((∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g W 2 (1 / 2) 0 (-1) t).mulVec v)) ∧
         (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g ((7 / 5) * W) 2 (1 / 2) 0 (-1) t).mulVec v)))) := by
  have hu128 := u128_max_val
  unfold verify_finite_w_crossing_impossibility_dual at hok
  by_cases hwn0 : params.w_num = 0#u64
  · simp [hwn0] at hok
  by_cases hwd0 : params.w_den = 0#u64
  · simp [hwn0, hwd0] at hok
  by_cases hwn_hi : params.w_num > MAX_CROSSING_W_PARAM
  · simp [hwn0, hwd0, hwn_hi] at hok
  by_cases hwd_hi : params.w_den > MAX_CROSSING_W_PARAM
  · simp [hwn0, hwd0, hwn_hi, hwd_hi] at hok
  simp only [hwn0, hwd0, hwn_hi, hwd_hi, ↓reduceIte, lift, bind_tc_ok] at hok
  have hwn_pos : 0 < params.w_num.val := by
    by_contra h
    have h0 : params.w_num.val = 0 := by omega
    exact hwn0 (UScalar.eq_of_val_eq h0)
  have hwd_pos : 0 < params.w_den.val := by
    by_contra h
    have h0 : params.w_den.val = 0 := by omega
    exact hwd0 (UScalar.eq_of_val_eq h0)
  have hcap : MAX_CROSSING_W_PARAM.val = 10000 := by
    unfold MAX_CROSSING_W_PARAM; rfl
  have hwn_le : params.w_num.val ≤ 10000 := by
    have : ¬ (params.w_num.val > MAX_CROSSING_W_PARAM.val) := hwn_hi
    omega
  have hwd_le : params.w_den.val ≤ 10000 := by
    have : ¬ (params.w_den.val > MAX_CROSSING_W_PARAM.val) := hwd_hi
    omega
  set wn : U128 := UScalar.cast .U128 params.w_num
  set wd : U128 := UScalar.cast .U128 params.w_den
  have hwnv : wn.val = params.w_num.val := u64_to_u128_val params.w_num
  have hwdv : wd.val = params.w_den.val := u64_to_u128_val params.w_den
  have hwn4_le : params.w_num.val ^ 4 ≤ 10000 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hwn_le 4
  have hwd4_le : params.w_den.val ^ 4 ≤ 10000 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hwd_le 4
  have hwn2_le : params.w_num.val ^ 2 ≤ 10000 ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hwn_le 2
  have hwd2_le : params.w_den.val ^ 2 ≤ 10000 ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hwd_le 2
  obtain ⟨wn2, hwn2, vwn2⟩ := u128_mul_exact wn wn
    (nat_mul_le_u128_max (M := 10000) (N := 10000) (by omega) (by omega) (by norm_num))
  obtain ⟨wd2, hwd2, vwd2⟩ := u128_mul_exact wd wd
    (nat_mul_le_u128_max (M := 10000) (N := 10000) (by omega) (by omega) (by norm_num))
  have vwn2' : wn2.val = params.w_num.val ^ 2 := by rw [vwn2, hwnv]; ring
  have vwd2' : wd2.val = params.w_den.val ^ 2 := by rw [vwd2, hwdv]; ring
  obtain ⟨wn4, hwn4, vwn4⟩ := u128_mul_exact wn2 wn2
    (nat_mul_le_u128_max (M := 10000 ^ 2) (N := 10000 ^ 2) (by omega) (by omega) (by norm_num))
  obtain ⟨wd4, hwd4, vwd4⟩ := u128_mul_exact wd2 wd2
    (nat_mul_le_u128_max (M := 10000 ^ 2) (N := 10000 ^ 2) (by omega) (by omega) (by norm_num))
  have vwn4' : wn4.val = params.w_num.val ^ 4 := by rw [vwn4, vwn2']; ring
  have vwd4' : wd4.val = params.w_den.val ^ 4 := by rw [vwd4, vwd2']; ring
  simp only [hwn2, hwd2, hwn4, hwd4, bind_tc_ok] at hok
  have hWpos : (0 : ℝ) < (params.w_num.val : ℝ) / (params.w_den.val : ℝ) :=
    div_pos (Nat.cast_pos.mpr hwn_pos) (Nat.cast_pos.mpr hwd_pos)
  have hreal_imposs :
      ∀ c1 c2 g : ℝ,
        let W : ℝ := (params.w_num.val : ℝ) / (params.w_den.val : ℝ)
        ¬ ((∀ u0 u1 : ℝ, 0 ≤ Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2
              (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds c1 c2 g W) u0 u1) ∧
           (∀ v0 v1 : ℝ, 0 ≤ Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2
              (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1)) :=
    fun c1 c2 g => Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kyp_all_finite_W_impossibility_at_seven_fifths hWpos c1 c2 g
  have hfull_imposs :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≤ 4 / 3 + δ → ∀ c1 c2 g : ℝ,
        let W : ℝ := (params.w_num.val : ℝ) / (params.w_den.val : ℝ)
        ¬ ((∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g W 2 (1 / 2) 0 (-1) t).mulVec v)) ∧
           (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g ((7 / 5) * W) 2 (1 / 2) 0 (-1) t).mulVec v))) :=
    Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.full_kyp6_all_finite_W_strict_gap_above_four_thirds hWpos
  by_cases hle : params.w_num ≤ params.w_den
  · have hle_nat : params.w_num.val ≤ params.w_den.val := hle
    simp only [hle, ↓reduceIte] at hok
    obtain ⟨t1, ht1, vt1⟩ := u128_mul_exact 2368#u128 wn4
      (nat_mul_le_u128_max (M := 2368) (N := 10000 ^ 4) (by change 2368 ≤ 2368; omega) (by omega) (by norm_num))
    obtain ⟨t2a, ht2a, vt2a⟩ := u128_mul_exact 1045#u128 wn2
      (nat_mul_le_u128_max (M := 1045) (N := 10000 ^ 2) (by change 1045 ≤ 1045; omega) (by omega) (by norm_num))
    have vt2a' : t2a.val = 1045 * params.w_num.val ^ 2 := by simpa [vwn2'] using vt2a
    have ht2a_le : t2a.val ≤ 1045 * 10000 ^ 2 := by rw [vt2a']; exact Nat.mul_le_mul_left 1045 hwn2_le
    obtain ⟨t2, ht2, vt2⟩ := u128_mul_exact t2a wd2
      (nat_mul_le_u128_max (M := 1045 * 10000 ^ 2) (N := 10000 ^ 2) ht2a_le (by omega) (by norm_num))
    have vt1' : t1.val = 2368 * params.w_num.val ^ 4 := by simpa [vwn4'] using vt1
    have vt2' : t2.val = 1045 * params.w_num.val ^ 2 * params.w_den.val ^ 2 := by
      rw [vt2, vt2a', vwd2']
    have ht1_le : t1.val ≤ 2368 * 10000 ^ 4 := by rw [vt1']; exact Nat.mul_le_mul_left 2368 hwn4_le
    have ht2_le : t2.val ≤ 1045 * 10000 ^ 2 * 10000 ^ 2 := by
      rw [vt2]; exact Nat.mul_le_mul ht2a_le (by omega)
    obtain ⟨lhs, hlhs, vlhs⟩ := u128_add_exact t1 t2 (by rw [hu128]; omega)
    obtain ⟨rhs, hrhs, vrhs⟩ := u128_mul_exact 3800#u128 wd4
      (nat_mul_le_u128_max (M := 3800) (N := 10000 ^ 4) (by change 3800 ≤ 3800; omega) (by omega) (by norm_num))
    have vrhs' : rhs.val = 3800 * params.w_den.val ^ 4 := by simpa [vwd4'] using vrhs
    simp only [ht1, ht2a, ht2, hlhs, hrhs, bind_tc_ok] at hok
    by_cases hge : lhs ≥ rhs
    · simp [hge] at hok
    · simp only [hge, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hok
      have hlt_nat : lhs.val < rhs.val := by
        have : ¬ (lhs.val ≥ rhs.val) := hge
        omega
      refine ⟨hwn_pos, hwd_pos, hwn_le, hwd_le, ?_, ?_, ?_, hreal_imposs, hfull_imposs⟩
      · rw [← hok]; simp [hle_nat]
      · rw [← hok]
      · simp only [hle_nat, ↓reduceIte]; omega
  · have hgt_nat : ¬ (params.w_num.val ≤ params.w_den.val) := hle
    simp only [hle, ↓reduceIte] at hok
    obtain ⟨i0, hi0, vi0⟩ := u128_mul_exact 24#u128 wn (by rw [hwnv, hu128]; change 24 * _ ≤ _; omega)
    obtain ⟨i1, hi1, vi1⟩ := u128_mul_exact 5#u128 wd (by rw [hwdv, hu128]; change 5 * _ ≤ _; omega)
    simp only [hi0, hi1, bind_tc_ok] at hok
    by_cases hsmall : i0 ≤ i1
    · simp [hsmall] at hok
    · simp only [hsmall, ↓reduceIte] at hok
      obtain ⟨wn6, hwn6, vwn6⟩ := u256_mul_u128_exact_spec wn4 wn2
      obtain ⟨wd6, hwd6, vwd6⟩ := u256_mul_u128_exact_spec wd4 wd2
      obtain ⟨wn4_wd2, hwn4_wd2, vwn4_wd2⟩ := u256_mul_u128_exact_spec wn4 wd2
      obtain ⟨wn2_wd4, hwn2_wd4, vwn2_wd4⟩ := u256_mul_u128_exact_spec wn2 wd4
      obtain ⟨o0, ho0, _, vo0⟩ := u256_mul_u64_exact_spec wn6 25952256#u64
      simp only [hwn6, hwd6, hwn4_wd2, hwn2_wd4, ho0, bind_tc_ok] at hok
      cases o0 with
      | none => simp at hok
      | some v =>
        obtain ⟨o1, ho1, _, vo1⟩ := u256_mul_u64_exact_spec wn4_wd2 17326080#u64
        simp only [ho1, bind_tc_ok] at hok
        cases o1 with
        | none => simp at hok
        | some v1 =>
          obtain ⟨o2, ho2, _, vo2⟩ := u256_add_exact_spec v v1
          simp only [ho2, bind_tc_ok] at hok
          cases o2 with
          | none => simp at hok
          | some v2 =>
            obtain ⟨o3, ho3, _, vo3⟩ := u256_mul_u64_exact_spec wn2_wd4 1637440#u64
            simp only [ho3, bind_tc_ok] at hok
            cases o3 with
            | none => simp at hok
            | some v3 =>
              obtain ⟨o4, ho4, _, vo4⟩ := u256_mul_u64_exact_spec wd6 18375#u64
              simp only [ho4, bind_tc_ok] at hok
              cases o4 with
              | none => simp at hok
              | some v4 =>
                obtain ⟨o5, ho5, _, vo5⟩ := u256_add_exact_spec v3 v4
                simp only [ho5, bind_tc_ok] at hok
                cases o5 with
                | none => simp at hok
                | some v5 =>
                  dsimp only at hok
                  rw [u256_lt_exact_spec v5 v2, bind_tc_ok] at hok
                  by_cases hlt_u256 : u256Val v5 < u256Val v2
                  · simp only [hlt_u256, decide_true, ↓reduceIte, ok.injEq,
                      core.result.Result.Ok.injEq] at hok
                    have hv : u256Val v = 25952256 * params.w_num.val ^ 6 := by
                      have h := vo0 v rfl
                      rw [h, vwn6, vwn4', vwn2']; change _ * 25952256 = _; ring
                    have hv1 : u256Val v1 = 17326080 * params.w_num.val ^ 4 * params.w_den.val ^ 2 := by
                      have h := vo1 v1 rfl
                      rw [h, vwn4_wd2, vwn4', vwd2']; change _ * 17326080 = _; ring
                    have hv2 : u256Val v2 =
                        25952256 * params.w_num.val ^ 6 + 17326080 * params.w_num.val ^ 4 * params.w_den.val ^ 2 := by
                      rw [vo2 v2 rfl, hv, hv1]
                    have hv3 : u256Val v3 = 1637440 * params.w_num.val ^ 2 * params.w_den.val ^ 4 := by
                      have h := vo3 v3 rfl
                      rw [h, vwn2_wd4, vwn2', vwd4']; change _ * 1637440 = _; ring
                    have hv4 : u256Val v4 = 18375 * params.w_den.val ^ 6 := by
                      have h := vo4 v4 rfl
                      rw [h, vwd6, vwd4', vwd2']; change _ * 18375 = _; ring
                    have hv5 : u256Val v5 =
                        1637440 * params.w_num.val ^ 2 * params.w_den.val ^ 4 + 18375 * params.w_den.val ^ 6 := by
                      rw [vo5 v5 rfl, hv3, hv4]
                    refine ⟨hwn_pos, hwd_pos, hwn_le, hwd_le, ?_, ?_, ?_, hreal_imposs, hfull_imposs⟩
                    · rw [← hok]; simp [hgt_nat]
                    · rw [← hok]
                    · simp only [hgt_nat, ↓reduceIte]; omega
                  · simp [hlt_u256] at hok

/-! ## Section 3: Unconditional Soundness of Extracted `verify_stokes_thin_layer_dichotomy` -/

private theorem in_range_u64_spec (x lo hi : U64) :
    in_range_u64 x lo hi = ok (decide (lo.val ≤ x.val ∧ x.val ≤ hi.val)) := by
  unfold in_range_u64
  by_cases h1 : x < lo
  · have hlt : x.val < lo.val := h1
    simp only [h1, ↓reduceIte]; congr 1; simp [show ¬ (lo.val ≤ x.val ∧ x.val ≤ hi.val) by omega]
  · have hge : lo.val ≤ x.val := by have : ¬ (x.val < lo.val) := h1; omega
    simp only [h1, ↓reduceIte]; congr 1
    by_cases h2 : x.val ≤ hi.val
    · have : (x ≤ hi) = True := propext ⟨fun _ => trivial, fun _ => h2⟩
      simp [hge, h2, this]
    · have : (x ≤ hi) = False := propext ⟨fun h => h2 h, False.elim⟩
      simp [hge, h2, this]

private theorem stokes_domain_ok_spec (p : StokesThinLayerParams) :
    stokes_domain_ok p = ok (decide (
      1 ≤ p.c0_num.val ∧ p.c0_num.val ≤ 10000 ∧
      1 ≤ p.c0_den.val ∧ p.c0_den.val ≤ 10000 ∧
      1 ≤ p.cb_num.val ∧ p.cb_num.val ≤ 10000 ∧
      1 ≤ p.cb_den.val ∧ p.cb_den.val ≤ 10000 ∧
      1 ≤ p.target_glob.val ∧ p.target_glob.val ≤ 10000 ∧
      1 ≤ p.lmax_mk.val ∧ p.lmax_mk.val ≤ 1000)) := by
  have hcap : MAX_STOKES_THIN_PARAM.val = 10000 := by unfold MAX_STOKES_THIN_PARAM; rfl
  unfold stokes_domain_ok
  simp only [in_range_u64_spec, bind_tc_ok, hcap,
    show (1#u64 : U64).val = 1 from rfl, show (1000#u64 : U64).val = 1000 from rfl]
  by_cases h1 : 1 ≤ p.c0_num.val ∧ p.c0_num.val ≤ 10000 <;>
  by_cases h2 : 1 ≤ p.c0_den.val ∧ p.c0_den.val ≤ 10000 <;>
  by_cases h3 : 1 ≤ p.cb_num.val ∧ p.cb_num.val ≤ 10000 <;>
  by_cases h4 : 1 ≤ p.cb_den.val ∧ p.cb_den.val ≤ 10000 <;>
  by_cases h5 : 1 ≤ p.target_glob.val ∧ p.target_glob.val ≤ 10000 <;>
  by_cases h6 : 1 ≤ p.lmax_mk.val ∧ p.lmax_mk.val ≤ 1000 <;>
  simp [h1, h2, h3, h4, h5, h6]

private theorem check_lmax_mk_sylvester_spec (lmax_mk : U64) (hl : lmax_mk.val ≤ 1000) :
    check_lmax_mk_sylvester lmax_mk = ok (decide (
      0 < 7 * (lmax_mk.val : ℤ) - 70 ∧
      0 < (7 * (lmax_mk.val : ℤ) - 70) * ((lmax_mk.val : ℤ) - 42) ∧
      0 < ((lmax_mk.val : ℤ) - 42) *
            ((7 * (lmax_mk.val : ℤ) - 70) * ((lmax_mk.val : ℤ) - 46) -
              ((-2) * (lmax_mk.val : ℤ) + 14) * ((-2) * (lmax_mk.val : ℤ) + 14)))) := by
  have ⟨himin, himax⟩ := i128_bounds
  unfold check_lmax_mk_sylvester
  set l : I128 := UScalar.hcast .I128 lmax_mk
  have hlv : l.val = (lmax_mk.val : ℤ) := u64_to_i128_val lmax_mk
  have hlz : (0 : ℤ) ≤ l.val ∧ l.val ≤ 1000 := by omega
  obtain ⟨i0, hi0, vi0⟩ := i128_mul_exact 7#i128 l (by change I128.min ≤ 7 * l.val; omega) (by change 7 * l.val ≤ I128.max; omega)
  have vi0' : i0.val = 7 * l.val := vi0
  obtain ⟨a00, ha00, va00⟩ := i128_sub_exact i0 70#i128 (by change I128.min ≤ i0.val - 70; omega) (by change i0.val - 70 ≤ I128.max; omega)
  have va00' : a00.val = 7 * l.val - 70 := by change a00.val = i0.val - 70 at va00; omega
  obtain ⟨a11, ha11, va11⟩ := i128_sub_exact l 42#i128 (by change I128.min ≤ l.val - 42; omega) (by change l.val - 42 ≤ I128.max; omega)
  have va11' : a11.val = l.val - 42 := va11
  obtain ⟨i1, hi1, vi1⟩ := i128_mul_exact (-2)#i128 l (by change I128.min ≤ (-2) * l.val; omega) (by change (-2) * l.val ≤ I128.max; omega)
  have vi1' : i1.val = (-2) * l.val := vi1
  obtain ⟨a02, ha02, va02⟩ := i128_add_exact i1 14#i128 (by change I128.min ≤ i1.val + 14; omega) (by change i1.val + 14 ≤ I128.max; omega)
  have va02' : a02.val = (-2) * l.val + 14 := by change a02.val = i1.val + 14 at va02; omega
  obtain ⟨a22, ha22, va22⟩ := i128_sub_exact l 46#i128 (by change I128.min ≤ l.val - 46; omega) (by change l.val - 46 ≤ I128.max; omega)
  have va22' : a22.val = l.val - 46 := va22
  have ha00_b : -(10000 : ℤ) ≤ a00.val ∧ a00.val ≤ 10000 := by omega
  have ha11_b : -(10000 : ℤ) ≤ a11.val ∧ a11.val ≤ 10000 := by omega
  have ha02_b : -(10000 : ℤ) ≤ a02.val ∧ a02.val ≤ 10000 := by omega
  have ha22_b : -(10000 : ℤ) ≤ a22.val ∧ a22.val ≤ 10000 := by omega
  simp only [lift, bind_tc_ok, hi0, ha00, ha11, hi1, ha02, ha22]
  by_cases h1 : a00 ≤ 0#i128
  · have h1' : a00.val ≤ 0 := h1
    simp only [h1, ↓reduceIte]; congr 1
    exact Eq.symm (decide_eq_false (by intro ⟨hp, _⟩; omega))
  · have h1' : 0 < a00.val := by have : ¬ (a00.val ≤ 0) := h1; omega
    have hi2_b := int_mul_in_i128 (B := 10000) ha00_b.1 ha00_b.2 ha11_b.1 ha11_b.2 (by norm_num)
    obtain ⟨i2, hi2, vi2⟩ := i128_mul_exact a00 a11 hi2_b.1 hi2_b.2
    simp only [h1, ↓reduceIte, hi2, bind_tc_ok]
    by_cases h2 : i2 ≤ 0#i128
    · have h2' : i2.val ≤ 0 := h2
      simp only [h2, ↓reduceIte]; congr 1
      refine Eq.symm (decide_eq_false ?_)
      intro ⟨_, hp2, _⟩
      rw [← hlv, ← va00', ← va11', ← vi2] at hp2
      omega
    · have h2' : 0 < i2.val := by have : ¬ (i2.val ≤ 0) := h2; omega
      have hi3_b := int_mul_in_i128 (B := 10000) ha00_b.1 ha00_b.2 ha22_b.1 ha22_b.2 (by norm_num)
      obtain ⟨i3, hi3, vi3⟩ := i128_mul_exact a00 a22 hi3_b.1 hi3_b.2
      have hi4_b := int_mul_in_i128 (B := 10000) ha02_b.1 ha02_b.2 ha02_b.1 ha02_b.2 (by norm_num)
      obtain ⟨i4, hi4, vi4⟩ := i128_mul_exact a02 a02 hi4_b.1 hi4_b.2
      have hi3_le : -(10 ^ 8 : ℤ) ≤ i3.val ∧ i3.val ≤ 10 ^ 8 := by
        rw [vi3]; constructor <;> nlinarith only [ha00_b.1, ha00_b.2, ha22_b.1, ha22_b.2]
      have hi4_le : -(10 ^ 8 : ℤ) ≤ i4.val ∧ i4.val ≤ 10 ^ 8 := by
        rw [vi4]; constructor <;> nlinarith only [ha02_b.1, ha02_b.2]
      obtain ⟨i5, hi5, vi5⟩ := i128_sub_exact i3 i4 (by omega) (by omega)
      have hi5_le : -(2 * 10 ^ 8 : ℤ) ≤ i5.val ∧ i5.val ≤ 2 * 10 ^ 8 := by omega
      have hi6_b := int_mul_in_i128 (x := a11.val) (y := i5.val) (B := 2 * 10 ^ 8)
        (by omega) (by omega) hi5_le.1 hi5_le.2 (by norm_num)
      obtain ⟨i6, hi6, vi6⟩ := i128_mul_exact a11 i5 hi6_b.1 hi6_b.2
      simp only [h2, ↓reduceIte, hi3, hi4, hi5, hi6, bind_tc_ok]
      congr 1
      have hp1 : 0 < 7 * (lmax_mk.val : ℤ) - 70 := by omega
      have hp2 : 0 < (7 * (lmax_mk.val : ℤ) - 70) * ((lmax_mk.val : ℤ) - 42) := by
        rw [← hlv, ← va00', ← va11', ← vi2]; exact h2'
      have hi6_eq : i6.val = ((lmax_mk.val : ℤ) - 42) *
            ((7 * (lmax_mk.val : ℤ) - 70) * ((lmax_mk.val : ℤ) - 46) -
              ((-2) * (lmax_mk.val : ℤ) + 14) * ((-2) * (lmax_mk.val : ℤ) + 14)) := by
        rw [vi6, vi5, vi3, vi4, va11', va00', va22', va02', hlv]
      by_cases h3 : i6 > 0#i128
      · have h3' : 0 < i6.val := h3
        rw [hi6_eq] at h3'
        rw [decide_eq_true h3, decide_eq_true ⟨hp1, hp2, h3'⟩]
      · have h3' : ¬ (0 < i6.val) := h3
        rw [hi6_eq] at h3'
        rw [decide_eq_false h3, decide_eq_false (fun ⟨_, _, h⟩ => h3' h)]

private theorem check_conforming_q4_q2_uniform_bound_spec (syl : Bool) (lmax_mk : U64) (hl : lmax_mk.val ≤ 1000) :
    check_conforming_q4_q2_uniform_bound syl lmax_mk =
      ok (decide (syl = true ∧ 100 * (lmax_mk.val : ℤ) + 6744 < 17496)) := by
  have ⟨himin, himax⟩ := i128_bounds
  unfold check_conforming_q4_q2_uniform_bound
  cases syl with
  | false => simp
  | true =>
    set l : I128 := UScalar.hcast .I128 lmax_mk
    have hlv : l.val = (lmax_mk.val : ℤ) := u64_to_i128_val lmax_mk
    obtain ⟨i1, hi1, vi1⟩ := i128_mul_exact 100#i128 l (by change I128.min ≤ 100 * l.val; omega) (by change 100 * l.val ≤ I128.max; omega)
    have vi1' : i1.val = 100 * l.val := vi1
    obtain ⟨i2, hi2, vi2⟩ := i128_add_exact i1 6744#i128 (by change I128.min ≤ i1.val + 6744; omega) (by change i1.val + 6744 ≤ I128.max; omega)
    have vi2' : i2.val = 100 * (lmax_mk.val : ℤ) + 6744 := by
      change i2.val = i1.val + 6744 at vi2; omega
    simp only [↓reduceIte, lift, bind_tc_ok]
    rw [hi1, bind_tc_ok, hi2, bind_tc_ok]
    by_cases hlt : i2 < 17496#i128
    · have hlt' : 100 * (lmax_mk.val : ℤ) + 6744 < 17496 := by
        have : i2.val < 17496 := hlt; omega
      rw [decide_eq_true hlt, decide_eq_true ⟨trivial, hlt'⟩]
    · have hlt' : ¬ (100 * (lmax_mk.val : ℤ) + 6744 < 17496) := by
        have : ¬ (i2.val < 17496) := hlt; omega
      rw [decide_eq_false hlt, decide_eq_false (fun ⟨_, h⟩ => hlt' h)]

/-- Positive leading Sylvester minors imply strict positive definiteness of
`l • thinLayerM1 - thinLayerK1` on the named frontier matrices (`K_1 ≺ l M_1`). -/
private theorem mk_posDef_of_sylvester (l : ℝ)
    (h1 : 0 < 7 * l - 70)
    (h2 : 0 < (7 * l - 70) * (l - 42))
    (h3 : 0 < (l - 42) * ((7 * l - 70) * (l - 46) - (-2 * l + 14) ^ 2)) :
    ∀ v : Fin 3 → ℝ, v ≠ 0 →
      dotProduct v (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerK1.mulVec v) <
        l * dotProduct v (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerM1.mulVec v) := by
  have ha11 : 0 < l - 42 := by nlinarith
  have hschur : 0 < (7 * l - 70) * (l - 46) - (-2 * l + 14) ^ 2 := by nlinarith
  intro v hv
  have hquad :
      210 * (l * dotProduct v (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerM1.mulVec v) -
        dotProduct v (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerK1.mulVec v)) =
      (7 * l - 70) * v 0 ^ 2 + 2 * (-2 * l + 14) * v 0 * v 2 +
        (l - 46) * v 2 ^ 2 + (l - 42) * v 1 ^ 2 := by
    simp [Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerM1, Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerK1,
      dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have hcomp :
      (7 * l - 70) * ((7 * l - 70) * v 0 ^ 2 + 2 * (-2 * l + 14) * v 0 * v 2 +
        (l - 46) * v 2 ^ 2 + (l - 42) * v 1 ^ 2) =
      ((7 * l - 70) * v 0 + (-2 * l + 14) * v 2) ^ 2 +
        ((7 * l - 70) * (l - 46) - (-2 * l + 14) ^ 2) * v 2 ^ 2 +
        (7 * l - 70) * (l - 42) * v 1 ^ 2 := by ring
  have hpos_scaled :
      0 < ((7 * l - 70) * v 0 + (-2 * l + 14) * v 2) ^ 2 +
        ((7 * l - 70) * (l - 46) - (-2 * l + 14) ^ 2) * v 2 ^ 2 +
        (7 * l - 70) * (l - 42) * v 1 ^ 2 := by
    by_cases hv1 : v 1 = 0
    · by_cases hv2 : v 2 = 0
      · have hv0 : v 0 ≠ 0 := by
          intro h0
          apply hv
          ext i
          fin_cases i <;> simp [h0, hv1, hv2]
        have hsq : 0 < ((7 * l - 70) * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt h1) hv0)
        simp only [hv1, hv2, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
        exact hsq
      · have hsq2 : 0 < v 2 ^ 2 := sq_pos_of_ne_zero hv2
        nlinarith [sq_nonneg ((7 * l - 70) * v 0 + (-2 * l + 14) * v 2),
          sq_nonneg (v 1)]
    · have hsq1 : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      nlinarith [sq_nonneg ((7 * l - 70) * v 0 + (-2 * l + 14) * v 2),
        sq_nonneg (v 2)]
  nlinarith

/-- **End-to-End frontier Soundness Bridge**:
WITHOUT ANY external assumption on `params`, whenever the live-extracted Rust kernel
`verify_stokes_thin_layer_dichotomy params` returns `ok (core.result.Result.Ok audit)`:
1. If `audit.twostage_target_met = true`, then `C_0 = c0_num / c0_den` and `C_b = cb_num / cb_den`
   satisfy the exact `(T2-G2)` two-stage Fortin inequality `((1 + C_b) * C_0)^2 + C_b^2 < target_glob^2`,
2. If `audit.lmax_mk_sylvester_positive = true`, then all three leading Sylvester minors of
   `210 * (lmax_mk • thinLayerM1 - thinLayerK1)` are strictly positive AND the named frontier matrices
   satisfy strict generalized positive definiteness `v^T K_1 v < lmax_mk * v^T M_1 v` for all
   nonzero `v : Fin 3 → ℝ`,
3. If `audit.conforming_q4_q2_uniform_one_eighteenth_verified = true`, then:
   - `audit.lmax_mk_sylvester_positive = true` (preserving Sylvester positivity on `thinLayerM1, thinLayerK1`),
   - the combined uniform 2-cell thin-layer bound
     `4 * (25/9) * (1 + lmax_mk / 6) + 4 * (16/3)^2 < 18^2` holds, and
   - The concrete conforming 2-cell `Q_4 / Q_2^{disc}` physical-cube uniform discrete inf-sup
     bound `β_h ≥ 1/18` holds for every `ε ∈ (0, 1/2]` and every mean-zero `q : TwoCellQ2`
     (bridging directly into `conforming_q4_q2_uniform_infsup_one_eighteenth`). -/
theorem verify_stokes_thin_layer_dichotomy_sound
    (params : StokesThinLayerParams)
    (audit : StokesThinLayerAudit)
    (hok : verify_stokes_thin_layer_dichotomy params = ok (core.result.Result.Ok audit)) :
    (audit.twostage_target_met = true →
      let C0 : ℝ := (params.c0_num.val : ℝ) / (params.c0_den.val : ℝ)
      let Cb : ℝ := (params.cb_num.val : ℝ) / (params.cb_den.val : ℝ)
      ((1 + Cb) * C0) ^ 2 + Cb ^ 2 < (params.target_glob.val : ℝ) ^ 2) ∧
    (audit.lmax_mk_sylvester_positive = true →
      let l : ℝ := (params.lmax_mk.val : ℝ)
      0 < 7 * l - 70 ∧
      0 < (7 * l - 70) * (l - 42) ∧
      0 < (l - 42) * ((7 * l - 70) * (l - 46) - (-2 * l + 14) ^ 2) ∧
      (∀ v : Fin 3 → ℝ, v ≠ 0 →
        dotProduct v (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerK1.mulVec v) <
          l * dotProduct v (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.thinLayerM1.mulVec v))) ∧
    (audit.conforming_q4_q2_uniform_one_eighteenth_verified = true →
      audit.lmax_mk_sylvester_positive = true ∧
      4 * (25 / 9 : ℝ) * (1 + (params.lmax_mk.val : ℝ) / 6) + 4 * (16 / 3 : ℝ) ^ 2 < 18 ^ 2 ∧
      (∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
        ∀ (q : Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.TwoCellQ2), q.isMeanZero ε →
          ∃ u : Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.ConformingTwoCellQ4,
            (∀ m : Fin 3,
              Continuous (fun pt : ℝ × ℝ × ℝ => u.evalField ε m pt.1 pt.2.1 pt.2.2) ∧
              (∀ y z, u.evalField ε m 0 y z = 0 ∧ u.evalField ε m 1 y z = 0) ∧
              (∀ x z, u.evalField ε m x 0 z = 0 ∧ u.evalField ε m x 1 z = 0) ∧
              (∀ x y, u.evalField ε m x y 0 = 0 ∧ u.evalField ε m x y 1 = 0)) ∧
            (∀ p : Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.TwoCellQ2,
              Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.physicalCubeIntegral (fun x y z => u.evalDiv ε x y z * p.evalField ε x y z) =
                Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.physicalCubeIntegral (fun x y z => q.evalField ε x y z * p.evalField ε x y z)) ∧
            (1 / 18) *
                Real.sqrt (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.physicalCubeIntegral (fun x y z => u.evalGradSq ε x y z)) *
                Real.sqrt (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.physicalCubeIntegral
                  (fun x y z => q.evalField ε x y z * q.evalField ε x y z)) ≤
              Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.physicalCubeIntegral
                (fun x y z => u.evalDiv ε x y z * q.evalField ε x y z))) := by
  have hu128 := u128_max_val
  unfold verify_stokes_thin_layer_dichotomy at hok
  rw [stokes_domain_ok_spec, bind_tc_ok] at hok
  by_cases hdom :
      1 ≤ params.c0_num.val ∧ params.c0_num.val ≤ 10000 ∧
      1 ≤ params.c0_den.val ∧ params.c0_den.val ≤ 10000 ∧
      1 ≤ params.cb_num.val ∧ params.cb_num.val ≤ 10000 ∧
      1 ≤ params.cb_den.val ∧ params.cb_den.val ≤ 10000 ∧
      1 ≤ params.target_glob.val ∧ params.target_glob.val ≤ 10000 ∧
      1 ≤ params.lmax_mk.val ∧ params.lmax_mk.val ≤ 1000
  · rcases hdom with ⟨hc0n1, hc0n2, hc0d1, hc0d2, hcbn1, hcbn2, hcbd1, hcbd2, ht1, ht2, hl1, hl2⟩
    simp only [hc0n1, hc0n2, hc0d1, hc0d2, hcbn1, hcbn2, hcbd1, hcbd2, ht1, ht2, hl1, hl2,
      and_self, decide_true, ↓reduceIte, lift, bind_tc_ok] at hok
    set cb_d : U128 := UScalar.cast .U128 params.cb_den
    set cb_n : U128 := UScalar.cast .U128 params.cb_num
    set c0_n : U128 := UScalar.cast .U128 params.c0_num
    set c0_d : U128 := UScalar.cast .U128 params.c0_den
    set tg : U128 := UScalar.cast .U128 params.target_glob
    have hcbd_v : cb_d.val = params.cb_den.val := u64_to_u128_val _
    have hcbn_v : cb_n.val = params.cb_num.val := u64_to_u128_val _
    have hc0n_v : c0_n.val = params.c0_num.val := u64_to_u128_val _
    have hc0d_v : c0_d.val = params.c0_den.val := u64_to_u128_val _
    have htg_v : tg.val = params.target_glob.val := u64_to_u128_val _
    obtain ⟨s_cb, hs_cb, vs_cb⟩ := u128_add_exact cb_d cb_n (by rw [hcbd_v, hcbn_v, hu128]; omega)
    obtain ⟨term1, hterm1, vterm1⟩ := u128_mul_exact s_cb c0_n
      (nat_mul_le_u128_max (M := 20000) (N := 10000) (by omega) (by omega) (by norm_num))
    obtain ⟨term2, hterm2, vterm2⟩ := u128_mul_exact cb_n c0_d
      (nat_mul_le_u128_max (M := 10000) (N := 10000) (by omega) (by omega) (by norm_num))
    obtain ⟨t_cbd, ht_cbd, vt_cbd⟩ := u128_mul_exact tg cb_d
      (nat_mul_le_u128_max (M := 10000) (N := 10000) (by omega) (by omega) (by norm_num))
    have ht_cbd_le : t_cbd.val ≤ 10000 * 10000 := by
      rw [vt_cbd, htg_v, hcbd_v]; exact Nat.mul_le_mul ht2 hcbd2
    obtain ⟨rhs_base, hrhs_base, vrhs_base⟩ := u128_mul_exact t_cbd c0_d
      (nat_mul_le_u128_max (M := 10000 * 10000) (N := 10000) ht_cbd_le (by omega) (by norm_num))
    obtain ⟨lhs_sq, hlhs_sq, vlhs_sq⟩ := u256_mul_u128_exact_spec term1 term1
    obtain ⟨lhs_sq2, hlhs_sq2, vlhs_sq2⟩ := u256_mul_u128_exact_spec term2 term2
    obtain ⟨o, ho, _, vo⟩ := u256_add_exact_spec lhs_sq lhs_sq2
    simp only [hs_cb, hterm1, hterm2, ht_cbd, hrhs_base, hlhs_sq, hlhs_sq2, ho, bind_tc_ok] at hok
    cases o with
    | none => simp at hok
    | some v =>
      dsimp only at hok
      obtain ⟨rhs_sq, hrhs_sq, vrhs_sq⟩ := u256_mul_u128_exact_spec rhs_base rhs_base
      rw [hrhs_sq, bind_tc_ok, u256_lt_exact_spec v rhs_sq, bind_tc_ok,
        check_lmax_mk_sylvester_spec params.lmax_mk hl2, bind_tc_ok,
        check_conforming_q4_q2_uniform_bound_spec _ params.lmax_mk hl2, bind_tc_ok] at hok
      simp only [ok.injEq, core.result.Result.Ok.injEq] at hok
      refine ⟨?_, ?_, ?_⟩
      · intro hts
        rw [← hok] at hts
        dsimp only at hts
        have hlt_u256 : u256Val v < u256Val rhs_sq := of_decide_eq_true hts
        have hv_eq : u256Val v =
            ((params.cb_den.val + params.cb_num.val) * params.c0_num.val) ^ 2 +
              (params.cb_num.val * params.c0_den.val) ^ 2 := by
          rw [vo v rfl, vlhs_sq, vlhs_sq2, vterm1, vterm2, vs_cb, hcbd_v, hcbn_v, hc0n_v, hc0d_v]
          ring
        have hrhs_eq : u256Val rhs_sq =
            (params.target_glob.val * params.cb_den.val * params.c0_den.val) ^ 2 := by
          rw [vrhs_sq, vrhs_base, vt_cbd, htg_v, hcbd_v, hc0d_v]
          ring
        have hnat_lt :
            ((params.cb_den.val + params.cb_num.val) * params.c0_num.val) ^ 2 +
              (params.cb_num.val * params.c0_den.val) ^ 2 <
            (params.target_glob.val * params.cb_den.val * params.c0_den.val) ^ 2 := by
          omega
        have hreal_lt :
            (((params.cb_den.val : ℝ) + (params.cb_num.val : ℝ)) * (params.c0_num.val : ℝ)) ^ 2 +
              ((params.cb_num.val : ℝ) * (params.c0_den.val : ℝ)) ^ 2 <
            ((params.target_glob.val : ℝ) * (params.cb_den.val : ℝ) * (params.c0_den.val : ℝ)) ^ 2 := by
          exact_mod_cast hnat_lt
        have hc0d_pos : (0 : ℝ) < (params.c0_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcbd_pos : (0 : ℝ) < (params.cb_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_pos : (0 : ℝ) < ((params.cb_den.val : ℝ) * (params.c0_den.val : ℝ)) ^ 2 := by positivity
        dsimp only
        have hscale :
            (((1 + (params.cb_num.val : ℝ) / (params.cb_den.val : ℝ)) *
                ((params.c0_num.val : ℝ) / (params.c0_den.val : ℝ))) ^ 2 +
              ((params.cb_num.val : ℝ) / (params.cb_den.val : ℝ)) ^ 2) *
              ((params.cb_den.val : ℝ) * (params.c0_den.val : ℝ)) ^ 2 =
            (((params.cb_den.val : ℝ) + (params.cb_num.val : ℝ)) * (params.c0_num.val : ℝ)) ^ 2 +
              ((params.cb_num.val : ℝ) * (params.c0_den.val : ℝ)) ^ 2 := by
          field_simp [ne_of_gt hc0d_pos, ne_of_gt hcbd_pos]
        have hrscale :
            (params.target_glob.val : ℝ) ^ 2 *
              ((params.cb_den.val : ℝ) * (params.c0_den.val : ℝ)) ^ 2 =
            ((params.target_glob.val : ℝ) * (params.cb_den.val : ℝ) * (params.c0_den.val : ℝ)) ^ 2 := by
          ring
        nlinarith
      · intro hsyl
        rw [← hok] at hsyl
        dsimp only at hsyl
        have ⟨h1, h2, h3⟩ := of_decide_eq_true hsyl
        have h1r : (0 : ℝ) < 7 * (params.lmax_mk.val : ℝ) - 70 := by exact_mod_cast h1
        have h2r : (0 : ℝ) < (7 * (params.lmax_mk.val : ℝ) - 70) * ((params.lmax_mk.val : ℝ) - 42) := by
          exact_mod_cast h2
        have h3r : (0 : ℝ) < ((params.lmax_mk.val : ℝ) - 42) *
            ((7 * (params.lmax_mk.val : ℝ) - 70) * ((params.lmax_mk.val : ℝ) - 46) -
              ((-2) * (params.lmax_mk.val : ℝ) + 14) ^ 2) := by
          have h3r' : (0 : ℝ) < ((params.lmax_mk.val : ℝ) - 42) *
                ((7 * (params.lmax_mk.val : ℝ) - 70) * ((params.lmax_mk.val : ℝ) - 46) -
                  ((-2) * (params.lmax_mk.val : ℝ) + 14) * ((-2) * (params.lmax_mk.val : ℝ) + 14)) := by
            exact_mod_cast h3
          linarith [show ((-2) * (params.lmax_mk.val : ℝ) + 14) ^ 2 =
            ((-2) * (params.lmax_mk.val : ℝ) + 14) * ((-2) * (params.lmax_mk.val : ℝ) + 14) by ring]
        dsimp only
        exact ⟨h1r, h2r, h3r, mk_posDef_of_sylvester (params.lmax_mk.val : ℝ) h1r h2r h3r⟩
      · intro hunif
        rw [← hok] at hunif
        dsimp only at hunif
        have ⟨hsyl_true, hlt_int⟩ := of_decide_eq_true hunif
        have hlt_r : 100 * (params.lmax_mk.val : ℝ) + 6744 < 17496 := by exact_mod_cast hlt_int
        refine ⟨?_, by linarith, ?_⟩
        · rw [← hok]; exact hsyl_true
        · intro ε hε0 hε1 q hmean
          rcases Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.conforming_q4_q2_uniform_infsup_one_eighteenth
              ε hε0 hε1 q hmean with ⟨u, hconf, _, _, hdiv, _, hinf⟩
          exact ⟨u, hconf, hdiv, hinf⟩
  · simp [hdom] at hok

/-! ## Section 4: Unconditional Soundness of Extracted `verify_spline_nonconvexity_and_repair` -/

private theorem spline_nonconvex_domain_ok_spec (p : SplineNonconvexityParams) :
    spline_nonconvex_domain_ok p = ok (decide (
      1 ≤ p.d_nc.val ∧ p.d_nc.val ≤ 10000 ∧
      1 ≤ p.cap_p.val ∧ p.cap_p.val ≤ 1000000 ∧
      1 ≤ p.cap_m.val ∧ p.cap_m.val ≤ 1000000 ∧
      1 ≤ p.mid_val.val ∧ p.mid_val.val ≤ 1000000 ∧
      1 ≤ p.lo_num.val ∧ p.lo_num.val ≤ 1000000 ∧
      1 ≤ p.lo_den.val ∧ p.lo_den.val ≤ 100000 ∧
      1 ≤ p.hi_num.val ∧ p.hi_num.val ≤ 1000000 ∧
      1 ≤ p.hi_den.val ∧ p.hi_den.val ≤ 100000)) := by
  unfold spline_nonconvex_domain_ok
  simp only [in_range_u64_spec, bind_tc_ok,
    show (1#u64 : U64).val = 1 from rfl,
    show (10000#u64 : U64).val = 10000 from rfl,
    show (100000#u64 : U64).val = 100000 from rfl,
    show (1000000#u64 : U64).val = 1000000 from rfl]
  by_cases h1 : 1 ≤ p.d_nc.val ∧ p.d_nc.val ≤ 10000 <;>
  by_cases h2 : 1 ≤ p.cap_p.val ∧ p.cap_p.val ≤ 1000000 <;>
  by_cases h3 : 1 ≤ p.cap_m.val ∧ p.cap_m.val ≤ 1000000 <;>
  by_cases h4 : 1 ≤ p.mid_val.val ∧ p.mid_val.val ≤ 1000000 <;>
  by_cases h5 : 1 ≤ p.lo_num.val ∧ p.lo_num.val ≤ 1000000 <;>
  by_cases h6 : 1 ≤ p.lo_den.val ∧ p.lo_den.val ≤ 100000 <;>
  by_cases h7 : 1 ≤ p.hi_num.val ∧ p.hi_num.val ≤ 1000000 <;>
  by_cases h8 : 1 ≤ p.hi_den.val ∧ p.hi_den.val ≤ 100000 <;>
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem conducting_box_canonical_witness_bounds_ok_spec
    (d_nc cap_p cap_m mid_val : U64)
    (hd : d_nc.val ≤ 10000) (hcp : cap_p.val ≤ 1000000)
    (hcm : cap_m.val ≤ 1000000) (hm : mid_val.val ≤ 1000000) :
    conducting_box_canonical_witness_bounds_ok d_nc cap_p cap_m mid_val =
      ok (decide (625 * d_nc.val ≤ 64 * cap_p.val ∧
        805 * d_nc.val ≤ 64 * cap_m.val ∧
        64 * mid_val.val ≤ 720 * d_nc.val)) := by
  have hu128 := u128_max_val
  unfold conducting_box_canonical_witness_bounds_ok
  obtain ⟨i1, hi1, vi1⟩ := u128_mul_exact 64#u128 (UScalar.cast .U128 cap_p)
    (by rw [u64_to_u128_val, hu128]; change 64 * _ ≤ _; omega)
  obtain ⟨i2, hi2, vi2⟩ := u128_mul_exact 625#u128 (UScalar.cast .U128 d_nc)
    (by rw [u64_to_u128_val, hu128]; change 625 * _ ≤ _; omega)
  have vi1' : i1.val = 64 * cap_p.val := by simpa [u64_to_u128_val] using vi1
  have vi2' : i2.val = 625 * d_nc.val := by simpa [u64_to_u128_val] using vi2
  simp only [lift, bind_tc_ok, hi1, hi2]
  by_cases h1 : i1 < i2
  · have h1' : 64 * cap_p.val < 625 * d_nc.val := by
      have : i1.val < i2.val := h1; omega
    simp only [h1, ↓reduceIte]; congr 1
    exact Eq.symm (decide_eq_false (by omega))
  · have h1' : 625 * d_nc.val ≤ 64 * cap_p.val := by
      have : ¬ (i1.val < i2.val) := h1; omega
    obtain ⟨i4, hi4, vi4⟩ := u128_mul_exact 64#u128 (UScalar.cast .U128 cap_m)
      (by rw [u64_to_u128_val, hu128]; change 64 * _ ≤ _; omega)
    obtain ⟨i5, hi5, vi5⟩ := u128_mul_exact 805#u128 (UScalar.cast .U128 d_nc)
      (by rw [u64_to_u128_val, hu128]; change 805 * _ ≤ _; omega)
    have vi4' : i4.val = 64 * cap_m.val := by simpa [u64_to_u128_val] using vi4
    have vi5' : i5.val = 805 * d_nc.val := by simpa [u64_to_u128_val] using vi5
    simp only [h1, ↓reduceIte, bind_tc_ok, hi4, hi5]
    by_cases h2 : i4 < i5
    · have h2' : 64 * cap_m.val < 805 * d_nc.val := by
        have : i4.val < i5.val := h2; omega
      simp only [h2, ↓reduceIte]; congr 1
      exact Eq.symm (decide_eq_false (by omega))
    · have h2' : 805 * d_nc.val ≤ 64 * cap_m.val := by
        have : ¬ (i4.val < i5.val) := h2; omega
      obtain ⟨i7, hi7, vi7⟩ := u128_mul_exact 64#u128 (UScalar.cast .U128 mid_val)
        (by rw [u64_to_u128_val, hu128]; change 64 * _ ≤ _; omega)
      obtain ⟨i8, hi8, vi8⟩ := u128_mul_exact 720#u128 (UScalar.cast .U128 d_nc)
        (by rw [u64_to_u128_val, hu128]; change 720 * _ ≤ _; omega)
      have vi7' : i7.val = 64 * mid_val.val := by simpa [u64_to_u128_val] using vi7
      have vi8' : i8.val = 720 * d_nc.val := by simpa [u64_to_u128_val] using vi8
      simp only [h2, ↓reduceIte, bind_tc_ok, hi7, hi8]
      congr 1
      by_cases h3 : i7 ≤ i8
      · have h3' : 64 * mid_val.val ≤ 720 * d_nc.val := by
          have : i7.val ≤ i8.val := h3; omega
        rw [decide_eq_true h3, decide_eq_true ⟨h1', h2', h3'⟩]
      · have h3' : ¬ (64 * mid_val.val ≤ 720 * d_nc.val) := by
          have : ¬ (i7.val ≤ i8.val) := h3; omega
        rw [decide_eq_false h3, decide_eq_false (fun ⟨_, _, h⟩ => h3' h)]

private theorem check_bracket_above_ten_spec
    (lo_num lo_den hi_num hi_den : U64)
    (hln : lo_num.val ≤ 1000000) (hld : lo_den.val ≤ 100000)
    (hhn : hi_num.val ≤ 1000000) (hhd : hi_den.val ≤ 100000) :
    check_bracket_above_ten lo_num lo_den hi_num hi_den =
      ok (decide (10 * lo_den.val < lo_num.val ∧
        1000 * lo_num.val ≤ 10583 * lo_den.val ∧
        1323 * hi_den.val ≤ 125 * hi_num.val)) := by
  have hu128 := u128_max_val
  unfold check_bracket_above_ten
  obtain ⟨i2, hi2, vi2⟩ := u128_mul_exact 10#u128 (UScalar.cast .U128 lo_den)
    (by rw [u64_to_u128_val, hu128]; change 10 * _ ≤ _; omega)
  have vi2' : i2.val = 10 * lo_den.val := by simpa [u64_to_u128_val] using vi2
  simp only [lift, bind_tc_ok, hi2]
  by_cases h1 : UScalar.cast .U128 lo_num ≤ i2
  · have h1' : lo_num.val ≤ 10 * lo_den.val := by
      have : (UScalar.cast .U128 lo_num).val ≤ i2.val := h1
      rw [u64_to_u128_val, vi2'] at this; exact this
    simp only [h1, ↓reduceIte]; congr 1
    exact Eq.symm (decide_eq_false (by omega))
  · have h1' : 10 * lo_den.val < lo_num.val := by
      have : ¬ ((UScalar.cast .U128 lo_num).val ≤ i2.val) := h1
      rw [u64_to_u128_val, vi2'] at this; omega
    obtain ⟨i4, hi4, vi4⟩ := u128_mul_exact 1000#u128 (UScalar.cast .U128 lo_num)
      (by rw [u64_to_u128_val, hu128]; change 1000 * _ ≤ _; omega)
    obtain ⟨i6, hi6, vi6⟩ := u128_mul_exact 10583#u128 (UScalar.cast .U128 lo_den)
      (by rw [u64_to_u128_val, hu128]; change 10583 * _ ≤ _; omega)
    have vi4' : i4.val = 1000 * lo_num.val := by simpa [u64_to_u128_val] using vi4
    have vi6' : i6.val = 10583 * lo_den.val := by simpa [u64_to_u128_val] using vi6
    simp only [h1, ↓reduceIte, bind_tc_ok, hi4, hi6]
    by_cases h2 : i4 > i6
    · have h2' : 10583 * lo_den.val < 1000 * lo_num.val := by
        have : i4.val > i6.val := h2; omega
      simp only [h2, ↓reduceIte]; congr 1
      exact Eq.symm (decide_eq_false (by omega))
    · have h2' : 1000 * lo_num.val ≤ 10583 * lo_den.val := by
        have : ¬ (i4.val > i6.val) := h2; omega
      obtain ⟨i8, hi8, vi8⟩ := u128_mul_exact 125#u128 (UScalar.cast .U128 hi_num)
        (by rw [u64_to_u128_val, hu128]; change 125 * _ ≤ _; omega)
      obtain ⟨i10, hi10, vi10⟩ := u128_mul_exact 1323#u128 (UScalar.cast .U128 hi_den)
        (by rw [u64_to_u128_val, hu128]; change 1323 * _ ≤ _; omega)
      have vi8' : i8.val = 125 * hi_num.val := by simpa [u64_to_u128_val] using vi8
      have vi10' : i10.val = 1323 * hi_den.val := by simpa [u64_to_u128_val] using vi10
      simp only [h2, ↓reduceIte, bind_tc_ok, hi8, hi10]
      congr 1
      by_cases h3 : i8 ≥ i10
      · have h3' : 1323 * hi_den.val ≤ 125 * hi_num.val := by
          have : i8.val ≥ i10.val := h3; omega
        rw [decide_eq_true h3, decide_eq_true ⟨h1', h2', h3'⟩]
      · have h3' : ¬ (1323 * hi_den.val ≤ 125 * hi_num.val) := by
          have : ¬ (i8.val ≥ i10.val) := h3; omega
        rw [decide_eq_false h3, decide_eq_false (fun ⟨_, _, h⟩ => h3' h)]

/-- **End-to-End frontier Soundness Bridge**:
WITHOUT ANY external assumption on `params`, whenever the live-extracted Rust kernel
`verify_spline_nonconvexity_and_repair params` returns `ok (core.result.Result.Ok audit)`:
1. The canonical Flow-2 witness bounds hold (`625/64 ≤ cap_p/d_nc`, `805/64 ≤ cap_m/d_nc`,
   `mid_val/d_nc ≤ 45/4`),
2. `0 < audit.double_gap_num.val`, the exact rational midpoint lower-bound gap identity holds:
   `((cap_p + cap_m) : ℝ) / (2 * d_nc) + (audit.double_gap_num.val : ℝ) / (2 * d_nc) = mid_val / d_nc`,
   the certified lower-bound gap satisfies `(audit.double_gap_num.val : ℝ) / (2 * d_nc) ≤ 5/64`, and
   it directly lower-bounds the actual `flow2Observable` midpoint non-convexity gap of the
   canonical admissible Flow-2 box masks `(w_+, w_-, w_0)` from
   `flow2_exact_nonconvexity_five_sixty_fourths`,
3. Conditionally, if `audit.bracket_above_ten_strict = true`, then the supplied conducting-box
   bracket satisfies the arithmetic ordering
   `10 < (lo_num : ℝ) / lo_den ≤ 10583/1000 < 1323/125 ≤ (hi_num : ℝ) / hi_den`. -/
theorem verify_spline_nonconvexity_and_repair_sound
    (params : SplineNonconvexityParams)
    (audit : SplineNonconvexityAudit)
    (hok : verify_spline_nonconvexity_and_repair params = ok (core.result.Result.Ok audit)) :
    (625 / 64 : ℝ) ≤ (params.cap_p.val : ℝ) / (params.d_nc.val : ℝ) ∧
    (805 / 64 : ℝ) ≤ (params.cap_m.val : ℝ) / (params.d_nc.val : ℝ) ∧
    (params.mid_val.val : ℝ) / (params.d_nc.val : ℝ) ≤ 45 / 4 ∧
    0 < audit.double_gap_num.val ∧
    ((params.cap_p.val : ℝ) + (params.cap_m.val : ℝ)) / (2 * (params.d_nc.val : ℝ)) +
      (audit.double_gap_num.val : ℝ) / (2 * (params.d_nc.val : ℝ)) =
      (params.mid_val.val : ℝ) / (params.d_nc.val : ℝ) ∧
    (audit.double_gap_num.val : ℝ) / (2 * (params.d_nc.val : ℝ)) ≤ 5 / 64 ∧
    (let wp := fun t : ℝ => 5 * (t * (1 - t)) + 5 * (t * (1 - t)) ^ 2
     let dwp := fun t : ℝ => (1 - 2 * t) * (5 + 10 * (t * (1 - t)))
     let wm := fun t : ℝ => 7 * (t * (1 - t)) - 5 * (t * (1 - t)) ^ 2
     let dwm := fun t : ℝ => (1 - 2 * t) * (7 - 10 * (t * (1 - t)))
     let w0 := fun t : ℝ => 6 * (t * (1 - t))
     let dw0 := fun t : ℝ => 6 * (1 - 2 * t)
     Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.IsAdmissibleBoxMask wp dwp ∧
       Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.IsAdmissibleBoxMask wm dwm ∧
       Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.IsAdmissibleBoxMask w0 dw0 ∧
       (∀ t : ℝ, (wp t + wm t) / 2 = w0 t ∧ (dwp t + dwm t) / 2 = dw0 t) ∧
       (audit.double_gap_num.val : ℝ) / (2 * (params.d_nc.val : ℝ)) ≤
         Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.flow2Observable w0 dw0 -
           (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.flow2Observable wp dwp +
             Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.flow2Observable wm dwm) / 2) ∧
    (audit.bracket_above_ten_strict = true →
      (10 : ℝ) < (params.lo_num.val : ℝ) / (params.lo_den.val : ℝ) ∧
      (params.lo_num.val : ℝ) / (params.lo_den.val : ℝ) ≤ 10583 / 1000 ∧
      (1323 / 125 : ℝ) ≤ (params.hi_num.val : ℝ) / (params.hi_den.val : ℝ) ∧
      (params.lo_num.val : ℝ) / (params.lo_den.val : ℝ) <
        (params.hi_num.val : ℝ) / (params.hi_den.val : ℝ)) := by
  have hu128 := u128_max_val
  unfold verify_spline_nonconvexity_and_repair at hok
  rw [spline_nonconvex_domain_ok_spec, bind_tc_ok] at hok
  by_cases hdom :
      1 ≤ params.d_nc.val ∧ params.d_nc.val ≤ 10000 ∧
      1 ≤ params.cap_p.val ∧ params.cap_p.val ≤ 1000000 ∧
      1 ≤ params.cap_m.val ∧ params.cap_m.val ≤ 1000000 ∧
      1 ≤ params.mid_val.val ∧ params.mid_val.val ≤ 1000000 ∧
      1 ≤ params.lo_num.val ∧ params.lo_num.val ≤ 1000000 ∧
      1 ≤ params.lo_den.val ∧ params.lo_den.val ≤ 100000 ∧
      1 ≤ params.hi_num.val ∧ params.hi_num.val ≤ 1000000 ∧
      1 ≤ params.hi_den.val ∧ params.hi_den.val ≤ 100000
  · rcases hdom with ⟨hd1, hd2, hcp1, hcp2, hcm1, hcm2, hm1, hm2, hln1, hln2, hld1, hld2, hhn1, hhn2, hhd1, hhd2⟩
    simp only [hd1, hd2, hcp1, hcp2, hcm1, hcm2, hm1, hm2, hln1, hln2, hld1, hld2, hhn1, hhn2, hhd1, hhd2,
      and_self, decide_true, ↓reduceIte, lift, bind_tc_ok] at hok
    rw [conducting_box_canonical_witness_bounds_ok_spec params.d_nc params.cap_p params.cap_m params.mid_val
      hd2 hcp2 hcm2 hm2, bind_tc_ok] at hok
    by_cases hwit :
        625 * params.d_nc.val ≤ 64 * params.cap_p.val ∧
        805 * params.d_nc.val ≤ 64 * params.cap_m.val ∧
        64 * params.mid_val.val ≤ 720 * params.d_nc.val
    · rcases hwit with ⟨hwp, hwm, hwmid⟩
      simp only [hwp, hwm, hwmid, and_self, decide_true, ↓reduceIte] at hok
      obtain ⟨two_mid, htm, vtm⟩ := u128_mul_exact 2#u128 (UScalar.cast .U128 params.mid_val)
        (by rw [u64_to_u128_val, hu128]; change 2 * _ ≤ _; omega)
      have vtm' : two_mid.val = 2 * params.mid_val.val := by simpa [u64_to_u128_val] using vtm
      obtain ⟨sum_caps, hsc, vsc⟩ := u128_add_exact (UScalar.cast .U128 params.cap_p) (UScalar.cast .U128 params.cap_m)
        (by rw [u64_to_u128_val, u64_to_u128_val, hu128]; omega)
      have vsc' : sum_caps.val = params.cap_p.val + params.cap_m.val := by
        simpa [u64_to_u128_val] using vsc
      simp only [htm, hsc, bind_tc_ok] at hok
      by_cases hle : two_mid ≤ sum_caps
      · simp [hle] at hok
      · have hgt : sum_caps.val < two_mid.val := by have : ¬ (two_mid.val ≤ sum_caps.val) := hle; omega
        obtain ⟨diff, hdiff, vdiff⟩ := u128_sub_exact two_mid sum_caps (by omega)
        have hdiff_lt : diff.val < 2 ^ 64 := by omega
        have hcast_gap : (UScalar.cast .U64 diff).val = 2 * params.mid_val.val - (params.cap_p.val + params.cap_m.val) := by
          rw [u128_val_cast_u64, Nat.mod_eq_of_lt hdiff_lt]; omega
        simp only [hle, ↓reduceIte, hdiff, bind_tc_ok] at hok
        rw [check_bracket_above_ten_spec params.lo_num params.lo_den params.hi_num params.hi_den
          hln2 hld2 hhn2 hhd2, bind_tc_ok, ok.injEq, core.result.Result.Ok.injEq] at hok
        rw [← hok]
        have hd_pos : (0 : ℝ) < (params.d_nc.val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_ne : (params.d_nc.val : ℝ) ≠ 0 := ne_of_gt hd_pos
        have hcp_r : (625 / 64 : ℝ) ≤ (params.cap_p.val : ℝ) / (params.d_nc.val : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) hd_pos]
          have hnat : 625 * params.d_nc.val ≤ params.cap_p.val * 64 := by omega
          exact_mod_cast hnat
        have hcm_r : (805 / 64 : ℝ) ≤ (params.cap_m.val : ℝ) / (params.d_nc.val : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) hd_pos]
          have hnat : 805 * params.d_nc.val ≤ params.cap_m.val * 64 := by omega
          exact_mod_cast hnat
        have hmid_r : (params.mid_val.val : ℝ) / (params.d_nc.val : ℝ) ≤ 45 / 4 := by
          rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 4)]
          have hmid_nat : 64 * params.mid_val.val ≤ 720 * params.d_nc.val := hwmid
          have hmid_real : (64 : ℝ) * (params.mid_val.val : ℝ) ≤ 720 * (params.d_nc.val : ℝ) := by
            exact_mod_cast hmid_nat
          linarith
        have hgap_r : ((UScalar.cast .U64 diff).val : ℝ) =
            2 * (params.mid_val.val : ℝ) - ((params.cap_p.val : ℝ) + (params.cap_m.val : ℝ)) := by
          have hsum_le : params.cap_p.val + params.cap_m.val ≤ 2 * params.mid_val.val := by omega
          rw [hcast_gap, Nat.cast_sub hsum_le]
          push_cast; ring
        have hgap_id :
            ((params.cap_p.val : ℝ) + (params.cap_m.val : ℝ)) / (2 * (params.d_nc.val : ℝ)) +
              ((UScalar.cast .U64 diff).val : ℝ) / (2 * (params.d_nc.val : ℝ)) =
              (params.mid_val.val : ℝ) / (params.d_nc.val : ℝ) := by
          rw [hgap_r]; field_simp [hd_ne]; ring
        have hgap_le : ((UScalar.cast .U64 diff).val : ℝ) / (2 * (params.d_nc.val : ℝ)) ≤ 5 / 64 := by
          have havg : ((params.cap_p.val : ℝ) + (params.cap_m.val : ℝ)) / (2 * (params.d_nc.val : ℝ)) =
              ((params.cap_p.val : ℝ) / (params.d_nc.val : ℝ) +
                (params.cap_m.val : ℝ) / (params.d_nc.val : ℝ)) / 2 := by
            field_simp [hd_ne]
          linarith
        have hflow2 := Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.flow2_exact_nonconvexity_five_sixty_fourths
        refine ⟨hcp_r, hcm_r, hmid_r, by rw [hcast_gap]; omega, hgap_id, hgap_le,
          ⟨hflow2.1, hflow2.2.1, hflow2.2.2.1, hflow2.2.2.2.1, le_trans hgap_le hflow2.2.2.2.2.2.2.2⟩, ?_⟩
        intro hbr
        dsimp only at hbr
        have ⟨hten_gt, hlo_ub, hhi_lb⟩ := of_decide_eq_true hbr
        have hld_pos : (0 : ℝ) < (params.lo_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hhd_pos : (0 : ℝ) < (params.hi_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (10 : ℝ) < (params.lo_num.val : ℝ) / (params.lo_den.val : ℝ) := by
          rw [lt_div_iff₀ hld_pos]; exact_mod_cast hten_gt
        have h2 : (params.lo_num.val : ℝ) / (params.lo_den.val : ℝ) ≤ 10583 / 1000 := by
          rw [div_le_div_iff₀ hld_pos (by norm_num : (0 : ℝ) < 1000)]
          have hnat : params.lo_num.val * 1000 ≤ 10583 * params.lo_den.val := by omega
          exact_mod_cast hnat
        have h3 : (1323 / 125 : ℝ) ≤ (params.hi_num.val : ℝ) / (params.hi_den.val : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 125) hhd_pos]
          have hnat : 1323 * params.hi_den.val ≤ params.hi_num.val * 125 := by omega
          exact_mod_cast hnat
        exact ⟨h1, h2, h3, by linarith⟩
    · simp [hwit] at hok
  · simp [hdom] at hok

end Mhd.PeriodicSteinKypTw2AeneasBridge
