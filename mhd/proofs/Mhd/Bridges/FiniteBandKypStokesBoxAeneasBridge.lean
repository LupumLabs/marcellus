import Mhd.Generated.FiniteBandKypStokesBoxCert
import Mhd.Frontiers.FiniteBandKypCornerStokesBoxFrontiers

/-!
# End-to-End Aeneas/Charon Refinement & Real-Analytic Soundness Bridge for Finite-Band KYP, Anisotropic Corner Stokes, Period-4 Gram-Anchored Stein, and Conducting-Box Verifiers

Connects ALL FOUR live Charon `0.1.232` (`nightly-2026-06-01`) + Aeneas `daa85d7e` extracted
`#![no_std]` Rust kernels in `Mhd.Generated.FiniteBandKypStokesBoxCert` (generated with zero
external axioms, zero opaque functions, and zero loops) unconditionally to the real-analytic
theorems in `Mhd.FiniteBandKypCornerStokesBoxFrontiers`:

1. **Section 1 (Extracted `verify_finite_band_kyp_barrier_and_dual` Unconditional Soundness)**:
   - Whenever `verify_finite_band_kyp_barrier_and_dual params = ok (Result.Ok audit)`, WITHOUT ANY
     external hypothesis on `params`:
     - `0 < W`, `1 < rho < 7/5`, `0 < h`, `27 * h^2 < 2`, `0 < t`,
     - `audit.strictly_beats_dual_barrier = true ↔ 147 < 64 * W^2 * rho * (7 - 5 * rho)`,
     - `audit.onset_w_beats_threshold = true ↔ 147 / 128 < W^2`,
     - Exact rational identities for `(w_curve, v_curve, lambda, gamma)` along `h`, and
     - Whenever `audit.objective_refuted_by_lifted_dual = true`, `t < 4 / 3` and by direct
       composition with `finite_band_kyp_lifted_dual_and_crossover`, NO real `(c1, c2, g)` can make
       both `gyroKypBlock6 ... W(h) ... t` and `gyroKypBlock6 ... V(h) ... t` PSD.

2. **Section 2 (Extracted `verify_stokes_layer_hanging_and_corner` Unconditional Soundness)**:
   - Whenever `verify_stokes_layer_hanging_and_corner params = ok (Result.Ok audit)`:
     - `audit.moment_mass_psd = true` implies `(m_bound • q4MomentN - q4MomentM) ⪰ 0`,
     - `audit.moment_stiffness_psd = true` implies `(d_bound • q4MomentN - q4MomentD) ⪰ 0`,
     - `audit.layer_energy_ceiling_certified = true` implies both PSD bounds and
       `m_bound^2 + (1 / 3) * d_bound * m_bound ≤ layer^2`,
     - `audit.two_stage_fortin_bound_met = true` implies `C_b + C_1 * (1 + C_b) ≤ 1 / min_beta`,
     - `audit.hanging_face_hadamard_capped = true` implies
       `∀ v : Fin 4 → ℝ, vᵀ (hangingFaceFiveCellE v) ≤ cap * (vᵀ v)` (via
       `hanging_face_five_cell_hadamard_bound`),
     - `audit.corner_within_cap = true` implies `cornerUpper4 ex ey ≤ corner_cap`, and
     - `audit.corner_exceeds_parabolic_floor = true` implies `25 / 3 < cornerUpper4 ex ey`.

3. **Section 3 (Extracted `verify_period4_gram_anchored_stein` Unconditional Soundness)**:
   - For ANY caller-supplied `4 x 4` integer matrices `params` such that
     `verify_period4_gram_anchored_stein params = ok (Result.Ok audit)`, letting
     `A0, A0Inv, U, N0, N1, N2, N3 : Matrix (Fin 4) (Fin 4) ℝ` be the decoded real matrices:
     - `A0 * A0Inv = 1` and the 4-phase monodromy equals `(1 / 16) • 1`,
     - `U` is injective and `R = Uᵀ * U` is strictly positive definite,
     - ALL FOUR cyclic metrics `N0, N1, N2, N3` are symmetric and strictly positive definite via
       their exact 4-block Gram anchors (`anchor_scale • U` plus `b_rest`),
     - ALL FOUR exact cyclic Stein identities
       `4 • N_j - A_jᵀ * N_{(j+1)%4} * A_j = residual_scale • (Uᵀ * U)` hold,
     - The row-0 Gershgorin margin of `R` equals `(audit.row0_gershgorin_margin : ℝ)`, and
     - Whenever `audit.constant_metric_refuted_by_rank2_dual = true`, NO single constant symmetric
       SPD matrix `P` satisfies both one-step Stein inequalities for `T_0 = (1/2) A0` and
       `T_1 = (1/2) A0ᵀ`.

4. **Section 4 (Extracted `verify_conducting_box_peano_and_shock_radii` Unconditional Soundness)**:
   - Whenever `verify_conducting_box_peano_and_shock_radii params = ok (Result.Ok audit)`:
     - `audit.mask_unit_integral_exact = true` implies the exact real integral
       `∫ t in (0 : ℝ)..1, (∑ k : Fin 5, a_k * (t * (1 - t)) ^ (k.val + 1)) = 1`,
     - `audit.relaxed_cap_below_1318_125 = true` implies `10 < pt ∧ pt ≤ cap ∧ cap ≤ 1318 / 125`,
     - `audit.peano_curvature_distance_consistent = true` implies `4 * b ≤ N ∧ b^3 / (36 * N) ≤ e_max^2`,
     - `audit.shock_radii_contraction_certified = true` implies by direct composition with
       `two_temp_shock_envelopes_and_radii_extractor` that
       `(y0 + y1 * lam + y2 * lam^2) + (z0 + z1 * lam - 1) * r + z2 * r^2 < 0`.
-/

namespace Mhd.FiniteBandKypStokesBoxAeneasBridge

open Aeneas Aeneas.Std Result Matrix BigOperators
open Mhd.Generated.FiniteBandKypStokesBox
open Mhd.Generated.FiniteBandKypStokesBox.finite_band_kyp_stokes_box_cert.kernel
open Mhd.Generated.FiniteBandKypStokesBox.finite_band_kyp_stokes_box_cert.kernel.finite_band_kyp
open Mhd.Generated.FiniteBandKypStokesBox.finite_band_kyp_stokes_box_cert.kernel.stokes_corner_hanging
open Mhd.Generated.FiniteBandKypStokesBox.finite_band_kyp_stokes_box_cert.kernel.period4_gram_stein
open Mhd.Generated.FiniteBandKypStokesBox.finite_band_kyp_stokes_box_cert.kernel.conducting_box_shock_peano
open Mhd.FiniteBandKypCornerStokesBoxFrontiers

set_option autoImplicit false

/-! ## Generic Aeneas Inversion Lemmas -/

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a : α, m = ok a ∧ f a = ok b := by
  cases hm : m with
  | ok a =>
    simp only [hm, bind_tc_ok] at h
    exact ⟨a, rfl, h⟩
  | fail e => simp [hm] at h
  | div => simp [hm] at h

private theorem u64_to_u128_val (x : U64) : (UScalar.cast .U128 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)

private theorem u64_to_i128_val (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have h : x.val < 2 ^ 127 := by
    have hx := x.hmax
    change x.val < 2 ^ 64 at hx
    omega
  simp only [UScalar.hcast, IScalar.val, UScalar.val, IScalarTy.numBits, UScalarTy.numBits]
  rw [BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.setWidth 128 x.bv).toNat = x.bv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  simp only [show 2 * x.bv.toNat < 2 ^ 128 by omega, ↓reduceIte]

private theorem i64_to_i128_val (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  have hx := x.hBounds
  simp only [IScalarTy.numBits, Int.bmod_def] at hx ⊢
  norm_num at hx ⊢; split_ifs <;> omega

private theorem i128_to_i64_val (x : I128) (hlo : I64.min ≤ x.val) (hhi : x.val ≤ I64.max) :
    (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  rw [I64.min_eq] at hlo; rw [I64.max_eq] at hhi
  simp only [IScalarTy.numBits, Int.bmod_def] at hlo hhi ⊢
  norm_num at hlo hhi ⊢; split_ifs <;> omega

private theorem u128_tryMk_inv {n : ℕ} {z : U128} (h : UScalar.tryMk .U128 n = ok z) : z.val = n := by
  simp only [UScalar.tryMk, UScalar.tryMkOpt, ofOption] at h
  split_ifs at h with hle
  · simp at h; rw [← h]; exact UScalar.ofNatCore_val_eq (by simp [UScalar.check_bounds] at hle; omega)

private theorem i128_tryMk_inv {n : ℤ} {z : I128} (h : IScalar.tryMk .I128 n = ok z) : z.val = n := by
  simp only [IScalar.tryMk, IScalar.tryMkOpt, ofOption] at h
  split_ifs at h with hle
  · simp at h; rw [← h]
    have hb : -(2 ^ 127 : ℤ) ≤ n ∧ n < 2 ^ 127 := by
      simpa [IScalar.check_bounds, IScalarTy.numBits] using hle
    change (BitVec.ofInt 128 n).toInt = n
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    norm_num at hb ⊢; split_ifs <;> omega

private theorem i64_tryMk_inv {n : ℤ} {z : I64} (h : IScalar.tryMk .I64 n = ok z) : z.val = n := by
  simp only [IScalar.tryMk, IScalar.tryMkOpt, ofOption] at h
  split_ifs at h with hle
  · simp at h; rw [← h]
    have hb : -(2 ^ 63 : ℤ) ≤ n ∧ n < 2 ^ 63 := by
      simpa [IScalar.check_bounds, IScalarTy.numBits] using hle
    change (BitVec.ofInt 64 n).toInt = n
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    norm_num at hb ⊢; split_ifs <;> omega

private theorem u128_add_inv {x y z : U128} (h : x + y = ok z) : z.val = x.val + y.val :=
  u128_tryMk_inv h

private theorem u128_sub_inv {x y z : U128} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  change UScalar.sub x y = ok z at h
  unfold UScalar.sub at h
  by_cases hlt : x.val < y.val
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    injection h with hz
    rw [← hz]
    refine ⟨by omega, ?_⟩
    have hx := x.hmax
    change x.val < 2 ^ 128 at hx
    simp only [UScalar.val, UScalarTy.numBits, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

private theorem u128_mul_inv {x y z : U128} (h : x * y = ok z) : z.val = x.val * y.val :=
  u128_tryMk_inv h

private theorem i128_add_inv {x y z : I128} (h : x + y = ok z) : z.val = x.val + y.val :=
  i128_tryMk_inv h

private theorem i128_sub_inv {x y z : I128} (h : x - y = ok z) : z.val = x.val - y.val :=
  i128_tryMk_inv h

private theorem i128_mul_inv {x y z : I128} (h : x * y = ok z) : z.val = x.val * y.val :=
  i128_tryMk_inv h

private theorem i128_neg_inv {x z : I128} (h : -. x = ok z) : z.val = -x.val :=
  i128_tryMk_inv h

private theorem i64_neg_inv {x z : I64} (h : -. x = ok z) : z.val = -x.val :=
  i64_tryMk_inv h

private theorem in_range_u64_true_inv {v lo hi : U64}
    (h : in_range_u64 v lo hi = ok true) : lo.val ≤ v.val ∧ v.val ≤ hi.val := by
  unfold in_range_u64 at h
  split_ifs at h with hge
  · injection h with hb
    have hle : v ≤ hi := of_decide_eq_true hb
    exact ⟨hge, hle⟩
  · simp at h

private theorem abs_i128_inv {x z : I128} (h : abs_i128 x = ok z) : z.val = |x.val| := by
  unfold abs_i128 at h
  split_ifs at h with hlt
  · have hneg := i128_neg_inv h
    have hltz : x.val < 0 := hlt
    rw [hneg, abs_of_neg hltz]
  · injection h with hz
    rw [← hz]
    have hgez : 0 ≤ x.val := by
      have : ¬ (x.val < 0) := hlt
      omega
    rw [abs_of_nonneg hgez]

private theorem array_index_inv {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = ok x) (hi : i.val < a.val.length) :
    x = a.val[i.val]'hi := by
  unfold Array.index_usize at h
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some v => ok v) = ok x at h
  rw [List.getElem?_eq_getElem hi] at h
  injection h with hx
  exact hx.symm

private theorem array4_len {α : Type} (a : Array α 4#usize) : a.val.length = 4 := a.property

private theorem array3_len {α : Type} (a : Array α 3#usize) : a.val.length = 3 := a.property

private theorem array5_len {α : Type} (a : Array α 5#usize) : a.val.length = 5 := a.property

private theorem uscalar_eq_of_val_eq {ty : UScalarTy} {x y : UScalar ty} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [UScalar.val] at h
  congr 1; exact BitVec.eq_of_toNat_eq h

private theorem iscalar_eq_of_val_eq {ty : IScalarTy} {x y : IScalar ty} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [IScalar.val] at h
  congr 1; exact BitVec.eq_of_toInt_eq h

private theorem bind_if_true_ok {m : Result Bool} {k : Result Bool}
    (h : (do let b ← m; if b = true then k else ok false) = ok true) :
    m = ok true ∧ k = ok true := by
  obtain ⟨b, hb, hk⟩ := bind_eq_ok h
  cases b
  · simp at hk
  · exact ⟨hb, by simpa using hk⟩

private theorem bind_if_true_res {α ε : Type} {m : Result Bool} {k : Result (core.result.Result α ε)}
    {e : ε} {a : α}
    (h : (do let b ← m; if b = true then k else ok (core.result.Result.Err e)) =
      ok (core.result.Result.Ok a)) :
    m = ok true ∧ k = ok (core.result.Result.Ok a) := by
  obtain ⟨b, hb, hk⟩ := bind_eq_ok h
  cases b
  · simp at hk
  · exact ⟨hb, by simpa using hk⟩

private theorem ite_false_ok {c : Prop} [Decidable c] {k : Result Bool}
    (h : (if c then ok false else k) = ok true) : ¬ c ∧ k = ok true := by
  by_cases hc : c
  · simp [hc] at h
  · exact ⟨hc, by simpa [hc] using h⟩

private theorem usize0_val : (0#usize).val = 0 := rfl
private theorem usize1_val : (1#usize).val = 1 := rfl
private theorem usize2_val : (2#usize).val = 2 := rfl
private theorem usize3_val : (3#usize).val = 3 := rfl
private theorem fin4_u0 {h : (0#usize).val < 4} : (⟨(0#usize).val, h⟩ : Fin 4) = 0 := rfl
private theorem fin4_u1 {h : (1#usize).val < 4} : (⟨(1#usize).val, h⟩ : Fin 4) = 1 := rfl
private theorem fin4_u2 {h : (2#usize).val < 4} : (⟨(2#usize).val, h⟩ : Fin 4) = 2 := rfl
private theorem fin4_u3 {h : (3#usize).val < 4} : (⟨(3#usize).val, h⟩ : Fin 4) = 3 := rfl

/-! ## Section 1: Extracted `verify_finite_band_kyp_barrier_and_dual` Unconditional Soundness -/

private theorem kyp_band_domain_ok_inv (p : FiniteBandKypParams)
    (h : kyp_band_domain_ok p = ok true) :
    1 ≤ p.w_num.val ∧ p.w_num.val ≤ 10000 ∧
    1 ≤ p.w_den.val ∧ p.w_den.val ≤ 10000 ∧
    1 ≤ p.rho_num.val ∧ p.rho_num.val ≤ 10000 ∧
    1 ≤ p.rho_den.val ∧ p.rho_den.val ≤ 10000 ∧
    1 ≤ p.h_num.val ∧ p.h_num.val ≤ 10000 ∧
    1 ≤ p.h_den.val ∧ p.h_den.val ≤ 10000 ∧
    1 ≤ p.t_num.val ∧ p.t_num.val ≤ 10000 ∧
    1 ≤ p.t_den.val ∧ p.t_den.val ≤ 10000 ∧
    p.rho_den.val < p.rho_num.val ∧
    5 * p.rho_num.val < 7 * p.rho_den.val ∧
    27 * p.h_num.val * p.h_num.val < 2 * p.h_den.val * p.h_den.val := by
  unfold kyp_band_domain_ok at h
  obtain ⟨hb, h⟩ := bind_if_true_ok h
  have hwn := in_range_u64_true_inv hb; simp only [MAX_KYP_BAND_PARAM] at hwn
  obtain ⟨hb1, h⟩ := bind_if_true_ok h
  have hwd := in_range_u64_true_inv hb1; simp only [MAX_KYP_BAND_PARAM] at hwd
  obtain ⟨hb2, h⟩ := bind_if_true_ok h
  have hrn := in_range_u64_true_inv hb2; simp only [MAX_KYP_BAND_PARAM] at hrn
  obtain ⟨hb3, h⟩ := bind_if_true_ok h
  have hrd := in_range_u64_true_inv hb3; simp only [MAX_KYP_BAND_PARAM] at hrd
  obtain ⟨hb4, h⟩ := bind_if_true_ok h
  have hhn := in_range_u64_true_inv hb4; simp only [MAX_KYP_BAND_PARAM] at hhn
  obtain ⟨hb5, h⟩ := bind_if_true_ok h
  have hhd := in_range_u64_true_inv hb5; simp only [MAX_KYP_BAND_PARAM] at hhd
  obtain ⟨hb6, h⟩ := bind_if_true_ok h
  have htn := in_range_u64_true_inv hb6; simp only [MAX_KYP_BAND_PARAM] at htn
  obtain ⟨hb7, h⟩ := bind_if_true_ok h
  have htd := in_range_u64_true_inv hb7; simp only [MAX_KYP_BAND_PARAM] at htd
  split_ifs at h with hle
  · simp at h
  · obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    split_ifs at h with hge
    · simp at h
    · obtain ⟨hn, hhn_l, h⟩ := bind_eq_ok h
      obtain ⟨hd, hhd_l, h⟩ := bind_eq_ok h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
      obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
      injection h with hlt
      have hlt' : i5.val < i7.val := of_decide_eq_true hlt
      injection hi with hi; subst hi
      injection hi2 with hi2; subst hi2
      injection hhn_l with hhn_l; subst hhn_l
      injection hhd_l with hhd_l; subst hhd_l
      have vi1 := u128_mul_inv hi1
      have vi3 := u128_mul_inv hi3
      have vi4 := u128_mul_inv hi4
      have vi5 := u128_mul_inv hi5
      have vi6 := u128_mul_inv hi6
      have vi7 := u128_mul_inv hi7
      rw [u64_to_u128_val] at vi1 vi3 vi4 vi6
      have hgt_r : p.rho_den.val < p.rho_num.val := by
        have : ¬ (p.rho_num ≤ p.rho_den) := hle
        change ¬ (p.rho_num.val ≤ p.rho_den.val) at this
        omega
      have hlt_75 : 5 * p.rho_num.val < 7 * p.rho_den.val := by
        have : ¬ (i1 ≥ i3) := hge
        change ¬ (i1.val ≥ i3.val) at this
        change i1.val = 5 * p.rho_num.val at vi1
        change i3.val = 7 * p.rho_den.val at vi3
        omega
      have hlt_h : 27 * p.h_num.val * p.h_num.val < 2 * p.h_den.val * p.h_den.val := by
        rw [vi5, vi4, vi7, vi6, u64_to_u128_val, u64_to_u128_val] at hlt'
        change 27 * p.h_num.val * p.h_num.val < 2 * p.h_den.val * p.h_den.val at hlt'
        exact hlt'
      exact ⟨hwn.1, hwn.2, hwd.1, hwd.2, hrn.1, hrn.2, hrd.1, hrd.2,
        hhn.1, hhn.2, hhd.1, hhd.2, htn.1, htn.2, htd.1, htd.2,
        hgt_r, hlt_75, hlt_h⟩

/-- **Unconditional Real-Analytic Soundness of Extracted `verify_finite_band_kyp_barrier_and_dual`**:
Whenever the live-extracted Rust kernel returns `ok (Result.Ok audit)`, without any external
hypothesis on `params`, all domain positivity/ordering bounds hold, `strictly_beats_dual_barrier`
and `onset_w_beats_threshold` exactly reflect the real inequalities `64 W^2 rho (7 - 5 rho) > 147`
and `W^2 > 147/128`, the rational curve fields equal `(W(h), V(h), lambda(h), gamma(h))`, and
whenever `audit.objective_refuted_by_lifted_dual = true`, NO real storage `(c1, c2, g)` can make
both `gyroKypBlock6` endpoints at `W(h)` and `V(h)` PSD at objective `t`. -/
theorem verify_finite_band_kyp_barrier_and_dual_sound
    (params : FiniteBandKypParams) (audit : FiniteBandKypAudit)
    (hok : verify_finite_band_kyp_barrier_and_dual params = ok (core.result.Result.Ok audit)) :
    let W : ℝ := (params.w_num.val : ℝ) / (params.w_den.val : ℝ)
    let rho : ℝ := (params.rho_num.val : ℝ) / (params.rho_den.val : ℝ)
    let h : ℝ := (params.h_num.val : ℝ) / (params.h_den.val : ℝ)
    let t : ℝ := (params.t_num.val : ℝ) / (params.t_den.val : ℝ)
    0 < W ∧ 1 < rho ∧ rho < 7 / 5 ∧ 0 < h ∧ 27 * h ^ 2 < 2 ∧ 0 < t ∧
    (audit.strictly_beats_dual_barrier = true ↔ 147 < 64 * W ^ 2 * rho * (7 - 5 * rho)) ∧
    (audit.onset_w_beats_threshold = true ↔ (147 / 128 : ℝ) < W ^ 2) ∧
    ((audit.w_curve_num.val : ℝ) / (audit.w_curve_den.val : ℝ) = (5 + 27 * h ^ 2) / (24 * h)) ∧
    ((audit.v_curve_num.val : ℝ) / (audit.v_curve_den.val : ℝ) = 7 / (24 * h)) ∧
    ((audit.lambda_num.val : ℝ) / (audit.lambda_den.val : ℝ) = (5 - 27 * h ^ 2) / 7) ∧
    ((audit.gamma_num.val : ℝ) / (audit.gamma_den.val : ℝ) =
      (11 - 9 * h ^ 2) * (13 + 27 * h ^ 2) / 28) ∧
    (audit.objective_refuted_by_lifted_dual = true →
      t < 4 / 3 ∧
      ∀ c1 c2 g : ℝ,
        ¬ ((∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g
                ((5 + 27 * h ^ 2) / (24 * h)) 2 (1 / 2) 0 (-1) t).mulVec v)) ∧
           (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g
                (7 / (24 * h)) 2 (1 / 2) 0 (-1) t).mulVec v)))) := by
  intro W rho h t
  unfold verify_finite_band_kyp_barrier_and_dual at hok
  obtain ⟨b, hb, hok⟩ := bind_eq_ok hok
  cases b
  · simp at hok
  · have hdom := kyp_band_domain_ok_inv params hb
    rcases hdom with ⟨hwn1, _, hwd1, _, hrn1, _, hrd1, _, hhn1, _, hhd1, _, htn1, _, htd1, _,
      hr_gt1, hr_lt75, hh_lt2⟩
    obtain ⟨wn, hwn_l, hok⟩ := bind_eq_ok hok; injection hwn_l with hwn_l; subst hwn_l
    obtain ⟨wd, hwd_l, hok⟩ := bind_eq_ok hok; injection hwd_l with hwd_l; subst hwd_l
    obtain ⟨rn, hrn_l, hok⟩ := bind_eq_ok hok; injection hrn_l with hrn_l; subst hrn_l
    obtain ⟨rd, hrd_l, hok⟩ := bind_eq_ok hok; injection hrd_l with hrd_l; subst hrd_l
    obtain ⟨hn, hhn_l, hok⟩ := bind_eq_ok hok; injection hhn_l with hhn_l; subst hhn_l
    obtain ⟨hd, hhd_l, hok⟩ := bind_eq_ok hok; injection hhd_l with hhd_l; subst hhd_l
    obtain ⟨tn, htn_l, hok⟩ := bind_eq_ok hok; injection htn_l with htn_l; subst htn_l
    obtain ⟨td, htd_l, hok⟩ := bind_eq_ok hok; injection htd_l with htd_l; subst htd_l
    obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
    obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
    obtain ⟨gap, hgap, hok⟩ := bind_eq_ok hok
    obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
    obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
    obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
    obtain ⟨lhs_b, hlhs_b, hok⟩ := bind_eq_ok hok
    obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
    obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
    obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
    obtain ⟨rhs_b, hrhs_b, hok⟩ := bind_eq_ok hok
    obtain ⟨i8, hi8, hok⟩ := bind_eq_ok hok
    obtain ⟨i9, hi9, hok⟩ := bind_eq_ok hok
    obtain ⟨i10, hi10, hok⟩ := bind_eq_ok hok
    obtain ⟨i11, hi11, hok⟩ := bind_eq_ok hok
    obtain ⟨i12, hi12, hok⟩ := bind_eq_ok hok
    obtain ⟨hn2, hhn2, hok⟩ := bind_eq_ok hok
    obtain ⟨hd2, hhd2, hok⟩ := bind_eq_ok hok
    obtain ⟨i13, hi13, hok⟩ := bind_eq_ok hok
    obtain ⟨i14, hi14, hok⟩ := bind_eq_ok hok
    obtain ⟨w_cn, hw_cn, hok⟩ := bind_eq_ok hok
    obtain ⟨i15, hi15, hok⟩ := bind_eq_ok hok
    obtain ⟨w_cd, hw_cd, hok⟩ := bind_eq_ok hok
    obtain ⟨v_cn, hv_cn, hok⟩ := bind_eq_ok hok
    obtain ⟨lam_n, hlam_n, hok⟩ := bind_eq_ok hok
    obtain ⟨lam_d, hlam_d, hok⟩ := bind_eq_ok hok
    obtain ⟨i16, hi16, hok⟩ := bind_eq_ok hok
    obtain ⟨i17, hi17, hok⟩ := bind_eq_ok hok
    obtain ⟨i18, hi18, hok⟩ := bind_eq_ok hok
    obtain ⟨i19, hi19, hok⟩ := bind_eq_ok hok
    obtain ⟨i20, hi20, hok⟩ := bind_eq_ok hok
    obtain ⟨gam_n, hgam_n, hok⟩ := bind_eq_ok hok
    obtain ⟨i21, hi21, hok⟩ := bind_eq_ok hok
    obtain ⟨gam_d, hgam_d, hok⟩ := bind_eq_ok hok
    injection hok with hres
    injection hres with haud
    subst haud
    have vi := u128_mul_inv hi; have vi1 := u128_mul_inv hi1
    have ⟨hgap_le, vgap⟩ := u128_sub_inv hgap
    have vi2 := u128_mul_inv hi2; have vi3 := u128_mul_inv hi3; have vi4 := u128_mul_inv hi4
    have vlhs_b := u128_mul_inv hlhs_b
    have vi5 := u128_mul_inv hi5; have vi6 := u128_mul_inv hi6; have vi7 := u128_mul_inv hi7
    have vrhs_b := u128_mul_inv hrhs_b
    have vi8 := u128_mul_inv hi8; have vi9 := u128_mul_inv hi9; have vi10 := u128_mul_inv hi10
    have vi11 := u128_mul_inv hi11; have vi12 := u128_mul_inv hi12
    have vhn2 := u128_mul_inv hhn2; have vhd2 := u128_mul_inv hhd2
    have vi13 := u128_mul_inv hi13; have vi14 := u128_mul_inv hi14
    have vw_cn := u128_add_inv hw_cn; have vi15 := u128_mul_inv hi15; have vw_cd := u128_mul_inv hw_cd
    have vv_cn := u128_mul_inv hv_cn
    have ⟨hlam_le, vlam_n⟩ := u128_sub_inv hlam_n; have vlam_d := u128_mul_inv hlam_d
    have vi16 := u128_mul_inv hi16; have vi17 := u128_mul_inv hi17
    have ⟨hi18_le, vi18⟩ := u128_sub_inv hi18
    have vi19 := u128_mul_inv hi19; have vi20 := u128_add_inv hi20
    have vgam_n := u128_mul_inv hgam_n; have vi21 := u128_mul_inv hi21; have vgam_d := u128_mul_inv hgam_d
    simp only [u64_to_u128_val] at vi vi1 vi2 vi3 vi4 vi5 vi6 vi7 vi8 vi9 vi10 vi11 vi12 vhn2 vhd2 vi15 vv_cn
    have hwn_p : (0 : ℝ) < (params.w_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwd_p : (0 : ℝ) < (params.w_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrn_p : (0 : ℝ) < (params.rho_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrd_p : (0 : ℝ) < (params.rho_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhn_p : (0 : ℝ) < (params.h_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhd_p : (0 : ℝ) < (params.h_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have htn_p : (0 : ℝ) < (params.t_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have htd_p : (0 : ℝ) < (params.t_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_p : 0 < W := div_pos hwn_p hwd_p
    have hr_1 : 1 < rho := by
      dsimp [rho]; rw [one_lt_div hrd_p]; exact_mod_cast hr_gt1
    have hr_75 : rho < 7 / 5 := by
      dsimp [rho]; rw [div_lt_div_iff₀ hrd_p (by norm_num : (0 : ℝ) < 5)]
      have hcast : (5 : ℝ) * (params.rho_num.val : ℝ) < 7 * (params.rho_den.val : ℝ) := by
        exact_mod_cast hr_lt75
      linarith
    have hh_p : 0 < h := div_pos hhn_p hhd_p
    have hh_2 : 27 * h ^ 2 < 2 := by
      dsimp [h]
      have hcast : (27 : ℝ) * (params.h_num.val : ℝ) * (params.h_num.val : ℝ) <
          2 * (params.h_den.val : ℝ) * (params.h_den.val : ℝ) := by exact_mod_cast hh_lt2
      have hden2 : (0 : ℝ) < (params.h_den.val : ℝ) ^ 2 := sq_pos_of_pos hhd_p
      rw [div_pow, mul_div_assoc', div_lt_iff₀ hden2]
      linarith
    have ht_p : 0 < t := div_pos htn_p htd_p
    refine ⟨hW_p, hr_1, hr_75, hh_p, hh_2, ht_p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- strictly_beats_dual_barrier
      change (decide (lhs_b.val > rhs_b.val) = true) ↔ 147 < 64 * W ^ 2 * rho * (7 - 5 * rho)
      rw [decide_eq_true_eq]
      have hlhs_n : lhs_b.val = 64 * params.w_num.val * params.w_num.val * params.rho_num.val *
          (7 * params.rho_den.val - 5 * params.rho_num.val) := by
        rw [vlhs_b, vi4, vi3, vi2, vgap, vi, vi1]; rfl
      have hrhs_n : rhs_b.val = 147 * params.w_den.val * params.w_den.val *
          params.rho_den.val * params.rho_den.val := by
        rw [vrhs_b, vi7, vi6, vi5]; rfl
      have hlhs_r : (lhs_b.val : ℝ) =
          64 * (params.w_num.val : ℝ) ^ 2 * (params.rho_num.val : ℝ) *
            (7 * (params.rho_den.val : ℝ) - 5 * (params.rho_num.val : ℝ)) := by
        rw [hlhs_n, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      have hrhs_r : (rhs_b.val : ℝ) =
          147 * (params.w_den.val : ℝ) ^ 2 * (params.rho_den.val : ℝ) ^ 2 := by
        rw [hrhs_n]; push_cast; ring
      have hden_pos : (0 : ℝ) < (params.w_den.val : ℝ) ^ 2 * (params.rho_den.val : ℝ) ^ 2 :=
        mul_pos (sq_pos_of_pos hwd_p) (sq_pos_of_pos hrd_p)
      constructor
      · intro hgt
        have hgt_r : (rhs_b.val : ℝ) < (lhs_b.val : ℝ) := by exact_mod_cast hgt
        rw [hlhs_r, hrhs_r] at hgt_r
        have h1 : 147 < (64 * (params.w_num.val : ℝ) ^ 2 * (params.rho_num.val : ℝ) *
            (7 * (params.rho_den.val : ℝ) - 5 * (params.rho_num.val : ℝ))) /
            ((params.w_den.val : ℝ) ^ 2 * (params.rho_den.val : ℝ) ^ 2) :=
          (lt_div_iff₀ hden_pos).mpr (by linarith)
        have h2 : (64 * (params.w_num.val : ℝ) ^ 2 * (params.rho_num.val : ℝ) *
            (7 * (params.rho_den.val : ℝ) - 5 * (params.rho_num.val : ℝ))) /
            ((params.w_den.val : ℝ) ^ 2 * (params.rho_den.val : ℝ) ^ 2) =
            64 * W ^ 2 * rho * (7 - 5 * rho) := by
          dsimp [W, rho]; field_simp [ne_of_gt hwd_p, ne_of_gt hrd_p]
        linarith
      · intro hgt
        have hgt_r : (rhs_b.val : ℝ) < (lhs_b.val : ℝ) := by
          rw [hlhs_r, hrhs_r]
          have h2 : 64 * W ^ 2 * rho * (7 - 5 * rho) *
              ((params.w_den.val : ℝ) ^ 2 * (params.rho_den.val : ℝ) ^ 2) =
              64 * (params.w_num.val : ℝ) ^ 2 * (params.rho_num.val : ℝ) *
                (7 * (params.rho_den.val : ℝ) - 5 * (params.rho_num.val : ℝ)) := by
            dsimp [W, rho]; field_simp [ne_of_gt hwd_p, ne_of_gt hrd_p]
          nlinarith
        exact_mod_cast hgt_r
    · -- onset_w_beats_threshold
      change (decide (i9.val > i10.val) = true) ↔ (147 / 128 : ℝ) < W ^ 2
      rw [decide_eq_true_eq]
      have h9n : i9.val = 128 * params.w_num.val * params.w_num.val := by rw [vi9, vi8]; rfl
      have h10n : i10.val = 147 * params.w_den.val * params.w_den.val := by rw [vi10, vi5]; rfl
      have h9 : (i9.val : ℝ) = 128 * (params.w_num.val : ℝ) ^ 2 := by rw [h9n]; push_cast; ring
      have h10 : (i10.val : ℝ) = 147 * (params.w_den.val : ℝ) ^ 2 := by rw [h10n]; push_cast; ring
      have hwd2 : (0 : ℝ) < (params.w_den.val : ℝ) ^ 2 := sq_pos_of_pos hwd_p
      constructor
      · intro hgt
        have hgt_r : (i10.val : ℝ) < (i9.val : ℝ) := by exact_mod_cast hgt
        rw [h9, h10] at hgt_r
        dsimp [W]; rw [div_pow, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 128) hwd2]; linarith only [hgt_r]
      · intro hgt
        have hgt_r : (i10.val : ℝ) < (i9.val : ℝ) := by
          rw [h9, h10]; dsimp [W] at hgt
          rw [div_pow, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 128) hwd2] at hgt; linarith only [hgt]
        exact_mod_cast hgt_r
    · -- w_curve
      dsimp [h]
      have hwcn_n : w_cn.val = 5 * (params.h_den.val * params.h_den.val) + 27 * (params.h_num.val * params.h_num.val) := by
        rw [vw_cn, vi13, vi14, vhd2, vhn2]; rfl
      have hwcd_n : w_cd.val = 24 * params.h_num.val * params.h_den.val := by
        rw [vw_cd, vi15, u64_to_u128_val]; rfl
      have hwcn : (w_cn.val : ℝ) = 5 * (params.h_den.val : ℝ) ^ 2 + 27 * (params.h_num.val : ℝ) ^ 2 := by
        rw [hwcn_n]; push_cast; ring
      have hwcd : (w_cd.val : ℝ) = 24 * (params.h_num.val : ℝ) * (params.h_den.val : ℝ) := by
        rw [hwcd_n]; push_cast; ring
      rw [hwcn, hwcd]; field_simp [ne_of_gt hhn_p, ne_of_gt hhd_p]
    · -- v_curve
      dsimp [h]
      have hvcn_n : v_cn.val = 7 * params.h_den.val := by rw [vv_cn]; rfl
      have hvcd_n : i15.val = 24 * params.h_num.val := by rw [vi15]; rfl
      have hvcn : (v_cn.val : ℝ) = 7 * (params.h_den.val : ℝ) := by rw [hvcn_n]; push_cast; ring
      have hvcd : (i15.val : ℝ) = 24 * (params.h_num.val : ℝ) := by rw [hvcd_n]; push_cast; ring
      rw [hvcn, hvcd]; field_simp [ne_of_gt hhn_p, ne_of_gt hhd_p]
    · -- lambda
      dsimp [h]
      have hln_n : lam_n.val = 5 * (params.h_den.val * params.h_den.val) - 27 * (params.h_num.val * params.h_num.val) := by
        rw [vlam_n, vi13, vi14, vhd2, vhn2]; rfl
      have hld_n : lam_d.val = 7 * (params.h_den.val * params.h_den.val) := by
        rw [vlam_d, vhd2]; rfl
      have hln : (lam_n.val : ℝ) = 5 * (params.h_den.val : ℝ) ^ 2 - 27 * (params.h_num.val : ℝ) ^ 2 := by
        rw [hln_n, Nat.cast_sub (by
          have : i14.val ≤ i13.val := hlam_le
          rw [vi13, vi14, vhd2, vhn2] at this
          exact this)]
        push_cast; ring
      have hld : (lam_d.val : ℝ) = 7 * (params.h_den.val : ℝ) ^ 2 := by
        rw [hld_n]; push_cast; ring
      rw [hln, hld]; field_simp [ne_of_gt hhd_p]
    · -- gamma
      dsimp [h]
      have hgn_n : gam_n.val =
          (11 * (params.h_den.val * params.h_den.val) - 9 * (params.h_num.val * params.h_num.val)) *
          (13 * (params.h_den.val * params.h_den.val) + 27 * (params.h_num.val * params.h_num.val)) := by
        rw [vgam_n, vi18, vi16, vi17, vi20, vi19, vi14, vhd2, vhn2]; rfl
      have hgd_n : gam_d.val = 28 * (params.h_den.val * params.h_den.val) * (params.h_den.val * params.h_den.val) := by
        rw [vgam_d, vi21, vhd2]; rfl
      have hgn : (gam_n.val : ℝ) =
          (11 * (params.h_den.val : ℝ) ^ 2 - 9 * (params.h_num.val : ℝ) ^ 2) *
          (13 * (params.h_den.val : ℝ) ^ 2 + 27 * (params.h_num.val : ℝ) ^ 2) := by
        rw [hgn_n, Nat.cast_mul, Nat.cast_sub (by
          have : i17.val ≤ i16.val := hi18_le
          rw [vi16, vi17, vhd2, vhn2] at this
          exact this)]
        push_cast; ring
      have hgd : (gam_d.val : ℝ) = 28 * (params.h_den.val : ℝ) ^ 4 := by
        rw [hgd_n]; push_cast; ring
      rw [hgn, hgd]; field_simp [ne_of_gt hhd_p]
    · -- objective_refuted_by_lifted_dual
      intro href
      change decide (i11.val < i12.val) = true at href
      rw [decide_eq_true_eq] at href
      have h11n : i11.val = 3 * params.t_num.val := by rw [vi11]; rfl
      have h12n : i12.val = 4 * params.t_den.val := by rw [vi12]; rfl
      have ht_lt : t < 4 / 3 := by
        have hlt_r : (i11.val : ℝ) < (i12.val : ℝ) := by exact_mod_cast href
        rw [h11n, h12n] at hlt_r; push_cast at hlt_r
        dsimp [t]; rw [div_lt_div_iff₀ htd_p (by norm_num : (0 : ℝ) < 3)]; linarith only [hlt_r]
      exact ⟨ht_lt, (finite_band_kyp_lifted_dual_and_crossover h hh_p hh_2).2.2.2.2.2.2.2 t ht_lt⟩

/-! ## Section 2: Extracted `verify_stokes_layer_hanging_and_corner` Unconditional Soundness -/

private theorem stokes_corner_domain_ok_inv (p : StokesLayerCornerParams)
    (h : stokes_corner_domain_ok p = ok true) :
    1 ≤ p.m_num.val ∧ 1 ≤ p.m_den.val ∧
    1 ≤ p.d_num.val ∧ 1 ≤ p.d_den.val ∧
    1 ≤ p.bubble_num.val ∧ 1 ≤ p.bubble_den.val ∧
    1 ≤ p.layer_num.val ∧ 1 ≤ p.layer_den.val ∧
    1 ≤ p.min_beta_num.val ∧ 1 ≤ p.min_beta_den.val ∧
    1 ≤ p.hanging_eig_cap.val ∧
    2 ≤ p.ex_den.val ∧ 1 ≤ p.ex_num.val ∧ 2 * p.ex_num.val ≤ p.ex_den.val ∧
    2 ≤ p.ey_den.val ∧ 1 ≤ p.ey_num.val ∧ 2 * p.ey_num.val ≤ p.ey_den.val ∧
    1 ≤ p.corner_cap_num.val ∧ 1 ≤ p.corner_cap_den.val := by
  unfold stokes_corner_domain_ok at h
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h1 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h2 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h3 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h4 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h5 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h6 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h7 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h8 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h9 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h10 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h11 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h12 := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have h13 := in_range_u64_true_inv hb
  by_cases hx0 : p.ex_num = 0#u64
  · simp [hx0] at h
  · simp only [hx0, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h; injection hi with hi; subst hi
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h; injection hi2 with hi2; subst hi2
    by_cases hx2 : i1 > UScalar.cast .U128 p.ex_den
    · simp [hx2] at h
    · simp only [hx2, ↓reduceIte] at h
      by_cases hy0 : p.ey_num = 0#u64
      · simp [hy0] at h
      · simp only [hy0, ↓reduceIte] at h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h; injection hi3 with hi3; subst hi3
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h; injection hi5 with hi5; subst hi5
        by_cases hy2 : i4 > UScalar.cast .U128 p.ey_den
        · simp [hy2] at h
        · simp only [hy2, ↓reduceIte] at h
          obtain ⟨hb, h⟩ := bind_if_true_ok h; have h14 := in_range_u64_true_inv hb
          obtain ⟨hb, _⟩ := bind_if_true_ok h; have h15 := in_range_u64_true_inv hb
          have vi1 := u128_mul_inv hi1
          have vi4 := u128_mul_inv hi4
          rw [u64_to_u128_val] at vi1 vi4
          have hx_pos : 1 ≤ p.ex_num.val := by
            have : p.ex_num.val ≠ 0 := fun hz => hx0 (uscalar_eq_of_val_eq (y := 0#u64) hz)
            omega
          have hy_pos : 1 ≤ p.ey_num.val := by
            have : p.ey_num.val ≠ 0 := fun hz => hy0 (uscalar_eq_of_val_eq (y := 0#u64) hz)
            omega
          have hx_le : 2 * p.ex_num.val ≤ p.ex_den.val := by
            have hng : ¬ (i1.val > (UScalar.cast .U128 p.ex_den).val) := hx2
            rw [u64_to_u128_val] at hng
            change i1.val = 2 * p.ex_num.val at vi1
            omega
          have hy_le : 2 * p.ey_num.val ≤ p.ey_den.val := by
            have hng : ¬ (i4.val > (UScalar.cast .U128 p.ey_den).val) := hy2
            rw [u64_to_u128_val] at hng
            change i4.val = 2 * p.ey_num.val at vi4
            omega
          exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1,
            h12.1, hx_pos, hx_le, h13.1, hy_pos, hy_le, h14.1, h15.1⟩

private theorem check_moment_mass_psd_sound (m_num m_den : U64) (hmd : 1 ≤ m_den.val)
    (hok : check_moment_mass_psd m_num m_den = ok true) :
    let m_b : ℝ := (m_num.val : ℝ) / (m_den.val : ℝ)
    ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((m_b • q4MomentN - q4MomentM).mulVec v) := by
  intro m_b v
  unfold check_moment_mass_psd at hok
  obtain ⟨mn, hmn, hok⟩ := bind_eq_ok hok; injection hmn with hmn; subst hmn
  obtain ⟨md, hmd_l, hok⟩ := bind_eq_ok hok; injection hmd_l with hmd_l; subst hmd_l
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨a00, ha00, hok⟩ := bind_eq_ok hok
  obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨a11, ha11, hok⟩ := bind_eq_ok hok
  obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
  obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
  obtain ⟨a22, ha22, hok⟩ := bind_eq_ok hok
  obtain ⟨a02, ha02, hok⟩ := bind_eq_ok hok
  split_ifs at hok with h0 h1 h2
  · simp at hok
  · simp at hok
  · simp at hok
  · obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
    obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
    injection hok with hge
    have hge' : i6.val ≥ i7.val := of_decide_eq_true hge
    have va00 : a00.val = 315 * (m_num.val : ℤ) - 350 * (m_den.val : ℤ) := by
      rw [i128_sub_inv ha00, i128_mul_inv hi, i128_mul_inv hi1, u64_to_i128_val, u64_to_i128_val]; rfl
    have va11 : a11.val = 105 * (m_num.val : ℤ) - 150 * (m_den.val : ℤ) := by
      rw [i128_sub_inv ha11, i128_mul_inv hi2, i128_mul_inv hi3, u64_to_i128_val, u64_to_i128_val]; rfl
    have va22 : a22.val = 63 * (m_num.val : ℤ) - 98 * (m_den.val : ℤ) := by
      rw [i128_sub_inv ha22, i128_mul_inv hi4, i128_mul_inv hi5, u64_to_i128_val, u64_to_i128_val]; rfl
    have va02 : a02.val = 35 * (m_den.val : ℤ) := by
      rw [i128_mul_inv ha02, u64_to_i128_val]; rfl
    have h0' : (0 : ℝ) ≤ (a00.val : ℝ) := by
      have : ¬ (a00.val < 0) := h0; exact_mod_cast (by omega : (0 : ℤ) ≤ a00.val)
    have h1' : (0 : ℝ) ≤ (a11.val : ℝ) := by
      have : ¬ (a11.val < 0) := h1; exact_mod_cast (by omega : (0 : ℤ) ≤ a11.val)
    have h2' : (0 : ℝ) ≤ (a22.val : ℝ) := by
      have : ¬ (a22.val < 0) := h2; exact_mod_cast (by omega : (0 : ℤ) ≤ a22.val)
    have hdet' : ((a02.val : ℝ)) ^ 2 ≤ (a00.val : ℝ) * (a22.val : ℝ) := by
      rw [i128_mul_inv hi6, i128_mul_inv hi7] at hge'
      have : (a02.val : ℝ) * (a02.val : ℝ) ≤ (a00.val : ℝ) * (a22.val : ℝ) := by exact_mod_cast hge'
      nlinarith
    have hmd_p : (0 : ℝ) < (m_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hquad : 315 * (m_den.val : ℝ) * dotProduct v ((m_b • q4MomentN - q4MomentM).mulVec v) =
        (a00.val : ℝ) * v 0 ^ 2 - 2 * (a02.val : ℝ) * v 0 * v 2 + (a22.val : ℝ) * v 2 ^ 2 +
        (a11.val : ℝ) * v 1 ^ 2 := by
      rw [va00, va11, va22, va02]; push_cast
      dsimp [m_b]
      simp [q4MomentN, q4MomentM, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      field_simp [ne_of_gt hmd_p]; ring
    have hnn : 0 ≤ (a00.val : ℝ) * v 0 ^ 2 - 2 * (a02.val : ℝ) * v 0 * v 2 + (a22.val : ℝ) * v 2 ^ 2 +
        (a11.val : ℝ) * v 1 ^ 2 := by
      by_cases ha0 : (a00.val : ℝ) = 0
      · have ha02_z : (a02.val : ℝ) = 0 := by nlinarith
        rw [ha0, ha02_z]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      · have ha0_p : 0 < (a00.val : ℝ) := lt_of_le_of_ne h0' (Ne.symm ha0)
        have hmul : (a00.val : ℝ) * ((a00.val : ℝ) * v 0 ^ 2 - 2 * (a02.val : ℝ) * v 0 * v 2 +
            (a22.val : ℝ) * v 2 ^ 2) =
            ((a00.val : ℝ) * v 0 - (a02.val : ℝ) * v 2) ^ 2 +
            ((a00.val : ℝ) * (a22.val : ℝ) - (a02.val : ℝ) ^ 2) * v 2 ^ 2 := by ring
        have hq02 : 0 ≤ (a00.val : ℝ) * v 0 ^ 2 - 2 * (a02.val : ℝ) * v 0 * v 2 +
            (a22.val : ℝ) * v 2 ^ 2 := by nlinarith [sq_nonneg ((a00.val : ℝ) * v 0 - (a02.val : ℝ) * v 2), sq_nonneg (v 2)]
        nlinarith [sq_nonneg (v 1)]
    nlinarith

private theorem check_moment_stiffness_psd_sound (d_num d_den : U64) (hdd : 1 ≤ d_den.val)
    (hok : check_moment_stiffness_psd d_num d_den = ok true) :
    let d_b : ℝ := (d_num.val : ℝ) / (d_den.val : ℝ)
    ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((d_b • q4MomentN - q4MomentD).mulVec v) := by
  intro d_b v
  unfold check_moment_stiffness_psd at hok
  obtain ⟨dn, hdn, hok⟩ := bind_eq_ok hok; injection hdn with hdn; subst hdn
  obtain ⟨dd, hdd_l, hok⟩ := bind_eq_ok hok; injection hdd_l with hdd_l; subst hdd_l
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨a00, ha00, hok⟩ := bind_eq_ok hok
  obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨a11, ha11, hok⟩ := bind_eq_ok hok
  obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
  obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
  obtain ⟨a22, ha22, hok⟩ := bind_eq_ok hok
  split_ifs at hok with h0 h1 h2
  · simp at hok
  · simp at hok
  · simp at hok
  · obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
    obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
    injection hok with hge
    have hge' : i6.val ≥ i7.val := of_decide_eq_true hge
    have va00 : a00.val = 15 * (d_num.val : ℤ) - 600 * (d_den.val : ℤ) := by
      rw [i128_sub_inv ha00, i128_mul_inv hi, i128_mul_inv hi1, u64_to_i128_val, u64_to_i128_val]; rfl
    have va11 : a11.val = 5 * (d_num.val : ℤ) - 300 * (d_den.val : ℤ) := by
      rw [i128_sub_inv ha11, i128_mul_inv hi2, i128_mul_inv hi3, u64_to_i128_val, u64_to_i128_val]; rfl
    have va22 : a22.val = 3 * (d_num.val : ℤ) - 420 * (d_den.val : ℤ) := by
      rw [i128_sub_inv ha22, i128_mul_inv hi4, i128_mul_inv hi5, u64_to_i128_val, u64_to_i128_val]; rfl
    have vi5 : i5.val = 420 * (d_den.val : ℤ) := by
      rw [i128_mul_inv hi5, u64_to_i128_val]; rfl
    have h0' : (0 : ℝ) ≤ (a00.val : ℝ) := by
      have : ¬ (a00.val < 0) := h0; exact_mod_cast (by omega : (0 : ℤ) ≤ a00.val)
    have h1' : (0 : ℝ) ≤ (a11.val : ℝ) := by
      have : ¬ (a11.val < 0) := h1; exact_mod_cast (by omega : (0 : ℤ) ≤ a11.val)
    have h2' : (0 : ℝ) ≤ (a22.val : ℝ) := by
      have : ¬ (a22.val < 0) := h2; exact_mod_cast (by omega : (0 : ℤ) ≤ a22.val)
    have hdet' : ((i5.val : ℝ)) ^ 2 ≤ (a00.val : ℝ) * (a22.val : ℝ) := by
      rw [i128_mul_inv hi6, i128_mul_inv hi7] at hge'
      have : (i5.val : ℝ) * (i5.val : ℝ) ≤ (a00.val : ℝ) * (a22.val : ℝ) := by exact_mod_cast hge'
      nlinarith
    have hdd_p : (0 : ℝ) < (d_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hquad : 15 * (d_den.val : ℝ) * dotProduct v ((d_b • q4MomentN - q4MomentD).mulVec v) =
        (a00.val : ℝ) * v 0 ^ 2 - 2 * (i5.val : ℝ) * v 0 * v 2 + (a22.val : ℝ) * v 2 ^ 2 +
        (a11.val : ℝ) * v 1 ^ 2 := by
      rw [va00, va11, va22, vi5]; push_cast
      dsimp [d_b]
      simp [q4MomentN, q4MomentD, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      field_simp [ne_of_gt hdd_p]; ring
    have hnn : 0 ≤ (a00.val : ℝ) * v 0 ^ 2 - 2 * (i5.val : ℝ) * v 0 * v 2 + (a22.val : ℝ) * v 2 ^ 2 +
        (a11.val : ℝ) * v 1 ^ 2 := by
      by_cases ha0 : (a00.val : ℝ) = 0
      · have hi5_z : (i5.val : ℝ) = 0 := by nlinarith
        rw [ha0, hi5_z]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      · have ha0_p : 0 < (a00.val : ℝ) := lt_of_le_of_ne h0' (Ne.symm ha0)
        have hmul : (a00.val : ℝ) * ((a00.val : ℝ) * v 0 ^ 2 - 2 * (i5.val : ℝ) * v 0 * v 2 +
            (a22.val : ℝ) * v 2 ^ 2) =
            ((a00.val : ℝ) * v 0 - (i5.val : ℝ) * v 2) ^ 2 +
            ((a00.val : ℝ) * (a22.val : ℝ) - (i5.val : ℝ) ^ 2) * v 2 ^ 2 := by ring
        have hq02 : 0 ≤ (a00.val : ℝ) * v 0 ^ 2 - 2 * (i5.val : ℝ) * v 0 * v 2 +
            (a22.val : ℝ) * v 2 ^ 2 := by nlinarith [sq_nonneg ((a00.val : ℝ) * v 0 - (i5.val : ℝ) * v 2), sq_nonneg (v 2)]
        nlinarith [sq_nonneg (v 1)]
    nlinarith

/-- **Unconditional Real-Analytic Soundness of Extracted `verify_stokes_layer_hanging_and_corner`**:
Whenever the live-extracted Rust kernel returns `ok (Result.Ok audit)`, every certified boolean
flag implies its exact real-analytic matrix PSD, two-stage Fortin, Hadamard eigenvalue, or
`cornerUpper4(ex, ey)` theorem from `Mhd.FiniteBandKypCornerStokesBoxFrontiers`. -/
theorem verify_stokes_layer_hanging_and_corner_sound
    (params : StokesLayerCornerParams) (audit : StokesLayerCornerAudit)
    (hok : verify_stokes_layer_hanging_and_corner params = ok (core.result.Result.Ok audit)) :
    let m_b : ℝ := (params.m_num.val : ℝ) / (params.m_den.val : ℝ)
    let d_b : ℝ := (params.d_num.val : ℝ) / (params.d_den.val : ℝ)
    let cb : ℝ := (params.bubble_num.val : ℝ) / (params.bubble_den.val : ℝ)
    let c1 : ℝ := (params.layer_num.val : ℝ) / (params.layer_den.val : ℝ)
    let min_beta : ℝ := (params.min_beta_num.val : ℝ) / (params.min_beta_den.val : ℝ)
    let ex : ℝ := (params.ex_num.val : ℝ) / (params.ex_den.val : ℝ)
    let ey : ℝ := (params.ey_num.val : ℝ) / (params.ey_den.val : ℝ)
    let corner_cap : ℝ := (params.corner_cap_num.val : ℝ) / (params.corner_cap_den.val : ℝ)
    0 < ex ∧ ex ≤ 1 / 2 ∧ 0 < ey ∧ ey ≤ 1 / 2 ∧
    (audit.moment_mass_psd = true →
      ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((m_b • q4MomentN - q4MomentM).mulVec v)) ∧
    (audit.moment_stiffness_psd = true →
      ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((d_b • q4MomentN - q4MomentD).mulVec v)) ∧
    (audit.layer_energy_ceiling_certified = true →
      (∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((m_b • q4MomentN - q4MomentM).mulVec v)) ∧
      (∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((d_b • q4MomentN - q4MomentD).mulVec v)) ∧
      m_b ^ 2 + (1 / 3 : ℝ) * d_b * m_b ≤ c1 ^ 2) ∧
    (audit.two_stage_fortin_bound_met = true →
      cb + c1 * (1 + cb) ≤ 1 / min_beta) ∧
    (audit.hanging_face_hadamard_capped = true →
      ∀ v : Fin 4 → ℝ,
        dotProduct v (hangingFaceFiveCellE.mulVec v) ≤
          (params.hanging_eig_cap.val : ℝ) * dotProduct v v) ∧
    (audit.corner_within_cap = true → cornerUpper4 ex ey ≤ corner_cap) ∧
    (audit.corner_exceeds_parabolic_floor = true → (25 / 3 : ℝ) < cornerUpper4 ex ey) := by
  intro m_b d_b cb c1 min_beta ex ey corner_cap
  unfold verify_stokes_layer_hanging_and_corner at hok
  obtain ⟨b, hb, hok⟩ := bind_eq_ok hok
  cases b
  · simp at hok
  · have hdom := stokes_corner_domain_ok_inv params hb
    rcases hdom with ⟨hmn1, hmd1, hdn1, hdd1, hbn1, hbd1, hln1, hld1, hmbn1, hmbd1, hcap1,
      hexd2, hexn1, hex_le, heyd2, heyn1, hey_le, hccn1, hccd1⟩
    obtain ⟨mm, hmm, hok⟩ := bind_eq_ok hok
    obtain ⟨ms, hms, hok⟩ := bind_eq_ok hok
    obtain ⟨le_c, hle_c, hok⟩ := bind_eq_ok hok
    obtain ⟨tsf, htsf, hok⟩ := bind_eq_ok hok
    obtain ⟨hfc, hhfc, hok⟩ := bind_eq_ok hok
    obtain ⟨⟨cn, cd⟩, hcorn, hok⟩ := bind_eq_ok hok
    obtain ⟨i, hi, hok⟩ := bind_eq_ok hok; injection hi with hi; subst hi
    obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
    obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok; injection hi2 with hi2; subst hi2
    obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
    obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
    obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
    injection hok with hres; injection hres with haud; subst haud
    have hexd_p : (0 : ℝ) < (params.ex_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexn_p : (0 : ℝ) < (params.ex_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have heyd_p : (0 : ℝ) < (params.ey_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have heyn_p : (0 : ℝ) < (params.ey_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hex_p : 0 < ex := div_pos hexn_p hexd_p
    have hey_p : 0 < ey := div_pos heyn_p heyd_p
    have hex_h : ex ≤ 1 / 2 := by
      dsimp [ex]; rw [div_le_div_iff₀ hexd_p (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) * (params.ex_num.val : ℝ) ≤ (params.ex_den.val : ℝ) := by exact_mod_cast hex_le
      linarith
    have hey_h : ey ≤ 1 / 2 := by
      dsimp [ey]; rw [div_le_div_iff₀ heyd_p (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) * (params.ey_num.val : ℝ) ≤ (params.ey_den.val : ℝ) := by exact_mod_cast hey_le
      linarith
    -- Decode corner_upper4_rational
    have hcorn_eq : (cn.val : ℝ) / (cd.val : ℝ) = cornerUpper4 ex ey ∧ (0 : ℝ) < (cd.val : ℝ) := by
      unfold corner_upper4_rational at hcorn
      obtain ⟨xn, hxn, hcorn⟩ := bind_eq_ok hcorn; injection hxn with hxn; subst hxn
      obtain ⟨xd, hxd, hcorn⟩ := bind_eq_ok hcorn; injection hxd with hxd; subst hxd
      obtain ⟨yn, hyn, hcorn⟩ := bind_eq_ok hcorn; injection hyn with hyn; subst hyn
      obtain ⟨yd, hyd, hcorn⟩ := bind_eq_ok hcorn; injection hyd with hyd; subst hyd
      obtain ⟨xd2, hxd2, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨xd4, hxd4, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨yd2, hyd2, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨yd4, hyd4, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨ox, hox, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨oy, hoy, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j0, hj0, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j1, hj1, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j2, hj2, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j3, hj3, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j4, hj4, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j5, hj5, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j6, hj6, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j7, hj7, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j8, hj8, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨num, hnum, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j9, hj9, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j10, hj10, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j11, hj11, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j12, hj12, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j13, hj13, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j14, hj14, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j15, hj15, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j16, hj16, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨j17, hj17, hcorn⟩ := bind_eq_ok hcorn
      obtain ⟨den, hden, hcorn⟩ := bind_eq_ok hcorn
      injection hcorn with hpair; injection hpair with hcn hcd; subst hcn; subst hcd
      have vxd2 := u128_mul_inv hxd2; have vxd4 := u128_mul_inv hxd4
      have vyd2 := u128_mul_inv hyd2; have vyd4 := u128_mul_inv hyd4
      have ⟨_, vox⟩ := u128_sub_inv hox; have ⟨_, voy⟩ := u128_sub_inv hoy
      have vj0 := u128_mul_inv hj0; have vj1 := u128_mul_inv hj1
      have vj2 := u128_mul_inv hj2; have vj3 := u128_mul_inv hj3
      have vj4 := u128_mul_inv hj4; have vj5 := u128_mul_inv hj5
      have vj6 := u128_mul_inv hj6; have vj7 := u128_mul_inv hj7
      have vj8 := u128_add_inv hj8; have vnum := u128_mul_inv hnum
      have vj9 := u128_mul_inv hj9; have vj10 := u128_mul_inv hj10
      have vj11 := u128_mul_inv hj11; have vj12 := u128_mul_inv hj12
      have vj13 := u128_mul_inv hj13; have vj14 := u128_mul_inv hj14
      have vj15 := u128_mul_inv hj15; have vj16 := u128_mul_inv hj16
      have ⟨hj17_le, vj17⟩ := u128_sub_inv hj17; have vden := u128_mul_inv hden
      simp only [u64_to_u128_val] at vxd2 vyd2 vox voy vj0 vj4 vj9 vj10 vj11 vj12 vj15 vj16
      have hox_pos : (0 : ℝ) < (params.ex_den.val : ℝ) - (params.ex_num.val : ℝ) := by
        have : params.ex_num.val < params.ex_den.val := by omega
        have : (params.ex_num.val : ℝ) < (params.ex_den.val : ℝ) := by exact_mod_cast this
        linarith
      have hoy_pos : (0 : ℝ) < (params.ey_den.val : ℝ) - (params.ey_num.val : ℝ) := by
        have : params.ey_num.val < params.ey_den.val := by omega
        have : (params.ey_num.val : ℝ) < (params.ey_den.val : ℝ) := by exact_mod_cast this
        linarith
      have hxy_pos : (0 : ℝ) < (params.ex_den.val : ℝ) * (params.ey_den.val : ℝ) -
          (params.ex_num.val : ℝ) * (params.ey_num.val : ℝ) := by nlinarith
      have hox_r : (ox.val : ℝ) = (params.ex_den.val : ℝ) - (params.ex_num.val : ℝ) := by
        rw [vox, Nat.cast_sub (by omega)]
      have hoy_r : (oy.val : ℝ) = (params.ey_den.val : ℝ) - (params.ey_num.val : ℝ) := by
        rw [voy, Nat.cast_sub (by omega)]
      have hj17_r : (j17.val : ℝ) =
          (params.ex_den.val : ℝ) * (params.ey_den.val : ℝ) -
          (params.ex_num.val : ℝ) * (params.ey_num.val : ℝ) := by
        rw [vj17, Nat.cast_sub hj17_le, vj15, vj16]; push_cast; ring
      have hcd_n : den.val =
          3 * params.ex_den.val * params.ey_den.val * params.ex_num.val * params.ey_num.val *
            ox.val * oy.val * j17.val := by
        rw [vden, vj14, vj13, vj12, vj11, vj10, vj9]; rfl
      have hcn_n : num.val =
          25 * (params.ey_num.val * params.ey_num.val * params.ey_num.val *
              ((params.ex_den.val * params.ex_den.val) * (params.ex_den.val * params.ex_den.val)) * oy.val +
            params.ex_num.val * params.ex_num.val * params.ex_num.val *
              ((params.ey_den.val * params.ey_den.val) * (params.ey_den.val * params.ey_den.val)) * ox.val) := by
        rw [vnum, vj8, vj3, vj2, vj1, vj0, vj7, vj6, vj5, vj4, vxd4, vxd2, vyd4, vyd2]; rfl
      have hcd_r : (den.val : ℝ) =
          3 * (params.ex_den.val : ℝ) * (params.ey_den.val : ℝ) *
          (params.ex_num.val : ℝ) * (params.ey_num.val : ℝ) *
          ((params.ex_den.val : ℝ) - (params.ex_num.val : ℝ)) *
          ((params.ey_den.val : ℝ) - (params.ey_num.val : ℝ)) *
          ((params.ex_den.val : ℝ) * (params.ey_den.val : ℝ) -
            (params.ex_num.val : ℝ) * (params.ey_num.val : ℝ)) := by
        rw [hcd_n]; push_cast; rw [hox_r, hoy_r, hj17_r]
      have hcn_r : (num.val : ℝ) =
          25 * ((params.ey_num.val : ℝ) ^ 3 * (params.ex_den.val : ℝ) ^ 4 *
              ((params.ey_den.val : ℝ) - (params.ey_num.val : ℝ)) +
            (params.ex_num.val : ℝ) ^ 3 * (params.ey_den.val : ℝ) ^ 4 *
              ((params.ex_den.val : ℝ) - (params.ex_num.val : ℝ))) := by
        rw [hcn_n]; push_cast; rw [hox_r, hoy_r]; ring
      have hcd_pos : (0 : ℝ) < (den.val : ℝ) := by rw [hcd_r]; positivity
      refine ⟨?_, hcd_pos⟩
      have hxn_eq : (params.ex_num.val : ℝ) = ex * (params.ex_den.val : ℝ) := by
        dsimp [ex]; field_simp [ne_of_gt hexd_p]
      have hyn_eq : (params.ey_num.val : ℝ) = ey * (params.ey_den.val : ℝ) := by
        dsimp [ey]; field_simp [ne_of_gt heyd_p]
      have h1x : 1 - ex ≠ 0 := by linarith only [hex_h]
      have h1y : 1 - ey ≠ 0 := by linarith only [hey_h]
      have h1xy : 1 - ex * ey ≠ 0 := ne_of_gt (by nlinarith only [hex_p, hex_h, hey_p, hey_h])
      rw [hcn_r, hcd_r, hxn_eq, hyn_eq]
      unfold cornerUpper4
      have hfac_n :
          25 * ((ey * (params.ey_den.val : ℝ)) ^ 3 * (params.ex_den.val : ℝ) ^ 4 *
              ((params.ey_den.val : ℝ) - ey * (params.ey_den.val : ℝ)) +
            (ex * (params.ex_den.val : ℝ)) ^ 3 * (params.ey_den.val : ℝ) ^ 4 *
              ((params.ex_den.val : ℝ) - ex * (params.ex_den.val : ℝ))) =
          ((params.ex_den.val : ℝ) ^ 4 * (params.ey_den.val : ℝ) ^ 4) *
            (25 * (ey ^ 3 * (1 - ey) + ex ^ 3 * (1 - ex))) := by ring
      have hfac_d :
          3 * (params.ex_den.val : ℝ) * (params.ey_den.val : ℝ) *
            (ex * (params.ex_den.val : ℝ)) * (ey * (params.ey_den.val : ℝ)) *
            ((params.ex_den.val : ℝ) - ex * (params.ex_den.val : ℝ)) *
            ((params.ey_den.val : ℝ) - ey * (params.ey_den.val : ℝ)) *
            ((params.ex_den.val : ℝ) * (params.ey_den.val : ℝ) -
              ex * (params.ex_den.val : ℝ) * (ey * (params.ey_den.val : ℝ))) =
          ((params.ex_den.val : ℝ) ^ 4 * (params.ey_den.val : ℝ) ^ 4) *
            (3 * ex * ey * (1 - ex) * (1 - ey) * (1 - ex * ey)) := by ring
      rw [hfac_n, hfac_d, mul_div_mul_left _ _ (by positivity)]
      field_simp [ne_of_gt hex_p, ne_of_gt hey_p, h1x, h1y, h1xy]
    refine ⟨hex_p, hex_h, hey_p, hey_h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro htrue; subst htrue; exact check_moment_mass_psd_sound params.m_num params.m_den hmd1 hmm
    · intro htrue; subst htrue; exact check_moment_stiffness_psd_sound params.d_num params.d_den hdd1 hms
    · -- layer_energy_ceiling_certified
      intro htrue; subst htrue
      unfold check_layer_energy_ceiling at hle_c
      cases mm; · simp at hle_c
      cases ms; · simp at hle_c
      obtain ⟨mn, hmn, hle_c⟩ := bind_eq_ok hle_c; injection hmn with hmn; subst hmn
      obtain ⟨md, hmd_l, hle_c⟩ := bind_eq_ok hle_c; injection hmd_l with hmd_l; subst hmd_l
      obtain ⟨dn, hdn, hle_c⟩ := bind_eq_ok hle_c; injection hdn with hdn; subst hdn
      obtain ⟨dd, hdd_l, hle_c⟩ := bind_eq_ok hle_c; injection hdd_l with hdd_l; subst hdd_l
      obtain ⟨ln, hln, hle_c⟩ := bind_eq_ok hle_c; injection hln with hln; subst hln
      obtain ⟨ld, hld_l, hle_c⟩ := bind_eq_ok hle_c; injection hld_l with hld_l; subst hld_l
      obtain ⟨k0, hk0, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k1, hk1, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k2, hk2, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k3, hk3, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k4, hk4, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k5, hk5, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k6, hk6, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨lhs, hlhs, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k7, hk7, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k8, hk8, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k9, hk9, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨k10, hk10, hle_c⟩ := bind_eq_ok hle_c
      obtain ⟨rhs, hrhs, hle_c⟩ := bind_eq_ok hle_c
      injection hle_c with hle_b
      have hle_n : lhs.val ≤ rhs.val := of_decide_eq_true hle_b
      have hle_n' :
          (3 * params.m_num.val * params.m_num.val * params.d_den.val +
            params.d_num.val * params.m_num.val * params.m_den.val) *
            params.layer_den.val * params.layer_den.val ≤
          3 * params.m_den.val * params.m_den.val * params.d_den.val *
            params.layer_num.val * params.layer_num.val := by
        rw [u128_mul_inv hlhs, u128_mul_inv hk6, u128_add_inv hk5, u128_mul_inv hk2, u128_mul_inv hk1,
          u128_mul_inv hk0, u128_mul_inv hk4, u128_mul_inv hk3,
          u128_mul_inv hrhs, u128_mul_inv hk10, u128_mul_inv hk9, u128_mul_inv hk8, u128_mul_inv hk7] at hle_n
        simp only [u64_to_u128_val] at hle_n
        exact hle_n
      have hle_r :
          (3 * (params.m_num.val : ℝ) ^ 2 * (params.d_den.val : ℝ) +
            (params.d_num.val : ℝ) * (params.m_num.val : ℝ) * (params.m_den.val : ℝ)) *
            (params.layer_den.val : ℝ) ^ 2 ≤
          3 * (params.m_den.val : ℝ) ^ 2 * (params.d_den.val : ℝ) * (params.layer_num.val : ℝ) ^ 2 := by
        have hcast :
            (((3 * params.m_num.val * params.m_num.val * params.d_den.val +
              params.d_num.val * params.m_num.val * params.m_den.val) *
              params.layer_den.val * params.layer_den.val : ℕ) : ℝ) ≤
            ((3 * params.m_den.val * params.m_den.val * params.d_den.val *
              params.layer_num.val * params.layer_num.val : ℕ) : ℝ) := by exact_mod_cast hle_n'
        push_cast at hcast; linarith only [hcast]
      have hmd_p : (0 : ℝ) < (params.m_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdd_p : (0 : ℝ) < (params.d_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hld_p : (0 : ℝ) < (params.layer_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : (0 : ℝ) < 3 * (params.m_den.val : ℝ) ^ 2 * (params.d_den.val : ℝ) * (params.layer_den.val : ℝ) ^ 2 := by
        positivity
      have hdiff : 0 ≤ (c1 ^ 2 - (m_b ^ 2 + (1 / 3 : ℝ) * d_b * m_b)) *
          (3 * (params.m_den.val : ℝ) ^ 2 * (params.d_den.val : ℝ) * (params.layer_den.val : ℝ) ^ 2) := by
        have heq : (c1 ^ 2 - (m_b ^ 2 + (1 / 3 : ℝ) * d_b * m_b)) *
            (3 * (params.m_den.val : ℝ) ^ 2 * (params.d_den.val : ℝ) * (params.layer_den.val : ℝ) ^ 2) =
            3 * (params.m_den.val : ℝ) ^ 2 * (params.d_den.val : ℝ) * (params.layer_num.val : ℝ) ^ 2 -
            (3 * (params.m_num.val : ℝ) ^ 2 * (params.d_den.val : ℝ) +
              (params.d_num.val : ℝ) * (params.m_num.val : ℝ) * (params.m_den.val : ℝ)) *
              (params.layer_den.val : ℝ) ^ 2 := by
          dsimp [c1, m_b, d_b]; field_simp [ne_of_gt hmd_p, ne_of_gt hdd_p, ne_of_gt hld_p]
        rw [heq]; linarith only [hle_r]
      exact ⟨check_moment_mass_psd_sound params.m_num params.m_den hmd1 hmm,
        check_moment_stiffness_psd_sound params.d_num params.d_den hdd1 hms,
        by nlinarith only [hden_pos, hdiff]⟩
    · -- two_stage_fortin_bound_met
      intro htrue; subst htrue
      unfold check_two_stage_fortin at htsf
      obtain ⟨bn, hbn, htsf⟩ := bind_eq_ok htsf; injection hbn with hbn; subst hbn
      obtain ⟨bd, hbd, htsf⟩ := bind_eq_ok htsf; injection hbd with hbd; subst hbd
      obtain ⟨ln, hln, htsf⟩ := bind_eq_ok htsf; injection hln with hln; subst hln
      obtain ⟨ld, hld, htsf⟩ := bind_eq_ok htsf; injection hld with hld; subst hld
      obtain ⟨mn, hmn, htsf⟩ := bind_eq_ok htsf; injection hmn with hmn; subst hmn
      obtain ⟨md, hmd, htsf⟩ := bind_eq_ok htsf; injection hmd with hmd; subst hmd
      obtain ⟨k0, hk0, htsf⟩ := bind_eq_ok htsf
      obtain ⟨k1, hk1, htsf⟩ := bind_eq_ok htsf
      obtain ⟨k2, hk2, htsf⟩ := bind_eq_ok htsf
      obtain ⟨k3, hk3, htsf⟩ := bind_eq_ok htsf
      obtain ⟨lhs, hlhs, htsf⟩ := bind_eq_ok htsf
      obtain ⟨k4, hk4, htsf⟩ := bind_eq_ok htsf
      obtain ⟨rhs, hrhs, htsf⟩ := bind_eq_ok htsf
      injection htsf with hle_b
      have hle_n : lhs.val ≤ rhs.val := of_decide_eq_true hle_b
      have hle_r : (lhs.val : ℝ) ≤ (rhs.val : ℝ) := by exact_mod_cast hle_n
      rw [u128_mul_inv hlhs, u128_add_inv hk3, u128_mul_inv hk0, u128_mul_inv hk2, u128_add_inv hk1,
        u128_mul_inv hrhs, u128_mul_inv hk4] at hle_r
      simp only [u64_to_u128_val] at hle_r; push_cast at hle_r
      have hbd_p : (0 : ℝ) < (params.bubble_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hld_p : (0 : ℝ) < (params.layer_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmn_p : (0 : ℝ) < (params.min_beta_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmd_p : (0 : ℝ) < (params.min_beta_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : (0 : ℝ) < (params.bubble_den.val : ℝ) * (params.layer_den.val : ℝ) * (params.min_beta_num.val : ℝ) := by
        positivity
      have hdiff : 0 ≤ (1 / min_beta - (cb + c1 * (1 + cb))) *
          ((params.bubble_den.val : ℝ) * (params.layer_den.val : ℝ) * (params.min_beta_num.val : ℝ)) := by
        have heq : (1 / min_beta - (cb + c1 * (1 + cb))) *
            ((params.bubble_den.val : ℝ) * (params.layer_den.val : ℝ) * (params.min_beta_num.val : ℝ)) =
            (params.bubble_den.val : ℝ) * (params.layer_den.val : ℝ) * (params.min_beta_den.val : ℝ) -
            ((params.bubble_num.val : ℝ) * (params.layer_den.val : ℝ) +
              (params.layer_num.val : ℝ) * ((params.bubble_den.val : ℝ) + (params.bubble_num.val : ℝ))) *
              (params.min_beta_num.val : ℝ) := by
          dsimp [min_beta, cb, c1]; field_simp [ne_of_gt hbd_p, ne_of_gt hld_p, ne_of_gt hmn_p, ne_of_gt hmd_p]
        rw [heq]; linarith only [hle_r]
      nlinarith only [hden_pos, hdiff]
    · -- hanging_face_hadamard_capped
      intro htrue v; subst htrue
      unfold check_hanging_face_cap at hhfc
      obtain ⟨c, hc, hhfc⟩ := bind_eq_ok hhfc; injection hc with hc; subst hc
      obtain ⟨k0, hk0, hhfc⟩ := bind_eq_ok hhfc
      split_ifs at hhfc with hge0
      · obtain ⟨k1, hk1, hhfc⟩ := bind_eq_ok hhfc
        split_ifs at hhfc with hge1
        · obtain ⟨k2, hk2, hhfc⟩ := bind_eq_ok hhfc
          injection hhfc with hge2
          have hge2' : k2.val ≥ 65536 := of_decide_eq_true hge2
          have vk0 := u128_mul_inv hk0
          have vk1 := u128_mul_inv hk1
          have vk2 := u128_mul_inv hk2
          simp only [u64_to_u128_val] at vk0 vk1 vk2
          have hc0 : (1872 / 25 : ℝ) ≤ (params.hanging_eig_cap.val : ℝ) := by
            have h1 : (1872 : ℝ) ≤ 25 * (params.hanging_eig_cap.val : ℝ) := by
              have : 1872 ≤ 25 * params.hanging_eig_cap.val := by
                change 1872 ≤ k0.val at hge0; rw [vk0] at hge0; exact hge0
              exact_mod_cast this
            linarith only [h1]
          have hc1 : (29696 / 175 : ℝ) ≤ (params.hanging_eig_cap.val : ℝ) := by
            have h1 : (29696 : ℝ) ≤ 175 * (params.hanging_eig_cap.val : ℝ) := by
              have : 29696 ≤ 175 * params.hanging_eig_cap.val := by
                change 29696 ≤ k1.val at hge1; rw [vk1] at hge1; exact hge1
              exact_mod_cast this
            linarith only [h1]
          have hc2 : (65536 / 245 : ℝ) ≤ (params.hanging_eig_cap.val : ℝ) := by
            have h1 : (65536 : ℝ) ≤ 245 * (params.hanging_eig_cap.val : ℝ) := by
              have : 65536 ≤ 245 * params.hanging_eig_cap.val := by
                rw [vk2] at hge2'; exact hge2'
              exact_mod_cast this
            linarith only [h1]
          have hdiag := hanging_face_five_cell_hadamard_bound.2.2.2.2.1 v
          have hparseval :
              ((v 0 + v 1 + v 2 + v 3) / 2) ^ 2 +
              ((v 0 + v 1 - v 2 - v 3) / 2) ^ 2 +
              ((v 0 - v 1 + v 2 - v 3) / 2) ^ 2 +
              ((v 0 - v 1 - v 2 + v 3) / 2) ^ 2 = dotProduct v v := by
            simp [dotProduct, Fin.sum_univ_four]; ring
          rw [hdiag, ← hparseval]
          nlinarith only [hc0, hc1, hc2,
            sq_nonneg ((v 0 + v 1 + v 2 + v 3) / 2),
            sq_nonneg ((v 0 + v 1 - v 2 - v 3) / 2),
            sq_nonneg ((v 0 - v 1 + v 2 - v 3) / 2),
            sq_nonneg ((v 0 - v 1 - v 2 + v 3) / 2)]
        · simp at hhfc
      · simp at hhfc
    · -- corner_within_cap
      intro htrue
      change decide (i1.val ≤ i3.val) = true at htrue
      rw [decide_eq_true_eq] at htrue
      have hle_r : (i1.val : ℝ) ≤ (i3.val : ℝ) := by exact_mod_cast htrue
      rw [u128_mul_inv hi1, u128_mul_inv hi3, u64_to_u128_val, u64_to_u128_val] at hle_r
      push_cast at hle_r
      have hccd_p : (0 : ℝ) < (params.corner_cap_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← hcorn_eq.1]
      dsimp [corner_cap]
      rw [div_le_div_iff₀ hcorn_eq.2 hccd_p]; linarith only [hle_r]
    · -- corner_exceeds_parabolic_floor
      intro htrue
      change decide (i4.val > i5.val) = true at htrue
      rw [decide_eq_true_eq] at htrue
      have hgt_n : 25 * cd.val < 3 * cn.val := by
        rw [u128_mul_inv hi4, u128_mul_inv hi5] at htrue; exact htrue
      have hgt_r : 25 * (cd.val : ℝ) < 3 * (cn.val : ℝ) := by exact_mod_cast hgt_n
      rw [← hcorn_eq.1]
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hcorn_eq.2]; linarith only [hgt_r]

/-! ## Section 3: Extracted `verify_period4_gram_anchored_stein` Unconditional Soundness -/

/-- Decode a Rust `[[i64; 4]; 4]` array into an exact integer `Matrix (Fin 4) (Fin 4) ℤ`. -/
def mat4Z (m : Array (Array I64 4#usize) 4#usize) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => ((m.val[i.val]'(by have := array4_len m; omega)).val[j.val]'(by
    have := array4_len (m.val[i.val]'(by have := array4_len m; omega)); omega)).val

/-- Decode a Rust `[[i64; 4]; 4]` array into a real `Matrix (Fin 4) (Fin 4) ℝ`. -/
def mat4R (m : Array (Array I64 4#usize) 4#usize) : Matrix (Fin 4) (Fin 4) ℝ :=
  (mat4Z m).map Int.cast

/-- Decode the `k`-th `Mat4` (`k : Fin 3`) from a Rust `[Mat4; 3]` array into `Matrix (Fin 4) (Fin 4) ℝ`. -/
def b3Mat4R (b : Array (Array (Array I64 4#usize) 4#usize) 3#usize) (k : Fin 3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  mat4R (b.val[k.val]'(by have := array3_len b; omega))

private theorem mat4_entry_index_inv (m : Array (Array I64 4#usize) 4#usize)
    (i j : Usize) (hi : i.val < 4) (hj : j.val < 4)
    {row : Array I64 4#usize} {x : I64}
    (hr : Array.index_usize m i = ok row) (hc : Array.index_usize row j = ok x) :
    x.val = mat4Z m ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  have h1 := array_index_inv hr (by have := array4_len m; omega)
  subst h1
  have h2 := array_index_inv hc (by have := array4_len (m.val[i.val]'(by have := array4_len m; omega)); omega)
  subst h2
  rfl

private theorem mul_entry_inv (a b : Array (Array I64 4#usize) 4#usize)
    (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) {out : I128}
    (h : mul_entry a b i j = ok out) :
    out.val = (mat4Z a * mat4Z b) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  unfold mul_entry at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h; obtain ⟨a0, ha0, h⟩ := bind_eq_ok h
  obtain ⟨ca0, hca0, h⟩ := bind_eq_ok h; injection hca0 with hca0; subst hca0
  obtain ⟨b0r, hb0r, h⟩ := bind_eq_ok h; obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  obtain ⟨cb0, hcb0, h⟩ := bind_eq_ok h; injection hcb0 with hcb0; subst hcb0
  obtain ⟨p0, hp0, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h; obtain ⟨ca1, hca1, h⟩ := bind_eq_ok h; injection hca1 with hca1; subst hca1
  obtain ⟨b1r, hb1r, h⟩ := bind_eq_ok h; obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨cb1, hcb1, h⟩ := bind_eq_ok h; injection hcb1 with hcb1; subst hcb1
  obtain ⟨p1, hp1, h⟩ := bind_eq_ok h; obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h; obtain ⟨ca2, hca2, h⟩ := bind_eq_ok h; injection hca2 with hca2; subst hca2
  obtain ⟨b2r, hb2r, h⟩ := bind_eq_ok h; obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨cb2, hcb2, h⟩ := bind_eq_ok h; injection hcb2 with hcb2; subst hcb2
  obtain ⟨p2, hp2, h⟩ := bind_eq_ok h; obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨a3, ha3, h⟩ := bind_eq_ok h; obtain ⟨ca3, hca3, h⟩ := bind_eq_ok h; injection hca3 with hca3; subst hca3
  obtain ⟨b3r, hb3r, h⟩ := bind_eq_ok h; obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨cb3, hcb3, h⟩ := bind_eq_ok h; injection hcb3 with hcb3; subst hcb3
  obtain ⟨p3, hp3, h⟩ := bind_eq_ok h
  rw [i128_add_inv h, i128_add_inv hs2, i128_add_inv hs1,
    i128_mul_inv hp0, i128_mul_inv hp1, i128_mul_inv hp2, i128_mul_inv hp3,
    i64_to_i128_val, i64_to_i128_val, i64_to_i128_val, i64_to_i128_val,
    i64_to_i128_val, i64_to_i128_val, i64_to_i128_val, i64_to_i128_val,
    mat4_entry_index_inv a i 0#usize hi (by decide) hr0 ha0,
    mat4_entry_index_inv a i 1#usize hi (by decide) hr0 ha1,
    mat4_entry_index_inv a i 2#usize hi (by decide) hr0 ha2,
    mat4_entry_index_inv a i 3#usize hi (by decide) hr0 ha3,
    mat4_entry_index_inv b 0#usize j (by decide) hj hb0r hb0,
    mat4_entry_index_inv b 1#usize j (by decide) hj hb1r hb1,
    mat4_entry_index_inv b 2#usize j (by decide) hj hb2r hb2,
    mat4_entry_index_inv b 3#usize j (by decide) hj hb3r hb3]
  simp [Matrix.mul_apply, Fin.sum_univ_four]

private theorem mat4_mul_is_id_inv (a b : Array (Array I64 4#usize) 4#usize)
    (h : mat4_mul_is_id a b = ok true) : mat4Z a * mat4Z b = 1 := by
  have hrow : ∀ (i : Usize) (hi : i.val < 4),
      mat4_mul_is_id_row a b i = ok true →
      ∀ j : Fin 4, (mat4Z a * mat4Z b) ⟨i.val, hi⟩ j = (1 : Matrix (Fin 4) (Fin 4) ℤ) ⟨i.val, hi⟩ j := by
    intro i hi hr j
    unfold mat4_mul_is_id_row at hr
    obtain ⟨e0, he0, hr⟩ := bind_eq_ok hr
    obtain ⟨e1, he1, hr⟩ := bind_eq_ok hr
    obtain ⟨e2, he2, hr⟩ := bind_eq_ok hr
    obtain ⟨e3, he3, hr⟩ := bind_eq_ok hr
    have hval_e : ∀ (k : Usize) (ek : I128), (if i = k then ok 1#i128 else ok 0#i128) = ok ek →
        ek.val = if i.val = k.val then 1 else 0 := by
      intro k ek hek
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte] at hek; injection hek with h; rw [← h]
        have heqv : i.val = k.val := congrArg UScalar.val hik
        simp only [heqv, ↓reduceIte]; rfl
      · simp only [hik, ↓reduceIte] at hek; injection hek with h; rw [← h]
        have hne : i.val ≠ k.val := fun hv => hik (uscalar_eq_of_val_eq hv)
        simp only [hne, ↓reduceIte]; rfl
    have ve0 := hval_e 0#usize e0 he0
    have ve1 := hval_e 1#usize e1 he1
    have ve2 := hval_e 2#usize e2 he2
    have ve3 := hval_e 3#usize e3 he3
    obtain ⟨m0, hm0, hr⟩ := bind_eq_ok hr
    split_ifs at hr with h0
    · obtain ⟨m1, hm1, hr⟩ := bind_eq_ok hr
      split_ifs at hr with h1
      · obtain ⟨m2, hm2, hr⟩ := bind_eq_ok hr
        split_ifs at hr with h2
        · obtain ⟨m3, hm3, hr⟩ := bind_eq_ok hr
          injection hr with h3
          have h3' : m3 = e3 := of_decide_eq_true h3
          have e0' : m0.val = (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 0 :=
            mul_entry_inv a b i 0#usize hi (by decide) hm0
          have e1' : m1.val = (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 1 :=
            mul_entry_inv a b i 1#usize hi (by decide) hm1
          have e2' : m2.val = (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 2 :=
            mul_entry_inv a b i 2#usize hi (by decide) hm2
          have e3' : m3.val = (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 3 :=
            mul_entry_inv a b i 3#usize hi (by decide) hm3
          fin_cases j
          · change (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 0 = _; rw [← e0', h0, ve0]; simp [Matrix.one_apply, Fin.ext_iff]
          · change (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 1 = _; rw [← e1', h1, ve1]; simp [Matrix.one_apply, Fin.ext_iff]
          · change (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 2 = _; rw [← e2', h2, ve2]; simp [Matrix.one_apply, Fin.ext_iff]
          · change (mat4Z a * mat4Z b) ⟨i.val, hi⟩ 3 = _; rw [← e3', h3', ve3]; simp [Matrix.one_apply, Fin.ext_iff]
        · simp at hr
      · simp at hr
    · simp at hr
  unfold mat4_mul_is_id at h
  obtain ⟨hb0, h⟩ := bind_if_true_ok h
  obtain ⟨hb1, h⟩ := bind_if_true_ok h
  obtain ⟨hb2, h⟩ := bind_if_true_ok h
  ext i j
  fin_cases i
  · exact hrow 0#usize (by decide) hb0 j
  · exact hrow 1#usize (by decide) hb1 j
  · exact hrow 2#usize (by decide) hb2 j
  · exact hrow 3#usize (by decide) h j

private theorem gram_entry_inv (m : Array (Array I64 4#usize) 4#usize)
    (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) {out : I128}
    (h : gram_entry m i j = ok out) :
    out.val = ((mat4Z m)ᵀ * mat4Z m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  unfold gram_entry at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h; obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨cx0, hcx0, h⟩ := bind_eq_ok h; injection hcx0 with hcx0; subst hcx0
  obtain ⟨y0, hy0, h⟩ := bind_eq_ok h; obtain ⟨cy0, hcy0, h⟩ := bind_eq_ok h; injection hcy0 with hcy0; subst hcy0
  obtain ⟨p0, hp0, h⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h; obtain ⟨x1, hx1, h⟩ := bind_eq_ok h
  obtain ⟨cx1, hcx1, h⟩ := bind_eq_ok h; injection hcx1 with hcx1; subst hcx1
  obtain ⟨y1, hy1, h⟩ := bind_eq_ok h; obtain ⟨cy1, hcy1, h⟩ := bind_eq_ok h; injection hcy1 with hcy1; subst hcy1
  obtain ⟨p1, hp1, h⟩ := bind_eq_ok h; obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h; obtain ⟨x2, hx2, h⟩ := bind_eq_ok h
  obtain ⟨cx2, hcx2, h⟩ := bind_eq_ok h; injection hcx2 with hcx2; subst hcx2
  obtain ⟨y2, hy2, h⟩ := bind_eq_ok h; obtain ⟨cy2, hcy2, h⟩ := bind_eq_ok h; injection hcy2 with hcy2; subst hcy2
  obtain ⟨p2, hp2, h⟩ := bind_eq_ok h; obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨r3, hr3, h⟩ := bind_eq_ok h; obtain ⟨x3, hx3, h⟩ := bind_eq_ok h
  obtain ⟨cx3, hcx3, h⟩ := bind_eq_ok h; injection hcx3 with hcx3; subst hcx3
  obtain ⟨y3, hy3, h⟩ := bind_eq_ok h; obtain ⟨cy3, hcy3, h⟩ := bind_eq_ok h; injection hcy3 with hcy3; subst hcy3
  obtain ⟨p3, hp3, h⟩ := bind_eq_ok h
  rw [i128_add_inv h, i128_add_inv hs2, i128_add_inv hs1,
    i128_mul_inv hp0, i128_mul_inv hp1, i128_mul_inv hp2, i128_mul_inv hp3,
    i64_to_i128_val, i64_to_i128_val, i64_to_i128_val, i64_to_i128_val,
    i64_to_i128_val, i64_to_i128_val, i64_to_i128_val, i64_to_i128_val,
    mat4_entry_index_inv m 0#usize i (by decide) hi hr0 hx0,
    mat4_entry_index_inv m 0#usize j (by decide) hj hr0 hy0,
    mat4_entry_index_inv m 1#usize i (by decide) hi hr1 hx1,
    mat4_entry_index_inv m 1#usize j (by decide) hj hr1 hy1,
    mat4_entry_index_inv m 2#usize i (by decide) hi hr2 hx2,
    mat4_entry_index_inv m 2#usize j (by decide) hj hr2 hy2,
    mat4_entry_index_inv m 3#usize i (by decide) hi hr3 hx3,
    mat4_entry_index_inv m 3#usize j (by decide) hj hr3 hy3]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]

private theorem gram_anchor_ok_inv
    (n u : Array (Array I64 4#usize) 4#usize) (anchor_sq : I128)
    (b_rest : Array (Array (Array I64 4#usize) 4#usize) 3#usize)
    (h : gram_anchor_ok n u anchor_sq b_rest = ok true) :
    mat4Z n = anchor_sq.val • ((mat4Z u)ᵀ * mat4Z u) +
      (mat4Z (b_rest.val[0]'(by have := array3_len b_rest; omega)))ᵀ *
        mat4Z (b_rest.val[0]'(by have := array3_len b_rest; omega)) +
      (mat4Z (b_rest.val[1]'(by have := array3_len b_rest; omega)))ᵀ *
        mat4Z (b_rest.val[1]'(by have := array3_len b_rest; omega)) +
      (mat4Z (b_rest.val[2]'(by have := array3_len b_rest; omega)))ᵀ *
        mat4Z (b_rest.val[2]'(by have := array3_len b_rest; omega)) := by
  have hentry : ∀ (i j : Usize) (hi : i.val < 4) (hj : j.val < 4),
      gram_anchor_entry_ok n u anchor_sq b_rest i j = ok true →
      mat4Z n ⟨i.val, hi⟩ ⟨j.val, hj⟩ =
        anchor_sq.val * ((mat4Z u)ᵀ * mat4Z u) ⟨i.val, hi⟩ ⟨j.val, hj⟩ +
        ((mat4Z (b_rest.val[0]'(by have := array3_len b_rest; omega)))ᵀ *
          mat4Z (b_rest.val[0]'(by have := array3_len b_rest; omega))) ⟨i.val, hi⟩ ⟨j.val, hj⟩ +
        ((mat4Z (b_rest.val[1]'(by have := array3_len b_rest; omega)))ᵀ *
          mat4Z (b_rest.val[1]'(by have := array3_len b_rest; omega))) ⟨i.val, hi⟩ ⟨j.val, hj⟩ +
        ((mat4Z (b_rest.val[2]'(by have := array3_len b_rest; omega)))ᵀ *
          mat4Z (b_rest.val[2]'(by have := array3_len b_rest; omega))) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
    intro i j hi hj he
    unfold gram_anchor_entry_ok at he
    obtain ⟨gu, hgu, he⟩ := bind_eq_ok he
    obtain ⟨p0, hp0, he⟩ := bind_eq_ok he
    obtain ⟨m0, hm0, he⟩ := bind_eq_ok he
    obtain ⟨g0, hg0, he⟩ := bind_eq_ok he
    obtain ⟨s1, hs1, he⟩ := bind_eq_ok he
    obtain ⟨m1, hm1, he⟩ := bind_eq_ok he
    obtain ⟨g1, hg1, he⟩ := bind_eq_ok he
    obtain ⟨s2, hs2, he⟩ := bind_eq_ok he
    obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
    obtain ⟨g2, hg2, he⟩ := bind_eq_ok he
    obtain ⟨rhs, hrhs, he⟩ := bind_eq_ok he
    obtain ⟨nr, hnr, he⟩ := bind_eq_ok he
    obtain ⟨nv, hnv, he⟩ := bind_eq_ok he
    obtain ⟨cnv, hcnv, he⟩ := bind_eq_ok he; injection hcnv with hcnv; subst hcnv
    injection he with heq
    have heq' : (IScalar.cast .I128 nv).val = rhs.val := congrArg IScalar.val (of_decide_eq_true heq)
    rw [i64_to_i128_val, mat4_entry_index_inv n i j hi hj hnr hnv,
      i128_add_inv hrhs, i128_add_inv hs2, i128_add_inv hs1, i128_mul_inv hp0,
      gram_entry_inv u i j hi hj hgu] at heq'
    have hm0' := array_index_inv hm0 (by rw [array3_len b_rest]; decide); subst hm0'
    have hm1' := array_index_inv hm1 (by rw [array3_len b_rest]; decide); subst hm1'
    have hm2' := array_index_inv hm2 (by rw [array3_len b_rest]; decide); subst hm2'
    rw [gram_entry_inv _ i j hi hj hg0, gram_entry_inv _ i j hi hj hg1, gram_entry_inv _ i j hi hj hg2] at heq'
    exact heq'
  have hrow : ∀ (i : Usize) (hi : i.val < 4),
      gram_anchor_row_ok n u anchor_sq b_rest i = ok true →
      ∀ j : Fin 4, mat4Z n ⟨i.val, hi⟩ j =
        (anchor_sq.val • ((mat4Z u)ᵀ * mat4Z u) +
          (mat4Z (b_rest.val[0]'(by have := array3_len b_rest; omega)))ᵀ *
            mat4Z (b_rest.val[0]'(by have := array3_len b_rest; omega)) +
          (mat4Z (b_rest.val[1]'(by have := array3_len b_rest; omega)))ᵀ *
            mat4Z (b_rest.val[1]'(by have := array3_len b_rest; omega)) +
          (mat4Z (b_rest.val[2]'(by have := array3_len b_rest; omega)))ᵀ *
            mat4Z (b_rest.val[2]'(by have := array3_len b_rest; omega))) ⟨i.val, hi⟩ j := by
    intro i hi hr j
    unfold gram_anchor_row_ok at hr
    obtain ⟨hb0, hr⟩ := bind_if_true_ok hr
    obtain ⟨hb1, hr⟩ := bind_if_true_ok hr
    obtain ⟨hb2, hr⟩ := bind_if_true_ok hr
    fin_cases j
    · exact hentry i 0#usize hi (by decide) hb0
    · exact hentry i 1#usize hi (by decide) hb1
    · exact hentry i 2#usize hi (by decide) hb2
    · exact hentry i 3#usize hi (by decide) hr
  unfold gram_anchor_ok at h
  obtain ⟨hb0, h⟩ := bind_if_true_ok h
  obtain ⟨hb1, h⟩ := bind_if_true_ok h
  obtain ⟨hb2, h⟩ := bind_if_true_ok h
  ext i j
  fin_cases i
  · exact hrow 0#usize (by decide) hb0 j
  · exact hrow 1#usize (by decide) hb1 j
  · exact hrow 2#usize (by decide) hb2 j
  · exact hrow 3#usize (by decide) h j

private theorem a_entry_inv (a : Array (Array I64 4#usize) 4#usize) (tr : Bool)
    (r c : Usize) (hr : r.val < 4) (hc : c.val < 4) {out : I128}
    (h : a_entry a tr r c = ok out) :
    out.val = (if tr then (mat4Z a)ᵀ else mat4Z a) ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
  unfold a_entry at h
  cases tr
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨row, hrow, h⟩ := bind_eq_ok h; obtain ⟨x, hx, h⟩ := bind_eq_ok h
    injection h with h; subst h
    rw [i64_to_i128_val, mat4_entry_index_inv a r c hr hc hrow hx]
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨row, hrow, h⟩ := bind_eq_ok h; obtain ⟨x, hx, h⟩ := bind_eq_ok h
    injection h with h; subst h
    rw [i64_to_i128_val, mat4_entry_index_inv a c r hc hr hrow hx]; rfl

private theorem conj_quad_entry_inv (a : Array (Array I64 4#usize) 4#usize) (tr : Bool)
    (n_next : Array (Array I64 4#usize) 4#usize)
    (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) {out : I128}
    (h : conj_quad_entry a tr n_next i j = ok out) :
    let A := if tr then (mat4Z a)ᵀ else mat4Z a
    out.val = (Aᵀ * mat4Z n_next * A) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  intro A
  unfold conj_quad_entry at h
  obtain ⟨a0j, ha0j, h⟩ := bind_eq_ok h
  obtain ⟨a1j, ha1j, h⟩ := bind_eq_ok h
  obtain ⟨a2j, ha2j, h⟩ := bind_eq_ok h
  obtain ⟨a3j, ha3j, h⟩ := bind_eq_ok h
  -- row 0 of n_next * a_j
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  obtain ⟨n00, hn00, h⟩ := bind_eq_ok h; obtain ⟨cn00, hcn00, h⟩ := bind_eq_ok h; injection hcn00 with hcn00; subst hcn00
  obtain ⟨p00, hp00, h⟩ := bind_eq_ok h
  obtain ⟨n01, hn01, h⟩ := bind_eq_ok h; obtain ⟨cn01, hcn01, h⟩ := bind_eq_ok h; injection hcn01 with hcn01; subst hcn01
  obtain ⟨p01, hp01, h⟩ := bind_eq_ok h; obtain ⟨s01, hs01, h⟩ := bind_eq_ok h
  obtain ⟨n02, hn02, h⟩ := bind_eq_ok h; obtain ⟨cn02, hcn02, h⟩ := bind_eq_ok h; injection hcn02 with hcn02; subst hcn02
  obtain ⟨p02, hp02, h⟩ := bind_eq_ok h; obtain ⟨s02, hs02, h⟩ := bind_eq_ok h
  obtain ⟨n03, hn03, h⟩ := bind_eq_ok h; obtain ⟨cn03, hcn03, h⟩ := bind_eq_ok h; injection hcn03 with hcn03; subst hcn03
  obtain ⟨p03, hp03, h⟩ := bind_eq_ok h; obtain ⟨y0, hy0, h⟩ := bind_eq_ok h
  -- row 1
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  obtain ⟨n10, hn10, h⟩ := bind_eq_ok h; obtain ⟨cn10, hcn10, h⟩ := bind_eq_ok h; injection hcn10 with hcn10; subst hcn10
  obtain ⟨p10, hp10, h⟩ := bind_eq_ok h
  obtain ⟨n11, hn11, h⟩ := bind_eq_ok h; obtain ⟨cn11, hcn11, h⟩ := bind_eq_ok h; injection hcn11 with hcn11; subst hcn11
  obtain ⟨p11, hp11, h⟩ := bind_eq_ok h; obtain ⟨s11, hs11, h⟩ := bind_eq_ok h
  obtain ⟨n12, hn12, h⟩ := bind_eq_ok h; obtain ⟨cn12, hcn12, h⟩ := bind_eq_ok h; injection hcn12 with hcn12; subst hcn12
  obtain ⟨p12, hp12, h⟩ := bind_eq_ok h; obtain ⟨s12, hs12, h⟩ := bind_eq_ok h
  obtain ⟨n13, hn13, h⟩ := bind_eq_ok h; obtain ⟨cn13, hcn13, h⟩ := bind_eq_ok h; injection hcn13 with hcn13; subst hcn13
  obtain ⟨p13, hp13, h⟩ := bind_eq_ok h; obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
  -- row 2
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨n20, hn20, h⟩ := bind_eq_ok h; obtain ⟨cn20, hcn20, h⟩ := bind_eq_ok h; injection hcn20 with hcn20; subst hcn20
  obtain ⟨p20, hp20, h⟩ := bind_eq_ok h
  obtain ⟨n21, hn21, h⟩ := bind_eq_ok h; obtain ⟨cn21, hcn21, h⟩ := bind_eq_ok h; injection hcn21 with hcn21; subst hcn21
  obtain ⟨p21, hp21, h⟩ := bind_eq_ok h; obtain ⟨s21, hs21, h⟩ := bind_eq_ok h
  obtain ⟨n22, hn22, h⟩ := bind_eq_ok h; obtain ⟨cn22, hcn22, h⟩ := bind_eq_ok h; injection hcn22 with hcn22; subst hcn22
  obtain ⟨p22, hp22, h⟩ := bind_eq_ok h; obtain ⟨s22, hs22, h⟩ := bind_eq_ok h
  obtain ⟨n23, hn23, h⟩ := bind_eq_ok h; obtain ⟨cn23, hcn23, h⟩ := bind_eq_ok h; injection hcn23 with hcn23; subst hcn23
  obtain ⟨p23, hp23, h⟩ := bind_eq_ok h; obtain ⟨y2, hy2, h⟩ := bind_eq_ok h
  -- row 3
  obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
  obtain ⟨n30, hn30, h⟩ := bind_eq_ok h; obtain ⟨cn30, hcn30, h⟩ := bind_eq_ok h; injection hcn30 with hcn30; subst hcn30
  obtain ⟨p30, hp30, h⟩ := bind_eq_ok h
  obtain ⟨n31, hn31, h⟩ := bind_eq_ok h; obtain ⟨cn31, hcn31, h⟩ := bind_eq_ok h; injection hcn31 with hcn31; subst hcn31
  obtain ⟨p31, hp31, h⟩ := bind_eq_ok h; obtain ⟨s31, hs31, h⟩ := bind_eq_ok h
  obtain ⟨n32, hn32, h⟩ := bind_eq_ok h; obtain ⟨cn32, hcn32, h⟩ := bind_eq_ok h; injection hcn32 with hcn32; subst hcn32
  obtain ⟨p32, hp32, h⟩ := bind_eq_ok h; obtain ⟨s32, hs32, h⟩ := bind_eq_ok h
  obtain ⟨n33, hn33, h⟩ := bind_eq_ok h; obtain ⟨cn33, hcn33, h⟩ := bind_eq_ok h; injection hcn33 with hcn33; subst hcn33
  obtain ⟨p33, hp33, h⟩ := bind_eq_ok h; obtain ⟨y3, hy3, h⟩ := bind_eq_ok h
  -- final dot with A_{*, i}
  obtain ⟨a0i, ha0i, h⟩ := bind_eq_ok h; obtain ⟨q0, hq0, h⟩ := bind_eq_ok h
  obtain ⟨a1i, ha1i, h⟩ := bind_eq_ok h; obtain ⟨q1, hq1, h⟩ := bind_eq_ok h; obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨a2i, ha2i, h⟩ := bind_eq_ok h; obtain ⟨q2, hq2, h⟩ := bind_eq_ok h; obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
  obtain ⟨a3i, ha3i, h⟩ := bind_eq_ok h; obtain ⟨q3, hq3, h⟩ := bind_eq_ok h
  rw [i128_add_inv h, i128_add_inv ht2, i128_add_inv ht1,
    i128_mul_inv hq0, i128_mul_inv hq1, i128_mul_inv hq2, i128_mul_inv hq3,
    i128_add_inv hy0, i128_add_inv hs02, i128_add_inv hs01,
    i128_add_inv hy1, i128_add_inv hs12, i128_add_inv hs11,
    i128_add_inv hy2, i128_add_inv hs22, i128_add_inv hs21,
    i128_add_inv hy3, i128_add_inv hs32, i128_add_inv hs31,
    i128_mul_inv hp00, i128_mul_inv hp01, i128_mul_inv hp02, i128_mul_inv hp03,
    i128_mul_inv hp10, i128_mul_inv hp11, i128_mul_inv hp12, i128_mul_inv hp13,
    i128_mul_inv hp20, i128_mul_inv hp21, i128_mul_inv hp22, i128_mul_inv hp23,
    i128_mul_inv hp30, i128_mul_inv hp31, i128_mul_inv hp32, i128_mul_inv hp33]
  simp only [i64_to_i128_val,
    a_entry_inv a tr 0#usize j (by decide) hj ha0j,
    a_entry_inv a tr 1#usize j (by decide) hj ha1j,
    a_entry_inv a tr 2#usize j (by decide) hj ha2j,
    a_entry_inv a tr 3#usize j (by decide) hj ha3j,
    a_entry_inv a tr 0#usize i (by decide) hi ha0i,
    a_entry_inv a tr 1#usize i (by decide) hi ha1i,
    a_entry_inv a tr 2#usize i (by decide) hi ha2i,
    a_entry_inv a tr 3#usize i (by decide) hi ha3i,
    mat4_entry_index_inv n_next 0#usize 0#usize (by decide) (by decide) hr0 hn00,
    mat4_entry_index_inv n_next 0#usize 1#usize (by decide) (by decide) hr0 hn01,
    mat4_entry_index_inv n_next 0#usize 2#usize (by decide) (by decide) hr0 hn02,
    mat4_entry_index_inv n_next 0#usize 3#usize (by decide) (by decide) hr0 hn03,
    mat4_entry_index_inv n_next 1#usize 0#usize (by decide) (by decide) hr1 hn10,
    mat4_entry_index_inv n_next 1#usize 1#usize (by decide) (by decide) hr1 hn11,
    mat4_entry_index_inv n_next 1#usize 2#usize (by decide) (by decide) hr1 hn12,
    mat4_entry_index_inv n_next 1#usize 3#usize (by decide) (by decide) hr1 hn13,
    mat4_entry_index_inv n_next 2#usize 0#usize (by decide) (by decide) hr2 hn20,
    mat4_entry_index_inv n_next 2#usize 1#usize (by decide) (by decide) hr2 hn21,
    mat4_entry_index_inv n_next 2#usize 2#usize (by decide) (by decide) hr2 hn22,
    mat4_entry_index_inv n_next 2#usize 3#usize (by decide) (by decide) hr2 hn23,
    mat4_entry_index_inv n_next 3#usize 0#usize (by decide) (by decide) hr3 hn30,
    mat4_entry_index_inv n_next 3#usize 1#usize (by decide) (by decide) hr3 hn31,
    mat4_entry_index_inv n_next 3#usize 2#usize (by decide) (by decide) hr3 hn32,
    mat4_entry_index_inv n_next 3#usize 3#usize (by decide) (by decide) hr3 hn33,
    fin4_u0, fin4_u1, fin4_u2, fin4_u3]
  simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

private theorem stein_step_ok_inv
    (n_cur n_next a u : Array (Array I64 4#usize) 4#usize) (tr : Bool) (res_scale : I128)
    (h : stein_step_ok n_cur n_next a tr u res_scale = ok true) :
    let A := if tr then (mat4Z a)ᵀ else mat4Z a
    (4 : ℤ) • mat4Z n_cur - Aᵀ * mat4Z n_next * A = res_scale.val • ((mat4Z u)ᵀ * mat4Z u) := by
  intro A
  have hrow : ∀ (i : Usize) (hi : i.val < 4),
      stein_step_row_ok n_cur n_next a tr u res_scale i = ok true →
      ∀ j : Fin 4,
        4 * mat4Z n_cur ⟨i.val, hi⟩ j - (Aᵀ * mat4Z n_next * A) ⟨i.val, hi⟩ j =
          res_scale.val * ((mat4Z u)ᵀ * mat4Z u) ⟨i.val, hi⟩ j := by
    intro i hi hr j
    unfold stein_step_row_ok at hr
    obtain ⟨row, hrow_i, hr⟩ := bind_eq_ok hr
    obtain ⟨x0, hx0, hr⟩ := bind_eq_ok hr; obtain ⟨cx0, hcx0, hr⟩ := bind_eq_ok hr; injection hcx0 with hcx0; subst hcx0
    obtain ⟨p0, hp0, hr⟩ := bind_eq_ok hr; obtain ⟨q0, hq0, hr⟩ := bind_eq_ok hr; obtain ⟨d0, hd0, hr⟩ := bind_eq_ok hr
    obtain ⟨g0, hg0, hr⟩ := bind_eq_ok hr; obtain ⟨r0, hr0, hr⟩ := bind_eq_ok hr
    obtain ⟨x1, hx1, hr⟩ := bind_eq_ok hr; obtain ⟨cx1, hcx1, hr⟩ := bind_eq_ok hr; injection hcx1 with hcx1; subst hcx1
    obtain ⟨p1, hp1, hr⟩ := bind_eq_ok hr; obtain ⟨q1, hq1, hr⟩ := bind_eq_ok hr; obtain ⟨d1, hd1, hr⟩ := bind_eq_ok hr
    obtain ⟨g1, hg1, hr⟩ := bind_eq_ok hr; obtain ⟨r1, hr1, hr⟩ := bind_eq_ok hr
    obtain ⟨x2, hx2, hr⟩ := bind_eq_ok hr; obtain ⟨cx2, hcx2, hr⟩ := bind_eq_ok hr; injection hcx2 with hcx2; subst hcx2
    obtain ⟨p2, hp2, hr⟩ := bind_eq_ok hr; obtain ⟨q2, hq2, hr⟩ := bind_eq_ok hr; obtain ⟨d2, hd2, hr⟩ := bind_eq_ok hr
    obtain ⟨g2, hg2, hr⟩ := bind_eq_ok hr; obtain ⟨r2, hr2, hr⟩ := bind_eq_ok hr
    obtain ⟨x3, hx3, hr⟩ := bind_eq_ok hr; obtain ⟨cx3, hcx3, hr⟩ := bind_eq_ok hr; injection hcx3 with hcx3; subst hcx3
    obtain ⟨p3, hp3, hr⟩ := bind_eq_ok hr; obtain ⟨q3, hq3, hr⟩ := bind_eq_ok hr; obtain ⟨d3, hd3, hr⟩ := bind_eq_ok hr
    obtain ⟨g3, hg3, hr⟩ := bind_eq_ok hr; obtain ⟨r3, hr3, hr⟩ := bind_eq_ok hr
    split_ifs at hr with h0 h1 h2
    · injection hr with h3
      have h3' : d3 = r3 := of_decide_eq_true h3
      fin_cases j
      · have heq := congrArg IScalar.val h0
        rw [i128_sub_inv hd0, i128_mul_inv hp0, i64_to_i128_val,
          mat4_entry_index_inv n_cur i 0#usize hi (by decide) hrow_i hx0,
          conj_quad_entry_inv a tr n_next i 0#usize hi (by decide) hq0,
          i128_mul_inv hr0, gram_entry_inv u i 0#usize hi (by decide) hg0] at heq
        exact heq
      · have heq := congrArg IScalar.val h1
        rw [i128_sub_inv hd1, i128_mul_inv hp1, i64_to_i128_val,
          mat4_entry_index_inv n_cur i 1#usize hi (by decide) hrow_i hx1,
          conj_quad_entry_inv a tr n_next i 1#usize hi (by decide) hq1,
          i128_mul_inv hr1, gram_entry_inv u i 1#usize hi (by decide) hg1] at heq
        exact heq
      · have heq := congrArg IScalar.val h2
        rw [i128_sub_inv hd2, i128_mul_inv hp2, i64_to_i128_val,
          mat4_entry_index_inv n_cur i 2#usize hi (by decide) hrow_i hx2,
          conj_quad_entry_inv a tr n_next i 2#usize hi (by decide) hq2,
          i128_mul_inv hr2, gram_entry_inv u i 2#usize hi (by decide) hg2] at heq
        exact heq
      · have heq := congrArg IScalar.val h3'
        rw [i128_sub_inv hd3, i128_mul_inv hp3, i64_to_i128_val,
          mat4_entry_index_inv n_cur i 3#usize hi (by decide) hrow_i hx3,
          conj_quad_entry_inv a tr n_next i 3#usize hi (by decide) hq3,
          i128_mul_inv hr3, gram_entry_inv u i 3#usize hi (by decide) hg3] at heq
        exact heq
    · simp at hr
    · simp at hr
    · simp at hr
  unfold stein_step_ok at h
  obtain ⟨hb0, h⟩ := bind_if_true_ok h
  obtain ⟨hb1, h⟩ := bind_if_true_ok h
  obtain ⟨hb2, h⟩ := bind_if_true_ok h
  ext i j
  fin_cases i
  · exact hrow 0#usize (by decide) hb0 j
  · exact hrow 1#usize (by decide) hb1 j
  · exact hrow 2#usize (by decide) hb2 j
  · exact hrow 3#usize (by decide) h j

private theorem upper_triangular_invertible_inv (u : Array (Array I64 4#usize) 4#usize)
    (h : upper_triangular_invertible u = ok true) :
    ∀ v : Fin 4 → ℝ, (mat4R u).mulVec v = 0 → v = 0 := by
  unfold upper_triangular_invertible at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h; obtain ⟨u00, hu00, h⟩ := bind_eq_ok h
  split_ifs at h with hd0
  · obtain ⟨r1, hr1, h⟩ := bind_eq_ok h; obtain ⟨u11, hu11, h⟩ := bind_eq_ok h
    split_ifs at h with hd1
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h; obtain ⟨u22, hu22, h⟩ := bind_eq_ok h
      split_ifs at h with hd2
      · obtain ⟨r3, hr3, h⟩ := bind_eq_ok h; obtain ⟨u33, hu33, h⟩ := bind_eq_ok h
        split_ifs at h with hd3
        · obtain ⟨u10, hu10, h⟩ := bind_eq_ok h; split_ifs at h with hz10
          · obtain ⟨u20, hu20, h⟩ := bind_eq_ok h; split_ifs at h with hz20
            · obtain ⟨u21, hu21, h⟩ := bind_eq_ok h; split_ifs at h with hz21
              · obtain ⟨u30, hu30, h⟩ := bind_eq_ok h; split_ifs at h with hz30
                · obtain ⟨u31, hu31, h⟩ := bind_eq_ok h; split_ifs at h with hz31
                  · obtain ⟨u32, hu32, h⟩ := bind_eq_ok h; injection h with hz32
                    have hz32' : u32 = 0#i64 := of_decide_eq_true hz32
                    have e00 : u00.val = mat4Z u 0 0 := mat4_entry_index_inv u 0#usize 0#usize (by decide) (by decide) hr0 hu00
                    have e11 : u11.val = mat4Z u 1 1 := mat4_entry_index_inv u 1#usize 1#usize (by decide) (by decide) hr1 hu11
                    have e22 : u22.val = mat4Z u 2 2 := mat4_entry_index_inv u 2#usize 2#usize (by decide) (by decide) hr2 hu22
                    have e33 : u33.val = mat4Z u 3 3 := mat4_entry_index_inv u 3#usize 3#usize (by decide) (by decide) hr3 hu33
                    have e10 : u10.val = mat4Z u 1 0 := mat4_entry_index_inv u 1#usize 0#usize (by decide) (by decide) hr1 hu10
                    have e20 : u20.val = mat4Z u 2 0 := mat4_entry_index_inv u 2#usize 0#usize (by decide) (by decide) hr2 hu20
                    have e21 : u21.val = mat4Z u 2 1 := mat4_entry_index_inv u 2#usize 1#usize (by decide) (by decide) hr2 hu21
                    have e30 : u30.val = mat4Z u 3 0 := mat4_entry_index_inv u 3#usize 0#usize (by decide) (by decide) hr3 hu30
                    have e31 : u31.val = mat4Z u 3 1 := mat4_entry_index_inv u 3#usize 1#usize (by decide) (by decide) hr3 hu31
                    have e32 : u32.val = mat4Z u 3 2 := mat4_entry_index_inv u 3#usize 2#usize (by decide) (by decide) hr3 hu32
                    have n00 : mat4Z u 0 0 ≠ 0 := by
                      have : u00.val ≠ 0 := fun hz => by
                        have h0 : u00 = 0#i64 := iscalar_eq_of_val_eq (y := 0#i64) (by change u00.val = 0; exact hz)
                        simp [h0] at hd0
                      rw [← e00]; exact this
                    have n11 : mat4Z u 1 1 ≠ 0 := by
                      have : u11.val ≠ 0 := fun hz => by
                        have h0 : u11 = 0#i64 := iscalar_eq_of_val_eq (y := 0#i64) (by change u11.val = 0; exact hz)
                        simp [h0] at hd1
                      rw [← e11]; exact this
                    have n22 : mat4Z u 2 2 ≠ 0 := by
                      have : u22.val ≠ 0 := fun hz => by
                        have h0 : u22 = 0#i64 := iscalar_eq_of_val_eq (y := 0#i64) (by change u22.val = 0; exact hz)
                        simp [h0] at hd2
                      rw [← e22]; exact this
                    have n33 : mat4Z u 3 3 ≠ 0 := by
                      have : u33.val ≠ 0 := fun hz => by
                        have h0 : u33 = 0#i64 := iscalar_eq_of_val_eq (y := 0#i64) (by change u33.val = 0; exact hz)
                        simp [h0] at hd3
                      rw [← e33]; exact this
                    have z10 : mat4Z u 1 0 = 0 := by rw [← e10, hz10]; rfl
                    have z20 : mat4Z u 2 0 = 0 := by rw [← e20, hz20]; rfl
                    have z21 : mat4Z u 2 1 = 0 := by rw [← e21, hz21]; rfl
                    have z30 : mat4Z u 3 0 = 0 := by rw [← e30, hz30]; rfl
                    have z31 : mat4Z u 3 1 = 0 := by rw [← e31, hz31]; rfl
                    have z32 : mat4Z u 3 2 = 0 := by rw [← e32, hz32']; rfl
                    intro v hv
                    have c3 := congrFun hv 3
                    simp [mat4R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z30, z31, z32] at c3
                    have hv3 : v 3 = 0 := c3.resolve_left n33
                    have c2 := congrFun hv 2
                    simp [mat4R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z20, z21, hv3] at c2
                    have hv2 : v 2 = 0 := c2.resolve_left n22
                    have c1 := congrFun hv 1
                    simp [mat4R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z10, hv2, hv3] at c1
                    have hv1 : v 1 = 0 := c1.resolve_left n11
                    have c0 := congrFun hv 0
                    simp [mat4R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv2, hv3] at c0
                    have hv0 : v 0 = 0 := c0.resolve_left n00
                    ext k; fin_cases k <;> assumption
                  · simp at h
                · simp at h
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem mat4_in_cap_inv (m : Array (Array I64 4#usize) 4#usize) (cap : I64)
    (h : mat4_in_cap m cap = ok true) :
    ∀ i j : Fin 4, -cap.val ≤ mat4Z m i j ∧ mat4Z m i j ≤ cap.val := by
  have hcell : ∀ (x : I64), in_abs_cap x cap = ok true → -cap.val ≤ x.val ∧ x.val ≤ cap.val := by
    intro x hx
    unfold in_abs_cap at hx
    obtain ⟨nc, hnc, hx⟩ := bind_eq_ok hx
    split_ifs at hx with hge
    · injection hx with hle
      have hle' : x.val ≤ cap.val := of_decide_eq_true hle
      have hge' : nc.val ≤ x.val := hge
      rw [i64_neg_inv hnc] at hge'
      exact ⟨hge', hle'⟩
    · simp at hx
  have hrow : ∀ (r : Usize) (hr : r.val < 4) (row : Array I64 4#usize),
      Array.index_usize m r = ok row → row_in_cap row cap = ok true →
      ∀ j : Fin 4, -cap.val ≤ mat4Z m ⟨r.val, hr⟩ j ∧ mat4Z m ⟨r.val, hr⟩ j ≤ cap.val := by
    intro r hr row hmr hrc j
    unfold row_in_cap at hrc
    obtain ⟨x0, hx0, hrc⟩ := bind_eq_ok hrc; obtain ⟨hb0, hrc⟩ := bind_if_true_ok hrc
    obtain ⟨x1, hx1, hrc⟩ := bind_eq_ok hrc; obtain ⟨hb1, hrc⟩ := bind_if_true_ok hrc
    obtain ⟨x2, hx2, hrc⟩ := bind_eq_ok hrc; obtain ⟨hb2, hrc⟩ := bind_if_true_ok hrc
    obtain ⟨x3, hx3, hrc⟩ := bind_eq_ok hrc
    fin_cases j
    · have h0 : x0.val = mat4Z m ⟨r.val, hr⟩ 0 := mat4_entry_index_inv m r 0#usize hr (by decide) hmr hx0
      change -cap.val ≤ mat4Z m ⟨r.val, hr⟩ 0 ∧ mat4Z m ⟨r.val, hr⟩ 0 ≤ cap.val
      rw [← h0]; exact hcell x0 hb0
    · have h1 : x1.val = mat4Z m ⟨r.val, hr⟩ 1 := mat4_entry_index_inv m r 1#usize hr (by decide) hmr hx1
      change -cap.val ≤ mat4Z m ⟨r.val, hr⟩ 1 ∧ mat4Z m ⟨r.val, hr⟩ 1 ≤ cap.val
      rw [← h1]; exact hcell x1 hb1
    · have h2 : x2.val = mat4Z m ⟨r.val, hr⟩ 2 := mat4_entry_index_inv m r 2#usize hr (by decide) hmr hx2
      change -cap.val ≤ mat4Z m ⟨r.val, hr⟩ 2 ∧ mat4Z m ⟨r.val, hr⟩ 2 ≤ cap.val
      rw [← h2]; exact hcell x2 hb2
    · have h3 : x3.val = mat4Z m ⟨r.val, hr⟩ 3 := mat4_entry_index_inv m r 3#usize hr (by decide) hmr hx3
      change -cap.val ≤ mat4Z m ⟨r.val, hr⟩ 3 ∧ mat4Z m ⟨r.val, hr⟩ 3 ≤ cap.val
      rw [← h3]; exact hcell x3 hrc
  unfold mat4_in_cap at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h; obtain ⟨hb0, h⟩ := bind_if_true_ok h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h; obtain ⟨hb1, h⟩ := bind_if_true_ok h
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h; obtain ⟨hb2, h⟩ := bind_if_true_ok h
  obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
  intro i j
  fin_cases i
  · exact hrow 0#usize (by decide) r0 hr0 hb0 j
  · exact hrow 1#usize (by decide) r1 hr1 hb1 j
  · exact hrow 2#usize (by decide) r2 hr2 hb2 j
  · exact hrow 3#usize (by decide) r3 hr3 h j

private theorem check_rank2_dual_sound (a0 : Array (Array I64 4#usize) 4#usize)
    (h : check_rank2_constant_metric_dual a0 = ok true) :
    ∀ P : Matrix (Fin 4) (Fin 4) ℝ, Pᵀ = P →
      (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) →
      ¬ ((∀ v : Fin 4 → ℝ, v ≠ 0 →
            0 < dotProduct v ((P - ((1 / 2 : ℝ) • mat4R a0)ᵀ * P * ((1 / 2 : ℝ) • mat4R a0)).mulVec v)) ∧
         (∀ v : Fin 4 → ℝ, v ≠ 0 →
            0 < dotProduct v ((P - ((1 / 2 : ℝ) • (mat4R a0)ᵀ)ᵀ * P * ((1 / 2 : ℝ) • (mat4R a0)ᵀ)).mulVec v))) := by
  unfold check_rank2_constant_metric_dual at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h; obtain ⟨a01, ha01, h⟩ := bind_eq_ok h
  obtain ⟨s, hs_l, h⟩ := bind_eq_ok h; injection hs_l with hs_l; subst hs_l
  obtain ⟨a00, ha00, h⟩ := bind_eq_ok h; split_ifs at h with h00
  · obtain ⟨r1, hr1, h⟩ := bind_eq_ok h; obtain ⟨a11, ha11, h⟩ := bind_eq_ok h
    split_ifs at h with h11
    · obtain ⟨a10, ha10, h⟩ := bind_eq_ok h; split_ifs at h with h10
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h; obtain ⟨a21, ha21, h⟩ := bind_eq_ok h
        split_ifs at h with h21
        · obtain ⟨r3, hr3, h⟩ := bind_eq_ok h; obtain ⟨a31, ha31, h⟩ := bind_eq_ok h
          split_ifs at h with h31
          · obtain ⟨a02, ha02, h⟩ := bind_eq_ok h; split_ifs at h with h02
            · obtain ⟨a03, ha03, h⟩ := bind_eq_ok h; split_ifs at h with h03
              · obtain ⟨abs_s, has, h⟩ := bind_eq_ok h; injection h with hge3
                have hge3' : (3 : ℤ) ≤ abs_s.val := of_decide_eq_true hge3
                have vas := abs_i128_inv has
                rw [i64_to_i128_val] at vas
                have e01 : a01.val = mat4Z a0 0 1 :=
                  mat4_entry_index_inv a0 0#usize 1#usize (by decide) (by decide) hr0 ha01
                have f00 : a00.val = mat4Z a0 0 0 := mat4_entry_index_inv a0 0#usize 0#usize (by decide) (by decide) hr0 ha00
                have f11 : a11.val = mat4Z a0 1 1 := mat4_entry_index_inv a0 1#usize 1#usize (by decide) (by decide) hr1 ha11
                have f10 : a10.val = mat4Z a0 1 0 := mat4_entry_index_inv a0 1#usize 0#usize (by decide) (by decide) hr1 ha10
                have f21 : a21.val = mat4Z a0 2 1 := mat4_entry_index_inv a0 2#usize 1#usize (by decide) (by decide) hr2 ha21
                have f31 : a31.val = mat4Z a0 3 1 := mat4_entry_index_inv a0 3#usize 1#usize (by decide) (by decide) hr3 ha31
                have f02 : a02.val = mat4Z a0 0 2 := mat4_entry_index_inv a0 0#usize 2#usize (by decide) (by decide) hr0 ha02
                have f03 : a03.val = mat4Z a0 0 3 := mat4_entry_index_inv a0 0#usize 3#usize (by decide) (by decide) hr0 ha03
                have e00 : mat4Z a0 0 0 = 1 := by rw [← f00, h00]; rfl
                have e11 : mat4Z a0 1 1 = 1 := by rw [← f11, h11]; rfl
                have e10 : mat4Z a0 1 0 = 0 := by rw [← f10, h10]; rfl
                have e21 : mat4Z a0 2 1 = 0 := by rw [← f21, h21]; rfl
                have e31 : mat4Z a0 3 1 = 0 := by rw [← f31, h31]; rfl
                have e02 : mat4Z a0 0 2 = 0 := by rw [← f02, h02]; rfl
                have e03 : mat4Z a0 0 3 = 0 := by rw [← f03, h03]; rfl
                have habs_s : (3 : ℝ) ≤ |(mat4Z a0 0 1 : ℝ)| := by
                  rw [← e01]; rw [vas] at hge3'; exact_mod_cast hge3'
                intro P hPsym hPpd ⟨hS0, hS1⟩
                let e0v : Fin 4 → ℝ := ![1, 0, 0, 0]
                let e1v : Fin 4 → ℝ := ![0, 1, 0, 0]
                let wp : Fin 4 → ℝ := ![1, 1, 0, 0]
                let wm : Fin 4 → ℝ := ![1, -1, 0, 0]
                have he0 : e0v ≠ 0 := fun hx => by have := congrFun hx 0; simp [e0v] at this
                have he1 : e1v ≠ 0 := fun hx => by have := congrFun hx 1; simp [e1v] at this
                have hwp : wp ≠ 0 := fun hx => by have := congrFun hx 0; simp [wp] at this
                have hwm : wm ≠ 0 := fun hx => by have := congrFun hx 0; simp [wm] at this
                have hP01 : P 1 0 = P 0 1 := by
                  have := congrFun (congrFun hPsym 0) 1; simpa using this
                have hp00 : 0 < P 0 0 := by
                  have := hPpd e0v he0; simpa [e0v, dotProduct, Matrix.mulVec, Fin.sum_univ_four] using this
                have hp11 : 0 < P 1 1 := by
                  have := hPpd e1v he1; simpa [e1v, dotProduct, Matrix.mulVec, Fin.sum_univ_four] using this
                have hq_wp : 0 < P 0 0 + 2 * P 0 1 + P 1 1 := by
                  have := hPpd wp hwp
                  simp [wp, dotProduct, Matrix.mulVec, Fin.sum_univ_four, hP01] at this; linarith
                have hq_wm : 0 < P 0 0 - 2 * P 0 1 + P 1 1 := by
                  have := hPpd wm hwm
                  simp [wm, dotProduct, Matrix.mulVec, Fin.sum_univ_four, hP01] at this; linarith
                have hsum_pos : 0 <
                    dotProduct e1v ((P - ((1 / 2 : ℝ) • mat4R a0)ᵀ * P * ((1 / 2 : ℝ) • mat4R a0)).mulVec e1v) +
                    dotProduct e0v ((P - ((1 / 2 : ℝ) • (mat4R a0)ᵀ)ᵀ * P * ((1 / 2 : ℝ) • (mat4R a0)ᵀ)).mulVec e0v) :=
                  add_pos (hS0 e1v he1) (hS1 e0v he0)
                set sr : ℝ := (mat4Z a0 0 1 : ℝ)
                have hsum_eq :
                    dotProduct e1v ((P - ((1 / 2 : ℝ) • mat4R a0)ᵀ * P * ((1 / 2 : ℝ) • mat4R a0)).mulVec e1v) +
                    dotProduct e0v ((P - ((1 / 2 : ℝ) • (mat4R a0)ᵀ)ᵀ * P * ((1 / 2 : ℝ) • (mat4R a0)ᵀ)).mulVec e0v) =
                    ((3 - sr ^ 2) / 4) * (P 0 0 + P 1 1) - sr * P 0 1 := by
                  simp [e0v, e1v, mat4R, sr, e00, e11, e10, e21, e31, e02, e03,
                    dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four, hP01]
                  ring
                rw [hsum_eq] at hsum_pos
                rcases le_or_gt 0 sr with hs_nn | hs_neg
                · have hs3 : 3 ≤ sr := by rwa [abs_of_nonneg hs_nn] at habs_s
                  have hdecomp : ((3 - sr ^ 2) / 4) * (P 0 0 + P 1 1) - sr * P 0 1 =
                      -(sr / 2) * (P 0 0 + 2 * P 0 1 + P 1 1) -
                      ((sr ^ 2 - 2 * sr - 3) / 4) * (P 0 0 + P 1 1) := by ring
                  have hfac : 0 ≤ sr ^ 2 - 2 * sr - 3 := by nlinarith
                  nlinarith
                · have hs3 : sr ≤ -3 := by rw [abs_of_neg hs_neg] at habs_s; linarith
                  have hdecomp : ((3 - sr ^ 2) / 4) * (P 0 0 + P 1 1) - sr * P 0 1 =
                      -((-sr) / 2) * (P 0 0 - 2 * P 0 1 + P 1 1) -
                      ((sr ^ 2 + 2 * sr - 3) / 4) * (P 0 0 + P 1 1) := by ring
                  have hfac : 0 ≤ sr ^ 2 + 2 * sr - 3 := by nlinarith
                  nlinarith
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

set_option maxHeartbeats 800000 in
/-- **Unconditional Real-Analytic Soundness of Extracted `verify_period4_gram_anchored_stein`**:
For ANY caller-supplied `4 x 4` integer matrices `params` accepted by the extracted Rust verifier,
`A0 * A0Inv = 1`, the 4-phase monodromy equals `(1 / 16) • 1`, `0 < anchor_scale` and
`0 < residual_scale`, `R = Uᵀ * U` and all four cyclic metrics `N0..N3` are symmetric, satisfy
their exact four-block Gram-anchor decompositions, and are strictly positive definite, all four
cyclic Stein identities hold, the row-0 Gershgorin margin matches `audit.row0_gershgorin_margin`
with `audit.row0_non_diagonally_dominant = true` iff that margin is negative, and whenever
`audit.constant_metric_refuted_by_rank2_dual = true`, no constant symmetric SPD metric `P`
satisfies both one-step Stein inequalities for `(T_0, T_1)`. -/
theorem verify_period4_gram_anchored_stein_sound
    (params : Period4GramSteinParams) (audit : Period4GramSteinAudit)
    (hok : verify_period4_gram_anchored_stein params = ok (core.result.Result.Ok audit)) :
    let A0 := mat4R params.a0
    let A0Inv := mat4R params.a0_inv
    let U := mat4R params.u_mat
    let N0 := mat4R params.n0
    let N1 := mat4R params.n1
    let N2 := mat4R params.n2
    let N3 := mat4R params.n3
    let R := Uᵀ * U
    let asc : ℝ := (params.anchor_scale.val : ℝ)
    let rs : ℝ := (params.residual_scale.val : ℝ)
    A0 * A0Inv = 1 ∧
    (((1 / 2 : ℝ) • A0Inv) * ((1 / 2 : ℝ) • A0Invᵀ) *
      ((1 / 2 : ℝ) • A0ᵀ) * ((1 / 2 : ℝ) • A0) = (1 / 16 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    0 < asc ∧ 0 < rs ∧
    (N0 = asc ^ 2 • R +
      (b3Mat4R params.b0_rest 0)ᵀ * b3Mat4R params.b0_rest 0 +
      (b3Mat4R params.b0_rest 1)ᵀ * b3Mat4R params.b0_rest 1 +
      (b3Mat4R params.b0_rest 2)ᵀ * b3Mat4R params.b0_rest 2) ∧
    (N1 = asc ^ 2 • R +
      (b3Mat4R params.b1_rest 0)ᵀ * b3Mat4R params.b1_rest 0 +
      (b3Mat4R params.b1_rest 1)ᵀ * b3Mat4R params.b1_rest 1 +
      (b3Mat4R params.b1_rest 2)ᵀ * b3Mat4R params.b1_rest 2) ∧
    (N2 = asc ^ 2 • R +
      (b3Mat4R params.b2_rest 0)ᵀ * b3Mat4R params.b2_rest 0 +
      (b3Mat4R params.b2_rest 1)ᵀ * b3Mat4R params.b2_rest 1 +
      (b3Mat4R params.b2_rest 2)ᵀ * b3Mat4R params.b2_rest 2) ∧
    (N3 = asc ^ 2 • R +
      (b3Mat4R params.b3_rest 0)ᵀ * b3Mat4R params.b3_rest 0 +
      (b3Mat4R params.b3_rest 1)ᵀ * b3Mat4R params.b3_rest 1 +
      (b3Mat4R params.b3_rest 2)ᵀ * b3Mat4R params.b3_rest 2) ∧
    (Rᵀ = R ∧ N0ᵀ = N0 ∧ N1ᵀ = N1 ∧ N2ᵀ = N2 ∧ N3ᵀ = N3) ∧
    (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (R.mulVec v)) ∧
    (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (N0.mulVec v)) ∧
    (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (N1.mulVec v)) ∧
    (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (N2.mulVec v)) ∧
    (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (N3.mulVec v)) ∧
    ((4 : ℝ) • N0 - A0ᵀ * N1 * A0 = rs • R) ∧
    ((4 : ℝ) • N1 - A0 * N2 * A0ᵀ = rs • R) ∧
    ((4 : ℝ) • N2 - A0Inv * N3 * A0Invᵀ = rs • R) ∧
    ((4 : ℝ) • N3 - A0Invᵀ * N0 * A0Inv = rs • R) ∧
    (R 0 0 - |R 0 1| - |R 0 2| - |R 0 3| = (audit.row0_gershgorin_margin.val : ℝ)) ∧
    (audit.row0_non_diagonally_dominant = true ↔ R 0 0 - |R 0 1| - |R 0 2| - |R 0 3| < 0) ∧
    (audit.constant_metric_refuted_by_rank2_dual = true →
      ∀ P : Matrix (Fin 4) (Fin 4) ℝ, Pᵀ = P →
        (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) →
        ¬ ((∀ v : Fin 4 → ℝ, v ≠ 0 →
              0 < dotProduct v ((P - ((1 / 2 : ℝ) • A0)ᵀ * P * ((1 / 2 : ℝ) • A0)).mulVec v)) ∧
           (∀ v : Fin 4 → ℝ, v ≠ 0 →
              0 < dotProduct v ((P - ((1 / 2 : ℝ) • A0ᵀ)ᵀ * P * ((1 / 2 : ℝ) • A0ᵀ)).mulVec v)))) := by
  intro A0 A0Inv U N0 N1 N2 N3 R asc rs
  unfold verify_period4_gram_anchored_stein at hok
  obtain ⟨hb, hok⟩ := bind_if_true_res hok
  obtain ⟨hb1, hok⟩ := bind_if_true_res hok
  obtain ⟨ia, hia, hok⟩ := bind_eq_ok hok; injection hia with hia; subst hia
  obtain ⟨ia1, hia1, hok⟩ := bind_eq_ok hok; injection hia1 with hia1; subst hia1
  obtain ⟨asq, hasq, hok⟩ := bind_eq_ok hok
  obtain ⟨hb2, hok⟩ := bind_if_true_res hok
  obtain ⟨hb3, hok⟩ := bind_if_true_res hok
  obtain ⟨hb4, hok⟩ := bind_if_true_res hok
  obtain ⟨hb5, hok⟩ := bind_if_true_res hok
  obtain ⟨res_s, hres_s, hok⟩ := bind_eq_ok hok; injection hres_s with hres_s; subst hres_s
  obtain ⟨hb6, hok⟩ := bind_if_true_res hok
  obtain ⟨hb7, hok⟩ := bind_if_true_res hok
  obtain ⟨hb8, hok⟩ := bind_if_true_res hok
  obtain ⟨hb9, hok⟩ := bind_if_true_res hok
  obtain ⟨r00, hr00, hok⟩ := bind_eq_ok hok
  obtain ⟨r01, hr01, hok⟩ := bind_eq_ok hok
  obtain ⟨r02, hr02, hok⟩ := bind_eq_ok hok
  obtain ⟨r03, hr03, hok⟩ := bind_eq_ok hok
  obtain ⟨ar01, har01, hok⟩ := bind_eq_ok hok
  obtain ⟨m1, hm1, hok⟩ := bind_eq_ok hok
  obtain ⟨ar02, har02, hok⟩ := bind_eq_ok hok
  obtain ⟨m2, hm2, hok⟩ := bind_eq_ok hok
  obtain ⟨ar03, har03, hok⟩ := bind_eq_ok hok
  obtain ⟨m3, hm3, hok⟩ := bind_eq_ok hok
  obtain ⟨m64, hm64, hok⟩ := bind_eq_ok hok; injection hm64 with hm64; subst hm64
  obtain ⟨cdual, hcdual, hok⟩ := bind_eq_ok hok
  injection hok with hres; injection hres with haud; subst haud
  -- Unpack domain bounds
  unfold stein4_domain_ok at hb
  obtain ⟨ha_lo, hb⟩ := ite_false_ok hb
  obtain ⟨_, hb⟩ := ite_false_ok hb
  obtain ⟨hr_lo, hb⟩ := ite_false_ok hb
  obtain ⟨_, hb⟩ := ite_false_ok hb
  obtain ⟨hba0, hb⟩ := bind_if_true_ok hb
  obtain ⟨hbai, hb⟩ := bind_if_true_ok hb
  obtain ⟨hbu, hb⟩ := bind_if_true_ok hb
  obtain ⟨hbut, _⟩ := bind_if_true_ok hb
  have hU_inj := upper_triangular_invertible_inv params.u_mat hbut
  have hU_cap := mat4_in_cap_inv params.u_mat MAX_STEIN4_SMALL_ENTRY hbu
  have ha_pos : 1 ≤ params.anchor_scale.val := by
    have : ¬ (params.anchor_scale.val < 1) := ha_lo; omega
  have hr_pos : 1 ≤ params.residual_scale.val := by
    have : ¬ (params.residual_scale.val < 1) := hr_lo; omega
  have hinvZ := mat4_mul_is_id_inv params.a0 params.a0_inv hb1
  have hg0Z := gram_anchor_ok_inv params.n0 params.u_mat asq params.b0_rest hb2
  have hg1Z := gram_anchor_ok_inv params.n1 params.u_mat asq params.b1_rest hb3
  have hg2Z := gram_anchor_ok_inv params.n2 params.u_mat asq params.b2_rest hb4
  have hg3Z := gram_anchor_ok_inv params.n3 params.u_mat asq params.b3_rest hb5
  have hs0Z := stein_step_ok_inv params.n0 params.n1 params.a0 params.u_mat false _ hb6
  have hs1Z := stein_step_ok_inv params.n1 params.n2 params.a0 params.u_mat true _ hb7
  have hs2Z := stein_step_ok_inv params.n2 params.n3 params.a0_inv params.u_mat true _ hb8
  have hs3Z := stein_step_ok_inv params.n3 params.n0 params.a0_inv params.u_mat false _ hb9
  have hcast_mul : ∀ X Y : Matrix (Fin 4) (Fin 4) ℤ,
      X.map (Int.cast : ℤ → ℝ) * Y.map Int.cast = (X * Y).map Int.cast := fun X Y => by
    ext a b; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  have hcast_one : (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hcast_tr : ∀ X : Matrix (Fin 4) (Fin 4) ℤ,
      (X.map (Int.cast : ℤ → ℝ))ᵀ = (Xᵀ).map Int.cast := fun X => by ext a b; rfl
  have hAinv : A0 * A0Inv = 1 := by
    dsimp [A0, A0Inv, mat4R]; rw [hcast_mul, hinvZ, hcast_one]
  have hAinv_l : A0Inv * A0 = 1 := mul_eq_one_comm.mp hAinv
  have hmono : (((1 / 2 : ℝ) • A0Inv) * ((1 / 2 : ℝ) • A0Invᵀ) *
      ((1 / 2 : ℝ) • A0ᵀ) * ((1 / 2 : ℝ) • A0) = (1 / 16 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    have htr_id : A0Invᵀ * A0ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hAinv, Matrix.transpose_one]
    have hprod : A0Inv * A0Invᵀ * A0ᵀ * A0 = 1 := by
      calc A0Inv * A0Invᵀ * A0ᵀ * A0 = A0Inv * (A0Invᵀ * A0ᵀ) * A0 := by simp [Matrix.mul_assoc]
        _ = A0Inv * 1 * A0 := by rw [htr_id]
        _ = A0Inv * A0 := by rw [Matrix.mul_one]
        _ = 1 := hAinv_l
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hprod]; norm_num
  have hR_pd : ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (R.mulVec v) := by
    intro v hv
    have hq : dotProduct v (R.mulVec v) = dotProduct (U.mulVec v) (U.mulVec v) := by
      dsimp [R]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hq]
    have hUv_ne : U.mulVec v ≠ 0 := fun hz => hv (hU_inj v hz)
    have hex : ∃ a : Fin 4, (U.mulVec v) a ≠ 0 := by
      by_contra hall; push Not at hall; exact hUv_ne (funext hall)
    rcases hex with ⟨a0, ha0⟩
    exact Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a0, Finset.mem_univ a0, mul_self_pos.mpr ha0⟩
  have hasq_eq : (asq.val : ℝ) = asc ^ 2 := by
    rw [i128_mul_inv hasq, i64_to_i128_val]; dsimp [asc]; push_cast; ring
  have hasq_pos : (0 : ℝ) < (asq.val : ℝ) := by
    rw [i128_mul_inv hasq, i64_to_i128_val]
    have : (1 : ℤ) ≤ params.anchor_scale.val * params.anchor_scale.val := by nlinarith only [ha_pos]
    exact_mod_cast (by omega : (0 : ℤ) < params.anchor_scale.val * params.anchor_scale.val)
  have hN_gram : ∀ (Nm : Array (Array I64 4#usize) 4#usize)
      (Br : Array (Array (Array I64 4#usize) 4#usize) 3#usize),
      mat4Z Nm = asq.val • ((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) +
        (mat4Z (Br.val[0]'(by have := array3_len Br; omega)))ᵀ *
          mat4Z (Br.val[0]'(by have := array3_len Br; omega)) +
        (mat4Z (Br.val[1]'(by have := array3_len Br; omega)))ᵀ *
          mat4Z (Br.val[1]'(by have := array3_len Br; omega)) +
        (mat4Z (Br.val[2]'(by have := array3_len Br; omega)))ᵀ *
          mat4Z (Br.val[2]'(by have := array3_len Br; omega)) →
      mat4R Nm = asc ^ 2 • R +
        (b3Mat4R Br 0)ᵀ * b3Mat4R Br 0 +
        (b3Mat4R Br 1)ᵀ * b3Mat4R Br 1 +
        (b3Mat4R Br 2)ᵀ * b3Mat4R Br 2 := by
    intro Nm Br hgZ
    rw [← hasq_eq]
    dsimp [mat4R, R, U, b3Mat4R]
    rw [hgZ]; ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sum]
    rfl
  have hgram_sym : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ)
      (B0 B1 B2 : Matrix (Fin 4) (Fin 4) ℝ),
      M = asc ^ 2 • R + B0ᵀ * B0 + B1ᵀ * B1 + B2ᵀ * B2 → Mᵀ = M := by
    intro M B0 B1 B2 hM
    rw [hM]
    simp only [R, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hN_pd : ∀ (Nm : Array (Array I64 4#usize) 4#usize)
      (Br : Array (Array (Array I64 4#usize) 4#usize) 3#usize),
      mat4R Nm = asc ^ 2 • R +
        (b3Mat4R Br 0)ᵀ * b3Mat4R Br 0 +
        (b3Mat4R Br 1)ᵀ * b3Mat4R Br 1 +
        (b3Mat4R Br 2)ᵀ * b3Mat4R Br 2 →
      ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v ((mat4R Nm).mulVec v) := by
    intro Nm Br hNmR v hv
    rw [hNmR, ← hasq_eq]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hterm : ∀ B : Matrix (Fin 4) (Fin 4) ℝ, 0 ≤ dotProduct v ((Bᵀ * B).mulVec v) := by
      intro B
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h0 := mul_pos hasq_pos (hR_pd v hv)
    linarith only [h0, hterm (b3Mat4R Br 0), hterm (b3Mat4R Br 1), hterm (b3Mat4R Br 2)]
  have hg0R := hN_gram params.n0 params.b0_rest hg0Z
  have hg1R := hN_gram params.n1 params.b1_rest hg1Z
  have hg2R := hN_gram params.n2 params.b2_rest hg2Z
  have hg3R := hN_gram params.n3 params.b3_rest hg3Z
  have hstep_lift : ∀ (Nc Nn Am : Array (Array I64 4#usize) 4#usize) (tr : Bool),
      (4 : ℤ) • mat4Z Nc - (if tr then (mat4Z Am)ᵀ else mat4Z Am)ᵀ * mat4Z Nn *
        (if tr then (mat4Z Am)ᵀ else mat4Z Am) =
        (IScalar.cast .I128 params.residual_scale).val • ((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) →
      (4 : ℝ) • mat4R Nc - (if tr then (mat4R Am)ᵀ else mat4R Am)ᵀ * mat4R Nn *
        (if tr then (mat4R Am)ᵀ else mat4R Am) = rs • R := by
    intro Nc Nn Am tr hst
    rw [i64_to_i128_val] at hst
    cases tr <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.transpose_transpose] at hst ⊢
      ext a b
      have hab := congrFun (congrFun hst a) b
      dsimp only [mat4R, R, U, rs]
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul] at hab ⊢
      have := congrArg (Int.cast : ℤ → ℝ) hab
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_ofNat] using this)
  -- Gershgorin margin
  have hgersh_pair :
      (R 0 0 - |R 0 1| - |R 0 2| - |R 0 3| = ((IScalar.cast .I64 m3).val : ℝ)) ∧
      (decide (m3 < 0#i128) = true ↔ R 0 0 - |R 0 1| - |R 0 2| - |R 0 3| < 0) := by
    have vr00 : r00.val = ((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 0 :=
      gram_entry_inv params.u_mat 0#usize 0#usize (by decide) (by decide) hr00
    have vr01 : r01.val = ((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 1 :=
      gram_entry_inv params.u_mat 0#usize 1#usize (by decide) (by decide) hr01
    have vr02 : r02.val = ((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 2 :=
      gram_entry_inv params.u_mat 0#usize 2#usize (by decide) (by decide) hr02
    have vr03 : r03.val = ((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 3 :=
      gram_entry_inv params.u_mat 0#usize 3#usize (by decide) (by decide) hr03
    have vm3 : m3.val = r00.val - |r01.val| - |r02.val| - |r03.val| := by
      rw [i128_sub_inv hm3, i128_sub_inv hm2, i128_sub_inv hm1,
        abs_i128_inv har01, abs_i128_inv har02, abs_i128_inv har03]
    have hbound_r : ∀ j : Fin 4, |((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 j| ≤ 4000000 := by
      intro j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      have b00 := hU_cap 0 0; have b10 := hU_cap 1 0; have b20 := hU_cap 2 0; have b30 := hU_cap 3 0
      have b0j := hU_cap 0 j; have b1j := hU_cap 1 j; have b2j := hU_cap 2 j; have b3j := hU_cap 3 j
      have h1000 : MAX_STEIN4_SMALL_ENTRY.val = 1000 := by
        simp only [MAX_STEIN4_SMALL_ENTRY]; rfl
      rw [h1000] at b00 b10 b20 b30 b0j b1j b2j b3j
      have h1 : |mat4Z params.u_mat 0 0 * mat4Z params.u_mat 0 j| ≤ 1000000 := by
        rw [abs_mul]; nlinarith only [abs_le.mpr b00, abs_le.mpr b0j, abs_nonneg (mat4Z params.u_mat 0 0), abs_nonneg (mat4Z params.u_mat 0 j)]
      have h2 : |mat4Z params.u_mat 1 0 * mat4Z params.u_mat 1 j| ≤ 1000000 := by
        rw [abs_mul]; nlinarith only [abs_le.mpr b10, abs_le.mpr b1j, abs_nonneg (mat4Z params.u_mat 1 0), abs_nonneg (mat4Z params.u_mat 1 j)]
      have h3 : |mat4Z params.u_mat 2 0 * mat4Z params.u_mat 2 j| ≤ 1000000 := by
        rw [abs_mul]; nlinarith only [abs_le.mpr b20, abs_le.mpr b2j, abs_nonneg (mat4Z params.u_mat 2 0), abs_nonneg (mat4Z params.u_mat 2 j)]
      have h4 : |mat4Z params.u_mat 3 0 * mat4Z params.u_mat 3 j| ≤ 1000000 := by
        rw [abs_mul]; nlinarith only [abs_le.mpr b30, abs_le.mpr b3j, abs_nonneg (mat4Z params.u_mat 3 0), abs_nonneg (mat4Z params.u_mat 3 j)]
      have ht1 := abs_add_le (mat4Z params.u_mat 0 0 * mat4Z params.u_mat 0 j +
        mat4Z params.u_mat 1 0 * mat4Z params.u_mat 1 j +
        mat4Z params.u_mat 2 0 * mat4Z params.u_mat 2 j) (mat4Z params.u_mat 3 0 * mat4Z params.u_mat 3 j)
      have ht2 := abs_add_le (mat4Z params.u_mat 0 0 * mat4Z params.u_mat 0 j +
        mat4Z params.u_mat 1 0 * mat4Z params.u_mat 1 j) (mat4Z params.u_mat 2 0 * mat4Z params.u_mat 2 j)
      have ht3 := abs_add_le (mat4Z params.u_mat 0 0 * mat4Z params.u_mat 0 j)
        (mat4Z params.u_mat 1 0 * mat4Z params.u_mat 1 j)
      linarith only [h1, h2, h3, h4, ht1, ht2, ht3]
    have hlo64 : I64.min ≤ m3.val := by
      rw [I64.min_eq, vm3, vr00, vr01, vr02, vr03]
      have h0 := abs_le.mp (hbound_r 0)
      have h1 := hbound_r 1; have h2 := hbound_r 2; have h3 := hbound_r 3
      norm_num; linarith only [h0.1, h1, h2, h3]
    have hhi64 : m3.val ≤ I64.max := by
      rw [I64.max_eq, vm3, vr00, vr01, vr02, vr03]
      have h0 := abs_le.mp (hbound_r 0)
      have h1 := abs_nonneg (((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 1)
      have h2 := abs_nonneg (((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 2)
      have h3 := abs_nonneg (((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 3)
      norm_num; linarith only [h0.2, h1, h2, h3]
    have hm3_cast : (IScalar.cast .I64 m3).val = m3.val := i128_to_i64_val m3 hlo64 hhi64
    have hR_cast : ∀ j : Fin 4, R 0 j = (((mat4Z params.u_mat)ᵀ * mat4Z params.u_mat) 0 j : ℝ) := by
      intro j; dsimp [R, U, mat4R]
      simp [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
    have hgersh : R 0 0 - |R 0 1| - |R 0 2| - |R 0 3| = ((IScalar.cast .I64 m3).val : ℝ) := by
      rw [hm3_cast, vm3, vr00, vr01, vr02, vr03, hR_cast 0, hR_cast 1, hR_cast 2, hR_cast 3]
      simp only [Int.cast_sub, Int.cast_abs]
    refine ⟨hgersh, ?_⟩
    rw [hgersh, hm3_cast, decide_eq_true_iff]
    change m3.val < (0 : ℤ) ↔ (m3.val : ℝ) < 0
    exact_mod_cast Iff.rfl
  refine ⟨hAinv, hmono,
    by dsimp [asc]; exact_mod_cast (by omega : (0 : ℤ) < params.anchor_scale.val),
    by dsimp [rs]; exact_mod_cast (by omega : (0 : ℤ) < params.residual_scale.val),
    hg0R, hg1R, hg2R, hg3R,
    ⟨by simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose],
      hgram_sym N0 _ _ _ hg0R, hgram_sym N1 _ _ _ hg1R,
      hgram_sym N2 _ _ _ hg2R, hgram_sym N3 _ _ _ hg3R⟩,
    hR_pd,
    hN_pd params.n0 params.b0_rest hg0R,
    hN_pd params.n1 params.b1_rest hg1R,
    hN_pd params.n2 params.b2_rest hg2R,
    hN_pd params.n3 params.b3_rest hg3R,
    hstep_lift params.n0 params.n1 params.a0 false hs0Z,
    by simpa [Matrix.transpose_transpose] using hstep_lift params.n1 params.n2 params.a0 true hs1Z,
    by simpa [Matrix.transpose_transpose] using hstep_lift params.n2 params.n3 params.a0_inv true hs2Z,
    hstep_lift params.n3 params.n0 params.a0_inv false hs3Z,
    hgersh_pair.1, hgersh_pair.2, ?_⟩
  intro htrue; subst htrue
  exact check_rank2_dual_sound params.a0 hcdual

/-! ## Section 4: Extracted `verify_conducting_box_peano_and_shock_radii` Unconditional Soundness -/

set_option maxHeartbeats 800000 in
private theorem box_peano_radii_domain_ok_inv (p : ConductingBoxPeanoRadiiParams)
    (h : box_peano_radii_domain_ok p = ok true) :
    1 ≤ p.mask_den.val ∧
    1 ≤ p.pt_num.val ∧ 1 ≤ p.pt_den.val ∧
    1 ≤ p.cap_num.val ∧ 1 ≤ p.cap_den.val ∧
    1 ≤ p.b_num.val ∧ 1 ≤ p.b_den.val ∧
    1 ≤ p.n_num.val ∧ 1 ≤ p.n_den.val ∧
    1 ≤ p.e_den.val ∧
    4 * p.b_num.val * p.n_den.val ≤ p.n_num.val * p.b_den.val ∧
    1 ≤ p.r_num.val ∧ 1 ≤ p.r_den.val ∧
    1 ≤ p.rad_den.val ∧
    1 ≤ p.l_num.val ∧ p.l_num.val ≤ p.l_den.val ∧
    1 ≤ p.lam_den.val := by
  unfold box_peano_radii_domain_ok at h
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hmd := in_range_u64_true_inv hb
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := bind_if_true_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := bind_if_true_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := bind_if_true_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := bind_if_true_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, h⟩ := bind_if_true_ok h
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hpn := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hpd := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hcn := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hcd := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hbn := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hbd := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hnn := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hnd := in_range_u64_true_inv hb
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hed := in_range_u64_true_inv hb
  obtain ⟨k0, hk0, h⟩ := bind_eq_ok h; injection hk0 with hk0; subst hk0
  obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
  obtain ⟨k2, hk2, h⟩ := bind_eq_ok h; injection hk2 with hk2; subst hk2
  obtain ⟨k3, hk3, h⟩ := bind_eq_ok h
  obtain ⟨k4, hk4, h⟩ := bind_eq_ok h; injection hk4 with hk4; subst hk4
  obtain ⟨k5, hk5, h⟩ := bind_eq_ok h; injection hk5 with hk5; subst hk5
  obtain ⟨k6, hk6, h⟩ := bind_eq_ok h
  obtain ⟨h4b, h⟩ := ite_false_ok h
  have h4b_le : 4 * p.b_num.val * p.n_den.val ≤ p.n_num.val * p.b_den.val := by
    have hle : k3.val ≤ k6.val := by
      have : ¬ (k3.val > k6.val) := h4b
      omega
    rw [u128_mul_inv hk3, u128_mul_inv hk1, u128_mul_inv hk6,
      u64_to_u128_val, u64_to_u128_val, u64_to_u128_val, u64_to_u128_val] at hle
    exact hle
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hrn := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hrd := in_range_u64_true_inv hb
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hrad := in_range_u64_true_inv hb
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨hb, h⟩ := bind_if_true_ok h; have hld := in_range_u64_true_inv hb
  obtain ⟨hl0, h⟩ := ite_false_ok h
  obtain ⟨hl_gt, h⟩ := ite_false_ok h
  obtain ⟨_, h⟩ := ite_false_ok h
  obtain ⟨hb, _⟩ := bind_if_true_ok h; have hlamd := in_range_u64_true_inv hb
  have hl1 : 1 ≤ p.l_num.val := by
    have : p.l_num.val ≠ 0 := fun hz => hl0 (uscalar_eq_of_val_eq (y := 0#u64) hz)
    omega
  have hlle : p.l_num.val ≤ p.l_den.val := by
    have : ¬ (p.l_num.val > p.l_den.val) := hl_gt; omega
  exact ⟨hmd.1, hpn.1, hpd.1, hcn.1, hcd.1, hbn.1, hbd.1, hnn.1, hnd.1, hed.1,
    h4b_le, hrn.1, hrd.1, hrad.1, hl1, hlle, hlamd.1⟩

private theorem beta_int_z_pow :
    (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 1) = 1 / 6 ∧
    (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 2) = 1 / 30 ∧
    (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 3) = 1 / 140 ∧
    (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 4) = 1 / 630 ∧
    (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 5) = 1 / 2772 := by
  have hint_ftc : ∀ (F f : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt F (f t) t) → Continuous f →
      (∫ t in (0 : ℝ)..1, f t) = F 1 - F 0 := fun F f hF hf =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hint_ftc (fun t => t ^ 2 / 2 - t ^ 3 / 3) (fun t => (t * (1 - t)) ^ 1)]
    · norm_num
    · intro t
      have h1 := ((hasDerivAt_id t).pow 2).div_const 2
      have h2 := ((hasDerivAt_id t).pow 3).div_const 3
      exact (h1.sub h2).congr_deriv (by simp; ring)
    · fun_prop
  · rw [hint_ftc (fun t => t ^ 3 / 3 - t ^ 4 / 2 + t ^ 5 / 5) (fun t => (t * (1 - t)) ^ 2)]
    · norm_num
    · intro t
      have h1 := ((hasDerivAt_id t).pow 3).div_const 3
      have h2 := ((hasDerivAt_id t).pow 4).div_const 2
      have h3 := ((hasDerivAt_id t).pow 5).div_const 5
      exact ((h1.sub h2).add h3).congr_deriv (by simp; ring)
    · fun_prop
  · rw [hint_ftc (fun t => t ^ 4 / 4 - 3 * t ^ 5 / 5 + t ^ 6 / 2 - t ^ 7 / 7)
        (fun t => (t * (1 - t)) ^ 3)]
    · norm_num
    · intro t
      have h1 := ((hasDerivAt_id t).pow 4).div_const 4
      have h2 := (((hasDerivAt_id t).pow 5).const_mul 3).div_const 5
      have h3 := ((hasDerivAt_id t).pow 6).div_const 2
      have h4 := ((hasDerivAt_id t).pow 7).div_const 7
      exact (((h1.sub h2).add h3).sub h4).congr_deriv (by simp; ring)
    · fun_prop
  · rw [hint_ftc (fun t => t ^ 5 / 5 - 2 * t ^ 6 / 3 + 6 * t ^ 7 / 7 - t ^ 8 / 2 + t ^ 9 / 9)
        (fun t => (t * (1 - t)) ^ 4)]
    · norm_num
    · intro t
      have h1 := ((hasDerivAt_id t).pow 5).div_const 5
      have h2 := (((hasDerivAt_id t).pow 6).const_mul 2).div_const 3
      have h3 := (((hasDerivAt_id t).pow 7).const_mul 6).div_const 7
      have h4 := ((hasDerivAt_id t).pow 8).div_const 2
      have h5 := ((hasDerivAt_id t).pow 9).div_const 9
      exact ((((h1.sub h2).add h3).sub h4).add h5).congr_deriv (by simp; ring)
    · fun_prop
  · rw [hint_ftc (fun t => t ^ 6 / 6 - 5 * t ^ 7 / 7 + 5 * t ^ 8 / 4 - 10 * t ^ 9 / 9 + t ^ 10 / 2 - t ^ 11 / 11)
        (fun t => (t * (1 - t)) ^ 5)]
    · norm_num
    · intro t
      have h1 := ((hasDerivAt_id t).pow 6).div_const 6
      have h2 := (((hasDerivAt_id t).pow 7).const_mul 5).div_const 7
      have h3 := (((hasDerivAt_id t).pow 8).const_mul 5).div_const 4
      have h4 := (((hasDerivAt_id t).pow 9).const_mul 10).div_const 9
      have h5 := ((hasDerivAt_id t).pow 10).div_const 2
      have h6 := ((hasDerivAt_id t).pow 11).div_const 11
      exact (((((h1.sub h2).add h3).sub h4).add h5).sub h6).congr_deriv (by simp; ring)
    · fun_prop

/-- **Unconditional Real-Analytic Soundness of Extracted `verify_conducting_box_peano_and_shock_radii`**:
Whenever the live-extracted Rust kernel returns `ok (Result.Ok audit)`, every certified boolean
flag implies its exact real-analytic unit-integral, relaxed-cap bracket, Peano curvature-distance,
or strict radii-polynomial contraction theorem (composing directly with
`two_temp_shock_envelopes_and_radii_extractor`). -/
theorem verify_conducting_box_peano_and_shock_radii_sound
    (params : ConductingBoxPeanoRadiiParams) (audit : ConductingBoxPeanoRadiiAudit)
    (hok : verify_conducting_box_peano_and_shock_radii params = ok (core.result.Result.Ok audit)) :
    let a : Fin 5 → ℝ := fun k =>
      ((params.mask_num.val[k.val]'(by have := array5_len params.mask_num; omega)).val : ℝ) /
        (params.mask_den.val : ℝ)
    let pt : ℝ := (params.pt_num.val : ℝ) / (params.pt_den.val : ℝ)
    let cap : ℝ := (params.cap_num.val : ℝ) / (params.cap_den.val : ℝ)
    let b : ℝ := (params.b_num.val : ℝ) / (params.b_den.val : ℝ)
    let N : ℝ := (params.n_num.val : ℝ) / (params.n_den.val : ℝ)
    let e_max : ℝ := (params.e_num.val : ℝ) / (params.e_den.val : ℝ)
    let r : ℝ := (params.r_num.val : ℝ) / (params.r_den.val : ℝ)
    let y0 : ℝ := (params.y0_num.val : ℝ) / (params.rad_den.val : ℝ)
    let y1 : ℝ := (params.y1_num.val : ℝ) / (params.rad_den.val : ℝ)
    let y2 : ℝ := (params.y2_num.val : ℝ) / (params.rad_den.val : ℝ)
    let z0 : ℝ := (params.z0_num.val : ℝ) / (params.rad_den.val : ℝ)
    let z1 : ℝ := (params.z1_num.val : ℝ) / (params.rad_den.val : ℝ)
    let z2 : ℝ := (params.z2_num.val : ℝ) / (params.rad_den.val : ℝ)
    let lam : ℝ := (params.lam_num.val : ℝ) / (params.lam_den.val : ℝ)
    (audit.mask_unit_integral_exact = true →
      (∫ t in (0 : ℝ)..1,
        a 0 * (t * (1 - t)) ^ 1 + a 1 * (t * (1 - t)) ^ 2 + a 2 * (t * (1 - t)) ^ 3 +
        a 3 * (t * (1 - t)) ^ 4 + a 4 * (t * (1 - t)) ^ 5) = 1) ∧
    (audit.relaxed_cap_below_1318_125 = true → 10 < pt ∧ pt ≤ cap ∧ cap ≤ 1318 / 125) ∧
    (audit.peano_curvature_distance_consistent = true →
      4 * b ≤ N ∧ b ^ 3 / (36 * N) ≤ e_max ^ 2) ∧
    (audit.shock_radii_contraction_certified = true →
      (y0 + y1 * lam + y2 * lam ^ 2) + (z0 + z1 * lam - 1) * r + z2 * r ^ 2 < 0) := by
  intro a pt cap b N e_max r y0 y1 y2 z0 z1 z2 lam
  unfold verify_conducting_box_peano_and_shock_radii at hok
  obtain ⟨bd, hbd_ok, hok⟩ := bind_eq_ok hok; cases bd; · simp at hok
  have hdom := box_peano_radii_domain_ok_inv params hbd_ok
  rcases hdom with ⟨hmd1, hpn1, hpd1, hcn1, hcd1, hbn1, hbd1, hnn1, hnd1, hed1, h4b_le,
    hrn1, hrd1, hrad1, hl1, hlle, hlamd1⟩
  obtain ⟨f_mask, hf_mask, hok⟩ := bind_eq_ok hok
  obtain ⟨f_cap, hf_cap, hok⟩ := bind_eq_ok hok
  obtain ⟨f_peano, hf_peano, hok⟩ := bind_eq_ok hok
  obtain ⟨f_rad, hf_rad, hok⟩ := bind_eq_ok hok
  injection hok with hres; injection hres with haud; subst haud
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- mask_unit_integral_exact
    intro htrue; subst htrue
    unfold check_mask_unit_integral at hf_mask
    obtain ⟨m0, hm0, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨cm0, hcm0, hf_mask⟩ := bind_eq_ok hf_mask; injection hcm0 with hcm0; subst hcm0
    obtain ⟨p0, hp0, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨m1, hm1, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨cm1, hcm1, hf_mask⟩ := bind_eq_ok hf_mask; injection hcm1 with hcm1; subst hcm1
    obtain ⟨p1, hp1, hf_mask⟩ := bind_eq_ok hf_mask; obtain ⟨s1, hs1, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨m2, hm2, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨cm2, hcm2, hf_mask⟩ := bind_eq_ok hf_mask; injection hcm2 with hcm2; subst hcm2
    obtain ⟨p2, hp2, hf_mask⟩ := bind_eq_ok hf_mask; obtain ⟨s2, hs2, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨m3, hm3, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨cm3, hcm3, hf_mask⟩ := bind_eq_ok hf_mask; injection hcm3 with hcm3; subst hcm3
    obtain ⟨p3, hp3, hf_mask⟩ := bind_eq_ok hf_mask; obtain ⟨s3, hs3, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨m4, hm4, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨cm4, hcm4, hf_mask⟩ := bind_eq_ok hf_mask; injection hcm4 with hcm4; subst hcm4
    obtain ⟨p4, hp4, hf_mask⟩ := bind_eq_ok hf_mask; obtain ⟨lhs, hlhs, hf_mask⟩ := bind_eq_ok hf_mask
    obtain ⟨md, hmd_l, hf_mask⟩ := bind_eq_ok hf_mask; injection hmd_l with hmd_l; subst hmd_l
    obtain ⟨rhs, hrhs, hf_mask⟩ := bind_eq_ok hf_mask
    injection hf_mask with heq
    have heq' : lhs.val = rhs.val := congrArg IScalar.val (of_decide_eq_true heq)
    rw [i128_add_inv hlhs, i128_add_inv hs3, i128_add_inv hs2, i128_add_inv hs1,
      i128_mul_inv hp0, i128_mul_inv hp1, i128_mul_inv hp2, i128_mul_inv hp3, i128_mul_inv hp4,
      i128_mul_inv hrhs, i64_to_i128_val, i64_to_i128_val, i64_to_i128_val, i64_to_i128_val,
      i64_to_i128_val, u64_to_i128_val,
      array_index_inv hm0 (by rw [array5_len]; decide),
      array_index_inv hm1 (by rw [array5_len]; decide),
      array_index_inv hm2 (by rw [array5_len]; decide),
      array_index_inv hm3 (by rw [array5_len]; decide),
      array_index_inv hm4 (by rw [array5_len]; decide)] at heq'
    have heq_z :
        4620 * (params.mask_num.val[0]'(by have := array5_len params.mask_num; omega)).val +
        924 * (params.mask_num.val[1]'(by have := array5_len params.mask_num; omega)).val +
        198 * (params.mask_num.val[2]'(by have := array5_len params.mask_num; omega)).val +
        44 * (params.mask_num.val[3]'(by have := array5_len params.mask_num; omega)).val +
        10 * (params.mask_num.val[4]'(by have := array5_len params.mask_num; omega)).val =
        27720 * (params.mask_den.val : ℤ) := by exact heq'
    have heq_r : 4620 * a 0 + 924 * a 1 + 198 * a 2 + 44 * a 3 + 10 * a 4 = 27720 := by
      have hmd_p : (0 : ℝ) < (params.mask_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmd_ne : (params.mask_den.val : ℝ) ≠ 0 := ne_of_gt hmd_p
      have hzr : (4620 : ℝ) * ((params.mask_num.val[0]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
          (924 : ℝ) * ((params.mask_num.val[1]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
          (198 : ℝ) * ((params.mask_num.val[2]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
          (44 : ℝ) * ((params.mask_num.val[3]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
          (10 : ℝ) * ((params.mask_num.val[4]'(by have := array5_len params.mask_num; omega)).val : ℝ) =
          (27720 : ℝ) * (params.mask_den.val : ℝ) := by
        have h := congrArg (Int.cast : ℤ → ℝ) heq_z
        push_cast at h; exact h
      have ha0 : a 0 = ((params.mask_num.val[0]'(by have := array5_len params.mask_num; omega)).val : ℝ) / (params.mask_den.val : ℝ) := rfl
      have ha1 : a 1 = ((params.mask_num.val[1]'(by have := array5_len params.mask_num; omega)).val : ℝ) / (params.mask_den.val : ℝ) := rfl
      have ha2 : a 2 = ((params.mask_num.val[2]'(by have := array5_len params.mask_num; omega)).val : ℝ) / (params.mask_den.val : ℝ) := rfl
      have ha3 : a 3 = ((params.mask_num.val[3]'(by have := array5_len params.mask_num; omega)).val : ℝ) / (params.mask_den.val : ℝ) := rfl
      have ha4 : a 4 = ((params.mask_num.val[4]'(by have := array5_len params.mask_num; omega)).val : ℝ) / (params.mask_den.val : ℝ) := rfl
      calc 4620 * a 0 + 924 * a 1 + 198 * a 2 + 44 * a 3 + 10 * a 4
          = ((4620 : ℝ) * ((params.mask_num.val[0]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
              (924 : ℝ) * ((params.mask_num.val[1]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
              (198 : ℝ) * ((params.mask_num.val[2]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
              (44 : ℝ) * ((params.mask_num.val[3]'(by have := array5_len params.mask_num; omega)).val : ℝ) +
              (10 : ℝ) * ((params.mask_num.val[4]'(by have := array5_len params.mask_num; omega)).val : ℝ)) /
              (params.mask_den.val : ℝ) := by
              rw [ha0, ha1, ha2, ha3, ha4]; ring
        _ = ((27720 : ℝ) * (params.mask_den.val : ℝ)) / (params.mask_den.val : ℝ) :=
              congrArg (· / (params.mask_den.val : ℝ)) hzr
        _ = 27720 := mul_div_cancel_right₀ 27720 hmd_ne
    have hc : ∀ k : ℕ, Continuous (fun t : ℝ => (t * (1 - t)) ^ k) := fun _ => by fun_prop
    have hi : ∀ (c : ℝ) (k : ℕ),
        IntervalIntegrable (fun t : ℝ => c * (t * (1 - t)) ^ k) MeasureTheory.volume 0 1 :=
      fun c k => ((hc k).const_mul c).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    rw [intervalIntegral.integral_add ((hi _ 1).add (hi _ 2) |>.add (hi _ 3) |>.add (hi _ 4)) (hi _ 5),
      intervalIntegral.integral_add ((hi _ 1).add (hi _ 2) |>.add (hi _ 3)) (hi _ 4),
      intervalIntegral.integral_add ((hi _ 1).add (hi _ 2)) (hi _ 3),
      intervalIntegral.integral_add (hi _ 1) (hi _ 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rcases beta_int_z_pow with ⟨b1, b2, b3, b4, b5⟩
    rw [b1, b2, b3, b4, b5]
    linarith
  · -- relaxed_cap_below_1318_125
    intro htrue; subst htrue
    unfold check_relaxed_cap_hierarchy at hf_cap
    obtain ⟨pn, hpn, hf_cap⟩ := bind_eq_ok hf_cap; injection hpn with hpn; subst hpn
    obtain ⟨pd, hpd, hf_cap⟩ := bind_eq_ok hf_cap; injection hpd with hpd; subst hpd
    obtain ⟨cn, hcn, hf_cap⟩ := bind_eq_ok hf_cap; injection hcn with hcn; subst hcn
    obtain ⟨cd, hcd, hf_cap⟩ := bind_eq_ok hf_cap; injection hcd with hcd; subst hcd
    obtain ⟨k0, hk0, hf_cap⟩ := bind_eq_ok hf_cap
    split_ifs at hf_cap with hgt10
    · obtain ⟨k1, hk1, hf_cap⟩ := bind_eq_ok hf_cap
      obtain ⟨k2, hk2, hf_cap⟩ := bind_eq_ok hf_cap
      split_ifs at hf_cap with hle_pc
      · obtain ⟨k3, hk3, hf_cap⟩ := bind_eq_ok hf_cap
        obtain ⟨k4, hk4, hf_cap⟩ := bind_eq_ok hf_cap
        injection hf_cap with hle_cap
        have hle_cap' : k3.val ≤ k4.val := of_decide_eq_true hle_cap
        have vk0 := u128_mul_inv hk0; have vk1 := u128_mul_inv hk1; have vk2 := u128_mul_inv hk2
        have vk3 := u128_mul_inv hk3; have vk4 := u128_mul_inv hk4
        simp only [u64_to_u128_val] at vk0 vk1 vk2 vk3 vk4
        have hpd_p : (0 : ℝ) < (params.pt_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcd_p : (0 : ℝ) < (params.cap_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
        refine ⟨?_, ?_, ?_⟩
        · dsimp [pt]; rw [lt_div_iff₀ hpd_p]
          have : 10 * params.pt_den.val < params.pt_num.val := by
            change k0.val < (UScalar.cast .U128 params.pt_num).val at hgt10
            rw [vk0, u64_to_u128_val] at hgt10; exact hgt10
          exact_mod_cast this
        · dsimp [pt, cap]; rw [div_le_div_iff₀ hpd_p hcd_p]
          have : params.pt_num.val * params.cap_den.val ≤ params.cap_num.val * params.pt_den.val := by
            change k1.val ≤ k2.val at hle_pc; rw [vk1, vk2] at hle_pc; exact hle_pc
          exact_mod_cast this
        · dsimp [cap]; rw [div_le_div_iff₀ hcd_p (by norm_num : (0 : ℝ) < 125)]
          have : 125 * params.cap_num.val ≤ 1318 * params.cap_den.val := by
            rw [vk3, vk4] at hle_cap'; exact hle_cap'
          have : (125 : ℝ) * (params.cap_num.val : ℝ) ≤ 1318 * (params.cap_den.val : ℝ) := by exact_mod_cast this
          linarith
      · simp at hf_cap
    · simp at hf_cap
  · -- peano_curvature_distance_consistent
    intro htrue; subst htrue
    unfold check_peano_curvature_distance at hf_peano
    obtain ⟨bn, hbn, hf_peano⟩ := bind_eq_ok hf_peano; injection hbn with hbn; subst hbn
    obtain ⟨bd, hbd, hf_peano⟩ := bind_eq_ok hf_peano; injection hbd with hbd; subst hbd
    obtain ⟨nn, hnn, hf_peano⟩ := bind_eq_ok hf_peano; injection hnn with hnn; subst hnn
    obtain ⟨nd, hnd, hf_peano⟩ := bind_eq_ok hf_peano; injection hnd with hnd; subst hnd
    obtain ⟨en, hen, hf_peano⟩ := bind_eq_ok hf_peano; injection hen with hen; subst hen
    obtain ⟨ed, hed, hf_peano⟩ := bind_eq_ok hf_peano; injection hed with hed; subst hed
    obtain ⟨k0, hk0, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k1, hk1, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k2, hk2, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k3, hk3, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨lhs, hlhs, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k4, hk4, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k5, hk5, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k6, hk6, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k7, hk7, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨k8, hk8, hf_peano⟩ := bind_eq_ok hf_peano
    obtain ⟨rhs, hrhs, hf_peano⟩ := bind_eq_ok hf_peano
    injection hf_peano with hle_b
    have hle_n : lhs.val ≤ rhs.val := of_decide_eq_true hle_b
    have hle_n' :
        params.b_num.val * params.b_num.val * params.b_num.val * params.n_den.val *
          params.e_den.val * params.e_den.val ≤
        36 * params.n_num.val * params.e_num.val * params.e_num.val *
          params.b_den.val * params.b_den.val * params.b_den.val := by
      rw [u128_mul_inv hlhs, u128_mul_inv hk3, u128_mul_inv hk2, u128_mul_inv hk1, u128_mul_inv hk0,
        u128_mul_inv hrhs, u128_mul_inv hk8, u128_mul_inv hk7, u128_mul_inv hk6, u128_mul_inv hk5,
        u128_mul_inv hk4] at hle_n
      simp only [u64_to_u128_val] at hle_n
      exact hle_n
    have hle_r :
        (params.b_num.val : ℝ) ^ 3 * (params.n_den.val : ℝ) * (params.e_den.val : ℝ) ^ 2 ≤
        36 * (params.n_num.val : ℝ) * (params.e_num.val : ℝ) ^ 2 * (params.b_den.val : ℝ) ^ 3 := by
      have hcast :
          ((params.b_num.val * params.b_num.val * params.b_num.val * params.n_den.val *
            params.e_den.val * params.e_den.val : ℕ) : ℝ) ≤
          ((36 * params.n_num.val * params.e_num.val * params.e_num.val *
            params.b_den.val * params.b_den.val * params.b_den.val : ℕ) : ℝ) := by exact_mod_cast hle_n'
      push_cast at hcast; linarith only [hcast]
    have hbd_p : (0 : ℝ) < (params.b_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnn_p : (0 : ℝ) < (params.n_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnd_p : (0 : ℝ) < (params.n_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hed_p : (0 : ℝ) < (params.e_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_p : 0 < N := div_pos hnn_p hnd_p
    refine ⟨?_, ?_⟩
    · dsimp [b, N]; rw [mul_div_assoc', div_le_div_iff₀ hbd_p hnd_p]
      have : (4 : ℝ) * (params.b_num.val : ℝ) * (params.n_den.val : ℝ) ≤
          (params.n_num.val : ℝ) * (params.b_den.val : ℝ) := by exact_mod_cast h4b_le
      linarith only [this]
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 36 * N)]
      have hden_pos : (0 : ℝ) < (params.b_den.val : ℝ) ^ 3 * (params.n_den.val : ℝ) * (params.e_den.val : ℝ) ^ 2 := by
        positivity
      have hdiff : 0 ≤ (e_max ^ 2 * (36 * N) - b ^ 3) *
          ((params.b_den.val : ℝ) ^ 3 * (params.n_den.val : ℝ) * (params.e_den.val : ℝ) ^ 2) := by
        have heq : (e_max ^ 2 * (36 * N) - b ^ 3) *
            ((params.b_den.val : ℝ) ^ 3 * (params.n_den.val : ℝ) * (params.e_den.val : ℝ) ^ 2) =
            36 * (params.n_num.val : ℝ) * (params.e_num.val : ℝ) ^ 2 * (params.b_den.val : ℝ) ^ 3 -
            (params.b_num.val : ℝ) ^ 3 * (params.n_den.val : ℝ) * (params.e_den.val : ℝ) ^ 2 := by
          dsimp [e_max, N, b]; field_simp [ne_of_gt hbd_p, ne_of_gt hnd_p, ne_of_gt hed_p]
        rw [heq]; linarith only [hle_r]
      nlinarith only [hden_pos, hdiff]
  · -- shock_radii_contraction_certified
    intro htrue; subst htrue
    unfold check_shock_radii_threshold at hf_rad
    obtain ⟨rn, hrn, hf_rad⟩ := bind_eq_ok hf_rad; injection hrn with hrn; subst hrn
    obtain ⟨rd, hrd, hf_rad⟩ := bind_eq_ok hf_rad; injection hrd with hrd; subst hrd
    obtain ⟨drad, hdrad, hf_rad⟩ := bind_eq_ok hf_rad; injection hdrad with hdrad; subst hdrad
    obtain ⟨cy0, hcy0, hf_rad⟩ := bind_eq_ok hf_rad; injection hcy0 with hcy0; subst hcy0
    obtain ⟨cy1, hcy1, hf_rad⟩ := bind_eq_ok hf_rad; injection hcy1 with hcy1; subst hcy1
    obtain ⟨cy2, hcy2, hf_rad⟩ := bind_eq_ok hf_rad; injection hcy2 with hcy2; subst hcy2
    obtain ⟨cz0, hcz0, hf_rad⟩ := bind_eq_ok hf_rad; injection hcz0 with hcz0; subst hcz0
    obtain ⟨cz1, hcz1, hf_rad⟩ := bind_eq_ok hf_rad; injection hcz1 with hcz1; subst hcz1
    obtain ⟨cz2, hcz2, hf_rad⟩ := bind_eq_ok hf_rad; injection hcz2 with hcz2; subst hcz2
    obtain ⟨ln, hln, hf_rad⟩ := bind_eq_ok hf_rad; injection hln with hln; subst hln
    obtain ⟨ld, hld, hf_rad⟩ := bind_eq_ok hf_rad; injection hld with hld; subst hld
    obtain ⟨lamn, hlamn, hf_rad⟩ := bind_eq_ok hf_rad; injection hlamn with hlamn; subst hlamn
    obtain ⟨lamd, hlamd, hf_rad⟩ := bind_eq_ok hf_rad; injection hlamd with hlamd; subst hlamd
    obtain ⟨k0, hk0, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨k1, hk1, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨k2, hk2, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨k3, hk3, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨k4, hk4, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨k5, hk5, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨k6, hk6, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨k7, hk7, hf_rad⟩ := bind_eq_ok hf_rad
    obtain ⟨m_n, hm_n, hf_rad⟩ := bind_eq_ok hf_rad
    split_ifs at hf_rad with hm_le
    · simp at hf_rad
    · obtain ⟨k8, hk8, hf_rad⟩ := bind_eq_ok hf_rad
      obtain ⟨k9, hk9, hf_rad⟩ := bind_eq_ok hf_rad
      obtain ⟨k10, hk10, hf_rad⟩ := bind_eq_ok hf_rad
      obtain ⟨d_n, hd_n, hf_rad⟩ := bind_eq_ok hf_rad
      split_ifs at hf_rad with hd_le
      · simp at hf_rad
      · obtain ⟨k11, hk11, hf_rad⟩ := bind_eq_ok hf_rad
        obtain ⟨k12, hk12, hf_rad⟩ := bind_eq_ok hf_rad
        split_ifs at hf_rad with hlam_gt
        · simp at hf_rad
        · obtain ⟨k13, hk13, hf_rad⟩ := bind_eq_ok hf_rad
          obtain ⟨k14, hk14, hf_rad⟩ := bind_eq_ok hf_rad
          obtain ⟨k15, hk15, hf_rad⟩ := bind_eq_ok hf_rad
          obtain ⟨k16, hk16, hf_rad⟩ := bind_eq_ok hf_rad
          injection hf_rad with hle_b
          have hle_z : k15.val ≤ k16.val := of_decide_eq_true hle_b
          have vm_n : m_n.val = ((params.rad_den.val : ℤ) - (params.z0_num.val : ℤ)) *
              (params.r_num.val : ℤ) * (params.r_den.val : ℤ) -
              (params.z2_num.val : ℤ) * (params.r_num.val : ℤ) * (params.r_num.val : ℤ) -
              (params.y0_num.val : ℤ) * (params.r_den.val : ℤ) * (params.r_den.val : ℤ) := by
            rw [i128_sub_inv hm_n, i128_sub_inv hk5, i128_mul_inv hk2, i128_mul_inv hk1,
              i128_sub_inv hk0, i128_mul_inv hk4, i128_mul_inv hk3, i128_mul_inv hk7, i128_mul_inv hk6]
            simp only [u64_to_i128_val]
          have vd_n : d_n.val = ((params.y1_num.val : ℤ) + (params.y2_num.val : ℤ)) *
              (params.r_den.val : ℤ) + (params.z1_num.val : ℤ) * (params.r_num.val : ℤ) := by
            rw [i128_add_inv hd_n, i128_mul_inv hk9, i128_add_inv hk8, i128_mul_inv hk10]
            simp only [u64_to_i128_val]
          have hm_pos_z : (0 : ℤ) < m_n.val := by
            have : ¬ (m_n.val ≤ 0) := hm_le; omega
          have hd_pos_z : (0 : ℤ) < d_n.val := by
            have : ¬ (d_n.val ≤ 0) := hd_le; omega
          have hlam_L_z : (params.lam_num.val : ℤ) * (params.l_den.val : ℤ) ≤
              (params.l_num.val : ℤ) * (params.lam_den.val : ℤ) := by
            have : ¬ (k11.val > k12.val) := hlam_gt
            rw [i128_mul_inv hk11, i128_mul_inv hk12, u64_to_i128_val, u64_to_i128_val,
              u64_to_i128_val, u64_to_i128_val] at this
            omega
          have h4dl_z : 4 * d_n.val * (params.r_den.val : ℤ) * (params.lam_num.val : ℤ) ≤
              m_n.val * (params.lam_den.val : ℤ) := by
            rw [i128_mul_inv hk15, i128_mul_inv hk14, i128_mul_inv hk13, i128_mul_inv hk16,
              u64_to_i128_val, u64_to_i128_val, u64_to_i128_val] at hle_z
            exact hle_z
          have hrn_p : (0 : ℝ) < (params.r_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
          have hrd_p : (0 : ℝ) < (params.r_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
          have hrad_p : (0 : ℝ) < (params.rad_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
          have hln_p : (0 : ℝ) < (params.l_num.val : ℝ) := Nat.cast_pos.mpr (by omega)
          have hld_p : (0 : ℝ) < (params.l_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlamd_p : (0 : ℝ) < (params.lam_den.val : ℝ) := Nat.cast_pos.mpr (by omega)
          let L : ℝ := (params.l_num.val : ℝ) / (params.l_den.val : ℝ)
          have hr_p : 0 < r := div_pos hrn_p hrd_p
          have hL_p : 0 < L := div_pos hln_p hld_p
          have hL_1 : L ≤ 1 := by
            dsimp [L]; rw [div_le_one hld_p]; exact_mod_cast hlle
          have hm_eq : (1 - z0) * r - z2 * r ^ 2 - y0 =
              (m_n.val : ℝ) / ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ) ^ 2) := by
            rw [vm_n]; push_cast
            dsimp [z0, z2, y0, r]; field_simp [ne_of_gt hrad_p, ne_of_gt hrd_p]
          have hd_eq : y1 + z1 * r + y2 =
              (d_n.val : ℝ) / ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ)) := by
            rw [vd_n]; push_cast
            dsimp [y1, z1, y2, r]; field_simp [ne_of_gt hrad_p, ne_of_gt hrd_p]; ring
          have hm_p : 0 < (1 - z0) * r - z2 * r ^ 2 - y0 := by
            rw [hm_eq]; exact div_pos (by exact_mod_cast hm_pos_z) (by positivity)
          have hd_p : 0 < y1 + z1 * r + y2 := by
            rw [hd_eq]; exact div_pos (by exact_mod_cast hd_pos_z) (by positivity)
          have hlam_L : lam ≤ L := by
            dsimp [lam, L]; rw [div_le_div_iff₀ hlamd_p hld_p]; exact_mod_cast hlam_L_z
          have hlam_m : lam ≤ ((1 - z0) * r - z2 * r ^ 2 - y0) / (4 * (y1 + z1 * r + y2)) := by
            rw [le_div_iff₀ (by positivity : 0 < 4 * (y1 + z1 * r + y2)), hm_eq, hd_eq]
            have h4dl_r : 4 * (d_n.val : ℝ) * (params.r_den.val : ℝ) * (params.lam_num.val : ℝ) ≤
                (m_n.val : ℝ) * (params.lam_den.val : ℝ) := by exact_mod_cast h4dl_z
            have hden_pos : (0 : ℝ) < (params.rad_den.val : ℝ) * (params.r_den.val : ℝ) ^ 2 *
                (params.lam_den.val : ℝ) := by positivity
            have hdiff : 0 ≤ ((m_n.val : ℝ) / ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ) ^ 2) -
                lam * (4 * ((d_n.val : ℝ) / ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ))))) *
                ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ) ^ 2 * (params.lam_den.val : ℝ)) := by
              have heq : ((m_n.val : ℝ) / ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ) ^ 2) -
                  lam * (4 * ((d_n.val : ℝ) / ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ))))) *
                  ((params.rad_den.val : ℝ) * (params.r_den.val : ℝ) ^ 2 * (params.lam_den.val : ℝ)) =
                  (m_n.val : ℝ) * (params.lam_den.val : ℝ) -
                  4 * (d_n.val : ℝ) * (params.r_den.val : ℝ) * (params.lam_num.val : ℝ) := by
                dsimp [lam]; field_simp [ne_of_gt hrad_p, ne_of_gt hrd_p, ne_of_gt hlamd_p]
              rw [heq]; linarith only [h4dl_r]
            nlinarith only [hden_pos, hdiff]
          exact two_temp_shock_envelopes_and_radii_extractor.2 r y0 y1 y2 z0 z1 z2 L lam
            hr_p (by dsimp [y0]; positivity) (by dsimp [y1]; positivity) (by dsimp [y2]; positivity)
            (by dsimp [z0]; positivity) (by dsimp [z1]; positivity) (by dsimp [z2]; positivity)
            hL_p hL_1 hd_p hm_p (by dsimp [lam]; positivity) (le_min hlam_L hlam_m)

end Mhd.FiniteBandKypStokesBoxAeneasBridge
