/-
  Navier.HomPolyCapture.EnergyEnstrophyRefinement

  End-to-end refinement of `hom_poly.kernel.u512_sub_ge` and the Charon/Aeneas-extracted
  coupled (L^2, H^1, H^2) small-H^1 viscous-absorption energy-enstrophy-palinstrophy
  substep verifier `hom_poly.kernel.check_energy_enstrophy_substep` (including
  `ee_check_l2_balance`, `ee_h1_force_sum`, `ee_check_h1_balance`, `ee_h2_force_sum`,
  `ee_check_h2_balance`, and `ee_check_i2_budget`) to exact unscaled rational
  inequalities on [0, 1/m].

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.ArithRefinement

set_option exponentiation.threshold 520

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement

namespace Navier.HomPolyCapture.EnergyEnstrophyRefinement

private theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem u512Val_eq_prefixVal (a : Array U64 8#usize) :
    u512Val a = prefixVal a 8 := rfl

/-- Exact total refinement of `hom_poly.kernel.u512_sub_ge`. -/
@[step]
theorem u512_sub_ge_spec (a b : hom_poly.kernel.U512)
    (hge : u512Val b.limbs ≤ u512Val a.limbs) :
    hom_poly.kernel.u512_sub_ge a b ⦃ r => u512Val r.limbs + u512Val b.limbs = u512Val a.limbs ⦄ := by
  unfold hom_poly.kernel.u512_sub_ge hom_poly.kernel.u512_sub_ge_loop
  dsimp only
  have hlena : a.limbs.val.length = 8 := by have := a.limbs.property; scalar_tac
  have hlenb : b.limbs.val.length = 8 := by have := b.limbs.property; scalar_tac
  have hloop :
      loop
        (fun (out1, borrow1, i1) =>
          hom_poly.kernel.u512_sub_ge_loop.body a b out1 borrow1 i1)
        (Array.repeat 8#usize 0#u64, 0#u128, 0#usize)
      ⦃ r => u512Val r + u512Val b.limbs = u512Val a.limbs ⦄ := by
    refine loop.spec_decr_nat
      (measure := fun ((_, _, i) : Array U64 8#usize × U128 × Usize) => 8 - i.val)
      (inv := fun ((out, borrow, i) : Array U64 8#usize × U128 × Usize) =>
        i.val ≤ 8 ∧ borrow.val ≤ 1
        ∧ prefixVal out i.val + prefixVal b.limbs i.val =
            prefixVal a.limbs i.val + borrow.val * 2 ^ (64 * i.val))
      (post := fun (r : Array U64 8#usize) => u512Val r + u512Val b.limbs = u512Val a.limbs)
      _ (Array.repeat 8#usize 0#u64, 0#u128, 0#usize) ?_ ?_
    · rintro ⟨out, borrow, i⟩ ⟨hi_le, hb_le, hinv⟩
      unfold hom_poly.kernel.u512_sub_ge_loop.body
      dsimp only
      have hleno : out.val.length = 8 := by have := out.property; scalar_tac
      by_cases hlt : i < 8#usize
      · rw [if_pos hlt]
        have hi_lt : i.val < 8 := (UScalar.lt_equiv _ _).mp hlt
        rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
        set ai_u := a.limbs.val[i.val]'(by omega)
        have hai_eq : limbVal a.limbs i.val = ai_u.val := limbVal_eq_getElem a.limbs (by omega)
        rw [lift_ok, bind_tc_ok]
        rw [array_index_usize_eq b.limbs i (by omega), bind_tc_ok]
        set bi_u := b.limbs.val[i.val]'(by omega)
        have hbi_eq : limbVal b.limbs i.val = bi_u.val := limbVal_eq_getElem b.limbs (by omega)
        rw [lift_ok, bind_tc_ok]
        have hca : (UScalar.cast .U128 ai_u).val = ai_u.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ai_u (by decide)]
        have hcb : (UScalar.cast .U128 bi_u).val = bi_u.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 bi_u (by decide)]
        have hai_lt : ai_u.val < 2 ^ 64 := by have := ai_u.hBounds; omega
        have hbi_lt : bi_u.val < 2 ^ 64 := by have := bi_u.hBounds; omega
        have hbi_add := U128.add_spec (x := UScalar.cast .U128 bi_u) (y := borrow)
          (by rw [hcb]; scalar_tac)
        obtain ⟨bi, hbi_call, hbi_val⟩ := spec_imp_exists hbi_add
        rw [hbi_call, bind_tc_ok]
        have hnext := usize_add_one_spec i (by scalar_tac)
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
        have hexp : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        by_cases hcmp : UScalar.cast .U128 ai_u ≥ bi
        · rw [if_pos hcmp]
          have hcmp_nat : bi.val ≤ (UScalar.cast .U128 ai_u).val := (UScalar.le_equiv _ _).mp hcmp
          have hsub := U128.sub_spec (x := UScalar.cast .U128 ai_u) (y := bi) hcmp_nat
          obtain ⟨diff, hdiff_call, hdiff_val⟩ := spec_imp_exists hsub
          rw [hdiff_call, bind_tc_ok, lift_ok, bind_tc_ok]
          obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 diff) (by omega)
          rw [hupd_call, bind_tc_ok, bind_tc_ok]
          change (do let i4 ← i + 1#usize; ok (cont (out1, 0#u128, i4))) ⦃ _ ⦄
          rw [hi1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          have hdiff_lt : diff.val < 2 ^ 64 := by omega
          have hcast_d : (UScalar.cast .U64 diff).val = diff.val := by
            simpa [UScalarTy.numBits] using UScalar.cast_val_mod_pow_of_inBounds_eq .U64 diff hdiff_lt
          refine ⟨⟨by omega, by scalar_tac, ?_⟩, by omega⟩
          rw [hi1_val, prefixVal_succ, prefixVal_succ, prefixVal_succ]
          rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set,
            hcast_d, hai_eq, hbi_eq]
          have hd_eq : diff.val + bi_u.val + borrow.val = ai_u.val := by omega
          have h0val : (0#u128).val = 0 := rfl
          rw [h0val, zero_mul, add_zero]
          have hstep : (diff.val + bi_u.val + borrow.val) * 2 ^ (64 * i.val) =
              ai_u.val * 2 ^ (64 * i.val) := by rw [hd_eq]
          linarith [hstep, hinv]
        · rw [if_neg hcmp]
          have hcmp_lt : (UScalar.cast .U128 ai_u).val < bi.val := by
            have : ¬ bi.val ≤ (UScalar.cast .U128 ai_u).val := fun h => hcmp ((UScalar.le_equiv _ _).mpr h)
            omega
          have hshl := U128.ShiftLeft_IScalar_spec 1#u128 64#i32 (by scalar_tac) (by scalar_tac)
          obtain ⟨base128, hshl_call, hshl_val, _⟩ := spec_imp_exists hshl
          have hbase_eq : base128.val = 2 ^ 64 := by
            rw [hshl_val]
            have h1 : (1#u128).val = 1 := rfl
            have h64 : (64#i32).toNat = 64 := by decide
            rw [h1, h64, Nat.shiftLeft_eq]
            norm_num [U128.size, UScalar.size, U128.numBits, UScalarTy.numBits]
          rw [hshl_call, bind_tc_ok]
          have hadd := U128.add_spec (x := base128) (y := UScalar.cast .U128 ai_u)
            (by rw [hbase_eq, hca]; scalar_tac)
          obtain ⟨top, htop_call, htop_val⟩ := spec_imp_exists hadd
          rw [htop_call, bind_tc_ok]
          have hsub := U128.sub_spec (x := top) (y := bi)
            (by rw [htop_val, hbase_eq, hca, hbi_val, hcb]; omega)
          obtain ⟨diff, hdiff_call, hdiff_val⟩ := spec_imp_exists hsub
          rw [hdiff_call, bind_tc_ok, lift_ok, bind_tc_ok]
          obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 diff) (by omega)
          rw [hupd_call, bind_tc_ok, bind_tc_ok]
          change (do let i4 ← i + 1#usize; ok (cont (out1, 1#u128, i4))) ⦃ _ ⦄
          rw [hi1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          have hdiff_lt : diff.val < 2 ^ 64 := by
            rw [hdiff_val.1, htop_val, hbase_eq, hca]; omega
          have hcast_d : (UScalar.cast .U64 diff).val = diff.val := by
            simpa [UScalarTy.numBits] using UScalar.cast_val_mod_pow_of_inBounds_eq .U64 diff hdiff_lt
          refine ⟨⟨by omega, by scalar_tac, ?_⟩, by omega⟩
          rw [hi1_val, prefixVal_succ, prefixVal_succ, prefixVal_succ]
          rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set,
            hcast_d, hai_eq, hbi_eq]
          have h1val : (1#u128).val = 1 := rfl
          rw [h1val, one_mul, hexp]
          have hd_eq : diff.val + bi_u.val + borrow.val = 2 ^ 64 + ai_u.val := by
            rw [hdiff_val.1, htop_val, hbase_eq, hca, hbi_val, hcb]; omega
          have hstep : (diff.val + bi_u.val + borrow.val) * 2 ^ (64 * i.val) =
              (2 ^ 64 + ai_u.val) * 2 ^ (64 * i.val) := by rw [hd_eq]
          linarith [hstep, hinv]
      · rw [if_neg hlt, WP.spec_ok]
        dsimp only
        have hi8 : i.val = 8 := by
          have : ¬ i.val < 8 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
          omega
        rw [hi8] at hinv
        rw [u512Val_eq_prefixVal, u512Val_eq_prefixVal] at hge
        rw [u512Val_eq_prefixVal, u512Val_eq_prefixVal, u512Val_eq_prefixVal]
        have hout_lt : prefixVal out 8 < 2 ^ 512 := by simpa using prefixVal_lt out 8
        have hb0 : borrow.val = 0 := by
          by_contra hnz
          have : 1 ≤ borrow.val := by omega
          have : 2 ^ 512 ≤ borrow.val * 2 ^ 512 := Nat.le_mul_of_pos_left _ this
          omega
        simpa [hb0] using hinv
    · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩
  obtain ⟨out1, hloop_call, hloop_post⟩ := spec_imp_exists hloop
  rw [hloop_call, bind_tc_ok, WP.spec_ok]
  exact hloop_post

/-- Exact `ℕ` refinement of `hom_poly.kernel.ee_check_l2_balance`. -/
theorem ee_check_l2_balance_sound
    (input : hom_poly.kernel.EnergyEnstrophySubstepInput)
    (hok : hom_poly.kernel.ee_check_l2_balance input = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let m := input.m_steps.val
    let growth := (input.a_minus.val * input.p_cap.val + input.d0.val * 2 ^ G) * input.kmin_sq_den.val
    (growth ≤ input.nu_scaled.val * input.p_cap.val * input.kmin_sq_num.val) ∨
      (m * input.p_prev.val * 2 ^ G * input.kmin_sq_den.val + growth ≤
       m * input.p_cap.val * 2 ^ G * input.kmin_sq_den.val) := by
  unfold hom_poly.kernel.ee_check_l2_balance at hok
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.p_cap)
  rw [hu_call, bind_tc_ok] at hok
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u512_mul_u64_spec u input.m_steps)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = input.p_cap.val * input.m_steps.val := by
      have h := ho_spec; rw [hu_val] at h; exact h
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_shl_spec v input.grid_shift)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val :
          u512Val v1.limbs = input.p_cap.val * input.m_steps.val * 2 ^ input.grid_shift.val := by
        have h := ho1_spec; rw [hv_val] at h; exact h
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec v1 input.kmin_sq_den)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs =
            input.m_steps.val * input.p_cap.val * 2 ^ input.grid_shift.val * input.kmin_sq_den.val := by
          have h := ho2_spec; rw [hv1_val] at h; rw [h]; ring
        obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.nu_scaled)
        rw [hu1_call, bind_tc_ok] at hok
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.p_cap)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs = input.nu_scaled.val * input.p_cap.val := by
            have h := ho3_spec; rw [hu1_val] at h; exact h
          obtain ⟨o4, ho4_call, ho4_spec⟩ :=
            spec_imp_exists (u512_mul_u128_spec v3 input.kmin_sq_num)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val :
                u512Val v4.limbs = input.nu_scaled.val * input.p_cap.val * input.kmin_sq_num.val := by
              have h := ho4_spec; rw [hv3_val] at h; exact h
            obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.p_prev)
            rw [hu2_call, bind_tc_ok] at hok
            obtain ⟨o5, ho5_call, ho5_spec⟩ := spec_imp_exists (u512_mul_u64_spec u2 input.m_steps)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val : u512Val v5.limbs = input.p_prev.val * input.m_steps.val := by
                have h := ho5_spec; rw [hu2_val] at h; exact h
              obtain ⟨o6, ho6_call, ho6_spec⟩ :=
                spec_imp_exists (u512_shl_spec v5 input.grid_shift)
              rw [ho6_call, bind_tc_ok] at hok
              cases o6 with
              | none => cases hok
              | some v6 =>
                dsimp only at hok
                have hv6_val : u512Val v6.limbs =
                    input.p_prev.val * input.m_steps.val * 2 ^ input.grid_shift.val := by
                  have h := ho6_spec; rw [hv5_val] at h; exact h
                obtain ⟨o7, ho7_call, ho7_spec⟩ :=
                  spec_imp_exists (u512_mul_u128_spec v6 input.kmin_sq_den)
                rw [ho7_call, bind_tc_ok] at hok
                cases o7 with
                | none => cases hok
                | some v7 =>
                  dsimp only at hok
                  have hv7_val : u512Val v7.limbs =
                      input.m_steps.val * input.p_prev.val * 2 ^ input.grid_shift.val *
                        input.kmin_sq_den.val := by
                    have h := ho7_spec; rw [hv6_val] at h; rw [h]; ring
                  obtain ⟨u3, hu3_call, hu3_val⟩ :=
                    spec_imp_exists (u512_from_u128_spec input.a_minus)
                  rw [hu3_call, bind_tc_ok] at hok
                  obtain ⟨o8, ho8_call, ho8_spec⟩ :=
                    spec_imp_exists (u512_mul_u128_spec u3 input.p_cap)
                  rw [ho8_call, bind_tc_ok] at hok
                  cases o8 with
                  | none => cases hok
                  | some v8 =>
                    dsimp only at hok
                    have hv8_val : u512Val v8.limbs = input.a_minus.val * input.p_cap.val := by
                      have h := ho8_spec; rw [hu3_val] at h; exact h
                    obtain ⟨u4, hu4_call, hu4_val⟩ :=
                      spec_imp_exists (u512_from_u128_spec input.d0)
                    rw [hu4_call, bind_tc_ok] at hok
                    obtain ⟨o9, ho9_call, ho9_spec⟩ :=
                      spec_imp_exists (u512_shl_spec u4 input.grid_shift)
                    rw [ho9_call, bind_tc_ok] at hok
                    cases o9 with
                    | none => cases hok
                    | some v9 =>
                      dsimp only at hok
                      have hv9_val :
                          u512Val v9.limbs = input.d0.val * 2 ^ input.grid_shift.val := by
                        have h := ho9_spec; rw [hu4_val] at h; exact h
                      obtain ⟨o10, ho10_call, ho10_spec⟩ := spec_imp_exists (u512_add_spec v8 v9)
                      rw [ho10_call, bind_tc_ok] at hok
                      cases o10 with
                      | none => cases hok
                      | some v10 =>
                        dsimp only at hok
                        have hv10_val : u512Val v10.limbs =
                            input.a_minus.val * input.p_cap.val +
                              input.d0.val * 2 ^ input.grid_shift.val := by
                          have h := ho10_spec; rw [hv8_val, hv9_val] at h; exact h
                        obtain ⟨o11, ho11_call, ho11_spec⟩ :=
                          spec_imp_exists (u512_mul_u128_spec v10 input.kmin_sq_den)
                        rw [ho11_call, bind_tc_ok] at hok
                        cases o11 with
                        | none => cases hok
                        | some v11 =>
                          dsimp only at hok
                          have hv11_val : u512Val v11.limbs =
                              (input.a_minus.val * input.p_cap.val +
                                input.d0.val * 2 ^ input.grid_shift.val) * input.kmin_sq_den.val := by
                            have h := ho11_spec; rw [hv10_val] at h; exact h
                          have hbal :=
                            check_continuous_cap_balance_sound_end_to_end v2 v7 v4 v11 hok
                          rw [hv2_val, hv7_val, hv4_val, hv11_val] at hbal
                          exact hbal

/-- Exact `ℕ` refinement of `hom_poly.kernel.ee_h1_force_sum`. -/
theorem ee_h1_force_sum_sound
    (input : hom_poly.kernel.EnergyEnstrophySubstepInput) (out : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.ee_h1_force_sum input = ok (some out)) :
    u512Val out.limbs =
      input.c1_strain.val * input.q_cap.val +
      input.v2.val * input.p_cap.val +
      input.d1.val * 2 ^ input.grid_shift.val := by
  unfold hom_poly.kernel.ee_h1_force_sum at hok
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.c1_strain)
  rw [hu_call, bind_tc_ok] at hok
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u512_mul_u128_spec u input.q_cap)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = input.c1_strain.val * input.q_cap.val := by
      have h := ho_spec; rw [hu_val] at h; exact h
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.v2)
    rw [hu1_call, bind_tc_ok] at hok
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.p_cap)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val : u512Val v1.limbs = input.v2.val * input.p_cap.val := by
        have h := ho1_spec; rw [hu1_val] at h; exact h
      obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.d1)
      rw [hu2_call, bind_tc_ok] at hok
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_shl_spec u2 input.grid_shift)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs = input.d1.val * 2 ^ input.grid_shift.val := by
          have h := ho2_spec; rw [hu2_val] at h; exact h
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_add_spec v v1)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs =
              input.c1_strain.val * input.q_cap.val + input.v2.val * input.p_cap.val := by
            have h := ho3_spec; rw [hv_val, hv1_val] at h; exact h
          obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_add_spec v3 v2)
          rw [ho4_call] at hok
          cases hok
          have h := ho4_spec
          rw [hv3_val, hv2_val] at h
          exact h

/-- Exact `ℕ` refinement of `hom_poly.kernel.ee_check_h1_balance`. -/
theorem ee_check_h1_balance_sound
    (input : hom_poly.kernel.EnergyEnstrophySubstepInput) (mu1 : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.ee_check_h1_balance input mu1 = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let m := input.m_steps.val
    let f_h1 :=
      input.c1_strain.val * input.q_cap.val +
      input.v2.val * input.p_cap.val +
      input.d1.val * 2 ^ G
    let growth := f_h1 * input.c2_den.val * input.kmin_sq_den.val
    (growth ≤ u512Val mu1.limbs * input.q_cap.val * input.kmin_sq_num.val) ∨
      (m * input.q_prev.val * 2 ^ G * input.c2_den.val * input.kmin_sq_den.val + growth ≤
       m * input.q_cap.val * 2 ^ G * input.c2_den.val * input.kmin_sq_den.val) := by
  unfold hom_poly.kernel.ee_check_h1_balance at hok
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.q_cap)
  rw [hu_call, bind_tc_ok] at hok
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u512_mul_u64_spec u input.m_steps)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = input.q_cap.val * input.m_steps.val := by
      have h := ho_spec; rw [hu_val] at h; exact h
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_shl_spec v input.grid_shift)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val :
          u512Val v1.limbs = input.q_cap.val * input.m_steps.val * 2 ^ input.grid_shift.val := by
        have h := ho1_spec; rw [hv_val] at h; exact h
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec v1 input.c2_den)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs =
            input.q_cap.val * input.m_steps.val * 2 ^ input.grid_shift.val * input.c2_den.val := by
          have h := ho2_spec; rw [hv1_val] at h; exact h
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u128_spec v2 input.kmin_sq_den)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs =
              input.m_steps.val * input.q_cap.val * 2 ^ input.grid_shift.val *
                input.c2_den.val * input.kmin_sq_den.val := by
            have h := ho3_spec; rw [hv2_val] at h; rw [h]; ring
          obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_mul_u128_spec mu1 input.q_cap)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val : u512Val v4.limbs = u512Val mu1.limbs * input.q_cap.val := ho4_spec
            obtain ⟨o5, ho5_call, ho5_spec⟩ :=
              spec_imp_exists (u512_mul_u128_spec v4 input.kmin_sq_num)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val :
                  u512Val v5.limbs = u512Val mu1.limbs * input.q_cap.val * input.kmin_sq_num.val := by
                have h := ho5_spec; rw [hv4_val] at h; exact h
              obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.q_prev)
              rw [hu1_call, bind_tc_ok] at hok
              obtain ⟨o6, ho6_call, ho6_spec⟩ :=
                spec_imp_exists (u512_mul_u64_spec u1 input.m_steps)
              rw [ho6_call, bind_tc_ok] at hok
              cases o6 with
              | none => cases hok
              | some v6 =>
                dsimp only at hok
                have hv6_val : u512Val v6.limbs = input.q_prev.val * input.m_steps.val := by
                  have h := ho6_spec; rw [hu1_val] at h; exact h
                obtain ⟨o7, ho7_call, ho7_spec⟩ :=
                  spec_imp_exists (u512_shl_spec v6 input.grid_shift)
                rw [ho7_call, bind_tc_ok] at hok
                cases o7 with
                | none => cases hok
                | some v7 =>
                  dsimp only at hok
                  have hv7_val : u512Val v7.limbs =
                      input.q_prev.val * input.m_steps.val * 2 ^ input.grid_shift.val := by
                    have h := ho7_spec; rw [hv6_val] at h; exact h
                  obtain ⟨o8, ho8_call, ho8_spec⟩ :=
                    spec_imp_exists (u512_mul_u128_spec v7 input.c2_den)
                  rw [ho8_call, bind_tc_ok] at hok
                  cases o8 with
                  | none => cases hok
                  | some v8 =>
                    dsimp only at hok
                    have hv8_val : u512Val v8.limbs =
                        input.q_prev.val * input.m_steps.val * 2 ^ input.grid_shift.val *
                          input.c2_den.val := by
                      have h := ho8_spec; rw [hv7_val] at h; exact h
                    obtain ⟨o9, ho9_call, ho9_spec⟩ :=
                      spec_imp_exists (u512_mul_u128_spec v8 input.kmin_sq_den)
                    rw [ho9_call, bind_tc_ok] at hok
                    cases o9 with
                    | none => cases hok
                    | some v9 =>
                      dsimp only at hok
                      have hv9_val : u512Val v9.limbs =
                          input.m_steps.val * input.q_prev.val * 2 ^ input.grid_shift.val *
                            input.c2_den.val * input.kmin_sq_den.val := by
                        have h := ho9_spec; rw [hv8_val] at h; rw [h]; ring
                      cases hf : hom_poly.kernel.ee_h1_force_sum input with
                      | fail e => rw [hf, bind_tc_fail] at hok; cases hok
                      | div => rw [hf, bind_tc_div] at hok; cases hok
                      | ok o10 =>
                        rw [hf, bind_tc_ok] at hok
                        cases o10 with
                        | none => cases hok
                        | some v10 =>
                          dsimp only at hok
                          have hv10_val := ee_h1_force_sum_sound input v10 hf
                          obtain ⟨o11, ho11_call, ho11_spec⟩ :=
                            spec_imp_exists (u512_mul_u128_spec v10 input.c2_den)
                          rw [ho11_call, bind_tc_ok] at hok
                          cases o11 with
                          | none => cases hok
                          | some v11 =>
                            dsimp only at hok
                            have hv11_val :
                                u512Val v11.limbs = u512Val v10.limbs * input.c2_den.val :=
                              ho11_spec
                            obtain ⟨o12, ho12_call, ho12_spec⟩ :=
                              spec_imp_exists (u512_mul_u128_spec v11 input.kmin_sq_den)
                            rw [ho12_call, bind_tc_ok] at hok
                            cases o12 with
                            | none => cases hok
                            | some v12 =>
                              dsimp only at hok
                              have hv12_val : u512Val v12.limbs =
                                  (input.c1_strain.val * input.q_cap.val +
                                    input.v2.val * input.p_cap.val +
                                    input.d1.val * 2 ^ input.grid_shift.val) *
                                    input.c2_den.val * input.kmin_sq_den.val := by
                                have h := ho12_spec
                                rw [hv11_val, hv10_val] at h
                                exact h
                              have hbal :=
                                check_continuous_cap_balance_sound_end_to_end v3 v9 v5 v12 hok
                              rw [hv3_val, hv9_val, hv5_val, hv12_val] at hbal
                              exact hbal

/-- Exact `ℕ` refinement of `hom_poly.kernel.ee_h2_force_sum`. -/
theorem ee_h2_force_sum_sound
    (input : hom_poly.kernel.EnergyEnstrophySubstepInput) (out : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.ee_h2_force_sum input = ok (some out)) :
    u512Val out.limbs =
      3 * input.s_v.val * input.z_cap.val +
      3 * input.v2.val * input.q_cap.val +
      input.v3.val * input.p_cap.val +
      input.d2.val * 2 ^ input.grid_shift.val := by
  unfold hom_poly.kernel.ee_h2_force_sum at hok
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.s_v)
  rw [hu_call, bind_tc_ok] at hok
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u512_mul_u128_spec u input.z_cap)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = input.s_v.val * input.z_cap.val := by
      have h := ho_spec; rw [hu_val] at h; exact h
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_mul_u64_spec v 3#u64)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val : u512Val v1.limbs = input.s_v.val * input.z_cap.val * 3 := by
        have h := ho1_spec; rw [hv_val] at h; exact h
      obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.v2)
      rw [hu1_call, bind_tc_ok] at hok
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.q_cap)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs = input.v2.val * input.q_cap.val := by
          have h := ho2_spec; rw [hu1_val] at h; exact h
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u64_spec v2 3#u64)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs = input.v2.val * input.q_cap.val * 3 := by
            have h := ho3_spec; rw [hv2_val] at h; exact h
          obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.v3)
          rw [hu2_call, bind_tc_ok] at hok
          obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_mul_u128_spec u2 input.p_cap)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val : u512Val v4.limbs = input.v3.val * input.p_cap.val := by
              have h := ho4_spec; rw [hu2_val] at h; exact h
            obtain ⟨u3, hu3_call, hu3_val⟩ := spec_imp_exists (u512_from_u128_spec input.d2)
            rw [hu3_call, bind_tc_ok] at hok
            obtain ⟨o5, ho5_call, ho5_spec⟩ := spec_imp_exists (u512_shl_spec u3 input.grid_shift)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val : u512Val v5.limbs = input.d2.val * 2 ^ input.grid_shift.val := by
                have h := ho5_spec; rw [hu3_val] at h; exact h
              obtain ⟨o6, ho6_call, ho6_spec⟩ := spec_imp_exists (u512_add_spec v1 v3)
              rw [ho6_call, bind_tc_ok] at hok
              cases o6 with
              | none => cases hok
              | some v6 =>
                dsimp only at hok
                have hv6_val : u512Val v6.limbs =
                    input.s_v.val * input.z_cap.val * 3 + input.v2.val * input.q_cap.val * 3 := by
                  have h := ho6_spec; rw [hv1_val, hv3_val] at h; exact h
                obtain ⟨o7, ho7_call, ho7_spec⟩ := spec_imp_exists (u512_add_spec v6 v4)
                rw [ho7_call, bind_tc_ok] at hok
                cases o7 with
                | none => cases hok
                | some v7 =>
                  dsimp only at hok
                  have hv7_val : u512Val v7.limbs =
                      input.s_v.val * input.z_cap.val * 3 +
                      input.v2.val * input.q_cap.val * 3 +
                      input.v3.val * input.p_cap.val := by
                    have h := ho7_spec; rw [hv6_val, hv4_val] at h; exact h
                  obtain ⟨o8, ho8_call, ho8_spec⟩ := spec_imp_exists (u512_add_spec v7 v5)
                  rw [ho8_call] at hok
                  cases hok
                  have h := ho8_spec
                  rw [hv7_val, hv5_val] at h
                  rw [h]
                  ring

/-- Exact `ℕ` refinement of `hom_poly.kernel.ee_check_h2_balance`. -/
theorem ee_check_h2_balance_sound
    (input : hom_poly.kernel.EnergyEnstrophySubstepInput) (mu2 : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.ee_check_h2_balance input mu2 = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let m := input.m_steps.val
    let f_h2 :=
      3 * input.s_v.val * input.z_cap.val +
      3 * input.v2.val * input.q_cap.val +
      input.v3.val * input.p_cap.val +
      input.d2.val * 2 ^ G
    let growth := f_h2 * input.c_sigma_den.val * input.kmin_sq_den.val
    (growth ≤ u512Val mu2.limbs * input.z_cap.val * input.kmin_sq_num.val) ∨
      (m * input.z_prev.val * 2 ^ G * input.c_sigma_den.val * input.kmin_sq_den.val + growth ≤
       m * input.z_cap.val * 2 ^ G * input.c_sigma_den.val * input.kmin_sq_den.val) := by
  unfold hom_poly.kernel.ee_check_h2_balance at hok
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.z_cap)
  rw [hu_call, bind_tc_ok] at hok
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u512_mul_u64_spec u input.m_steps)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = input.z_cap.val * input.m_steps.val := by
      have h := ho_spec; rw [hu_val] at h; exact h
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_shl_spec v input.grid_shift)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val :
          u512Val v1.limbs = input.z_cap.val * input.m_steps.val * 2 ^ input.grid_shift.val := by
        have h := ho1_spec; rw [hv_val] at h; exact h
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec v1 input.c_sigma_den)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs =
            input.z_cap.val * input.m_steps.val * 2 ^ input.grid_shift.val *
              input.c_sigma_den.val := by
          have h := ho2_spec; rw [hv1_val] at h; exact h
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u128_spec v2 input.kmin_sq_den)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs =
              input.m_steps.val * input.z_cap.val * 2 ^ input.grid_shift.val *
                input.c_sigma_den.val * input.kmin_sq_den.val := by
            have h := ho3_spec; rw [hv2_val] at h; rw [h]; ring
          obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_mul_u128_spec mu2 input.z_cap)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val : u512Val v4.limbs = u512Val mu2.limbs * input.z_cap.val := ho4_spec
            obtain ⟨o5, ho5_call, ho5_spec⟩ :=
              spec_imp_exists (u512_mul_u128_spec v4 input.kmin_sq_num)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val :
                  u512Val v5.limbs = u512Val mu2.limbs * input.z_cap.val * input.kmin_sq_num.val := by
                have h := ho5_spec; rw [hv4_val] at h; exact h
              obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.z_prev)
              rw [hu1_call, bind_tc_ok] at hok
              obtain ⟨o6, ho6_call, ho6_spec⟩ :=
                spec_imp_exists (u512_mul_u64_spec u1 input.m_steps)
              rw [ho6_call, bind_tc_ok] at hok
              cases o6 with
              | none => cases hok
              | some v6 =>
                dsimp only at hok
                have hv6_val : u512Val v6.limbs = input.z_prev.val * input.m_steps.val := by
                  have h := ho6_spec; rw [hu1_val] at h; exact h
                obtain ⟨o7, ho7_call, ho7_spec⟩ :=
                  spec_imp_exists (u512_shl_spec v6 input.grid_shift)
                rw [ho7_call, bind_tc_ok] at hok
                cases o7 with
                | none => cases hok
                | some v7 =>
                  dsimp only at hok
                  have hv7_val : u512Val v7.limbs =
                      input.z_prev.val * input.m_steps.val * 2 ^ input.grid_shift.val := by
                    have h := ho7_spec; rw [hv6_val] at h; exact h
                  obtain ⟨o8, ho8_call, ho8_spec⟩ :=
                    spec_imp_exists (u512_mul_u128_spec v7 input.c_sigma_den)
                  rw [ho8_call, bind_tc_ok] at hok
                  cases o8 with
                  | none => cases hok
                  | some v8 =>
                    dsimp only at hok
                    have hv8_val : u512Val v8.limbs =
                        input.z_prev.val * input.m_steps.val * 2 ^ input.grid_shift.val *
                          input.c_sigma_den.val := by
                      have h := ho8_spec; rw [hv7_val] at h; exact h
                    obtain ⟨o9, ho9_call, ho9_spec⟩ :=
                      spec_imp_exists (u512_mul_u128_spec v8 input.kmin_sq_den)
                    rw [ho9_call, bind_tc_ok] at hok
                    cases o9 with
                    | none => cases hok
                    | some v9 =>
                      dsimp only at hok
                      have hv9_val : u512Val v9.limbs =
                          input.m_steps.val * input.z_prev.val * 2 ^ input.grid_shift.val *
                            input.c_sigma_den.val * input.kmin_sq_den.val := by
                        have h := ho9_spec; rw [hv8_val] at h; rw [h]; ring
                      cases hf : hom_poly.kernel.ee_h2_force_sum input with
                      | fail e => rw [hf, bind_tc_fail] at hok; cases hok
                      | div => rw [hf, bind_tc_div] at hok; cases hok
                      | ok o10 =>
                        rw [hf, bind_tc_ok] at hok
                        cases o10 with
                        | none => cases hok
                        | some v10 =>
                          dsimp only at hok
                          have hv10_val := ee_h2_force_sum_sound input v10 hf
                          obtain ⟨o11, ho11_call, ho11_spec⟩ :=
                            spec_imp_exists (u512_mul_u128_spec v10 input.c_sigma_den)
                          rw [ho11_call, bind_tc_ok] at hok
                          cases o11 with
                          | none => cases hok
                          | some v11 =>
                            dsimp only at hok
                            have hv11_val :
                                u512Val v11.limbs = u512Val v10.limbs * input.c_sigma_den.val :=
                              ho11_spec
                            obtain ⟨o12, ho12_call, ho12_spec⟩ :=
                              spec_imp_exists (u512_mul_u128_spec v11 input.kmin_sq_den)
                            rw [ho12_call, bind_tc_ok] at hok
                            cases o12 with
                            | none => cases hok
                            | some v12 =>
                              dsimp only at hok
                              have hv12_val : u512Val v12.limbs =
                                  (3 * input.s_v.val * input.z_cap.val +
                                    3 * input.v2.val * input.q_cap.val +
                                    input.v3.val * input.p_cap.val +
                                    input.d2.val * 2 ^ input.grid_shift.val) *
                                    input.c_sigma_den.val * input.kmin_sq_den.val := by
                                have h := ho12_spec
                                rw [hv11_val, hv10_val] at h
                                exact h
                              have hbal :=
                                check_continuous_cap_balance_sound_end_to_end v3 v9 v5 v12 hok
                              rw [hv3_val, hv9_val, hv5_val, hv12_val] at hbal
                              exact hbal

/-- Exact `ℕ` refinement of `hom_poly.kernel.ee_check_i2_budget`. -/
theorem ee_check_i2_budget_sound
    (input : hom_poly.kernel.EnergyEnstrophySubstepInput) (mu1 : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.ee_check_i2_budget input mu1 = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let m := input.m_steps.val
    let f_h1 :=
      input.c1_strain.val * input.q_cap.val +
      input.v2.val * input.p_cap.val +
      input.d1.val * 2 ^ G
    (m * input.q_prev.val ^ 2 * 2 ^ G + 2 * f_h1 * input.q_cap.val) * input.c2_den.val ≤
      2 * m * u512Val mu1.limbs * input.i2_cap.val := by
  unfold hom_poly.kernel.ee_check_i2_budget at hok
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u512_mul_u64_spec mu1 input.m_steps)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = u512Val mu1.limbs * input.m_steps.val := ho_spec
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_shl_spec v 1#u32)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val : u512Val v1.limbs = u512Val mu1.limbs * input.m_steps.val * 2 := by
        have h := ho1_spec; rw [hv_val] at h; exact h
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec v1 input.i2_cap)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val :
            u512Val v2.limbs = 2 * input.m_steps.val * u512Val mu1.limbs * input.i2_cap.val := by
          have h := ho2_spec; rw [hv1_val] at h; rw [h]; ring
        obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.q_prev)
        rw [hu_call, bind_tc_ok] at hok
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u128_spec u input.q_prev)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs = input.q_prev.val * input.q_prev.val := by
            have h := ho3_spec; rw [hu_val] at h; exact h
          obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_mul_u64_spec v3 input.m_steps)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val :
                u512Val v4.limbs = input.q_prev.val * input.q_prev.val * input.m_steps.val := by
              have h := ho4_spec; rw [hv3_val] at h; exact h
            obtain ⟨o5, ho5_call, ho5_spec⟩ :=
              spec_imp_exists (u512_shl_spec v4 input.grid_shift)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val : u512Val v5.limbs =
                  input.m_steps.val * input.q_prev.val ^ 2 * 2 ^ input.grid_shift.val := by
                have h := ho5_spec; rw [hv4_val] at h; rw [h]; ring
              cases hf : hom_poly.kernel.ee_h1_force_sum input with
              | fail e => rw [hf, bind_tc_fail] at hok; cases hok
              | div => rw [hf, bind_tc_div] at hok; cases hok
              | ok o6 =>
                rw [hf, bind_tc_ok] at hok
                cases o6 with
                | none => cases hok
                | some v6 =>
                  dsimp only at hok
                  have hv6_val := ee_h1_force_sum_sound input v6 hf
                  obtain ⟨o7, ho7_call, ho7_spec⟩ :=
                    spec_imp_exists (u512_mul_u128_spec v6 input.q_cap)
                  rw [ho7_call, bind_tc_ok] at hok
                  cases o7 with
                  | none => cases hok
                  | some v7 =>
                    dsimp only at hok
                    have hv7_val : u512Val v7.limbs = u512Val v6.limbs * input.q_cap.val :=
                      ho7_spec
                    obtain ⟨o8, ho8_call, ho8_spec⟩ := spec_imp_exists (u512_shl_spec v7 1#u32)
                    rw [ho8_call, bind_tc_ok] at hok
                    cases o8 with
                    | none => cases hok
                    | some v8 =>
                      dsimp only at hok
                      have hv8_val : u512Val v8.limbs = 2 * u512Val v6.limbs * input.q_cap.val := by
                        have h := ho8_spec
                        have h1 : (1#u32).val = 1 := rfl
                        rw [hv7_val, h1] at h; rw [h]; ring
                      obtain ⟨o9, ho9_call, ho9_spec⟩ := spec_imp_exists (u512_add_spec v5 v8)
                      rw [ho9_call, bind_tc_ok] at hok
                      cases o9 with
                      | none => cases hok
                      | some v9 =>
                        dsimp only at hok
                        have hv9_val : u512Val v9.limbs =
                            input.m_steps.val * input.q_prev.val ^ 2 * 2 ^ input.grid_shift.val +
                              2 * u512Val v6.limbs * input.q_cap.val := by
                          have h := ho9_spec; rw [hv5_val, hv8_val] at h; exact h
                        obtain ⟨o10, ho10_call, ho10_spec⟩ :=
                          spec_imp_exists (u512_mul_u128_spec v9 input.c2_den)
                        rw [ho10_call, bind_tc_ok] at hok
                        cases o10 with
                        | none => cases hok
                        | some v10 =>
                          dsimp only at hok
                          have hv10_val : u512Val v10.limbs =
                              (input.m_steps.val * input.q_prev.val ^ 2 * 2 ^ input.grid_shift.val +
                                2 * (input.c1_strain.val * input.q_cap.val +
                                  input.v2.val * input.p_cap.val +
                                  input.d1.val * 2 ^ input.grid_shift.val) * input.q_cap.val) *
                                input.c2_den.val := by
                            have h := ho10_spec
                            rw [hv9_val, hv6_val] at h
                            exact h
                          obtain ⟨cmp, hcmp_call, hcmp_spec⟩ := spec_imp_exists (u512_cmp_spec v2 v10)
                          rw [hcmp_call, bind_tc_ok] at hok
                          by_cases hlt : cmp < 0#i8
                          · rw [if_pos hlt] at hok; cases hok
                          · have hge : u512Val v10.limbs ≤ u512Val v2.limbs := by
                              by_contra hnot
                              push Not at hnot
                              have hneg : cmp.val = -1 := hcmp_spec.1.mpr hnot
                              apply hlt
                              scalar_tac
                            rw [hv10_val, hv2_val] at hge
                            exact hge

private theorem ee_l2_rat_of_nat {G m p_prev p_cap nu knum kden am d0 : ℕ}
    (hm : 0 < m) (hk : 0 < kden)
    (h : ((am * p_cap + d0 * 2 ^ G) * kden ≤ nu * p_cap * knum) ∨
      (m * p_prev * 2 ^ G * kden + (am * p_cap + d0 * 2 ^ G) * kden ≤
        m * p_cap * 2 ^ G * kden)) :
    let s : ℚ := (2 : ℚ) ^ G
    ((am : ℚ) / s * ((p_cap : ℚ) / s) + (d0 : ℚ) / s ≤
      (nu : ℚ) / s * ((knum : ℚ) / (kden : ℚ)) * ((p_cap : ℚ) / s)) ∨
    ((p_prev : ℚ) / s +
      ((am : ℚ) / s * ((p_cap : ℚ) / s) + (d0 : ℚ) / s) / (m : ℚ) ≤ (p_cap : ℚ) / s) := by
  dsimp only
  have hs_pos : (0 : ℚ) < (2 : ℚ) ^ G := by positivity
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hk_pos : (0 : ℚ) < (kden : ℚ) := by exact_mod_cast hk
  have hs_ne : (2 : ℚ) ^ G ≠ 0 := ne_of_gt hs_pos
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hk_ne : (kden : ℚ) ≠ 0 := ne_of_gt hk_pos
  rcases h with hdamp | hstep
  · left
    have hq : (((am : ℚ) * (p_cap : ℚ) + (d0 : ℚ) * (2 : ℚ) ^ G) * (kden : ℚ)) ≤
        (nu : ℚ) * (p_cap : ℚ) * (knum : ℚ) := by exact_mod_cast hdamp
    have hden : (0 : ℚ) < (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
    have hlhs : (((am : ℚ) * (p_cap : ℚ) + (d0 : ℚ) * (2 : ℚ) ^ G) * (kden : ℚ)) /
        ((kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        (am : ℚ) / (2 : ℚ) ^ G * ((p_cap : ℚ) / (2 : ℚ) ^ G) + (d0 : ℚ) / (2 : ℚ) ^ G := by
      field_simp [hs_ne, hk_ne]
    have hrhs : ((nu : ℚ) * (p_cap : ℚ) * (knum : ℚ)) / ((kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        (nu : ℚ) / (2 : ℚ) ^ G * ((knum : ℚ) / (kden : ℚ)) * ((p_cap : ℚ) / (2 : ℚ) ^ G) := by
      field_simp [hs_ne, hk_ne]
    rw [← hlhs, ← hrhs]; exact hdiv
  · right
    have hq : (m : ℚ) * (p_prev : ℚ) * (2 : ℚ) ^ G * (kden : ℚ) +
        ((am : ℚ) * (p_cap : ℚ) + (d0 : ℚ) * (2 : ℚ) ^ G) * (kden : ℚ) ≤
        (m : ℚ) * (p_cap : ℚ) * (2 : ℚ) ^ G * (kden : ℚ) := by exact_mod_cast hstep
    have hden : (0 : ℚ) < (m : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
    have hlhs : ((m : ℚ) * (p_prev : ℚ) * (2 : ℚ) ^ G * (kden : ℚ) +
        ((am : ℚ) * (p_cap : ℚ) + (d0 : ℚ) * (2 : ℚ) ^ G) * (kden : ℚ)) /
        ((m : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        (p_prev : ℚ) / (2 : ℚ) ^ G +
          ((am : ℚ) / (2 : ℚ) ^ G * ((p_cap : ℚ) / (2 : ℚ) ^ G) +
            (d0 : ℚ) / (2 : ℚ) ^ G) / (m : ℚ) := by
      field_simp [hs_ne, hm_ne, hk_ne]
    have hrhs : ((m : ℚ) * (p_cap : ℚ) * (2 : ℚ) ^ G * (kden : ℚ)) /
        ((m : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) = (p_cap : ℚ) / (2 : ℚ) ^ G := by
      field_simp [hs_ne, hm_ne, hk_ne]
    rw [← hlhs, ← hrhs]; exact hdiv

private theorem ee_h1_rat_of_nat {G m p_cap q_prev q_cap nu knum kden c1 v2 d1 c2num c2den mu1 : ℕ}
    (hm : 0 < m) (hk : 0 < kden) (hc2 : 0 < c2den)
    (hmu1 : mu1 + c2num * q_cap = nu * c2den)
    (h : ((c1 * q_cap + v2 * p_cap + d1 * 2 ^ G) * c2den * kden ≤ mu1 * q_cap * knum) ∨
      (m * q_prev * 2 ^ G * c2den * kden +
        (c1 * q_cap + v2 * p_cap + d1 * 2 ^ G) * c2den * kden ≤
        m * q_cap * 2 ^ G * c2den * kden)) :
    let s : ℚ := (2 : ℚ) ^ G
    let F : ℚ := (c1 : ℚ) / s * ((q_cap : ℚ) / s) + (v2 : ℚ) / s * ((p_cap : ℚ) / s) + (d1 : ℚ) / s
    (F ≤ ((nu : ℚ) / s - (c2num : ℚ) / (c2den : ℚ) * ((q_cap : ℚ) / s)) *
      ((knum : ℚ) / (kden : ℚ)) * ((q_cap : ℚ) / s)) ∨
    ((q_prev : ℚ) / s + F / (m : ℚ) ≤ (q_cap : ℚ) / s) := by
  dsimp only
  have hs_pos : (0 : ℚ) < (2 : ℚ) ^ G := by positivity
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hk_pos : (0 : ℚ) < (kden : ℚ) := by exact_mod_cast hk
  have hc2_pos : (0 : ℚ) < (c2den : ℚ) := by exact_mod_cast hc2
  have hs_ne : (2 : ℚ) ^ G ≠ 0 := ne_of_gt hs_pos
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hk_ne : (kden : ℚ) ≠ 0 := ne_of_gt hk_pos
  have hc2_ne : (c2den : ℚ) ≠ 0 := ne_of_gt hc2_pos
  have hmu1_q : (mu1 : ℚ) = (nu : ℚ) * (c2den : ℚ) - (c2num : ℚ) * (q_cap : ℚ) := by
    have h' : (mu1 : ℚ) + (c2num : ℚ) * (q_cap : ℚ) = (nu : ℚ) * (c2den : ℚ) := by
      exact_mod_cast hmu1
    linarith
  rcases h with hdamp | hstep
  · left
    have hq : ((c1 : ℚ) * (q_cap : ℚ) + (v2 : ℚ) * (p_cap : ℚ) + (d1 : ℚ) * (2 : ℚ) ^ G) *
        (c2den : ℚ) * (kden : ℚ) ≤ (mu1 : ℚ) * (q_cap : ℚ) * (knum : ℚ) := by exact_mod_cast hdamp
    rw [hmu1_q] at hq
    have hden : (0 : ℚ) < (c2den : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
    have hlhs : (((c1 : ℚ) * (q_cap : ℚ) + (v2 : ℚ) * (p_cap : ℚ) + (d1 : ℚ) * (2 : ℚ) ^ G) *
        (c2den : ℚ) * (kden : ℚ)) / ((c2den : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        (c1 : ℚ) / (2 : ℚ) ^ G * ((q_cap : ℚ) / (2 : ℚ) ^ G) +
          (v2 : ℚ) / (2 : ℚ) ^ G * ((p_cap : ℚ) / (2 : ℚ) ^ G) + (d1 : ℚ) / (2 : ℚ) ^ G := by
      field_simp [hs_ne, hc2_ne, hk_ne]
    have hrhs : (((nu : ℚ) * (c2den : ℚ) - (c2num : ℚ) * (q_cap : ℚ)) *
        (q_cap : ℚ) * (knum : ℚ)) / ((c2den : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        ((nu : ℚ) / (2 : ℚ) ^ G - (c2num : ℚ) / (c2den : ℚ) * ((q_cap : ℚ) / (2 : ℚ) ^ G)) *
          ((knum : ℚ) / (kden : ℚ)) * ((q_cap : ℚ) / (2 : ℚ) ^ G) := by
      field_simp [hs_ne, hc2_ne, hk_ne]
    rw [← hlhs, ← hrhs]; exact hdiv
  · right
    have hq : (m : ℚ) * (q_prev : ℚ) * (2 : ℚ) ^ G * (c2den : ℚ) * (kden : ℚ) +
        ((c1 : ℚ) * (q_cap : ℚ) + (v2 : ℚ) * (p_cap : ℚ) + (d1 : ℚ) * (2 : ℚ) ^ G) *
          (c2den : ℚ) * (kden : ℚ) ≤
        (m : ℚ) * (q_cap : ℚ) * (2 : ℚ) ^ G * (c2den : ℚ) * (kden : ℚ) := by exact_mod_cast hstep
    have hden : (0 : ℚ) < (m : ℚ) * (c2den : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
    have hlhs : ((m : ℚ) * (q_prev : ℚ) * (2 : ℚ) ^ G * (c2den : ℚ) * (kden : ℚ) +
        ((c1 : ℚ) * (q_cap : ℚ) + (v2 : ℚ) * (p_cap : ℚ) + (d1 : ℚ) * (2 : ℚ) ^ G) *
          (c2den : ℚ) * (kden : ℚ)) /
        ((m : ℚ) * (c2den : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        (q_prev : ℚ) / (2 : ℚ) ^ G +
          ((c1 : ℚ) / (2 : ℚ) ^ G * ((q_cap : ℚ) / (2 : ℚ) ^ G) +
            (v2 : ℚ) / (2 : ℚ) ^ G * ((p_cap : ℚ) / (2 : ℚ) ^ G) +
            (d1 : ℚ) / (2 : ℚ) ^ G) / (m : ℚ) := by
      field_simp [hs_ne, hm_ne, hc2_ne, hk_ne]
    have hrhs : ((m : ℚ) * (q_cap : ℚ) * (2 : ℚ) ^ G * (c2den : ℚ) * (kden : ℚ)) /
        ((m : ℚ) * (c2den : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) = (q_cap : ℚ) / (2 : ℚ) ^ G := by
      field_simp [hs_ne, hm_ne, hc2_ne, hk_ne]
    rw [← hlhs, ← hrhs]; exact hdiv

private theorem ee_h2_rat_of_nat {G m p_cap q_cap z_prev z_cap nu knum kden sv v2 v3 d2 csnum csden mu2 : ℕ}
    (hm : 0 < m) (hk : 0 < kden) (hcs : 0 < csden)
    (hmu2 : mu2 + 3 * csnum * q_cap = nu * csden)
    (h : ((3 * sv * z_cap + 3 * v2 * q_cap + v3 * p_cap + d2 * 2 ^ G) * csden * kden ≤
        mu2 * z_cap * knum) ∨
      (m * z_prev * 2 ^ G * csden * kden +
        (3 * sv * z_cap + 3 * v2 * q_cap + v3 * p_cap + d2 * 2 ^ G) * csden * kden ≤
        m * z_cap * 2 ^ G * csden * kden)) :
    let s : ℚ := (2 : ℚ) ^ G
    let F : ℚ :=
      3 * ((sv : ℚ) / s) * ((z_cap : ℚ) / s) +
      3 * ((v2 : ℚ) / s) * ((q_cap : ℚ) / s) +
      (v3 : ℚ) / s * ((p_cap : ℚ) / s) +
      (d2 : ℚ) / s
    (F ≤ ((nu : ℚ) / s - 3 * ((csnum : ℚ) / (csden : ℚ)) * ((q_cap : ℚ) / s)) *
      ((knum : ℚ) / (kden : ℚ)) * ((z_cap : ℚ) / s)) ∨
    ((z_prev : ℚ) / s + F / (m : ℚ) ≤ (z_cap : ℚ) / s) := by
  dsimp only
  have hs_pos : (0 : ℚ) < (2 : ℚ) ^ G := by positivity
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hk_pos : (0 : ℚ) < (kden : ℚ) := by exact_mod_cast hk
  have hcs_pos : (0 : ℚ) < (csden : ℚ) := by exact_mod_cast hcs
  have hs_ne : (2 : ℚ) ^ G ≠ 0 := ne_of_gt hs_pos
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hk_ne : (kden : ℚ) ≠ 0 := ne_of_gt hk_pos
  have hcs_ne : (csden : ℚ) ≠ 0 := ne_of_gt hcs_pos
  have hmu2_q : (mu2 : ℚ) = (nu : ℚ) * (csden : ℚ) - 3 * (csnum : ℚ) * (q_cap : ℚ) := by
    have h' : (mu2 : ℚ) + 3 * (csnum : ℚ) * (q_cap : ℚ) = (nu : ℚ) * (csden : ℚ) := by
      exact_mod_cast hmu2
    linarith
  rcases h with hdamp | hstep
  · left
    have hq : (3 * (sv : ℚ) * (z_cap : ℚ) + 3 * (v2 : ℚ) * (q_cap : ℚ) +
        (v3 : ℚ) * (p_cap : ℚ) + (d2 : ℚ) * (2 : ℚ) ^ G) *
        (csden : ℚ) * (kden : ℚ) ≤ (mu2 : ℚ) * (z_cap : ℚ) * (knum : ℚ) := by exact_mod_cast hdamp
    rw [hmu2_q] at hq
    have hden : (0 : ℚ) < (csden : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
    have hlhs : ((3 * (sv : ℚ) * (z_cap : ℚ) + 3 * (v2 : ℚ) * (q_cap : ℚ) +
        (v3 : ℚ) * (p_cap : ℚ) + (d2 : ℚ) * (2 : ℚ) ^ G) *
        (csden : ℚ) * (kden : ℚ)) / ((csden : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        3 * ((sv : ℚ) / (2 : ℚ) ^ G) * ((z_cap : ℚ) / (2 : ℚ) ^ G) +
          3 * ((v2 : ℚ) / (2 : ℚ) ^ G) * ((q_cap : ℚ) / (2 : ℚ) ^ G) +
          (v3 : ℚ) / (2 : ℚ) ^ G * ((p_cap : ℚ) / (2 : ℚ) ^ G) + (d2 : ℚ) / (2 : ℚ) ^ G := by
      field_simp [hs_ne, hcs_ne, hk_ne]
    have hrhs : (((nu : ℚ) * (csden : ℚ) - 3 * (csnum : ℚ) * (q_cap : ℚ)) *
        (z_cap : ℚ) * (knum : ℚ)) / ((csden : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        ((nu : ℚ) / (2 : ℚ) ^ G - 3 * ((csnum : ℚ) / (csden : ℚ)) * ((q_cap : ℚ) / (2 : ℚ) ^ G)) *
          ((knum : ℚ) / (kden : ℚ)) * ((z_cap : ℚ) / (2 : ℚ) ^ G) := by
      field_simp [hs_ne, hcs_ne, hk_ne]
    rw [← hlhs, ← hrhs]; exact hdiv
  · right
    have hq : (m : ℚ) * (z_prev : ℚ) * (2 : ℚ) ^ G * (csden : ℚ) * (kden : ℚ) +
        (3 * (sv : ℚ) * (z_cap : ℚ) + 3 * (v2 : ℚ) * (q_cap : ℚ) +
          (v3 : ℚ) * (p_cap : ℚ) + (d2 : ℚ) * (2 : ℚ) ^ G) * (csden : ℚ) * (kden : ℚ) ≤
        (m : ℚ) * (z_cap : ℚ) * (2 : ℚ) ^ G * (csden : ℚ) * (kden : ℚ) := by exact_mod_cast hstep
    have hden : (0 : ℚ) < (m : ℚ) * (csden : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
    have hlhs : ((m : ℚ) * (z_prev : ℚ) * (2 : ℚ) ^ G * (csden : ℚ) * (kden : ℚ) +
        (3 * (sv : ℚ) * (z_cap : ℚ) + 3 * (v2 : ℚ) * (q_cap : ℚ) +
          (v3 : ℚ) * (p_cap : ℚ) + (d2 : ℚ) * (2 : ℚ) ^ G) * (csden : ℚ) * (kden : ℚ)) /
        ((m : ℚ) * (csden : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) =
        (z_prev : ℚ) / (2 : ℚ) ^ G +
          (3 * ((sv : ℚ) / (2 : ℚ) ^ G) * ((z_cap : ℚ) / (2 : ℚ) ^ G) +
            3 * ((v2 : ℚ) / (2 : ℚ) ^ G) * ((q_cap : ℚ) / (2 : ℚ) ^ G) +
            (v3 : ℚ) / (2 : ℚ) ^ G * ((p_cap : ℚ) / (2 : ℚ) ^ G) +
            (d2 : ℚ) / (2 : ℚ) ^ G) / (m : ℚ) := by
      field_simp [hs_ne, hm_ne, hcs_ne, hk_ne]
    have hrhs : ((m : ℚ) * (z_cap : ℚ) * (2 : ℚ) ^ G * (csden : ℚ) * (kden : ℚ)) /
        ((m : ℚ) * (csden : ℚ) * (kden : ℚ) * ((2 : ℚ) ^ G) ^ 2) = (z_cap : ℚ) / (2 : ℚ) ^ G := by
      field_simp [hs_ne, hm_ne, hcs_ne, hk_ne]
    rw [← hlhs, ← hrhs]; exact hdiv

private theorem ee_i2_rat_of_nat {G m p_cap q_prev q_cap nu c1 v2 d1 c2num c2den mu1 i2 : ℕ}
    (hm : 0 < m) (hc2 : 0 < c2den)
    (hmu1 : mu1 + c2num * q_cap = nu * c2den)
    (h : (m * q_prev ^ 2 * 2 ^ G + 2 * (c1 * q_cap + v2 * p_cap + d1 * 2 ^ G) * q_cap) * c2den ≤
      2 * m * mu1 * i2) :
    let s : ℚ := (2 : ℚ) ^ G
    let F : ℚ := (c1 : ℚ) / s * ((q_cap : ℚ) / s) + (v2 : ℚ) / s * ((p_cap : ℚ) / s) + (d1 : ℚ) / s
    ((q_prev : ℚ) / s) ^ 2 + 2 * F * ((q_cap : ℚ) / s) / (m : ℚ) ≤
      2 * ((nu : ℚ) / s - (c2num : ℚ) / (c2den : ℚ) * ((q_cap : ℚ) / s)) * ((i2 : ℚ) / s ^ 2) := by
  dsimp only
  have hs_pos : (0 : ℚ) < (2 : ℚ) ^ G := by positivity
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hc2_pos : (0 : ℚ) < (c2den : ℚ) := by exact_mod_cast hc2
  have hs_ne : (2 : ℚ) ^ G ≠ 0 := ne_of_gt hs_pos
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hc2_ne : (c2den : ℚ) ≠ 0 := ne_of_gt hc2_pos
  have hmu1_q : (mu1 : ℚ) = (nu : ℚ) * (c2den : ℚ) - (c2num : ℚ) * (q_cap : ℚ) := by
    have h' : (mu1 : ℚ) + (c2num : ℚ) * (q_cap : ℚ) = (nu : ℚ) * (c2den : ℚ) := by
      exact_mod_cast hmu1
    linarith
  have hq : ((m : ℚ) * (q_prev : ℚ) ^ 2 * (2 : ℚ) ^ G +
      2 * ((c1 : ℚ) * (q_cap : ℚ) + (v2 : ℚ) * (p_cap : ℚ) + (d1 : ℚ) * (2 : ℚ) ^ G) *
        (q_cap : ℚ)) * (c2den : ℚ) ≤
      2 * (m : ℚ) * (mu1 : ℚ) * (i2 : ℚ) := by exact_mod_cast h
  rw [hmu1_q] at hq
  have hden : (0 : ℚ) < (m : ℚ) * (c2den : ℚ) * ((2 : ℚ) ^ G) ^ 3 := by positivity
  have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
  have hlhs : (((m : ℚ) * (q_prev : ℚ) ^ 2 * (2 : ℚ) ^ G +
      2 * ((c1 : ℚ) * (q_cap : ℚ) + (v2 : ℚ) * (p_cap : ℚ) + (d1 : ℚ) * (2 : ℚ) ^ G) *
        (q_cap : ℚ)) * (c2den : ℚ)) / ((m : ℚ) * (c2den : ℚ) * ((2 : ℚ) ^ G) ^ 3) =
      ((q_prev : ℚ) / (2 : ℚ) ^ G) ^ 2 +
        2 * ((c1 : ℚ) / (2 : ℚ) ^ G * ((q_cap : ℚ) / (2 : ℚ) ^ G) +
          (v2 : ℚ) / (2 : ℚ) ^ G * ((p_cap : ℚ) / (2 : ℚ) ^ G) +
          (d1 : ℚ) / (2 : ℚ) ^ G) * ((q_cap : ℚ) / (2 : ℚ) ^ G) / (m : ℚ) := by
    field_simp [hs_ne, hm_ne, hc2_ne]
  have hrhs : (2 * (m : ℚ) * ((nu : ℚ) * (c2den : ℚ) - (c2num : ℚ) * (q_cap : ℚ)) * (i2 : ℚ)) /
      ((m : ℚ) * (c2den : ℚ) * ((2 : ℚ) ^ G) ^ 3) =
      2 * ((nu : ℚ) / (2 : ℚ) ^ G - (c2num : ℚ) / (c2den : ℚ) * ((q_cap : ℚ) / (2 : ℚ) ^ G)) *
        ((i2 : ℚ) / ((2 : ℚ) ^ G) ^ 2) := by
    field_simp [hs_ne, hm_ne, hc2_ne]
  rw [← hlhs, ← hrhs]; exact hdiv

/-- End-to-end Rust-to-`ℚ` soundness theorem for
    `hom_poly.kernel.check_energy_enstrophy_substep`:
    whenever the extracted Rust verifier returns `HomStatus.Ok`, all scale bounds,
    monotone `(P, Q, Z)` caps, strict small-`H^1` viscous absorption inequalities
    `C_2 * Q_cap < nu` and `3 * C_sigma * Q_cap < nu`, all three coupled
    `(L^2, H^1, H^2)` balance inequalities, and the integrated squared homogeneous
    `H^2` dissipation witness `Q_prev^2 + 2 * F_h1 * Q_cap / m ≤ 2 * mu_1 * I2_cap`
    hold over `ℚ` on `[0, 1/m]`. -/
theorem check_energy_enstrophy_substep_sound_end_to_end
    (input : hom_poly.kernel.EnergyEnstrophySubstepInput)
    (hok : hom_poly.kernel.check_energy_enstrophy_substep input = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let scale : ℚ := (2 : ℚ) ^ G
    let m : ℚ := (input.m_steps.val : ℚ)
    let P_prev : ℚ := (input.p_prev.val : ℚ) / scale
    let Q_prev : ℚ := (input.q_prev.val : ℚ) / scale
    let Z_prev : ℚ := (input.z_prev.val : ℚ) / scale
    let P_cap : ℚ := (input.p_cap.val : ℚ) / scale
    let Q_cap : ℚ := (input.q_cap.val : ℚ) / scale
    let Z_cap : ℚ := (input.z_cap.val : ℚ) / scale
    let nu : ℚ := (input.nu_scaled.val : ℚ) / scale
    let kmin_sq : ℚ := (input.kmin_sq_num.val : ℚ) / (input.kmin_sq_den.val : ℚ)
    let a_minus : ℚ := (input.a_minus.val : ℚ) / scale
    let c1 : ℚ := (input.c1_strain.val : ℚ) / scale
    let s_v : ℚ := (input.s_v.val : ℚ) / scale
    let v2 : ℚ := (input.v2.val : ℚ) / scale
    let v3 : ℚ := (input.v3.val : ℚ) / scale
    let d0 : ℚ := (input.d0.val : ℚ) / scale
    let d1 : ℚ := (input.d1.val : ℚ) / scale
    let d2 : ℚ := (input.d2.val : ℚ) / scale
    let C2 : ℚ := (input.c2_num.val : ℚ) / (input.c2_den.val : ℚ)
    let C_sigma : ℚ := (input.c_sigma_num.val : ℚ) / (input.c_sigma_den.val : ℚ)
    let mu1 : ℚ := nu - C2 * Q_cap
    let mu2 : ℚ := nu - 3 * C_sigma * Q_cap
    let I2_cap : ℚ := (input.i2_cap.val : ℚ) / scale ^ 2
    let F_h1 : ℚ := c1 * Q_cap + v2 * P_cap + d1
    let F_h2 : ℚ := 3 * s_v * Z_cap + 3 * v2 * Q_cap + v3 * P_cap + d2
    0 < input.m_steps.val ∧
    0 < input.nu_scaled.val ∧
    0 < input.kmin_sq_den.val ∧
    0 < input.c2_den.val ∧
    0 < input.c_sigma_den.val ∧
    G ≤ 64 ∧
    P_prev ≤ P_cap ∧
    Q_prev ≤ Q_cap ∧
    Z_prev ≤ Z_cap ∧
    0 < mu1 ∧
    0 < mu2 ∧
    ((a_minus * P_cap + d0 ≤ nu * kmin_sq * P_cap) ∨
      (P_prev + (a_minus * P_cap + d0) / m ≤ P_cap)) ∧
    ((F_h1 ≤ mu1 * kmin_sq * Q_cap) ∨ (Q_prev + F_h1 / m ≤ Q_cap)) ∧
    ((F_h2 ≤ mu2 * kmin_sq * Z_cap) ∨ (Z_prev + F_h2 / m ≤ Z_cap)) ∧
    (Q_prev ^ 2 + 2 * F_h1 * Q_cap / m ≤ 2 * mu1 * I2_cap) := by
  unfold hom_poly.kernel.check_energy_enstrophy_substep at hok
  by_cases hm0 : input.m_steps = 0#u64
  · rw [if_pos hm0] at hok; cases hok
  rw [if_neg hm0] at hok
  by_cases hnu0 : input.nu_scaled = 0#u128
  · rw [if_pos hnu0] at hok; cases hok
  rw [if_neg hnu0] at hok
  by_cases hk0 : input.kmin_sq_den = 0#u128
  · rw [if_pos hk0] at hok; cases hok
  rw [if_neg hk0] at hok
  by_cases hc20 : input.c2_den = 0#u128
  · rw [if_pos hc20] at hok; cases hok
  rw [if_neg hc20] at hok
  by_cases hcs0 : input.c_sigma_den = 0#u128
  · rw [if_pos hcs0] at hok; cases hok
  rw [if_neg hcs0] at hok
  by_cases hg : input.grid_shift > 64#u32
  · rw [if_pos hg] at hok; cases hok
  rw [if_neg hg] at hok
  by_cases hp : input.p_cap < input.p_prev
  · rw [if_pos hp] at hok; cases hok
  rw [if_neg hp] at hok
  by_cases hq : input.q_cap < input.q_prev
  · rw [if_pos hq] at hok; cases hok
  rw [if_neg hq] at hok
  by_cases hz : input.z_cap < input.z_prev
  · rw [if_pos hz] at hok; cases hok
  rw [if_neg hz] at hok
  have hm_pos : 0 < input.m_steps.val := by
    have : input.m_steps.val ≠ 0 := fun h => hm0 (UScalar.eq_of_val_eq h); omega
  have hnu_pos : 0 < input.nu_scaled.val := by
    have : input.nu_scaled.val ≠ 0 := fun h => hnu0 (UScalar.eq_of_val_eq h); omega
  have hk_pos : 0 < input.kmin_sq_den.val := by
    have : input.kmin_sq_den.val ≠ 0 := fun h => hk0 (UScalar.eq_of_val_eq h); omega
  have hc2_pos : 0 < input.c2_den.val := by
    have : input.c2_den.val ≠ 0 := fun h => hc20 (UScalar.eq_of_val_eq h); omega
  have hcs_pos : 0 < input.c_sigma_den.val := by
    have : input.c_sigma_den.val ≠ 0 := fun h => hcs0 (UScalar.eq_of_val_eq h); omega
  have hg_le : input.grid_shift.val ≤ 64 := by scalar_tac
  have hp_le : input.p_prev.val ≤ input.p_cap.val := by scalar_tac
  have hq_le : input.q_prev.val ≤ input.q_cap.val := by scalar_tac
  have hz_le : input.z_prev.val ≤ input.z_cap.val := by scalar_tac
  -- Step through mu1 computation
  obtain ⟨u0, hu0_call, hu0_val⟩ := spec_imp_exists (u512_from_u128_spec input.c2_num)
  rw [hu0_call, bind_tc_ok] at hok
  obtain ⟨o0, ho0_call, ho0_spec⟩ := spec_imp_exists (u512_mul_u128_spec u0 input.q_cap)
  rw [ho0_call, bind_tc_ok] at hok
  cases o0 with
  | none => cases hok
  | some v0 =>
    dsimp only at hok
    have hv0_val : u512Val v0.limbs = input.c2_num.val * input.q_cap.val := by
      have h := ho0_spec; rw [hu0_val] at h; exact h
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.nu_scaled)
    rw [hu1_call, bind_tc_ok] at hok
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.c2_den)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val : u512Val v1.limbs = input.nu_scaled.val * input.c2_den.val := by
        have h := ho1_spec; rw [hu1_val] at h; exact h
      obtain ⟨cmp1, hcmp1_call, hcmp1_spec⟩ := spec_imp_exists (u512_cmp_spec v0 v1)
      rw [hcmp1_call, bind_tc_ok] at hok
      by_cases hge1 : cmp1 ≥ 0#i8
      · rw [if_pos hge1] at hok; cases hok
      rw [if_neg hge1] at hok
      have hmu1_lt : u512Val v0.limbs < u512Val v1.limbs := by
        by_contra hnot
        push Not at hnot
        rcases eq_or_lt_of_le hnot with heq | hgt
        · have hz1 : cmp1.val = 0 := hcmp1_spec.2.1.mpr heq.symm
          apply hge1; scalar_tac
        · have hp1 : cmp1.val = 1 := hcmp1_spec.2.2.mpr hgt
          apply hge1; scalar_tac
      obtain ⟨mu1_w, hmu1_call, hmu1_eq⟩ :=
        spec_imp_exists (u512_sub_ge_spec v1 v0 (le_of_lt hmu1_lt))
      rw [hmu1_call, bind_tc_ok] at hok
      -- Step through mu2 computation
      obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.c_sigma_num)
      rw [hu2_call, bind_tc_ok] at hok
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec u2 input.q_cap)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs = input.c_sigma_num.val * input.q_cap.val := by
          have h := ho2_spec; rw [hu2_val] at h; exact h
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u64_spec v2 3#u64)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs = 3 * input.c_sigma_num.val * input.q_cap.val := by
            have h := ho3_spec
            have h3 : (3#u64).val = 3 := rfl
            rw [hv2_val, h3] at h; rw [h]; ring
          obtain ⟨o4, ho4_call, ho4_spec⟩ :=
            spec_imp_exists (u512_mul_u128_spec u1 input.c_sigma_den)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val : u512Val v4.limbs = input.nu_scaled.val * input.c_sigma_den.val := by
              have h := ho4_spec; rw [hu1_val] at h; exact h
            obtain ⟨cmp2, hcmp2_call, hcmp2_spec⟩ := spec_imp_exists (u512_cmp_spec v3 v4)
            rw [hcmp2_call, bind_tc_ok] at hok
            by_cases hge2 : cmp2 ≥ 0#i8
            · rw [if_pos hge2] at hok; cases hok
            rw [if_neg hge2] at hok
            have hmu2_lt : u512Val v3.limbs < u512Val v4.limbs := by
              by_contra hnot
              push Not at hnot
              rcases eq_or_lt_of_le hnot with heq | hgt
              · have hz2 : cmp2.val = 0 := hcmp2_spec.2.1.mpr heq.symm
                apply hge2; scalar_tac
              · have hp2 : cmp2.val = 1 := hcmp2_spec.2.2.mpr hgt
                apply hge2; scalar_tac
            obtain ⟨mu2_w, hmu2_call, hmu2_eq⟩ :=
              spec_imp_exists (u512_sub_ge_spec v4 v3 (le_of_lt hmu2_lt))
            rw [hmu2_call, bind_tc_ok] at hok
            -- Dispatch L^2, H^1, H^2, and I_2 checkers
            cases hl2 : hom_poly.kernel.ee_check_l2_balance input with
            | fail e => rw [hl2, bind_tc_fail] at hok; cases hok
            | div => rw [hl2, bind_tc_div] at hok; cases hok
            | ok st_l2 =>
              rw [hl2, bind_tc_ok] at hok
              cases st_l2 with
              | InvalidDegree => cases hok
              | InvalidWord => cases hok
              | InvalidScale => cases hok
              | WidthLimit => cases hok
              | SignFailed => cases hok
              | EqualityFailed => cases hok
              | BracketFailed => cases hok
              | Ok =>
                dsimp only at hok
                cases hh1 : hom_poly.kernel.ee_check_h1_balance input mu1_w with
                | fail e => rw [hh1, bind_tc_fail] at hok; cases hok
                | div => rw [hh1, bind_tc_div] at hok; cases hok
                | ok st_h1 =>
                  rw [hh1, bind_tc_ok] at hok
                  cases st_h1 with
                  | InvalidDegree => cases hok
                  | InvalidWord => cases hok
                  | InvalidScale => cases hok
                  | WidthLimit => cases hok
                  | SignFailed => cases hok
                  | EqualityFailed => cases hok
                  | BracketFailed => cases hok
                  | Ok =>
                    dsimp only at hok
                    cases hh2 : hom_poly.kernel.ee_check_h2_balance input mu2_w with
                    | fail e => rw [hh2, bind_tc_fail] at hok; cases hok
                    | div => rw [hh2, bind_tc_div] at hok; cases hok
                    | ok st_h2 =>
                      rw [hh2, bind_tc_ok] at hok
                      cases st_h2 with
                      | InvalidDegree => cases hok
                      | InvalidWord => cases hok
                      | InvalidScale => cases hok
                      | WidthLimit => cases hok
                      | SignFailed => cases hok
                      | EqualityFailed => cases hok
                      | BracketFailed => cases hok
                      | Ok =>
                        dsimp only at hok
                        have hl2_nat := ee_check_l2_balance_sound input hl2
                        have hh1_nat := ee_check_h1_balance_sound input mu1_w hh1
                        have hh2_nat := ee_check_h2_balance_sound input mu2_w hh2
                        have hi2_nat := ee_check_i2_budget_sound input mu1_w hok
                        dsimp only
                        have hscale_pos : (0 : ℚ) < (2 : ℚ) ^ input.grid_shift.val := by positivity
                        have hc2_qpos : (0 : ℚ) < (input.c2_den.val : ℚ) := by exact_mod_cast hc2_pos
                        have hcs_qpos : (0 : ℚ) < (input.c_sigma_den.val : ℚ) := by exact_mod_cast hcs_pos
                        have hs_ne : ((2 : ℚ) ^ input.grid_shift.val) ≠ 0 := ne_of_gt hscale_pos
                        have hc2_ne : (input.c2_den.val : ℚ) ≠ 0 := ne_of_gt hc2_qpos
                        have hcs_ne : (input.c_sigma_den.val : ℚ) ≠ 0 := ne_of_gt hcs_qpos
                        have hmu1_nat : u512Val mu1_w.limbs + input.c2_num.val * input.q_cap.val =
                            input.nu_scaled.val * input.c2_den.val := by
                          rw [← hv0_val, ← hv1_val]; exact hmu1_eq
                        have hmu2_nat : u512Val mu2_w.limbs + 3 * input.c_sigma_num.val * input.q_cap.val =
                            input.nu_scaled.val * input.c_sigma_den.val := by
                          rw [← hv3_val, ← hv4_val]; exact hmu2_eq
                        have hmu1_q :
                            (u512Val mu1_w.limbs : ℚ) =
                              (input.nu_scaled.val : ℚ) * (input.c2_den.val : ℚ) -
                                (input.c2_num.val : ℚ) * (input.q_cap.val : ℚ) := by
                          have h : (u512Val mu1_w.limbs : ℚ) +
                              (input.c2_num.val : ℚ) * (input.q_cap.val : ℚ) =
                              (input.nu_scaled.val : ℚ) * (input.c2_den.val : ℚ) := by
                            exact_mod_cast hmu1_nat
                          linarith
                        have hmu2_q :
                            (u512Val mu2_w.limbs : ℚ) =
                              (input.nu_scaled.val : ℚ) * (input.c_sigma_den.val : ℚ) -
                                3 * (input.c_sigma_num.val : ℚ) * (input.q_cap.val : ℚ) := by
                          have h : (u512Val mu2_w.limbs : ℚ) +
                              3 * (input.c_sigma_num.val : ℚ) * (input.q_cap.val : ℚ) =
                              (input.nu_scaled.val : ℚ) * (input.c_sigma_den.val : ℚ) := by
                            exact_mod_cast hmu2_nat
                          linarith
                        have hmu1_pos_nat : 0 < u512Val mu1_w.limbs := by
                          rw [hv0_val, hv1_val] at hmu1_lt; omega
                        have hmu2_pos_nat : 0 < u512Val mu2_w.limbs := by
                          rw [hv3_val, hv4_val] at hmu2_lt; omega
                        refine ⟨hm_pos, hnu_pos, hk_pos, hc2_pos, hcs_pos, hg_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                        · exact div_le_div_of_nonneg_right (by exact_mod_cast hp_le) (le_of_lt hscale_pos)
                        · exact div_le_div_of_nonneg_right (by exact_mod_cast hq_le) (le_of_lt hscale_pos)
                        · exact div_le_div_of_nonneg_right (by exact_mod_cast hz_le) (le_of_lt hscale_pos)
                        · have hpos : (0 : ℚ) < (u512Val mu1_w.limbs : ℚ) /
                              ((input.c2_den.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val) := by
                            have : (0 : ℚ) < (u512Val mu1_w.limbs : ℚ) := by exact_mod_cast hmu1_pos_nat
                            positivity
                          have heq :
                              (u512Val mu1_w.limbs : ℚ) /
                                ((input.c2_den.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val) =
                              (input.nu_scaled.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val -
                                (input.c2_num.val : ℚ) / (input.c2_den.val : ℚ) *
                                  ((input.q_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) := by
                            rw [hmu1_q]; field_simp [hs_ne, hc2_ne]
                          rw [← heq]; exact hpos
                        · have hpos : (0 : ℚ) < (u512Val mu2_w.limbs : ℚ) /
                              ((input.c_sigma_den.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val) := by
                            have : (0 : ℚ) < (u512Val mu2_w.limbs : ℚ) := by exact_mod_cast hmu2_pos_nat
                            positivity
                          have heq :
                              (u512Val mu2_w.limbs : ℚ) /
                                ((input.c_sigma_den.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val) =
                              (input.nu_scaled.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val -
                                3 * ((input.c_sigma_num.val : ℚ) / (input.c_sigma_den.val : ℚ)) *
                                  ((input.q_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) := by
                            rw [hmu2_q]; field_simp [hs_ne, hcs_ne]
                          rw [← heq]; exact hpos
                        · exact ee_l2_rat_of_nat hm_pos hk_pos hl2_nat
                        · exact ee_h1_rat_of_nat hm_pos hk_pos hc2_pos hmu1_nat hh1_nat
                        · exact ee_h2_rat_of_nat hm_pos hk_pos hcs_pos hmu2_nat hh2_nat
                        · exact ee_i2_rat_of_nat hm_pos hc2_pos hmu1_nat hi2_nat

end Navier.HomPolyCapture.EnergyEnstrophyRefinement
