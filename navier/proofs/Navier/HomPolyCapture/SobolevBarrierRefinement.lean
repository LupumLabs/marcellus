/-
  Navier.HomPolyCapture.SobolevBarrierRefinement

  End-to-end refinement of the Charon/Aeneas-extracted coupled (L^2, H^2)
  Sobolev constant-cap barrier substep verifier
  `hom_poly.kernel.check_sobolev_barrier_substep` (including its helper kernels
  `check_sobolev_l2_balance`, `sobolev_h2_lin_terms`, `sobolev_h2_growth`, and
  `check_sobolev_h2_balance`) to exact natural-number and unscaled rational
  continuous-time barrier inequalities on [0, 1/m].

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.ArithRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.ArithRefinement

namespace Navier.HomPolyCapture.SobolevBarrierRefinement

/-- Exact `ℕ` refinement of `hom_poly.kernel.check_sobolev_l2_balance`: whenever
    it returns `HomStatus.Ok`, the scaled `L^2` Nagumo invariant barrier or
    conservative no-damping-credit step holds. -/
theorem check_sobolev_l2_balance_sound
    (input : hom_poly.kernel.SobolevSubstepInput)
    (hok : hom_poly.kernel.check_sobolev_l2_balance input = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let m := input.m_steps.val
    let growth := input.s_v.val * input.p_cap.val + input.d0.val * 2 ^ G
    (growth ≤ input.damping_0.val * input.p_cap.val) ∨
      (m * input.p_prev.val * 2 ^ G + growth ≤ m * input.p_cap.val * 2 ^ G) := by
  unfold hom_poly.kernel.check_sobolev_l2_balance at hok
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
      obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.damping_0)
      rw [hu1_call, bind_tc_ok] at hok
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.p_cap)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs = input.damping_0.val * input.p_cap.val := by
          have h := ho2_spec; rw [hu1_val] at h; exact h
        obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.p_prev)
        rw [hu2_call, bind_tc_ok] at hok
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u64_spec u2 input.m_steps)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs = input.p_prev.val * input.m_steps.val := by
            have h := ho3_spec; rw [hu2_val] at h; exact h
          obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_shl_spec v3 input.grid_shift)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val :
                u512Val v4.limbs = input.p_prev.val * input.m_steps.val * 2 ^ input.grid_shift.val := by
              have h := ho4_spec; rw [hv3_val] at h; exact h
            obtain ⟨u3, hu3_call, hu3_val⟩ := spec_imp_exists (u512_from_u128_spec input.s_v)
            rw [hu3_call, bind_tc_ok] at hok
            obtain ⟨o5, ho5_call, ho5_spec⟩ := spec_imp_exists (u512_mul_u128_spec u3 input.p_cap)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val : u512Val v5.limbs = input.s_v.val * input.p_cap.val := by
                have h := ho5_spec; rw [hu3_val] at h; exact h
              obtain ⟨u4, hu4_call, hu4_val⟩ := spec_imp_exists (u512_from_u128_spec input.d0)
              rw [hu4_call, bind_tc_ok] at hok
              obtain ⟨o6, ho6_call, ho6_spec⟩ := spec_imp_exists (u512_shl_spec u4 input.grid_shift)
              rw [ho6_call, bind_tc_ok] at hok
              cases o6 with
              | none => cases hok
              | some v6 =>
                dsimp only at hok
                have hv6_val : u512Val v6.limbs = input.d0.val * 2 ^ input.grid_shift.val := by
                  have h := ho6_spec; rw [hu4_val] at h; exact h
                obtain ⟨o7, ho7_call, ho7_spec⟩ := spec_imp_exists (u512_add_spec v5 v6)
                rw [ho7_call, bind_tc_ok] at hok
                cases o7 with
                | none => cases hok
                | some v7 =>
                  dsimp only at hok
                  have hv7_val :
                      u512Val v7.limbs =
                        input.s_v.val * input.p_cap.val + input.d0.val * 2 ^ input.grid_shift.val := by
                    have h := ho7_spec; rw [hv5_val, hv6_val] at h; exact h
                  have hbal := check_continuous_cap_balance_sound_end_to_end v1 v4 v2 v7 hok
                  rw [hv1_val, hv4_val, hv2_val, hv7_val] at hbal
                  rcases hbal with hdamp | hstep
                  · exact Or.inl hdamp
                  · right
                    have h1 : input.m_steps.val * input.p_prev.val * 2 ^ input.grid_shift.val =
                        input.p_prev.val * input.m_steps.val * 2 ^ input.grid_shift.val := by ring
                    have h2 : input.m_steps.val * input.p_cap.val * 2 ^ input.grid_shift.val =
                        input.p_cap.val * input.m_steps.val * 2 ^ input.grid_shift.val := by ring
                    rw [h1, h2]
                    exact hstep

/-- Exact `ℕ` refinement of `hom_poly.kernel.sobolev_h2_lin_terms`. -/
theorem sobolev_h2_lin_terms_sound
    (input : hom_poly.kernel.SobolevSubstepInput) (out : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.sobolev_h2_lin_terms input = ok (some out)) :
    u512Val out.limbs =
      (3 * input.s_v.val * input.z_cap.val +
       3 * input.v2.val * input.s_cap.val +
       input.v3.val * input.p_cap.val) * 2 ^ input.grid_shift.val := by
  unfold hom_poly.kernel.sobolev_h2_lin_terms at hok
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
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.s_cap)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs = input.v2.val * input.s_cap.val := by
          have h := ho2_spec; rw [hu1_val] at h; exact h
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u64_spec v2 3#u64)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs = input.v2.val * input.s_cap.val * 3 := by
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
            obtain ⟨o5, ho5_call, ho5_spec⟩ := spec_imp_exists (u512_add_spec v1 v3)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val : u512Val v5.limbs =
                  input.s_v.val * input.z_cap.val * 3 + input.v2.val * input.s_cap.val * 3 := by
                have h := ho5_spec; rw [hv1_val, hv3_val] at h; exact h
              obtain ⟨o6, ho6_call, ho6_spec⟩ := spec_imp_exists (u512_add_spec v5 v4)
              rw [ho6_call, bind_tc_ok] at hok
              cases o6 with
              | none => cases hok
              | some v6 =>
                dsimp only at hok
                have hv6_val : u512Val v6.limbs =
                    input.s_v.val * input.z_cap.val * 3 +
                    input.v2.val * input.s_cap.val * 3 +
                    input.v3.val * input.p_cap.val := by
                  have h := ho6_spec; rw [hv5_val, hv4_val] at h; exact h
                obtain ⟨o7, ho7_call, ho7_spec⟩ := spec_imp_exists (u512_shl_spec v6 input.grid_shift)
                rw [ho7_call] at hok
                cases hok
                have h := ho7_spec
                rw [hv6_val] at h
                rw [h]
                ring

/-- Exact `ℕ` refinement of `hom_poly.kernel.sobolev_h2_growth` for `grid_shift ≤ 64`. -/
theorem sobolev_h2_growth_sound
    (input : hom_poly.kernel.SobolevSubstepInput) (out : hom_poly.kernel.U512)
    (hg : input.grid_shift.val ≤ 64)
    (hok : hom_poly.kernel.sobolev_h2_growth input = ok (some out)) :
    let G := input.grid_shift.val
    u512Val out.limbs =
      input.c3_den.val *
        ((3 * input.s_v.val * input.z_cap.val +
          3 * input.v2.val * input.s_cap.val +
          input.v3.val * input.p_cap.val) * 2 ^ G +
         input.d2.val * 2 ^ (2 * G)) +
      input.c3_num.val * input.z_cap.val ^ 3 := by
  unfold hom_poly.kernel.sobolev_h2_growth at hok
  have hg2_spec := U32.mul_spec (x := input.grid_shift) (y := 2#u32) (by scalar_tac)
  obtain ⟨g2, hg2_call, hg2_val⟩ := spec_imp_exists hg2_spec
  rw [hg2_call, bind_tc_ok] at hok
  have hg2_eq : g2.val = 2 * input.grid_shift.val := by scalar_tac
  cases hlin : hom_poly.kernel.sobolev_h2_lin_terms input with
  | fail e => rw [hlin, bind_tc_fail] at hok; cases hok
  | div => rw [hlin, bind_tc_div] at hok; cases hok
  | ok o =>
    rw [hlin, bind_tc_ok] at hok
    cases o with
    | none => cases hok
    | some v =>
      dsimp only at hok
      have hv_val := sobolev_h2_lin_terms_sound input v hlin
      obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.d2)
      rw [hu_call, bind_tc_ok] at hok
      obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_shl_spec u g2)
      rw [ho1_call, bind_tc_ok] at hok
      cases o1 with
      | none => cases hok
      | some v1 =>
        dsimp only at hok
        have hv1_val : u512Val v1.limbs = input.d2.val * 2 ^ (2 * input.grid_shift.val) := by
          have h := ho1_spec; rw [hu_val, hg2_eq] at h; exact h
        obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_add_spec v v1)
        rw [ho2_call, bind_tc_ok] at hok
        cases o2 with
        | none => cases hok
        | some v2 =>
          dsimp only at hok
          have hv2_val : u512Val v2.limbs = u512Val v.limbs + u512Val v1.limbs := ho2_spec
          obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u128_spec v2 input.c3_den)
          rw [ho3_call, bind_tc_ok] at hok
          cases o3 with
          | none => cases hok
          | some v3 =>
            dsimp only at hok
            have hv3_val :
                u512Val v3.limbs = (u512Val v.limbs + u512Val v1.limbs) * input.c3_den.val := by
              have h := ho3_spec; rw [hv2_val] at h; exact h
            obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.z_cap)
            rw [hu1_call, bind_tc_ok] at hok
            obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.z_cap)
            rw [ho4_call, bind_tc_ok] at hok
            cases o4 with
            | none => cases hok
            | some v4 =>
              dsimp only at hok
              have hv4_val : u512Val v4.limbs = input.z_cap.val * input.z_cap.val := by
                have h := ho4_spec; rw [hu1_val] at h; exact h
              obtain ⟨o5, ho5_call, ho5_spec⟩ := spec_imp_exists (u512_mul_u128_spec v4 input.z_cap)
              rw [ho5_call, bind_tc_ok] at hok
              cases o5 with
              | none => cases hok
              | some v5 =>
                dsimp only at hok
                have hv5_val :
                    u512Val v5.limbs = input.z_cap.val * input.z_cap.val * input.z_cap.val := by
                  have h := ho5_spec; rw [hv4_val] at h; exact h
                obtain ⟨o6, ho6_call, ho6_spec⟩ := spec_imp_exists (u512_mul_u128_spec v5 input.c3_num)
                rw [ho6_call, bind_tc_ok] at hok
                cases o6 with
                | none => cases hok
                | some v6 =>
                  dsimp only at hok
                  have hv6_val :
                      u512Val v6.limbs =
                        input.z_cap.val * input.z_cap.val * input.z_cap.val * input.c3_num.val := by
                    have h := ho6_spec; rw [hv5_val] at h; exact h
                  obtain ⟨o7, ho7_call, ho7_spec⟩ := spec_imp_exists (u512_add_spec v3 v6)
                  rw [ho7_call] at hok
                  cases hok
                  have h := ho7_spec
                  rw [hv3_val, hv6_val, hv_val, hv1_val] at h
                  rw [h]
                  ring

/-- Exact `ℕ` refinement of `hom_poly.kernel.check_sobolev_h2_balance` for `grid_shift ≤ 64`. -/
theorem check_sobolev_h2_balance_sound
    (input : hom_poly.kernel.SobolevSubstepInput)
    (hg : input.grid_shift.val ≤ 64)
    (hok : hom_poly.kernel.check_sobolev_h2_balance input = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let m := input.m_steps.val
    let G_h2 :=
      input.c3_den.val *
        ((3 * input.s_v.val * input.z_cap.val +
          3 * input.v2.val * input.s_cap.val +
          input.v3.val * input.p_cap.val) * 2 ^ G +
         input.d2.val * 2 ^ (2 * G)) +
      input.c3_num.val * input.z_cap.val ^ 3
    (G_h2 ≤ input.c3_den.val * input.damping_2.val * input.z_cap.val * 2 ^ G) ∨
      (input.c3_den.val * m * input.z_prev.val * 2 ^ (2 * G) + G_h2 ≤
       input.c3_den.val * m * input.z_cap.val * 2 ^ (2 * G)) := by
  unfold hom_poly.kernel.check_sobolev_h2_balance at hok
  have hg2_spec := U32.mul_spec (x := input.grid_shift) (y := 2#u32) (by scalar_tac)
  obtain ⟨g2, hg2_call, hg2_val⟩ := spec_imp_exists hg2_spec
  rw [hg2_call, bind_tc_ok] at hok
  have hg2_eq : g2.val = 2 * input.grid_shift.val := by scalar_tac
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
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_shl_spec v g2)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val :
          u512Val v1.limbs = input.z_cap.val * input.m_steps.val * 2 ^ (2 * input.grid_shift.val) := by
        have h := ho1_spec; rw [hv_val, hg2_eq] at h; exact h
      obtain ⟨o2, ho2_call, ho2_spec⟩ := spec_imp_exists (u512_mul_u128_spec v1 input.c3_den)
      rw [ho2_call, bind_tc_ok] at hok
      cases o2 with
      | none => cases hok
      | some v2 =>
        dsimp only at hok
        have hv2_val : u512Val v2.limbs =
            input.c3_den.val * input.m_steps.val * input.z_cap.val * 2 ^ (2 * input.grid_shift.val) := by
          have h := ho2_spec; rw [hv1_val] at h; rw [h]; ring
        obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.z_prev)
        rw [hu1_call, bind_tc_ok] at hok
        obtain ⟨o3, ho3_call, ho3_spec⟩ := spec_imp_exists (u512_mul_u64_spec u1 input.m_steps)
        rw [ho3_call, bind_tc_ok] at hok
        cases o3 with
        | none => cases hok
        | some v3 =>
          dsimp only at hok
          have hv3_val : u512Val v3.limbs = input.z_prev.val * input.m_steps.val := by
            have h := ho3_spec; rw [hu1_val] at h; exact h
          obtain ⟨o4, ho4_call, ho4_spec⟩ := spec_imp_exists (u512_shl_spec v3 g2)
          rw [ho4_call, bind_tc_ok] at hok
          cases o4 with
          | none => cases hok
          | some v4 =>
            dsimp only at hok
            have hv4_val :
                u512Val v4.limbs =
                  input.z_prev.val * input.m_steps.val * 2 ^ (2 * input.grid_shift.val) := by
              have h := ho4_spec; rw [hv3_val, hg2_eq] at h; exact h
            obtain ⟨o5, ho5_call, ho5_spec⟩ := spec_imp_exists (u512_mul_u128_spec v4 input.c3_den)
            rw [ho5_call, bind_tc_ok] at hok
            cases o5 with
            | none => cases hok
            | some v5 =>
              dsimp only at hok
              have hv5_val : u512Val v5.limbs =
                  input.c3_den.val * input.m_steps.val * input.z_prev.val *
                    2 ^ (2 * input.grid_shift.val) := by
                have h := ho5_spec; rw [hv4_val] at h; rw [h]; ring
              obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec input.damping_2)
              rw [hu2_call, bind_tc_ok] at hok
              obtain ⟨o6, ho6_call, ho6_spec⟩ := spec_imp_exists (u512_mul_u128_spec u2 input.z_cap)
              rw [ho6_call, bind_tc_ok] at hok
              cases o6 with
              | none => cases hok
              | some v6 =>
                dsimp only at hok
                have hv6_val : u512Val v6.limbs = input.damping_2.val * input.z_cap.val := by
                  have h := ho6_spec; rw [hu2_val] at h; exact h
                obtain ⟨o7, ho7_call, ho7_spec⟩ := spec_imp_exists (u512_shl_spec v6 input.grid_shift)
                rw [ho7_call, bind_tc_ok] at hok
                cases o7 with
                | none => cases hok
                | some v7 =>
                  dsimp only at hok
                  have hv7_val :
                      u512Val v7.limbs =
                        input.damping_2.val * input.z_cap.val * 2 ^ input.grid_shift.val := by
                    have h := ho7_spec; rw [hv6_val] at h; exact h
                  obtain ⟨o8, ho8_call, ho8_spec⟩ :=
                    spec_imp_exists (u512_mul_u128_spec v7 input.c3_den)
                  rw [ho8_call, bind_tc_ok] at hok
                  cases o8 with
                  | none => cases hok
                  | some v8 =>
                    dsimp only at hok
                    have hv8_val : u512Val v8.limbs =
                        input.c3_den.val * input.damping_2.val * input.z_cap.val *
                          2 ^ input.grid_shift.val := by
                      have h := ho8_spec; rw [hv7_val] at h; rw [h]; ring
                    cases hgrow : hom_poly.kernel.sobolev_h2_growth input with
                    | fail e => rw [hgrow, bind_tc_fail] at hok; cases hok
                    | div => rw [hgrow, bind_tc_div] at hok; cases hok
                    | ok o9 =>
                      rw [hgrow, bind_tc_ok] at hok
                      cases o9 with
                      | none => cases hok
                      | some v9 =>
                        dsimp only at hok
                        have hv9_val := sobolev_h2_growth_sound input v9 hg hgrow
                        have hbal := check_continuous_cap_balance_sound_end_to_end v2 v5 v8 v9 hok
                        rw [hv2_val, hv5_val, hv8_val, hv9_val] at hbal
                        exact hbal

/-- Shared tail of `check_sobolev_barrier_substep` after the zero-cap guard. -/
private theorem sobolev_barrier_tail_sound
    (input : hom_poly.kernel.SobolevSubstepInput)
    (hok :
      (do
        let u ← hom_poly.kernel.u512_from_u128 input.s_cap
        let o ← hom_poly.kernel.u512_mul_u128 u input.s_cap
        match o with
        | none => ok hom_poly.kernel.HomStatus.WidthLimit
        | some v =>
          let u1 ← hom_poly.kernel.u512_from_u128 input.p_cap
          let o1 ← hom_poly.kernel.u512_mul_u128 u1 input.z_cap
          match o1 with
          | none => ok hom_poly.kernel.HomStatus.WidthLimit
          | some v1 =>
            let i ← hom_poly.kernel.u512_cmp v v1
            if i < 0#i8
            then ok hom_poly.kernel.HomStatus.BracketFailed
            else
              let l2_status ← hom_poly.kernel.check_sobolev_l2_balance input
              match l2_status with
              | hom_poly.kernel.HomStatus.Ok => hom_poly.kernel.check_sobolev_h2_balance input
              | hom_poly.kernel.HomStatus.InvalidDegree => ok hom_poly.kernel.HomStatus.InvalidDegree
              | hom_poly.kernel.HomStatus.InvalidWord => ok hom_poly.kernel.HomStatus.InvalidWord
              | hom_poly.kernel.HomStatus.InvalidScale => ok hom_poly.kernel.HomStatus.InvalidScale
              | hom_poly.kernel.HomStatus.WidthLimit => ok hom_poly.kernel.HomStatus.WidthLimit
              | hom_poly.kernel.HomStatus.SignFailed => ok hom_poly.kernel.HomStatus.SignFailed
              | hom_poly.kernel.HomStatus.EqualityFailed => ok hom_poly.kernel.HomStatus.EqualityFailed
              | hom_poly.kernel.HomStatus.BracketFailed => ok hom_poly.kernel.HomStatus.BracketFailed)
      = ok hom_poly.kernel.HomStatus.Ok) :
    input.p_cap.val * input.z_cap.val ≤ input.s_cap.val * input.s_cap.val ∧
    hom_poly.kernel.check_sobolev_l2_balance input = ok hom_poly.kernel.HomStatus.Ok ∧
    hom_poly.kernel.check_sobolev_h2_balance input = ok hom_poly.kernel.HomStatus.Ok := by
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec input.s_cap)
  rw [hu_call, bind_tc_ok] at hok
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u512_mul_u128_spec u input.s_cap)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = input.s_cap.val * input.s_cap.val := by
      have h := ho_spec; rw [hu_val] at h; exact h
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec input.p_cap)
    rw [hu1_call, bind_tc_ok] at hok
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (u512_mul_u128_spec u1 input.z_cap)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some v1 =>
      dsimp only at hok
      have hv1_val : u512Val v1.limbs = input.p_cap.val * input.z_cap.val := by
        have h := ho1_spec; rw [hu1_val] at h; exact h
      obtain ⟨cmp, hcmp_call, hcmp_spec⟩ := spec_imp_exists (u512_cmp_spec v v1)
      rw [hcmp_call, bind_tc_ok] at hok
      by_cases hlt : cmp < 0#i8
      · rw [if_pos hlt] at hok; cases hok
      · rw [if_neg hlt] at hok
        have hs_ge : input.p_cap.val * input.z_cap.val ≤ input.s_cap.val * input.s_cap.val := by
          have hge : u512Val v1.limbs ≤ u512Val v.limbs := by
            by_contra hnot
            push Not at hnot
            have hneg : cmp.val = -1 := hcmp_spec.1.mpr hnot
            apply hlt
            scalar_tac
          rw [hv_val, hv1_val] at hge
          exact hge
        cases hl2 : hom_poly.kernel.check_sobolev_l2_balance input with
        | fail e => rw [hl2, bind_tc_fail] at hok; cases hok
        | div => rw [hl2, bind_tc_div] at hok; cases hok
        | ok st =>
          rw [hl2, bind_tc_ok] at hok
          cases st with
          | Ok => exact ⟨hs_ge, rfl, hok⟩
          | InvalidDegree => cases hok
          | InvalidWord => cases hok
          | InvalidScale => cases hok
          | WidthLimit => cases hok
          | SignFailed => cases hok
          | EqualityFailed => cases hok
          | BracketFailed => cases hok

/-- End-to-end Rust-to-`ℚ` soundness theorem for
    `hom_poly.kernel.check_sobolev_barrier_substep`:
    whenever the extracted Rust verifier returns `HomStatus.Ok`, the input scale
    parameters are valid, the coupled `(P, Z, S)` caps are monotone and satisfy
    `P_cap * Z_cap ≤ S_cap^2` plus the non-Lipschitz `Z_cap = 0` guard, and BOTH
    the unscaled rational `L^2` and `H^2` continuous-time Nagumo / no-damping-credit
    barrier inequalities hold on `[0, 1/m]`. -/
theorem check_sobolev_barrier_substep_sound_end_to_end
    (input : hom_poly.kernel.SobolevSubstepInput)
    (hok : hom_poly.kernel.check_sobolev_barrier_substep input = ok hom_poly.kernel.HomStatus.Ok) :
    let G := input.grid_shift.val
    let scale : ℚ := (2 : ℚ) ^ G
    let m : ℚ := (input.m_steps.val : ℚ)
    let P_prev : ℚ := (input.p_prev.val : ℚ) / scale
    let Z_prev : ℚ := (input.z_prev.val : ℚ) / scale
    let P_cap : ℚ := (input.p_cap.val : ℚ) / scale
    let Z_cap : ℚ := (input.z_cap.val : ℚ) / scale
    let S_cap : ℚ := (input.s_cap.val : ℚ) / scale
    let s_v : ℚ := (input.s_v.val : ℚ) / scale
    let damp0 : ℚ := (input.damping_0.val : ℚ) / scale
    let damp2 : ℚ := (input.damping_2.val : ℚ) / scale
    let v2 : ℚ := (input.v2.val : ℚ) / scale
    let v3 : ℚ := (input.v3.val : ℚ) / scale
    let d0 : ℚ := (input.d0.val : ℚ) / scale
    let d2 : ℚ := (input.d2.val : ℚ) / scale
    let c3 : ℚ := (input.c3_num.val : ℚ) / (input.c3_den.val : ℚ)
    let G_h2 : ℚ := 3 * s_v * Z_cap + 3 * v2 * S_cap + v3 * P_cap + d2 + c3 * Z_cap ^ 3
    0 < input.m_steps.val ∧
    0 < input.c3_den.val ∧
    G ≤ 64 ∧
    P_prev ≤ P_cap ∧
    Z_prev ≤ Z_cap ∧
    P_cap * Z_cap ≤ S_cap ^ 2 ∧
    (input.z_cap.val = 0 → input.v2.val = 0 ∨ input.p_cap.val = 0) ∧
    ((s_v * P_cap + d0 ≤ damp0 * P_cap) ∨ (P_prev + (s_v * P_cap + d0) / m ≤ P_cap)) ∧
    ((G_h2 ≤ damp2 * Z_cap) ∨ (Z_prev + G_h2 / m ≤ Z_cap)) := by
  unfold hom_poly.kernel.check_sobolev_barrier_substep at hok
  by_cases hm0 : input.m_steps = 0#u64
  · rw [if_pos hm0] at hok; cases hok
  rw [if_neg hm0] at hok
  by_cases hc0 : input.c3_den = 0#u128
  · rw [if_pos hc0] at hok; cases hok
  rw [if_neg hc0] at hok
  by_cases hg : input.grid_shift > 64#u32
  · rw [if_pos hg] at hok; cases hok
  rw [if_neg hg] at hok
  by_cases hp : input.p_cap < input.p_prev
  · rw [if_pos hp] at hok; cases hok
  rw [if_neg hp] at hok
  by_cases hz : input.z_cap < input.z_prev
  · rw [if_pos hz] at hok; cases hok
  rw [if_neg hz] at hok
  have hm_pos : 0 < input.m_steps.val := by
    have : input.m_steps.val ≠ 0 := fun h => hm0 (UScalar.eq_of_val_eq h)
    omega
  have hc_pos : 0 < input.c3_den.val := by
    have : input.c3_den.val ≠ 0 := fun h => hc0 (UScalar.eq_of_val_eq h)
    omega
  have hg_le : input.grid_shift.val ≤ 64 := by scalar_tac
  have hp_le : input.p_prev.val ≤ input.p_cap.val := by scalar_tac
  have hz_le : input.z_prev.val ≤ input.z_cap.val := by scalar_tac
  have ⟨hzero_guard, hs_ge, hl2, hh2⟩ :
      (input.z_cap.val = 0 → input.v2.val = 0 ∨ input.p_cap.val = 0) ∧
      input.p_cap.val * input.z_cap.val ≤ input.s_cap.val * input.s_cap.val ∧
      hom_poly.kernel.check_sobolev_l2_balance input = ok hom_poly.kernel.HomStatus.Ok ∧
      hom_poly.kernel.check_sobolev_h2_balance input = ok hom_poly.kernel.HomStatus.Ok := by
    by_cases hz0 : input.z_cap = 0#u128
    · rw [if_pos hz0] at hok
      by_cases hv2 : input.v2 > 0#u128
      · rw [if_pos hv2] at hok
        by_cases hp0 : input.p_cap > 0#u128
        · rw [if_pos hp0] at hok; cases hok
        · rw [if_neg hp0] at hok
          have hp_eq0 : input.p_cap.val = 0 := by scalar_tac
          obtain ⟨hs, l2, h2⟩ := sobolev_barrier_tail_sound input hok
          exact ⟨fun _ => Or.inr hp_eq0, hs, l2, h2⟩
      · rw [if_neg hv2] at hok
        have hv2_eq0 : input.v2.val = 0 := by scalar_tac
        obtain ⟨hs, l2, h2⟩ := sobolev_barrier_tail_sound input hok
        exact ⟨fun _ => Or.inl hv2_eq0, hs, l2, h2⟩
    · rw [if_neg hz0] at hok
      have hz_ne : input.z_cap.val ≠ 0 := fun h => hz0 (UScalar.eq_of_val_eq h)
      obtain ⟨hs, l2, h2⟩ := sobolev_barrier_tail_sound input hok
      exact ⟨fun h => False.elim (hz_ne h), hs, l2, h2⟩
  have hl2_nat := check_sobolev_l2_balance_sound input hl2
  have hh2_nat := check_sobolev_h2_balance_sound input hg_le hh2
  dsimp only
  have hscale_pos : (0 : ℚ) < (2 : ℚ) ^ input.grid_shift.val := by positivity
  have hm_qpos : (0 : ℚ) < (input.m_steps.val : ℚ) := by exact_mod_cast hm_pos
  have hc_qpos : (0 : ℚ) < (input.c3_den.val : ℚ) := by exact_mod_cast hc_pos
  refine ⟨hm_pos, hc_pos, hg_le, ?_, ?_, ?_, hzero_guard, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hp_le) (le_of_lt hscale_pos)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hz_le) (le_of_lt hscale_pos)
  · have hs_q : ((input.p_cap.val : ℚ) * (input.z_cap.val : ℚ)) ≤
        (input.s_cap.val : ℚ) * (input.s_cap.val : ℚ) := by exact_mod_cast hs_ge
    have hsq_pos : (0 : ℚ) < ((2 : ℚ) ^ input.grid_shift.val) ^ 2 := by positivity
    rw [div_mul_div_comm, div_pow, ← sq]
    have : (input.s_cap.val : ℚ) ^ 2 = (input.s_cap.val : ℚ) * (input.s_cap.val : ℚ) := sq _
    rw [this]
    exact div_le_div_of_nonneg_right hs_q (le_of_lt hsq_pos)
  · rcases hl2_nat with hdamp | hstep
    · left
      have hq :
          (input.s_v.val : ℚ) * (input.p_cap.val : ℚ) +
            (input.d0.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val ≤
          (input.damping_0.val : ℚ) * (input.p_cap.val : ℚ) := by exact_mod_cast hdamp
      have hsq_pos : (0 : ℚ) < ((2 : ℚ) ^ input.grid_shift.val) ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hsq_pos)
      have hne : ((2 : ℚ) ^ input.grid_shift.val) ≠ 0 := ne_of_gt hscale_pos
      have hlhs :
          ((input.s_v.val : ℚ) * (input.p_cap.val : ℚ) +
            (input.d0.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val) /
            ((2 : ℚ) ^ input.grid_shift.val) ^ 2 =
          (input.s_v.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val *
            ((input.p_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
          (input.d0.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val := by
        field_simp [hne]
      have hrhs :
          ((input.damping_0.val : ℚ) * (input.p_cap.val : ℚ)) /
            ((2 : ℚ) ^ input.grid_shift.val) ^ 2 =
          (input.damping_0.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val *
            ((input.p_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) := by
        field_simp [hne]
      rw [← hlhs, ← hrhs]
      exact hdiv
    · right
      have hq :
          (input.m_steps.val : ℚ) * (input.p_prev.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val +
            ((input.s_v.val : ℚ) * (input.p_cap.val : ℚ) +
              (input.d0.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val) ≤
          (input.m_steps.val : ℚ) * (input.p_cap.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val := by
        exact_mod_cast hstep
      have hden_pos : (0 : ℚ) < (input.m_steps.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 2 := by
        positivity
      have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden_pos)
      have hne : ((2 : ℚ) ^ input.grid_shift.val) ≠ 0 := ne_of_gt hscale_pos
      have hm_ne : (input.m_steps.val : ℚ) ≠ 0 := ne_of_gt hm_qpos
      have hlhs :
          ((input.m_steps.val : ℚ) * (input.p_prev.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val +
            ((input.s_v.val : ℚ) * (input.p_cap.val : ℚ) +
              (input.d0.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val)) /
            ((input.m_steps.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 2) =
          (input.p_prev.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val +
            ((input.s_v.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val *
              ((input.p_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
              (input.d0.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) /
              (input.m_steps.val : ℚ) := by
        field_simp [hne, hm_ne]
      have hrhs :
          ((input.m_steps.val : ℚ) * (input.p_cap.val : ℚ) * (2 : ℚ) ^ input.grid_shift.val) /
            ((input.m_steps.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 2) =
          (input.p_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val := by
        field_simp [hne, hm_ne]
      rw [← hlhs, ← hrhs]
      exact hdiv
  · have hne : ((2 : ℚ) ^ input.grid_shift.val) ≠ 0 := ne_of_gt hscale_pos
    have hm_ne : (input.m_steps.val : ℚ) ≠ 0 := ne_of_gt hm_qpos
    have hc_ne : (input.c3_den.val : ℚ) ≠ 0 := ne_of_gt hc_qpos
    have hpow2 : ((2 : ℚ) ^ (2 * input.grid_shift.val)) = ((2 : ℚ) ^ input.grid_shift.val) ^ 2 := by
      rw [pow_mul']
    rcases hh2_nat with hdamp | hstep
    · left
      have hq :
          (input.c3_den.val : ℚ) *
            ((3 * (input.s_v.val : ℚ) * (input.z_cap.val : ℚ) +
              3 * (input.v2.val : ℚ) * (input.s_cap.val : ℚ) +
              (input.v3.val : ℚ) * (input.p_cap.val : ℚ)) * (2 : ℚ) ^ input.grid_shift.val +
             (input.d2.val : ℚ) * (2 : ℚ) ^ (2 * input.grid_shift.val)) +
          (input.c3_num.val : ℚ) * (input.z_cap.val : ℚ) ^ 3 ≤
          (input.c3_den.val : ℚ) * (input.damping_2.val : ℚ) * (input.z_cap.val : ℚ) *
            (2 : ℚ) ^ input.grid_shift.val := by
        exact_mod_cast hdamp
      rw [hpow2] at hq
      have hden_pos : (0 : ℚ) < (input.c3_den.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 3 := by
        positivity
      have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden_pos)
      have hlhs :
          ((input.c3_den.val : ℚ) *
            ((3 * (input.s_v.val : ℚ) * (input.z_cap.val : ℚ) +
              3 * (input.v2.val : ℚ) * (input.s_cap.val : ℚ) +
              (input.v3.val : ℚ) * (input.p_cap.val : ℚ)) * (2 : ℚ) ^ input.grid_shift.val +
             (input.d2.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 2) +
           (input.c3_num.val : ℚ) * (input.z_cap.val : ℚ) ^ 3) /
            ((input.c3_den.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 3) =
          3 * ((input.s_v.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) *
              ((input.z_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
            3 * ((input.v2.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) *
              ((input.s_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
            ((input.v3.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) *
              ((input.p_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
            (input.d2.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val +
            (input.c3_num.val : ℚ) / (input.c3_den.val : ℚ) *
              ((input.z_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) ^ 3 := by
        field_simp [hne, hc_ne]
      have hrhs :
          ((input.c3_den.val : ℚ) * (input.damping_2.val : ℚ) * (input.z_cap.val : ℚ) *
            (2 : ℚ) ^ input.grid_shift.val) /
            ((input.c3_den.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 3) =
          (input.damping_2.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val *
            ((input.z_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) := by
        field_simp [hne, hc_ne]
      rw [← hlhs, ← hrhs]
      exact hdiv
    · right
      have hq :
          (input.c3_den.val : ℚ) * (input.m_steps.val : ℚ) * (input.z_prev.val : ℚ) *
              (2 : ℚ) ^ (2 * input.grid_shift.val) +
            ((input.c3_den.val : ℚ) *
              ((3 * (input.s_v.val : ℚ) * (input.z_cap.val : ℚ) +
                3 * (input.v2.val : ℚ) * (input.s_cap.val : ℚ) +
                (input.v3.val : ℚ) * (input.p_cap.val : ℚ)) * (2 : ℚ) ^ input.grid_shift.val +
               (input.d2.val : ℚ) * (2 : ℚ) ^ (2 * input.grid_shift.val)) +
             (input.c3_num.val : ℚ) * (input.z_cap.val : ℚ) ^ 3) ≤
          (input.c3_den.val : ℚ) * (input.m_steps.val : ℚ) * (input.z_cap.val : ℚ) *
            (2 : ℚ) ^ (2 * input.grid_shift.val) := by
        exact_mod_cast hstep
      rw [hpow2] at hq
      have hden_pos :
          (0 : ℚ) < (input.c3_den.val : ℚ) * (input.m_steps.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 3 := by
        positivity
      have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden_pos)
      have hlhs :
          ((input.c3_den.val : ℚ) * (input.m_steps.val : ℚ) * (input.z_prev.val : ℚ) *
              ((2 : ℚ) ^ input.grid_shift.val) ^ 2 +
            ((input.c3_den.val : ℚ) *
              ((3 * (input.s_v.val : ℚ) * (input.z_cap.val : ℚ) +
                3 * (input.v2.val : ℚ) * (input.s_cap.val : ℚ) +
                (input.v3.val : ℚ) * (input.p_cap.val : ℚ)) * (2 : ℚ) ^ input.grid_shift.val +
               (input.d2.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 2) +
             (input.c3_num.val : ℚ) * (input.z_cap.val : ℚ) ^ 3)) /
            ((input.c3_den.val : ℚ) * (input.m_steps.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 3) =
          (input.z_prev.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val +
            (3 * ((input.s_v.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) *
                ((input.z_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
              3 * ((input.v2.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) *
                ((input.s_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
              ((input.v3.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) *
                ((input.p_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) +
              (input.d2.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val +
              (input.c3_num.val : ℚ) / (input.c3_den.val : ℚ) *
                ((input.z_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val) ^ 3) /
              (input.m_steps.val : ℚ) := by
        field_simp [hne, hm_ne, hc_ne]
      have hrhs :
          ((input.c3_den.val : ℚ) * (input.m_steps.val : ℚ) * (input.z_cap.val : ℚ) *
            ((2 : ℚ) ^ input.grid_shift.val) ^ 2) /
            ((input.c3_den.val : ℚ) * (input.m_steps.val : ℚ) * ((2 : ℚ) ^ input.grid_shift.val) ^ 3) =
          (input.z_cap.val : ℚ) / (2 : ℚ) ^ input.grid_shift.val := by
        field_simp [hne, hm_ne, hc_ne]
      rw [← hlhs, ← hrhs]
      exact hdiv

end Navier.HomPolyCapture.SobolevBarrierRefinement
