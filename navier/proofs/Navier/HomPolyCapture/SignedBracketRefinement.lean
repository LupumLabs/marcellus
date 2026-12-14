/-
  Navier.HomPolyCapture.SignedBracketRefinement

  End-to-end refinement of the Charon/Aeneas-extracted signed outward dyadic
  bracket verifier `hom_poly.kernel.check_signed_outward_dyadic_bracket` to exact
  rational enclosure and unit-ULP width bounds:
    floor_a / 2^F ≤ num / den ≤ ceil_b / 2^F  and  0 ≤ (ceil_b - floor_a) / 2^F ≤ 1 / 2^F.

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
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement

namespace Navier.HomPolyCapture.SignedBracketRefinement

private theorem i512Val_mul_nat (neg : Bool) (mag : Array U64 4#usize) (k : ℕ)
    (u : hom_poly.kernel.U512) (hu : u512Val u.limbs = mag4Val mag * k) :
    i512Val neg u = i256Val { negative := neg, limbs := mag } * (k : ℤ) := by
  unfold i512Val i256Val
  cases neg <;> simp [hu]

private theorem signed_bracket_tail_sound
    (num : hom_poly.kernel.I256) (den : Array U64 4#usize)
    (shift_f : U32) (floor_a ceil_b : hom_poly.kernel.I256)
    (hok :
      (do
        let o ← hom_poly.kernel.u256_shl_to_u512 num.limbs shift_f
        match o with
        | none => ok hom_poly.kernel.HomStatus.WidthLimit
        | some v =>
          let a ← hom_poly.kernel.mul_mag4_full floor_a.limbs den
          let a1 ← hom_poly.kernel.mul_mag4_full ceil_b.limbs den
          let i4 ← hom_poly.kernel.i512_cmp floor_a.negative { limbs := a } num.negative v
          if i4 > 0#i8
          then ok hom_poly.kernel.HomStatus.BracketFailed
          else
            let i5 ← hom_poly.kernel.i512_cmp num.negative v ceil_b.negative { limbs := a1 }
            if i5 > 0#i8
            then ok hom_poly.kernel.HomStatus.BracketFailed
            else
              let i6 ← hom_poly.kernel.i256_cmp floor_a ceil_b
              if i6 > 0#i8
              then ok hom_poly.kernel.HomStatus.BracketFailed
              else
                let o1 ← hom_poly.kernel.i256_sub ceil_b floor_a
                match o1 with
                | none => ok hom_poly.kernel.HomStatus.BracketFailed
                | some diff =>
                  let i7 ←
                    hom_poly.kernel.i256_cmp diff
                      {
                        negative := false,
                        limbs := (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64])
                      }
                  if i7 > 0#i8
                  then ok hom_poly.kernel.HomStatus.BracketFailed
                  else ok hom_poly.kernel.HomStatus.Ok)
      = ok hom_poly.kernel.HomStatus.Ok) :
    i256Val floor_a * (mag4Val den : ℤ) ≤ i256Val num * ((2 ^ shift_f.val : ℕ) : ℤ) ∧
    i256Val num * ((2 ^ shift_f.val : ℕ) : ℤ) ≤ i256Val ceil_b * (mag4Val den : ℤ) ∧
    i256Val floor_a ≤ i256Val ceil_b ∧
    i256Val ceil_b - i256Val floor_a ≤ 1 := by
  obtain ⟨o, ho_call, ho_spec⟩ := spec_imp_exists (u256_shl_to_u512_spec num.limbs shift_f)
  rw [ho_call, bind_tc_ok] at hok
  cases o with
  | none => cases hok
  | some v =>
    dsimp only at hok
    have hv_val : u512Val v.limbs = mag4Val num.limbs * 2 ^ shift_f.val := ho_spec
    obtain ⟨a, ha_call, ha_val⟩ := spec_imp_exists (mul_mag4_full_spec floor_a.limbs den)
    rw [ha_call, bind_tc_ok] at hok
    obtain ⟨a1, ha1_call, ha1_val⟩ := spec_imp_exists (mul_mag4_full_spec ceil_b.limbs den)
    rw [ha1_call, bind_tc_ok] at hok
    obtain ⟨c4, hc4_call, hc4_spec⟩ :=
      spec_imp_exists (i512_cmp_spec floor_a.negative { limbs := a } num.negative v)
    rw [hc4_call, bind_tc_ok] at hok
    by_cases hgt4 : c4 > 0#i8
    · rw [if_pos hgt4] at hok; cases hok
    rw [if_neg hgt4] at hok
    have hlo_i512 : i512Val floor_a.negative { limbs := a } ≤ i512Val num.negative v := by
      by_contra hnot
      push Not at hnot
      have hp : c4.val = 1 := hc4_spec.2.2.mpr hnot
      apply hgt4; scalar_tac
    obtain ⟨c5, hc5_call, hc5_spec⟩ :=
      spec_imp_exists (i512_cmp_spec num.negative v ceil_b.negative { limbs := a1 })
    rw [hc5_call, bind_tc_ok] at hok
    by_cases hgt5 : c5 > 0#i8
    · rw [if_pos hgt5] at hok; cases hok
    rw [if_neg hgt5] at hok
    have hhi_i512 : i512Val num.negative v ≤ i512Val ceil_b.negative { limbs := a1 } := by
      by_contra hnot
      push Not at hnot
      have hp : c5.val = 1 := hc5_spec.2.2.mpr hnot
      apply hgt5; scalar_tac
    obtain ⟨c6, hc6_call, hc6_spec⟩ := spec_imp_exists (i256_cmp_spec floor_a ceil_b)
    rw [hc6_call, bind_tc_ok] at hok
    by_cases hgt6 : c6 > 0#i8
    · rw [if_pos hgt6] at hok; cases hok
    rw [if_neg hgt6] at hok
    have hord : i256Val floor_a ≤ i256Val ceil_b := by
      by_contra hnot
      push Not at hnot
      have hp : c6.val = 1 := hc6_spec.2.2.mpr hnot
      apply hgt6; scalar_tac
    obtain ⟨o1, ho1_call, ho1_spec⟩ := spec_imp_exists (i256_sub_spec ceil_b floor_a)
    rw [ho1_call, bind_tc_ok] at hok
    cases o1 with
    | none => cases hok
    | some diff =>
      dsimp only at hok
      have hdiff_val : i256Val diff = i256Val ceil_b - i256Val floor_a := ho1_spec.2.2.2
      let one256 : hom_poly.kernel.I256 :=
        { negative := false, limbs := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64] }
      have hone_val : i256Val one256 = 1 := by
        unfold i256Val mag4Val one256
        simp [Array.make]
      obtain ⟨c7, hc7_call, hc7_spec⟩ := spec_imp_exists (i256_cmp_spec diff one256)
      rw [hc7_call, bind_tc_ok] at hok
      by_cases hgt7 : c7 > 0#i8
      · rw [if_pos hgt7] at hok; cases hok
      have hwidth : i256Val ceil_b - i256Val floor_a ≤ 1 := by
        rw [← hdiff_val, ← hone_val]
        by_contra hnot
        push Not at hnot
        have hp : c7.val = 1 := hc7_spec.2.2.mpr hnot
        apply hgt7; scalar_tac
      have hv_eq := i512Val_mul_nat num.negative num.limbs (2 ^ shift_f.val) v hv_val
      have ha_eq := i512Val_mul_nat floor_a.negative floor_a.limbs (mag4Val den) { limbs := a } ha_val
      have ha1_eq := i512Val_mul_nat ceil_b.negative ceil_b.limbs (mag4Val den) { limbs := a1 } ha1_val
      rw [ha_eq, hv_eq] at hlo_i512
      rw [hv_eq, ha1_eq] at hhi_i512
      exact ⟨hlo_i512, hhi_i512, hord, hwidth⟩

/-- End-to-end Rust-to-`ℚ` soundness theorem for
    `hom_poly.kernel.check_signed_outward_dyadic_bracket`:
    whenever the extracted Rust verifier returns `HomStatus.Ok`, all three `I256`
    inputs are canonical, `den > 0`, the signed rational `num / den` lies inside
    `[floor_a / 2^F, ceil_b / 2^F]`, and the bracket width satisfies
    `0 ≤ ceil_b / 2^F - floor_a / 2^F ≤ 1 / 2^F`. -/
theorem check_signed_outward_dyadic_bracket_sound_end_to_end
    (num : hom_poly.kernel.I256) (den : Array U64 4#usize)
    (shift_f : U32) (floor_a ceil_b : hom_poly.kernel.I256)
    (hok : hom_poly.kernel.check_signed_outward_dyadic_bracket num den shift_f floor_a ceil_b =
      ok hom_poly.kernel.HomStatus.Ok) :
    let F := shift_f.val
    let lo : ℚ := (i256Val floor_a : ℚ) / (2 : ℚ) ^ F
    let hi : ℚ := (i256Val ceil_b : ℚ) / (2 : ℚ) ^ F
    let q : ℚ := (i256Val num : ℚ) / (mag4Val den : ℚ)
    i256Canonical num ∧
    i256Canonical floor_a ∧
    i256Canonical ceil_b ∧
    0 < mag4Val den ∧
    lo ≤ q ∧
    q ≤ hi ∧
    0 ≤ hi - lo ∧
    hi - lo ≤ 1 / (2 : ℚ) ^ F := by
  unfold hom_poly.kernel.check_signed_outward_dyadic_bracket at hok
  obtain ⟨b, hb_call, hb_iff⟩ := spec_imp_exists (i256_is_canonical_spec num)
  rw [hb_call, bind_tc_ok] at hok
  cases b with
  | false => cases hok
  | true =>
    simp only [↓reduceIte] at hok
    have hcan_num : i256Canonical num := hb_iff.mp rfl
    obtain ⟨b1, hb1_call, hb1_iff⟩ := spec_imp_exists (i256_is_canonical_spec floor_a)
    rw [hb1_call, bind_tc_ok] at hok
    cases b1 with
    | false => cases hok
    | true =>
      simp only [↓reduceIte] at hok
      have hcan_fl : i256Canonical floor_a := hb1_iff.mp rfl
      obtain ⟨b2, hb2_call, hb2_iff⟩ := spec_imp_exists (i256_is_canonical_spec ceil_b)
      rw [hb2_call, bind_tc_ok] at hok
      cases b2 with
      | false => cases hok
      | true =>
        simp only [↓reduceIte] at hok
        have hcan_ce : i256Canonical ceil_b := hb2_iff.mp rfl
        have hlend : den.val.length = 4 := by have := den.property; scalar_tac
        have hmag_def :
            mag4Val den =
              (den.val[0]'(by omega)).val +
              (den.val[1]'(by omega)).val * 2 ^ 64 +
              (den.val[2]'(by omega)).val * 2 ^ 128 +
              (den.val[3]'(by omega)).val * 2 ^ 192 := by
          unfold mag4Val
          simp
        have ⟨hden_pos, hlo_z, hhi_z, hord_z, hwid_z⟩ :
            0 < mag4Val den ∧
            i256Val floor_a * (mag4Val den : ℤ) ≤ i256Val num * ((2 ^ shift_f.val : ℕ) : ℤ) ∧
            i256Val num * ((2 ^ shift_f.val : ℕ) : ℤ) ≤ i256Val ceil_b * (mag4Val den : ℤ) ∧
            i256Val floor_a ≤ i256Val ceil_b ∧
            i256Val ceil_b - i256Val floor_a ≤ 1 := by
          rw [array_index_usize_eq den 0#usize (by scalar_tac), bind_tc_ok] at hok
          by_cases hd0 : (den.val[(0#usize).val]'(by scalar_tac)) = 0#u64
          · rw [if_pos hd0] at hok
            rw [array_index_usize_eq den 1#usize (by scalar_tac), bind_tc_ok] at hok
            by_cases hd1 : (den.val[(1#usize).val]'(by scalar_tac)) = 0#u64
            · rw [if_pos hd1] at hok
              rw [array_index_usize_eq den 2#usize (by scalar_tac), bind_tc_ok] at hok
              by_cases hd2 : (den.val[(2#usize).val]'(by scalar_tac)) = 0#u64
              · rw [if_pos hd2] at hok
                rw [array_index_usize_eq den 3#usize (by scalar_tac), bind_tc_ok] at hok
                by_cases hd3 : (den.val[(3#usize).val]'(by scalar_tac)) = 0#u64
                · rw [if_pos hd3] at hok; cases hok
                · rw [if_neg hd3] at hok
                  have hne3 : (den.val[3]'(by omega)).val ≠ 0 :=
                    fun h => hd3 (UScalar.eq_of_val_eq (by simpa using h))
                  have hpos : 0 < mag4Val den := by
                    rw [hmag_def]; positivity
                  obtain ⟨h1, h2, h3, h4⟩ := signed_bracket_tail_sound num den shift_f floor_a ceil_b hok
                  exact ⟨hpos, h1, h2, h3, h4⟩
              · rw [if_neg hd2] at hok
                have hne2 : (den.val[2]'(by omega)).val ≠ 0 :=
                  fun h => hd2 (UScalar.eq_of_val_eq (by simpa using h))
                have hpos : 0 < mag4Val den := by
                  rw [hmag_def]; positivity
                obtain ⟨h1, h2, h3, h4⟩ := signed_bracket_tail_sound num den shift_f floor_a ceil_b hok
                exact ⟨hpos, h1, h2, h3, h4⟩
            · rw [if_neg hd1] at hok
              have hne1 : (den.val[1]'(by omega)).val ≠ 0 :=
                fun h => hd1 (UScalar.eq_of_val_eq (by simpa using h))
              have hpos : 0 < mag4Val den := by
                rw [hmag_def]; positivity
              obtain ⟨h1, h2, h3, h4⟩ := signed_bracket_tail_sound num den shift_f floor_a ceil_b hok
              exact ⟨hpos, h1, h2, h3, h4⟩
          · rw [if_neg hd0] at hok
            have hne0 : (den.val[0]'(by omega)).val ≠ 0 :=
              fun h => hd0 (UScalar.eq_of_val_eq (by simpa using h))
            have hpos : 0 < mag4Val den := by
              rw [hmag_def]; omega
            obtain ⟨h1, h2, h3, h4⟩ := signed_bracket_tail_sound num den shift_f floor_a ceil_b hok
            exact ⟨hpos, h1, h2, h3, h4⟩
        dsimp only
        have hden_qpos : (0 : ℚ) < (mag4Val den : ℚ) := by exact_mod_cast hden_pos
        have hpow_qpos : (0 : ℚ) < (2 : ℚ) ^ shift_f.val := by positivity
        have hprod_qpos : (0 : ℚ) < (mag4Val den : ℚ) * (2 : ℚ) ^ shift_f.val := by positivity
        have hden_ne : (mag4Val den : ℚ) ≠ 0 := ne_of_gt hden_qpos
        have hpow_ne : (2 : ℚ) ^ shift_f.val ≠ 0 := ne_of_gt hpow_qpos
        refine ⟨hcan_num, hcan_fl, hcan_ce, hden_pos, ?_, ?_, ?_, ?_⟩
        · have hq : (i256Val floor_a : ℚ) * (mag4Val den : ℚ) ≤
              (i256Val num : ℚ) * (2 : ℚ) ^ shift_f.val := by exact_mod_cast hlo_z
          have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hprod_qpos)
          have hl : ((i256Val floor_a : ℚ) * (mag4Val den : ℚ)) /
              ((mag4Val den : ℚ) * (2 : ℚ) ^ shift_f.val) =
              (i256Val floor_a : ℚ) / (2 : ℚ) ^ shift_f.val := by field_simp [hden_ne, hpow_ne]
          have hr : ((i256Val num : ℚ) * (2 : ℚ) ^ shift_f.val) /
              ((mag4Val den : ℚ) * (2 : ℚ) ^ shift_f.val) =
              (i256Val num : ℚ) / (mag4Val den : ℚ) := by field_simp [hden_ne, hpow_ne]
          rw [← hl, ← hr]; exact hdiv
        · have hq : (i256Val num : ℚ) * (2 : ℚ) ^ shift_f.val ≤
              (i256Val ceil_b : ℚ) * (mag4Val den : ℚ) := by exact_mod_cast hhi_z
          have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hprod_qpos)
          have hl : ((i256Val num : ℚ) * (2 : ℚ) ^ shift_f.val) /
              ((mag4Val den : ℚ) * (2 : ℚ) ^ shift_f.val) =
              (i256Val num : ℚ) / (mag4Val den : ℚ) := by field_simp [hden_ne, hpow_ne]
          have hr : ((i256Val ceil_b : ℚ) * (mag4Val den : ℚ)) /
              ((mag4Val den : ℚ) * (2 : ℚ) ^ shift_f.val) =
              (i256Val ceil_b : ℚ) / (2 : ℚ) ^ shift_f.val := by field_simp [hden_ne, hpow_ne]
          rw [← hl, ← hr]; exact hdiv
        · have hq : (i256Val floor_a : ℚ) ≤ (i256Val ceil_b : ℚ) := by exact_mod_cast hord_z
          rw [← sub_div]
          exact div_nonneg (sub_nonneg.mpr hq) (le_of_lt hpow_qpos)
        · have hq : (i256Val ceil_b : ℚ) - (i256Val floor_a : ℚ) ≤ 1 := by exact_mod_cast hwid_z
          rw [← sub_div]
          exact div_le_div_of_nonneg_right hq (le_of_lt hpow_qpos)

end Navier.HomPolyCapture.SignedBracketRefinement
