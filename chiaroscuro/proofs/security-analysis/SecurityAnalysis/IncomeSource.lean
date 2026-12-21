/-
  Machine-checked proofs of Ch. 41 source-of-income decomposition and high-cost
  vs. low-cost operating-margin leverage (Graham and Dodd, Security Analysis,
  Ch. 41, pp. 524-531: Copper Companies A/B/C cost-interest equivalence,
  Northern Pipe Line 1923-1925, Lackawanna Securities 1931, and Tobacco
  Products Corp. 1931).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.LeaseCoverage
import SecurityAnalysis.DebtDiscount

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.lease_coverage
open SecurityAnalysis.Generated.debt_discount
open SecurityAnalysis.Generated.income_source

namespace SecurityAnalysis

private theorem is_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem is_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem is_u128_div_wp (a b : Std.U128) (hb : b.val ≠ 0) :
    (a / b) ⦃ q => q.val = a.val / b.val ⦄ := by
  obtain ⟨q, hq_eq, hq_val⟩ := UScalar.div_spec (x := a) (y := b) hb
  rw [hq_eq, WP.spec_ok]
  exact hq_val

private theorem is_signedMagQ_of_i128 (x : Std.I128) :
    signedMagQ x.val.natAbs (decide (x < 0#i128)) = (x.val : ℚ) := by
  by_cases hlt : x < 0#i128
  · have hx_neg : x.val < 0 := by scalar_tac
    have hdec : decide (x < 0#i128) = true := decide_eq_true hlt
    rw [hdec]; unfold signedMagQ; simp only [↓reduceIte]
    have hnat : (x.val.natAbs : Int) = -x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = -(x.val : ℚ) := by rw [hnat]; push_cast; rfl
    rw [Int.cast_natCast] at hq; linarith
  · have hx_nn : 0 ≤ x.val := by scalar_tac
    have hdec : decide (x < 0#i128) = false := decide_eq_false hlt
    rw [hdec]; unfold signedMagQ; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnat : (x.val.natAbs : Int) = x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = (x.val : ℚ) := by rw [hnat]
    simpa [Int.cast_natCast] using hq

private theorem is_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have h2 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast hcross

private theorem optional_ratio_i128_spec (num : Std.I128) (den : Std.U128) :
    optional_ratio_i128 num den ⦃ res =>
      match res with
      | core.result.Result.Err e => e = IncomeSourceKernelError.Overflow
      | core.result.Result.Ok opt =>
          match opt with
          | none => den.val = 0
          | some r =>
              0 < den.val ∧ 0 < r.den.val ∧
              Nat.Coprime r.num.val.natAbs r.den.val ∧
              ratVal r = (num.val : ℚ) / (den.val : ℚ) ⦄ := by
  unfold optional_ratio_i128
  by_cases hd0 : den = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
    scalar_tac
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < den.val := by by_contra hle; exact hd0 (by scalar_tac)
    step as ⟨r, hr⟩
    cases r with
    | Err _ => simp only [WP.spec_ok]
    | Ok r1 =>
      dsimp only at hr
      simp only [WP.spec_ok]
      rcases hr with ⟨_, hrd_pos, _, hcop, hrat⟩
      exact ⟨hd_pos, hrd_pos, hcop, hrat⟩

private theorem compute_shifted_earnings_change_pct_spec
    (mult : RationalU128) (shift_num : Std.I128) (shift_den : Std.U128)
    (hmd : 0 < mult.den.val) (hsd : 0 < shift_den.val) :
    compute_shifted_earnings_change_pct mult shift_num shift_den ⦃ res =>
      match res with
      | core.result.Result.Err e => e = IncomeSourceKernelError.Overflow
      | core.result.Result.Ok out =>
          0 < out.den.val ∧ Nat.Coprime out.num.val.natAbs out.den.val ∧
          ratVal out = ratU128Q mult * ((shift_num.val : ℚ) / (shift_den.val : ℚ)) ⦄ := by
  unfold compute_shifted_earnings_change_pct
  by_cases hs0 : shift_num = 0#i128
  · simp only [hs0, ↓reduceIte, WP.spec_ok]
    have hsv : shift_num.val = 0 := by scalar_tac
    refine ⟨by decide, by decide, ?_⟩
    simp [ratVal]
  · simp only [hs0, ↓reduceIte]
    have hsv_ne : shift_num.val ≠ 0 := by intro h; exact hs0 (by scalar_tac)
    by_cases hm0 : mult.num = 0#u128
    · simp only [hm0, ↓reduceIte, WP.spec_ok]
      have hmv : mult.num.val = 0 := by scalar_tac
      refine ⟨by decide, by decide, ?_⟩
      simp [ratVal, ratU128Q, hmv]
    · simp only [hm0, ↓reduceIte]
      step as ⟨shift_mag, hsm⟩
      step as ⟨r, hr⟩
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok prod_u =>
        dsimp only at hr
        rcases hr with ⟨_, _, _, hpd_pos, hpcop, hp_eq⟩
        have hsm_pos : (shift_mag.val : ℚ) ≠ 0 := by
          have : 0 < shift_mag.val := by omega
          exact_mod_cast (Nat.ne_of_gt this)
        have hsd_q : (shift_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hsd)
        have hp_rat : ratU128Q prod_u = ratU128Q mult * ((shift_mag.val : ℚ) / (shift_den.val : ℚ)) := by
          rw [hp_eq]
          unfold ratU128Q
          field_simp [hsm_pos, hsd_q]
        by_cases hneg : shift_num < 0#i128
        · have hs_neg : shift_num.val < 0 := by scalar_tac
          simp only [hneg, ↓reduceIte]
          step as ⟨o, ho⟩
          cases o with
          | none => simp only [WP.spec_ok]
          | some neg =>
            dsimp only at ho
            simp only [WP.spec_ok]
            have hneg_val : neg.val = -(prod_u.num.val : Int) := ho
            have habs : neg.val.natAbs = prod_u.num.val := by omega
            refine ⟨hpd_pos, by rw [habs]; exact hpcop, ?_⟩
            have hsm_q : (shift_mag.val : ℚ) = -(shift_num.val : ℚ) := by
              have hnat : (shift_num.val.natAbs : Int) = -shift_num.val := by omega
              have hq : ((shift_num.val.natAbs : Int) : ℚ) = -(shift_num.val : ℚ) := by
                rw [hnat]; push_cast; rfl
              rw [hsm]; simpa [Int.cast_natCast] using hq
            unfold ratVal
            rw [hneg_val]
            push_cast
            have hdiv : -((prod_u.num.val : ℚ)) / (prod_u.den.val : ℚ) = -ratU128Q prod_u := by
              unfold ratU128Q; ring
            rw [hdiv, hp_rat, hsm_q]
            ring
        · have hs_nn : 0 ≤ shift_num.val := by scalar_tac
          simp only [hneg, ↓reduceIte]
          step as ⟨o, ho⟩
          cases o with
          | none => simp only [WP.spec_ok]
          | some pos =>
            dsimp only at ho
            simp only [WP.spec_ok]
            have hpos_val : pos.val = (prod_u.num.val : Int) := ho.1
            have habs : pos.val.natAbs = prod_u.num.val := by omega
            refine ⟨hpd_pos, by rw [habs]; exact hpcop, ?_⟩
            have hsm_q : (shift_mag.val : ℚ) = (shift_num.val : ℚ) := by
              have hnat : (shift_num.val.natAbs : Int) = shift_num.val := by omega
              have hq : ((shift_num.val.natAbs : Int) : ℚ) = (shift_num.val : ℚ) := by rw [hnat]
              rw [hsm]; simpa [Int.cast_natCast] using hq
            unfold ratVal
            rw [hpos_val]
            push_cast
            change ratU128Q prod_u = _
            rw [hp_rat, hsm_q]

private theorem compute_price_leverage_fields_spec
    (operating_revenue : Std.U128) (common_operating_earnings : Std.I128)
    (shift_num : Std.I128) (shift_den : Std.U128) (hsd : 0 < shift_den.val) :
    compute_price_leverage_fields operating_revenue common_operating_earnings shift_num shift_den ⦃ res =>
      match res with
      | core.result.Result.Err e => e = IncomeSourceKernelError.Overflow
      | core.result.Result.Ok pair =>
          (common_operating_earnings.val ≤ 0 → pair.1 = none ∧ pair.2 = none) ∧
          (0 < common_operating_earnings.val →
            ∃ mult pct, pair.1 = some mult ∧ pair.2 = some pct ∧
              0 < mult.den.val ∧ Nat.Coprime mult.num.val mult.den.val ∧
              ratU128Q mult = (operating_revenue.val : ℚ) / (common_operating_earnings.val : ℚ) ∧
              0 < pct.den.val ∧ Nat.Coprime pct.num.val.natAbs pct.den.val ∧
              ratVal pct = ratU128Q mult * ((shift_num.val : ℚ) / (shift_den.val : ℚ))) ⦄ := by
  unfold compute_price_leverage_fields
  by_cases hle : common_operating_earnings <= 0#i128
  · have hcoe_le : common_operating_earnings.val ≤ 0 := by scalar_tac
    simp only [hle, ↓reduceIte, WP.spec_ok]
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun hpos => by omega⟩
  · have hcoe_pos : 0 < common_operating_earnings.val := by scalar_tac
    simp only [hle, ↓reduceIte]
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some coe_u =>
      dsimp only at ho
      have hcoe_u_eq : (coe_u.val : Int) = common_operating_earnings.val := ho.1
      have hcoe_u_pos : 0 < coe_u.val := by omega
      step as ⟨r, hr⟩
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok mult =>
        dsimp only at hr
        rcases hr with ⟨_, hmd_pos, hmcross, hmcop⟩
        apply is_bind_wp (compute_shifted_earnings_change_pct_spec mult shift_num shift_den hmd_pos hsd)
        intro r1 hr1
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok]
          exact hr1
        | Ok pct =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, WP.spec_ok]
          dsimp only at hr1
          rcases hr1 with ⟨hpd_pos, hpcop, hp_eq⟩
          refine ⟨fun h => by omega, fun _ => ?_⟩
          refine ⟨mult, pct, rfl, rfl, hmd_pos, hmcop, ?_, hpd_pos, hpcop, hp_eq⟩
          have hq_u : (coe_u.val : ℚ) = (common_operating_earnings.val : ℚ) := by
            exact_mod_cast hcoe_u_eq
          rw [← hq_u]
          exact is_ratU128Q_of_reduce mult operating_revenue.val coe_u.val hmd_pos hcoe_u_pos hmcross

private theorem compute_earnings_share_fields_spec
    (common_operating_earnings passive_investment_income total_common_earnings : Std.I128) :
    compute_earnings_share_fields common_operating_earnings passive_investment_income total_common_earnings ⦃ res =>
      match res with
      | core.result.Result.Err e => e = IncomeSourceKernelError.Overflow
      | core.result.Result.Ok pair =>
          (total_common_earnings.val ≤ 0 → pair.1 = none ∧ pair.2 = none) ∧
          (0 < total_common_earnings.val →
            ∃ op_sh pas_sh, pair.1 = some op_sh ∧ pair.2 = some pas_sh ∧
              0 < op_sh.den.val ∧ Nat.Coprime op_sh.num.val.natAbs op_sh.den.val ∧
              ratVal op_sh = (common_operating_earnings.val : ℚ) / (total_common_earnings.val : ℚ) ∧
              0 < pas_sh.den.val ∧ Nat.Coprime pas_sh.num.val.natAbs pas_sh.den.val ∧
              ratVal pas_sh = (passive_investment_income.val : ℚ) / (total_common_earnings.val : ℚ)) ⦄ := by
  unfold compute_earnings_share_fields
  by_cases hle : total_common_earnings <= 0#i128
  · have htce_le : total_common_earnings.val ≤ 0 := by scalar_tac
    simp only [hle, ↓reduceIte, WP.spec_ok]
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun hpos => by omega⟩
  · have htce_pos : 0 < total_common_earnings.val := by scalar_tac
    simp only [hle, ↓reduceIte]
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some tce_u =>
      dsimp only at ho
      have htce_u_eq : (tce_u.val : Int) = total_common_earnings.val := ho.1
      have htce_u_pos : 0 < tce_u.val := by omega
      have hq_tce : (tce_u.val : ℚ) = (total_common_earnings.val : ℚ) := by
        exact_mod_cast htce_u_eq
      step as ⟨r, hr⟩
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok op_sh =>
        dsimp only at hr
        rcases hr with ⟨_, hopd_pos, _, hopcop, hoprat⟩
        step as ⟨r1, hr1⟩
        cases r1 with
        | Err _ => simp only [WP.spec_ok]
        | Ok pas_sh =>
          dsimp only at hr1
          rcases hr1 with ⟨_, hpasd_pos, _, hpascop, hpasrat⟩
          simp only [WP.spec_ok]
          refine ⟨fun h => by omega, fun _ => ?_⟩
          refine ⟨op_sh, pas_sh, rfl, rfl, hopd_pos, hopcop, ?_, hpasd_pos, hpascop, ?_⟩
          · rw [hoprat, hq_tce]
          · rw [hpasrat, hq_tce]

private theorem combine_i128_and_scaled_u128_ratio_spec
    (lhs : Std.I128) (base : Std.U128) (scale_num : Std.I128) (scale_den : Std.U128) :
    combine_i128_and_scaled_u128_ratio lhs base scale_num scale_den ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < scale_den.val ∧ 0 < r.den.val ∧
          Nat.Coprime r.num.val.natAbs r.den.val ∧
          ratVal r = (lhs.val : ℚ) + (base.val : ℚ) * ((scale_num.val : ℚ) / (scale_den.val : ℚ)) ⦄ := by
  unfold combine_i128_and_scaled_u128_ratio
  by_cases hsd0 : scale_den = 0#u128
  · simp only [hsd0, ↓reduceIte, WP.spec_ok]
  · simp only [hsd0, ↓reduceIte]
    have hsd_pos : 0 < scale_den.val := by by_contra hle; exact hsd0 (by scalar_tac)
    step as ⟨shift_mag, hsm⟩
    by_cases hb0 : base = 0#u128
    · have hbv : base.val = 0 := by scalar_tac
      simp only [hb0, ↓reduceIte]
      step as ⟨i, hi⟩
      apply is_mono_wp (combine_wide_int_and_ratio_spec i (decide (lhs < 0#i128)) 0#u128 false 1#u128)
      intro opt hopt
      cases opt with
      | none => trivial
      | some r =>
        rcases hopt with ⟨_, hrd_pos, hcop, hr_eq⟩
        refine ⟨hsd_pos, hrd_pos, hcop, ?_⟩
        rw [hr_eq, hi, is_signedMagQ_of_i128]
        simp [signedMagQ]
    · simp only [hb0, ↓reduceIte]
      have hb_pos : 0 < base.val := by by_contra hle; exact hb0 (by scalar_tac)
      by_cases hsm0 : shift_mag = 0#u128
      · have hsnv : scale_num.val = 0 := by
          have : shift_mag.val = 0 := by scalar_tac
          omega
        simp only [hsm0, ↓reduceIte]
        step as ⟨i, hi⟩
        apply is_mono_wp (combine_wide_int_and_ratio_spec i (decide (lhs < 0#i128)) 0#u128 false 1#u128)
        intro opt hopt
        cases opt with
        | none => trivial
        | some r =>
          rcases hopt with ⟨_, hrd_pos, hcop, hr_eq⟩
          refine ⟨hsd_pos, hrd_pos, hcop, ?_⟩
          rw [hr_eq, hi, is_signedMagQ_of_i128]
          simp [signedMagQ, hsnv]
      · simp only [hsm0, ↓reduceIte]
        have hsm_pos : 0 < shift_mag.val := by by_contra hle; exact hsm0 (by scalar_tac)
        step as ⟨g1, hg1⟩
        have hg1_pos : 0 < g1.val := by
          rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hsd_pos
        have hg1_ne : g1.val ≠ 0 := Nat.ne_of_gt hg1_pos
        apply is_bind_wp (is_u128_div_wp shift_mag g1 hg1_ne)
        intro sm hsm_div
        apply is_bind_wp (is_u128_div_wp scale_den g1 hg1_ne)
        intro sd1 hsd1_div
        have hg1_dvd_sm : g1.val ∣ shift_mag.val := by rw [hg1]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_sd : g1.val ∣ scale_den.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
        have hsm_mul : sm.val * g1.val = shift_mag.val := by
          rw [hsm_div]; exact Nat.div_mul_cancel hg1_dvd_sm
        have hsd1_mul : sd1.val * g1.val = scale_den.val := by
          rw [hsd1_div]; exact Nat.div_mul_cancel hg1_dvd_sd
        have hsd1_pos : 0 < sd1.val := by
          by_contra hle
          have h0 : sd1.val = 0 := by omega
          rw [h0, zero_mul] at hsd1_mul; omega
        step as ⟨g2, hg2⟩
        have hg2_pos : 0 < g2.val := by
          rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hsd1_pos
        have hg2_ne : g2.val ≠ 0 := Nat.ne_of_gt hg2_pos
        apply is_bind_wp (is_u128_div_wp base g2 hg2_ne)
        intro b2 hb2_div
        apply is_bind_wp (is_u128_div_wp sd1 g2 hg2_ne)
        intro sd2 hsd2_div
        have hg2_dvd_b : g2.val ∣ base.val := by rw [hg2]; exact Nat.gcd_dvd_left _ _
        have hg2_dvd_sd1 : g2.val ∣ sd1.val := by rw [hg2]; exact Nat.gcd_dvd_right _ _
        have hb2_mul : b2.val * g2.val = base.val := by
          rw [hb2_div]; exact Nat.div_mul_cancel hg2_dvd_b
        have hsd2_mul : sd2.val * g2.val = sd1.val := by
          rw [hsd2_div]; exact Nat.div_mul_cancel hg2_dvd_sd1
        have hsd2_pos : 0 < sd2.val := by
          by_contra hle
          have h0 : sd2.val = 0 := by omega
          rw [h0, zero_mul] at hsd2_mul; omega
        have hsd2_q_ne : (sd2.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hsd2_pos)
        have hsd_q_ne : (scale_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hsd_pos)
        have hg1_q_ne : (g1.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg1_pos)
        have hg2_q_ne : (g2.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg2_pos)
        have hfrac_mag :
            ((b2.val : ℚ) * (sm.val : ℚ)) / (sd2.val : ℚ) =
              (base.val : ℚ) * ((shift_mag.val : ℚ) / (scale_den.val : ℚ)) := by
          have hb2q : (b2.val : ℚ) * (g2.val : ℚ) = (base.val : ℚ) := by exact_mod_cast hb2_mul
          have hsmq : (sm.val : ℚ) * (g1.val : ℚ) = (shift_mag.val : ℚ) := by exact_mod_cast hsm_mul
          have hsdq : (sd2.val : ℚ) * (g2.val : ℚ) * (g1.val : ℚ) = (scale_den.val : ℚ) := by
            have h1 : (sd2.val : ℚ) * (g2.val : ℚ) = (sd1.val : ℚ) := by exact_mod_cast hsd2_mul
            have h2 : (sd1.val : ℚ) * (g1.val : ℚ) = (scale_den.val : ℚ) := by exact_mod_cast hsd1_mul
            rw [h1, h2]
          rw [← hb2q, ← hsmq, ← hsdq]
          field_simp [hsd2_q_ne, hg1_q_ne, hg2_q_ne]
        step as ⟨lhs_mag, hlm⟩
        step as ⟨lhs_wide, hlw⟩
        step as ⟨rhs_wide, hrw⟩
        have hlw_q : (u256Val lhs_wide : ℚ) = (lhs_mag.val : ℚ) * (sd2.val : ℚ) := by
          exact_mod_cast hlw
        have hrw_q : (u256Val rhs_wide : ℚ) = (b2.val : ℚ) * (sm.val : ℚ) := by
          exact_mod_cast hrw
        have hlm_q : signedMagQ lhs_mag.val (decide (lhs < 0#i128)) = (lhs.val : ℚ) := by
          rw [hlm]; exact is_signedMagQ_of_i128 lhs
        have hsm_signed_q : signedMagQ shift_mag.val (decide (scale_num < 0#i128)) = (scale_num.val : ℚ) := by
          rw [hsm]; exact is_signedMagQ_of_i128 scale_num
        split
        · rename_i hsame
          split
          · simp only [WP.spec_ok]
          · rename_i hlhi
            have hlhi0 : lhs_wide.hi.val = 0 := by scalar_tac
            split
            · simp only [WP.spec_ok]
            · rename_i hrhi
              have hrhi0 : rhs_wide.hi.val = 0 := by scalar_tac
              step as ⟨o, ho⟩
              cases o with
              | none => simp only [WP.spec_ok]
              | some sum =>
                dsimp only at ho
                apply is_mono_wp (combine_wide_int_and_ratio_spec 0#u128 false sum (decide (lhs < 0#i128)) sd2)
                intro opt hopt
                cases opt with
                | none => trivial
                | some r =>
                  rcases hopt with ⟨_, hrd_pos, hcop, hr_eq⟩
                  refine ⟨hsd_pos, hrd_pos, hcop, ?_⟩
                  have hlw_lo : (lhs_wide.lo.val : ℚ) = (lhs_mag.val : ℚ) * (sd2.val : ℚ) := by
                    have h1 : u256Val lhs_wide = lhs_wide.lo.val := by simp [u256Val, hlhi0]
                    rw [← h1]; exact hlw_q
                  have hrw_lo : (rhs_wide.lo.val : ℚ) = (b2.val : ℚ) * (sm.val : ℚ) := by
                    have h1 : u256Val rhs_wide = rhs_wide.lo.val := by simp [u256Val, hrhi0]
                    rw [← h1]; exact hrw_q
                  have hsum_q : (sum.val : ℚ) = (lhs_wide.lo.val : ℚ) + (rhs_wide.lo.val : ℚ) := by
                    exact_mod_cast ho.2.1
                  rw [hr_eq]
                  have h0z : signedMagQ (0#u128 : Std.U128).val false = 0 := by simp [signedMagQ]
                  rw [h0z, zero_add]
                  have hsame_dec : decide (lhs < 0#i128) = decide (scale_num < 0#i128) := by
                    simpa using hsame
                  cases hdec : decide (lhs < 0#i128)
                  · have hdec2 : decide (scale_num < 0#i128) = false := by rw [← hsame_dec, hdec]
                    rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q
                    simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte] at hlm_q hsm_signed_q ⊢
                    rw [hsum_q, hlw_lo, hrw_lo, add_div, mul_div_cancel_right₀ _ hsd2_q_ne,
                        hfrac_mag, hlm_q, hsm_signed_q]
                  · have hdec2 : decide (scale_num < 0#i128) = true := by rw [← hsame_dec, hdec]
                    rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q
                    simp only [signedMagQ, ↓reduceIte] at hlm_q hsm_signed_q ⊢
                    have hlhs_eq : (lhs_mag.val : ℚ) = -(lhs.val : ℚ) := by linarith
                    have hsm_eq : (shift_mag.val : ℚ) = -(scale_num.val : ℚ) := by linarith
                    rw [hsum_q, hlw_lo, hrw_lo, neg_add, add_div, neg_div, neg_div,
                        mul_div_cancel_right₀ _ hsd2_q_ne, hfrac_mag, hlhs_eq, hsm_eq]
                    ring
        · rename_i hdiff_sign
          have hsame : ¬ (decide (lhs < 0#i128) = decide (scale_num < 0#i128)) := by
            intro heq; exact hdiff_sign (by simpa using heq)
          step as ⟨ro, hro_lt, hro_eq, hro_gt⟩
          cases ro with
          | Equal =>
            have heq : u256Val lhs_wide = u256Val rhs_wide := hro_eq.mp rfl
            clear hro_lt hro_eq hro_gt
            simp only [WP.spec_ok]
            refine ⟨hsd_pos, by decide, by decide, ?_⟩
            have heq_q : (u256Val lhs_wide : ℚ) = (u256Val rhs_wide : ℚ) := by exact_mod_cast heq
            rw [hlw_q, hrw_q] at heq_q
            have hbase_eq : (lhs_mag.val : ℚ) = (base.val : ℚ) * ((shift_mag.val : ℚ) / (scale_den.val : ℚ)) := by
              rw [← hfrac_mag]
              exact (eq_div_iff hsd2_q_ne).mpr heq_q
            unfold ratVal
            have h0z : ((0#i128 : Std.I128).val : ℚ) = 0 := by norm_num
            rw [h0z, zero_div]
            cases hdec : decide (lhs < 0#i128)
            · have hdec2 : decide (scale_num < 0#i128) = true := by
                cases h2 : decide (scale_num < 0#i128)
                · exfalso; exact hsame (by rw [hdec, h2])
                · rfl
              rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q
              simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte] at hlm_q hsm_signed_q
              have hsm_eq : (shift_mag.val : ℚ) = -(scale_num.val : ℚ) := by linarith
              rw [← hlm_q, hbase_eq, hsm_eq]; ring
            · have hdec2 : decide (scale_num < 0#i128) = false := by
                cases h2 : decide (scale_num < 0#i128)
                · rfl
                · exfalso; exact hsame (by rw [hdec, h2])
              rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q
              simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte] at hlm_q hsm_signed_q
              have hlhs_eq : (lhs_mag.val : ℚ) = -(lhs.val : ℚ) := by linarith
              rw [← hsm_signed_q]
              linarith
          | Less =>
            have hlt : u256Val lhs_wide < u256Val rhs_wide := hro_lt.mp rfl
            clear hro_lt hro_eq hro_gt
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some diff =>
              dsimp only at ho
              apply is_mono_wp (combine_wide_int_and_ratio_spec 0#u128 false diff (decide (scale_num < 0#i128)) sd2)
              intro opt hopt
              cases opt with
              | none => trivial
              | some r =>
                rcases hopt with ⟨_, hrd_pos, hcop, hr_eq⟩
                refine ⟨hsd_pos, hrd_pos, hcop, ?_⟩
                have hdiff_q : (diff.val : ℚ) + (u256Val lhs_wide : ℚ) = (u256Val rhs_wide : ℚ) := by
                  have hq : ((diff.val + u256Val lhs_wide : ℕ) : ℚ) = (u256Val rhs_wide : ℚ) := by
                    rw [ho]
                  push_cast at hq; exact hq
                rw [hlw_q, hrw_q] at hdiff_q
                have hdiff_div : (diff.val : ℚ) / (sd2.val : ℚ) =
                    (base.val : ℚ) * ((shift_mag.val : ℚ) / (scale_den.val : ℚ)) - (lhs_mag.val : ℚ) := by
                  rw [← hfrac_mag]
                  have h1 : (diff.val : ℚ) = (b2.val : ℚ) * (sm.val : ℚ) - (lhs_mag.val : ℚ) * (sd2.val : ℚ) := by linarith
                  rw [h1, sub_div, mul_div_cancel_right₀ _ hsd2_q_ne]
                rw [hr_eq]
                have h0z : signedMagQ (0#u128 : Std.U128).val false = 0 := by simp [signedMagQ]
                rw [h0z, zero_add]
                cases hdec : decide (lhs < 0#i128)
                · have hdec2 : decide (scale_num < 0#i128) = true := by
                    cases h2 : decide (scale_num < 0#i128)
                    · exfalso; exact hsame (by rw [hdec, h2])
                    · rfl
                  rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q ⊢
                  simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte] at hlm_q hsm_signed_q ⊢
                  have hsm_eq : (shift_mag.val : ℚ) = -(scale_num.val : ℚ) := by linarith
                  rw [neg_div, hdiff_div, hlm_q, hsm_eq]; ring
                · have hdec2 : decide (scale_num < 0#i128) = false := by
                    cases h2 : decide (scale_num < 0#i128)
                    · rfl
                    · exfalso; exact hsame (by rw [hdec, h2])
                  rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q ⊢
                  simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte] at hlm_q hsm_signed_q ⊢
                  have hlhs_eq : (lhs_mag.val : ℚ) = -(lhs.val : ℚ) := by linarith
                  rw [hdiff_div, hlhs_eq, hsm_signed_q]; ring
          | Greater =>
            have hgt : u256Val rhs_wide < u256Val lhs_wide := hro_gt.mp rfl
            clear hro_lt hro_eq hro_gt
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some diff =>
              dsimp only at ho
              apply is_mono_wp (combine_wide_int_and_ratio_spec 0#u128 false diff (decide (lhs < 0#i128)) sd2)
              intro opt hopt
              cases opt with
              | none => trivial
              | some r =>
                rcases hopt with ⟨_, hrd_pos, hcop, hr_eq⟩
                refine ⟨hsd_pos, hrd_pos, hcop, ?_⟩
                have hdiff_q : (diff.val : ℚ) + (u256Val rhs_wide : ℚ) = (u256Val lhs_wide : ℚ) := by
                  have hq : ((diff.val + u256Val rhs_wide : ℕ) : ℚ) = (u256Val lhs_wide : ℚ) := by
                    rw [ho]
                  push_cast at hq; exact hq
                rw [hlw_q, hrw_q] at hdiff_q
                have hdiff_div : (diff.val : ℚ) / (sd2.val : ℚ) =
                    (lhs_mag.val : ℚ) - (base.val : ℚ) * ((shift_mag.val : ℚ) / (scale_den.val : ℚ)) := by
                  rw [← hfrac_mag]
                  have h1 : (diff.val : ℚ) = (lhs_mag.val : ℚ) * (sd2.val : ℚ) - (b2.val : ℚ) * (sm.val : ℚ) := by linarith
                  rw [h1, sub_div, mul_div_cancel_right₀ _ hsd2_q_ne]
                rw [hr_eq]
                have h0z : signedMagQ (0#u128 : Std.U128).val false = 0 := by simp [signedMagQ]
                rw [h0z, zero_add]
                cases hdec : decide (lhs < 0#i128)
                · have hdec2 : decide (scale_num < 0#i128) = true := by
                    cases h2 : decide (scale_num < 0#i128)
                    · exfalso; exact hsame (by rw [hdec, h2])
                    · rfl
                  rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q
                  simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte] at hlm_q hsm_signed_q ⊢
                  have hsm_eq : (shift_mag.val : ℚ) = -(scale_num.val : ℚ) := by linarith
                  rw [hdiff_div, hlm_q, hsm_eq]; ring
                · have hdec2 : decide (scale_num < 0#i128) = false := by
                    cases h2 : decide (scale_num < 0#i128)
                    · rfl
                    · exfalso; exact hsame (by rw [hdec, h2])
                  rw [hdec] at hlm_q; rw [hdec2] at hsm_signed_q
                  simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte] at hlm_q hsm_signed_q ⊢
                  have hlhs_eq : (lhs_mag.val : ℚ) = -(lhs.val : ℚ) := by linarith
                  rw [neg_div, hdiff_div, hlhs_eq, hsm_signed_q]; ring

private theorem finalize_income_source_ratios_spec
    (input : KernelIncomeSourceInput)
    (operating_profit : Std.I128) (total_hurdle_burden : Std.U128)
    (common_operating_earnings total_common_earnings : Std.I128)
    (total_book_capital : Std.U128)
    (shifted_common_operating_earnings : RationalI128)
    (hsh : 0 < input.common_shares.val) (hsd : 0 < input.selling_price_shift_den.val) :
    finalize_income_source_ratios input operating_profit total_hurdle_burden
      common_operating_earnings total_common_earnings total_book_capital
      shifted_common_operating_earnings ⦃ res =>
      match res with
      | core.result.Result.Err e => e = IncomeSourceKernelError.Overflow
      | core.result.Result.Ok out =>
          out.operating_profit = operating_profit ∧
          out.total_hurdle_burden = total_hurdle_burden ∧
          out.common_operating_earnings = common_operating_earnings ∧
          out.total_common_earnings = total_common_earnings ∧
          out.total_book_capital = total_book_capital ∧
          out.shifted_common_operating_earnings = shifted_common_operating_earnings ∧
          (match out.operating_margin with
           | none => input.operating_revenue.val = 0
           | some r => 0 < input.operating_revenue.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (operating_profit.val : ℚ) / (input.operating_revenue.val : ℚ)) ∧
          (match out.net_operating_margin with
           | none => input.operating_revenue.val = 0
           | some r => 0 < input.operating_revenue.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (common_operating_earnings.val : ℚ) / (input.operating_revenue.val : ℚ)) ∧
          (common_operating_earnings.val ≤ 0 →
            out.price_leverage_multiplier = none ∧ out.shifted_earnings_change_pct = none) ∧
          (0 < common_operating_earnings.val →
            ∃ mult pct, out.price_leverage_multiplier = some mult ∧
              out.shifted_earnings_change_pct = some pct ∧
              0 < mult.den.val ∧ Nat.Coprime mult.num.val mult.den.val ∧
              ratU128Q mult = (input.operating_revenue.val : ℚ) / (common_operating_earnings.val : ℚ) ∧
              0 < pct.den.val ∧ Nat.Coprime pct.num.val.natAbs pct.den.val ∧
              ratVal pct = ratU128Q mult * ((input.selling_price_shift_num.val : ℚ) / (input.selling_price_shift_den.val : ℚ))) ∧
          (total_common_earnings.val ≤ 0 →
            out.operating_earnings_share = none ∧ out.passive_earnings_share = none) ∧
          (0 < total_common_earnings.val →
            ∃ op_sh pas_sh, out.operating_earnings_share = some op_sh ∧
              out.passive_earnings_share = some pas_sh ∧
              0 < op_sh.den.val ∧ Nat.Coprime op_sh.num.val.natAbs op_sh.den.val ∧
              ratVal op_sh = (common_operating_earnings.val : ℚ) / (total_common_earnings.val : ℚ) ∧
              0 < pas_sh.den.val ∧ Nat.Coprime pas_sh.num.val.natAbs pas_sh.den.val ∧
              ratVal pas_sh = (input.passive_investment_income.val : ℚ) / (total_common_earnings.val : ℚ)) ∧
          (match out.operating_return_on_operating_capital with
           | none => input.operating_book_capital.val = 0
           | some r => 0 < input.operating_book_capital.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (common_operating_earnings.val : ℚ) / (input.operating_book_capital.val : ℚ)) ∧
          (match out.passive_investment_yield with
           | none => input.passive_investment_assets.val = 0
           | some r => 0 < input.passive_investment_assets.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (input.passive_investment_income.val : ℚ) / (input.passive_investment_assets.val : ℚ)) ∧
          (match out.blended_return_on_total_capital with
           | none => total_book_capital.val = 0
           | some r => 0 < total_book_capital.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (total_common_earnings.val : ℚ) / (total_book_capital.val : ℚ)) ∧
          0 < out.operating_eps.den.val ∧ Nat.Coprime out.operating_eps.num.val.natAbs out.operating_eps.den.val ∧
          ratVal out.operating_eps = (common_operating_earnings.val : ℚ) / (input.common_shares.val : ℚ) ∧
          0 < out.passive_eps.den.val ∧ Nat.Coprime out.passive_eps.num.val.natAbs out.passive_eps.den.val ∧
          ratVal out.passive_eps = (input.passive_investment_income.val : ℚ) / (input.common_shares.val : ℚ) ∧
          0 < out.total_eps.den.val ∧ Nat.Coprime out.total_eps.num.val.natAbs out.total_eps.den.val ∧
          ratVal out.total_eps = (total_common_earnings.val : ℚ) / (input.common_shares.val : ℚ) ∧
          0 < out.passive_assets_per_share.den.val ∧
          Nat.Coprime out.passive_assets_per_share.num.val out.passive_assets_per_share.den.val ∧
          ratU128Q out.passive_assets_per_share = (input.passive_investment_assets.val : ℚ) / (input.common_shares.val : ℚ) ⦄ := by
  unfold finalize_income_source_ratios
  apply is_bind_wp (optional_ratio_i128_spec operating_profit input.operating_revenue)
  intro r hr
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, WP.spec_ok]
    exact hr
  | Ok om =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; dsimp only at hr
    apply is_bind_wp (optional_ratio_i128_spec common_operating_earnings input.operating_revenue)
    intro r1 hr1
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok, WP.spec_ok]
      exact hr1
    | Ok nom =>
      simp only [bind_tc_ok]; dsimp only at hr1
      apply is_bind_wp (compute_price_leverage_fields_spec input.operating_revenue common_operating_earnings
        input.selling_price_shift_num input.selling_price_shift_den hsd)
      intro r2 hr2
      cases r2 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
        exact hr2
      | Ok val2 =>
        simp only [bind_tc_ok]; dsimp only at hr2
        rcases val2 with ⟨plm, spct⟩
        dsimp only at hr2 ⊢
        apply is_bind_wp (compute_earnings_share_fields_spec common_operating_earnings
          input.passive_investment_income total_common_earnings)
        intro r3 hr3
        cases r3 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok]
          exact hr3
        | Ok val3 =>
          simp only [bind_tc_ok]; dsimp only at hr3
          rcases val3 with ⟨oes, pes⟩
          dsimp only at hr3 ⊢
          apply is_bind_wp (optional_ratio_i128_spec common_operating_earnings input.operating_book_capital)
          intro r4 hr4
          cases r4 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok, WP.spec_ok]
            exact hr4
          | Ok rooc =>
            simp only [bind_tc_ok]; dsimp only at hr4
            apply is_bind_wp (optional_ratio_i128_spec input.passive_investment_income input.passive_investment_assets)
            intro r5 hr5
            cases r5 with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                bind_tc_ok, WP.spec_ok]
              exact hr5
            | Ok py =>
              simp only [bind_tc_ok]; dsimp only at hr5
              apply is_bind_wp (optional_ratio_i128_spec total_common_earnings total_book_capital)
              intro r6 hr6
              cases r6 with
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  bind_tc_ok, WP.spec_ok]
                exact hr6
              | Ok broc =>
                simp only [bind_tc_ok]; dsimp only at hr6
                step as ⟨r7, hr7⟩
                cases r7 with
                | Err _ => simp only [WP.spec_ok]
                | Ok oeps =>
                  dsimp only at hr7
                  rcases hr7 with ⟨_, hoepsd, _, hoepscop, hoepsrat⟩
                  step as ⟨r8, hr8⟩
                  cases r8 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok peps =>
                    dsimp only at hr8
                    rcases hr8 with ⟨_, hpepsd, _, hpepscop, hpepsrat⟩
                    step as ⟨r9, hr9⟩
                    cases r9 with
                    | Err _ => simp only [WP.spec_ok]
                    | Ok teps =>
                      dsimp only at hr9
                      rcases hr9 with ⟨_, htepsd, _, htepscop, htepsrat⟩
                      step as ⟨r10, hr10⟩
                      cases r10 with
                      | Err _ => simp only [WP.spec_ok]
                      | Ok paps =>
                        dsimp only at hr10
                        rcases hr10 with ⟨_, hpapsd, hpapscross, hpapscop⟩
                        simp only [WP.spec_ok]
                        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial,
                          hr, hr1, hr2.1, hr2.2, hr3.1, hr3.2,
                          hr4, hr5, hr6, hoepsd, hoepscop, hoepsrat, hpepsd, hpepscop, hpepsrat,
                          htepsd, htepscop, htepsrat, hpapsd, hpapscop, ?_⟩
                        exact is_ratU128Q_of_reduce paps input.passive_investment_assets.val
                          input.common_shares.val hpapsd hsh hpapscross

/-- Theorem 1: Full functional specification of `evaluate_income_source` including
    validation guards, exact accounting identities, and reduced `Nat.Coprime`
    postconditions on every rational output. -/
@[step]
theorem evaluate_income_source_spec (input : KernelIncomeSourceInput) :
    evaluate_income_source input ⦃ res =>
      match res with
      | core.result.Result.Err IncomeSourceKernelError.ZeroCommonShares =>
          input.common_shares.val = 0
      | core.result.Result.Err IncomeSourceKernelError.ZeroShiftDenominator =>
          0 < input.common_shares.val ∧ input.selling_price_shift_den.val = 0
      | core.result.Result.Err IncomeSourceKernelError.Overflow =>
          0 < input.common_shares.val ∧ 0 < input.selling_price_shift_den.val
      | core.result.Result.Ok out =>
          0 < input.common_shares.val ∧
          0 < input.selling_price_shift_den.val ∧
          out.operating_profit.val =
            (input.operating_revenue.val : Int) - (input.operating_costs.val : Int) ∧
          out.total_hurdle_burden.val =
            input.operating_costs.val + input.senior_fixed_charges.val ∧
          out.common_operating_earnings.val =
            (input.operating_revenue.val : Int) - (out.total_hurdle_burden.val : Int) ∧
          out.total_common_earnings.val =
            out.common_operating_earnings.val + input.passive_investment_income.val ∧
          out.total_book_capital.val =
            input.operating_book_capital.val + input.passive_investment_assets.val ∧
          0 < out.shifted_common_operating_earnings.den.val ∧
          Nat.Coprime out.shifted_common_operating_earnings.num.val.natAbs
            out.shifted_common_operating_earnings.den.val ∧
          ratVal out.shifted_common_operating_earnings =
            (out.common_operating_earnings.val : ℚ) +
              (input.operating_revenue.val : ℚ) *
                ((input.selling_price_shift_num.val : ℚ) / (input.selling_price_shift_den.val : ℚ)) ∧
          (match out.operating_margin with
           | none => input.operating_revenue.val = 0
           | some r => 0 < input.operating_revenue.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (out.operating_profit.val : ℚ) / (input.operating_revenue.val : ℚ)) ∧
          (match out.net_operating_margin with
           | none => input.operating_revenue.val = 0
           | some r => 0 < input.operating_revenue.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (out.common_operating_earnings.val : ℚ) / (input.operating_revenue.val : ℚ)) ∧
          (out.common_operating_earnings.val ≤ 0 →
            out.price_leverage_multiplier = none ∧ out.shifted_earnings_change_pct = none) ∧
          (0 < out.common_operating_earnings.val →
            ∃ mult pct, out.price_leverage_multiplier = some mult ∧
              out.shifted_earnings_change_pct = some pct ∧
              0 < mult.den.val ∧ Nat.Coprime mult.num.val mult.den.val ∧
              ratU128Q mult = (input.operating_revenue.val : ℚ) / (out.common_operating_earnings.val : ℚ) ∧
              0 < pct.den.val ∧ Nat.Coprime pct.num.val.natAbs pct.den.val ∧
              ratVal pct = ratU128Q mult * ((input.selling_price_shift_num.val : ℚ) / (input.selling_price_shift_den.val : ℚ))) ∧
          (out.total_common_earnings.val ≤ 0 →
            out.operating_earnings_share = none ∧ out.passive_earnings_share = none) ∧
          (0 < out.total_common_earnings.val →
            ∃ op_sh pas_sh, out.operating_earnings_share = some op_sh ∧
              out.passive_earnings_share = some pas_sh ∧
              0 < op_sh.den.val ∧ Nat.Coprime op_sh.num.val.natAbs op_sh.den.val ∧
              ratVal op_sh = (out.common_operating_earnings.val : ℚ) / (out.total_common_earnings.val : ℚ) ∧
              0 < pas_sh.den.val ∧ Nat.Coprime pas_sh.num.val.natAbs pas_sh.den.val ∧
              ratVal pas_sh = (input.passive_investment_income.val : ℚ) / (out.total_common_earnings.val : ℚ)) ∧
          (match out.operating_return_on_operating_capital with
           | none => input.operating_book_capital.val = 0
           | some r => 0 < input.operating_book_capital.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (out.common_operating_earnings.val : ℚ) / (input.operating_book_capital.val : ℚ)) ∧
          (match out.passive_investment_yield with
           | none => input.passive_investment_assets.val = 0
           | some r => 0 < input.passive_investment_assets.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (input.passive_investment_income.val : ℚ) / (input.passive_investment_assets.val : ℚ)) ∧
          (match out.blended_return_on_total_capital with
           | none => out.total_book_capital.val = 0
           | some r => 0 < out.total_book_capital.val ∧ 0 < r.den.val ∧
               Nat.Coprime r.num.val.natAbs r.den.val ∧
               ratVal r = (out.total_common_earnings.val : ℚ) / (out.total_book_capital.val : ℚ)) ∧
          0 < out.operating_eps.den.val ∧ Nat.Coprime out.operating_eps.num.val.natAbs out.operating_eps.den.val ∧
          ratVal out.operating_eps = (out.common_operating_earnings.val : ℚ) / (input.common_shares.val : ℚ) ∧
          0 < out.passive_eps.den.val ∧ Nat.Coprime out.passive_eps.num.val.natAbs out.passive_eps.den.val ∧
          ratVal out.passive_eps = (input.passive_investment_income.val : ℚ) / (input.common_shares.val : ℚ) ∧
          0 < out.total_eps.den.val ∧ Nat.Coprime out.total_eps.num.val.natAbs out.total_eps.den.val ∧
          ratVal out.total_eps = (out.total_common_earnings.val : ℚ) / (input.common_shares.val : ℚ) ∧
          0 < out.passive_assets_per_share.den.val ∧
          Nat.Coprime out.passive_assets_per_share.num.val out.passive_assets_per_share.den.val ∧
          ratU128Q out.passive_assets_per_share = (input.passive_investment_assets.val : ℚ) / (input.common_shares.val : ℚ) ⦄ := by
  unfold evaluate_income_source
  by_cases hsh0 : input.common_shares = 0#u128
  · simp only [hsh0, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hsh0, ↓reduceIte]
    have hsh_pos : 0 < input.common_shares.val := by by_contra hle; exact hsh0 (by scalar_tac)
    by_cases hsd0 : input.selling_price_shift_den = 0#u128
    · simp only [hsd0, ↓reduceIte, WP.spec_ok]
      exact ⟨hsh_pos, by scalar_tac⟩
    · simp only [hsd0, ↓reduceIte]
      have hsd_pos : 0 < input.selling_price_shift_den.val := by by_contra hle; exact hsd0 (by scalar_tac)
      step as ⟨o, ho⟩
      cases o with
      | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
      | some op_prof =>
        dsimp only at ho
        step as ⟨o1, ho1⟩
        cases o1 with
        | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
        | some hurdle =>
          dsimp only at ho1
          step as ⟨o2, ho2⟩
          cases o2 with
          | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
          | some coe =>
            dsimp only at ho2
            step as ⟨o3, ho3⟩
            cases o3 with
            | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
            | some tce_acc0 =>
              dsimp only at ho3
              step as ⟨o4, ho4⟩
              cases o4 with
              | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
              | some tce_acc =>
                dsimp only at ho4
                step as ⟨o5, ho5⟩
                cases o5 with
                | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
                | some tce =>
                  dsimp only at ho5
                  have hzero : accVal SignedAcc256.ZERO = 0 := by
                    simp [accVal, SignedAcc256.ZERO, u256Val]
                  have htce_eq : tce.val = coe.val + input.passive_investment_income.val := by
                    rw [ho5, ho4, ho3, hzero, zero_add]
                  step as ⟨o6, ho6⟩
                  cases o6 with
                  | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
                  | some tot_cap =>
                    dsimp only at ho6
                    apply is_bind_wp (combine_i128_and_scaled_u128_ratio_spec coe input.operating_revenue
                      input.selling_price_shift_num input.selling_price_shift_den)
                    intro o7 ho7
                    cases o7 with
                    | none => simp only [WP.spec_ok]; exact ⟨hsh_pos, hsd_pos⟩
                    | some shifted =>
                      dsimp only at ho7
                      rcases ho7 with ⟨_, hshd_pos, hshcop, hsh_eq⟩
                      apply is_mono_wp (finalize_income_source_ratios_spec input op_prof hurdle coe tce tot_cap shifted hsh_pos hsd_pos)
                      intro res hres
                      cases res with
                      | Err e =>
                        subst hres
                        exact ⟨hsh_pos, hsd_pos⟩
                      | Ok out =>
                        rcases hres with ⟨hop_e, hhur_e, hcoe_e, htce_e, hcap_e, hsh_e, rest⟩
                        subst hop_e; subst hhur_e; subst hcoe_e; subst htce_e; subst hcap_e; subst hsh_e
                        exact ⟨hsh_pos, hsd_pos, ho, ho1.2.1, ho2, htce_eq, ho6.2.1,
                          hshd_pos, hshcop, hsh_eq, rest⟩

/-- Theorem 2: Exact accounting conservation for operating profit, common
    operating earnings, total common earnings, and per-share EPS decomposition. -/
theorem income_source_earnings_and_per_share_conservation
    (input : KernelIncomeSourceInput) (out : KernelIncomeSourceAudit)
    (hok : evaluate_income_source input = Result.ok (core.result.Result.Ok out)) :
    out.common_operating_earnings.val =
      out.operating_profit.val - (input.senior_fixed_charges.val : Int) ∧
    out.total_common_earnings.val =
      out.common_operating_earnings.val + input.passive_investment_income.val ∧
    ratVal out.total_eps = ratVal out.operating_eps + ratVal out.passive_eps := by
  have hspec := evaluate_income_source_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, hop, hhur, hcoe, htce, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hoeps, _, _, hpeps, _, _, hteps, _, _, _⟩
  refine ⟨by omega, htce, ?_⟩
  rw [hteps, hoeps, hpeps, htce]
  push_cast
  rw [add_div]

/-- Theorem 3 (Ch. 41 Copper Companies B vs. C cost-interest equivalence):
    Two firms with identical revenue, share count, price shift, and combined
    hurdle (`operating_costs + senior_fixed_charges`) have identical common
    operating earnings, net operating margin, price leverage multiplier,
    counterfactual shifted earnings, earnings change percentage, and operating
    EPS, regardless of whether the hurdle is operating cost or bond interest. -/
theorem income_source_cost_interest_equivalence_law
    (in1 in2 : KernelIncomeSourceInput) (out1 out2 : KernelIncomeSourceAudit)
    (h1 : evaluate_income_source in1 = Result.ok (core.result.Result.Ok out1))
    (h2 : evaluate_income_source in2 = Result.ok (core.result.Result.Ok out2))
    (hrev : in1.operating_revenue = in2.operating_revenue)
    (hsh : in1.common_shares = in2.common_shares)
    (hsn : in1.selling_price_shift_num = in2.selling_price_shift_num)
    (hsd : in1.selling_price_shift_den = in2.selling_price_shift_den)
    (hhurdle : in1.operating_costs.val + in1.senior_fixed_charges.val =
               in2.operating_costs.val + in2.senior_fixed_charges.val) :
    out1.total_hurdle_burden.val = out2.total_hurdle_burden.val ∧
    out1.common_operating_earnings.val = out2.common_operating_earnings.val ∧
    ratVal out1.shifted_common_operating_earnings = ratVal out2.shifted_common_operating_earnings ∧
    ratVal out1.operating_eps = ratVal out2.operating_eps ∧
    Option.map ratVal out1.net_operating_margin = Option.map ratVal out2.net_operating_margin ∧
    Option.map ratU128Q out1.price_leverage_multiplier =
      Option.map ratU128Q out2.price_leverage_multiplier ∧
    Option.map ratVal out1.shifted_earnings_change_pct =
      Option.map ratVal out2.shifted_earnings_change_pct := by
  have hs1 := evaluate_income_source_spec in1
  rw [h1, WP.spec_ok] at hs1
  have hs2 := evaluate_income_source_spec in2
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 with ⟨_, _, _, hhur1, hcoe1, _, _, _, _, hsh1, _, hnom1, hplle1, hplpos1, _, _, _, _, _, _, _, hoeps1, _⟩
  rcases hs2 with ⟨_, _, _, hhur2, hcoe2, _, _, _, _, hsh2, _, hnom2, hplle2, hplpos2, _, _, _, _, _, _, _, hoeps2, _⟩
  have hhur_eq : out1.total_hurdle_burden.val = out2.total_hurdle_burden.val := by omega
  have hcoe_eq : out1.common_operating_earnings.val = out2.common_operating_earnings.val := by
    rw [hcoe1, hcoe2, hrev, hhur_eq]
  refine ⟨hhur_eq, hcoe_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsh1, hsh2, hcoe_eq, hrev, hsn, hsd]
  · rw [hoeps1, hoeps2, hcoe_eq, hsh]
  · cases hn1 : out1.net_operating_margin <;> cases hn2 : out2.net_operating_margin
    · rfl
    · rw [hn1] at hnom1; rw [hn2] at hnom2; rw [hrev] at hnom1; omega
    · rw [hn1] at hnom1; rw [hn2] at hnom2; rw [hrev] at hnom1; omega
    · rw [hn1] at hnom1; rw [hn2] at hnom2
      simp only [Option.map_some, Option.some.injEq]
      rw [hnom1.2.2.2, hnom2.2.2.2, hcoe_eq, hrev]
  · by_cases hpos : 0 < out1.common_operating_earnings.val
    · obtain ⟨m1, _, hm1, _, _, _, hq1, _⟩ := hplpos1 hpos
      obtain ⟨m2, _, hm2, _, _, _, hq2, _⟩ := hplpos2 (by omega)
      rw [hm1, hm2]
      simp only [Option.map_some, Option.some.injEq]
      rw [hq1, hq2, hrev, hcoe_eq]
    · rw [(hplle1 (by omega)).1, (hplle2 (by omega)).1]
  · by_cases hpos : 0 < out1.common_operating_earnings.val
    · obtain ⟨m1, p1, _, hp1, _, _, hq1, _, _, hpq1⟩ := hplpos1 hpos
      obtain ⟨m2, p2, _, hp2, _, _, hq2, _, _, hpq2⟩ := hplpos2 (by omega)
      rw [hp1, hp2]
      simp only [Option.map_some, Option.some.injEq]
      rw [hpq1, hpq2, hq1, hq2, hrev, hcoe_eq, hsn, hsd]
    · rw [(hplle1 (by omega)).2, (hplle2 (by omega)).2]

/-- Theorem 4 (Ch. 41 selling-price leverage amplification law):
    When common operating earnings and revenue are positive, the price leverage
    multiplier is the exact reciprocal of the net operating margin, is at least
    `1`, and scales any fractional selling-price shift into the exact fractional
    change in common operating earnings. -/
theorem income_source_price_leverage_amplification_law
    (input : KernelIncomeSourceInput) (out : KernelIncomeSourceAudit)
    (hok : evaluate_income_source input = Result.ok (core.result.Result.Ok out))
    (hrev : 0 < input.operating_revenue.val)
    (hcoe : 0 < out.common_operating_earnings.val) :
    ∃ nom mult pct,
      out.net_operating_margin = some nom ∧
      out.price_leverage_multiplier = some mult ∧
      out.shifted_earnings_change_pct = some pct ∧
      ratU128Q mult * ratVal nom = 1 ∧
      (1 : ℚ) ≤ ratU128Q mult ∧
      ratVal pct =
        (ratVal out.shifted_common_operating_earnings - (out.common_operating_earnings.val : ℚ)) /
          (out.common_operating_earnings.val : ℚ) := by
  have hspec := evaluate_income_source_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, hcoe_eq, _, _, _, _, hsh_eq, _, hnom, _, hplpos, _⟩
  obtain ⟨mult, pct, hmult, hpct, _, _, hmult_q, _, _, hpct_q⟩ := hplpos hcoe
  cases hnom_eq : out.net_operating_margin with
  | none =>
    rw [hnom_eq] at hnom; omega
  | some nom =>
    rw [hnom_eq] at hnom
    rcases hnom with ⟨_, _, _, hnom_q⟩
    have hrev_q : (input.operating_revenue.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrev)
    have hcoe_q_pos : (0 : ℚ) < (out.common_operating_earnings.val : ℚ) := by exact_mod_cast hcoe
    have hcoe_q_ne : (out.common_operating_earnings.val : ℚ) ≠ 0 := ne_of_gt hcoe_q_pos
    refine ⟨nom, mult, pct, rfl, hmult, hpct, ?_, ?_, ?_⟩
    · rw [hmult_q, hnom_q]; field_simp [hrev_q, hcoe_q_ne]
    · rw [hmult_q, le_div_iff₀ hcoe_q_pos, one_mul]
      have hle : out.common_operating_earnings.val ≤ (input.operating_revenue.val : Int) := by omega
      exact_mod_cast hle
    · rw [hpct_q, hmult_q, hsh_eq]
      field_simp [hcoe_q_ne]
      ring

/-- Theorem 5 (Ch. 41 high-cost vs. low-cost producer dominance law):
    Between two profitable producers with equal revenue and price shift, the
    higher-hurdle producer has strictly larger price leverage multiplier,
    strictly larger percentage upside on a price increase, and strictly worse
    percentage downside on a price decrease. -/
theorem income_source_high_cost_producer_dominance_law
    (inA inB : KernelIncomeSourceInput) (outA outB : KernelIncomeSourceAudit)
    (hA : evaluate_income_source inA = Result.ok (core.result.Result.Ok outA))
    (hB : evaluate_income_source inB = Result.ok (core.result.Result.Ok outB))
    (hrev : inA.operating_revenue = inB.operating_revenue)
    (hrev_pos : 0 < inA.operating_revenue.val)
    (hsn : inA.selling_price_shift_num = inB.selling_price_shift_num)
    (hsd : inA.selling_price_shift_den = inB.selling_price_shift_den)
    (hcoeA : 0 < outA.common_operating_earnings.val)
    (hcoeB : 0 < outB.common_operating_earnings.val)
    (hhigh : outA.total_hurdle_burden.val < outB.total_hurdle_burden.val) :
    ∃ mA mB pA pB,
      outA.price_leverage_multiplier = some mA ∧
      outB.price_leverage_multiplier = some mB ∧
      outA.shifted_earnings_change_pct = some pA ∧
      outB.shifted_earnings_change_pct = some pB ∧
      ratU128Q mA < ratU128Q mB ∧
      (0 < inA.selling_price_shift_num.val → ratVal pA < ratVal pB) ∧
      (inA.selling_price_shift_num.val < 0 → ratVal pB < ratVal pA) := by
  have hsA := evaluate_income_source_spec inA
  rw [hA, WP.spec_ok] at hsA
  have hsB := evaluate_income_source_spec inB
  rw [hB, WP.spec_ok] at hsB
  rcases hsA with ⟨_, hsdA_pos, _, _, hcoeA_eq, _, _, _, _, _, _, _, _, hplA, _⟩
  rcases hsB with ⟨_, _, _, _, hcoeB_eq, _, _, _, _, _, _, _, _, hplB, _⟩
  obtain ⟨mA, pA, hmA, hpA, _, _, hmAq, _, _, hpAq⟩ := hplA hcoeA
  obtain ⟨mB, pB, hmB, hpB, _, _, hmBq, _, _, hpBq⟩ := hplB hcoeB
  have hcoe_lt : outB.common_operating_earnings.val < outA.common_operating_earnings.val := by
    rw [hcoeA_eq, hcoeB_eq, hrev]; omega
  have hrev_q : (0 : ℚ) < (inA.operating_revenue.val : ℚ) := by exact_mod_cast hrev_pos
  have hcoeA_q : (0 : ℚ) < (outA.common_operating_earnings.val : ℚ) := by exact_mod_cast hcoeA
  have hcoeB_q : (0 : ℚ) < (outB.common_operating_earnings.val : ℚ) := by exact_mod_cast hcoeB
  have hcoe_q_lt : (outB.common_operating_earnings.val : ℚ) < (outA.common_operating_earnings.val : ℚ) := by
    exact_mod_cast hcoe_lt
  have hmult_lt : ratU128Q mA < ratU128Q mB := by
    rw [hmAq, hmBq, ← hrev]
    rw [div_lt_div_iff₀ hcoeA_q hcoeB_q]
    nlinarith
  have hsd_q : (0 : ℚ) < (inA.selling_price_shift_den.val : ℚ) := by exact_mod_cast hsdA_pos
  refine ⟨mA, mB, pA, pB, hmA, hmB, hpA, hpB, hmult_lt, ?_, ?_⟩
  · intro hup
    rw [hpAq, hpBq, ← hsn, ← hsd]
    have hsh_pos : (0 : ℚ) < (inA.selling_price_shift_num.val : ℚ) / (inA.selling_price_shift_den.val : ℚ) :=
      div_pos (by exact_mod_cast hup) hsd_q
    exact mul_lt_mul_of_pos_right hmult_lt hsh_pos
  · intro hdn
    rw [hpAq, hpBq, ← hsn, ← hsd]
    have hsh_neg : (inA.selling_price_shift_num.val : ℚ) / (inA.selling_price_shift_den.val : ℚ) < 0 := by
      rw [div_lt_iff₀ hsd_q]
      have hdn_q : (inA.selling_price_shift_num.val : ℚ) < 0 := by exact_mod_cast hdn
      linarith
    nlinarith

/-- Theorem 6 (Ch. 41 Northern Pipe Line / Lackawanna Securities blended-return
    weighted-average law): When both operating book capital and passive
    investment assets are positive, blended return on total capital is the
    exact capital-weighted average of operating return and passive yield, and
    is bracketed between them. -/
theorem income_source_blended_return_weighted_average_law
    (input : KernelIncomeSourceInput) (out : KernelIncomeSourceAudit)
    (hok : evaluate_income_source input = Result.ok (core.result.Result.Ok out))
    (hop_cap : 0 < input.operating_book_capital.val)
    (hpas_cap : 0 < input.passive_investment_assets.val) :
    ∃ r_op r_pas r_bl,
      out.operating_return_on_operating_capital = some r_op ∧
      out.passive_investment_yield = some r_pas ∧
      out.blended_return_on_total_capital = some r_bl ∧
      ratVal r_bl =
        ((input.operating_book_capital.val : ℚ) * ratVal r_op +
          (input.passive_investment_assets.val : ℚ) * ratVal r_pas) /
          (out.total_book_capital.val : ℚ) ∧
      min (ratVal r_op) (ratVal r_pas) ≤ ratVal r_bl ∧
      ratVal r_bl ≤ max (ratVal r_op) (ratVal r_pas) := by
  have hspec := evaluate_income_source_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, htce, hcap, _, _, _, _, _, _, _, _, _, hrooc, hpy, hbroc, _⟩
  have htot_pos : 0 < out.total_book_capital.val := by omega
  cases hrooc_eq : out.operating_return_on_operating_capital with
  | none => rw [hrooc_eq] at hrooc; omega
  | some r_op =>
    rw [hrooc_eq] at hrooc
    cases hpy_eq : out.passive_investment_yield with
    | none => rw [hpy_eq] at hpy; omega
    | some r_pas =>
      rw [hpy_eq] at hpy
      cases hbroc_eq : out.blended_return_on_total_capital with
      | none => rw [hbroc_eq] at hbroc; omega
      | some r_bl =>
        rw [hbroc_eq] at hbroc
        have hop_q : (0 : ℚ) < (input.operating_book_capital.val : ℚ) := by exact_mod_cast hop_cap
        have hpas_q : (0 : ℚ) < (input.passive_investment_assets.val : ℚ) := by exact_mod_cast hpas_cap
        have htot_q : (0 : ℚ) < (out.total_book_capital.val : ℚ) := by exact_mod_cast htot_pos
        have hcap_q : (out.total_book_capital.val : ℚ) =
            (input.operating_book_capital.val : ℚ) + (input.passive_investment_assets.val : ℚ) := by
          exact_mod_cast hcap
        have havg : ratVal r_bl =
            ((input.operating_book_capital.val : ℚ) * ratVal r_op +
              (input.passive_investment_assets.val : ℚ) * ratVal r_pas) /
              (out.total_book_capital.val : ℚ) := by
          rw [hbroc.2.2.2, hrooc.2.2.2, hpy.2.2.2, htce]
          push_cast
          field_simp [ne_of_gt hop_q, ne_of_gt hpas_q, ne_of_gt htot_q]
        refine ⟨r_op, r_pas, r_bl, rfl, rfl, rfl, havg, ?_, ?_⟩
        · rw [havg, le_div_iff₀ htot_q, hcap_q]
          have h1 : min (ratVal r_op) (ratVal r_pas) ≤ ratVal r_op := min_le_left _ _
          have h2 : min (ratVal r_op) (ratVal r_pas) ≤ ratVal r_pas := min_le_right _ _
          nlinarith
        · rw [havg, div_le_iff₀ htot_q, hcap_q]
          have h1 : ratVal r_op ≤ max (ratVal r_op) (ratVal r_pas) := le_max_left _ _
          have h2 : ratVal r_pas ≤ max (ratVal r_op) (ratVal r_pas) := le_max_right _ _
          nlinarith

/-- Theorem 7: When total common earnings are positive, operating and passive
    earnings shares sum to `1`, and both lie in `[0, 1]` whenever neither
    source is a loss. -/
theorem income_source_earnings_share_decomposition_law
    (input : KernelIncomeSourceInput) (out : KernelIncomeSourceAudit)
    (hok : evaluate_income_source input = Result.ok (core.result.Result.Ok out))
    (htce : 0 < out.total_common_earnings.val) :
    ∃ op_sh pas_sh,
      out.operating_earnings_share = some op_sh ∧
      out.passive_earnings_share = some pas_sh ∧
      ratVal op_sh + ratVal pas_sh = 1 ∧
      (0 ≤ out.common_operating_earnings.val → 0 ≤ input.passive_investment_income.val →
        0 ≤ ratVal op_sh ∧ ratVal op_sh ≤ 1 ∧ 0 ≤ ratVal pas_sh ∧ ratVal pas_sh ≤ 1) := by
  have hspec := evaluate_income_source_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, htce_eq, _, _, _, _, _, _, _, _, _, hshpos, _⟩
  obtain ⟨op_sh, pas_sh, hop_eq, hpas_eq, _, _, hop_q, _, _, hpas_q⟩ := hshpos htce
  have htce_q : (0 : ℚ) < (out.total_common_earnings.val : ℚ) := by exact_mod_cast htce
  have hsum : ratVal op_sh + ratVal pas_sh = 1 := by
    rw [hop_q, hpas_q, ← add_div]
    have hnum : (out.common_operating_earnings.val : ℚ) + (input.passive_investment_income.val : ℚ) =
        (out.total_common_earnings.val : ℚ) := by
      rw [htce_eq]; push_cast; rfl
    rw [hnum, div_self (ne_of_gt htce_q)]
  refine ⟨op_sh, pas_sh, hop_eq, hpas_eq, hsum, ?_⟩
  intro hcoe_nn hpas_nn
  have hop_nn : 0 ≤ ratVal op_sh := by
    rw [hop_q]; exact div_nonneg (by exact_mod_cast hcoe_nn) (le_of_lt htce_q)
  have hpas_nn_q : 0 ≤ ratVal pas_sh := by
    rw [hpas_q]; exact div_nonneg (by exact_mod_cast hpas_nn) (le_of_lt htce_q)
  exact ⟨hop_nn, by linarith, hpas_nn_q, by linarith⟩

/-- Theorem 8: Degenerate zero-passive and zero-price-shift boundary
    identities. -/
theorem income_source_zero_passive_and_zero_shift_identities
    (input : KernelIncomeSourceInput) (out : KernelIncomeSourceAudit)
    (hok : evaluate_income_source input = Result.ok (core.result.Result.Ok out)) :
    (input.passive_investment_income.val = 0 → input.passive_investment_assets.val = 0 →
      out.total_common_earnings.val = out.common_operating_earnings.val ∧
      ratVal out.total_eps = ratVal out.operating_eps ∧
      ratVal out.passive_eps = 0 ∧
      ratU128Q out.passive_assets_per_share = 0) ∧
    (input.selling_price_shift_num.val = 0 →
      ratVal out.shifted_common_operating_earnings = (out.common_operating_earnings.val : ℚ) ∧
      (∀ pct, out.shifted_earnings_change_pct = some pct → ratVal pct = 0)) := by
  have hspec := evaluate_income_source_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, htce_eq, _, _, _, hsh_eq, _, _, hplle, hplpos, _, _, _, _, _,
    _, _, hoeps, _, _, hpeps, _, _, hteps, _, _, hpaps⟩
  refine ⟨?_, ?_⟩
  · intro hpi hpa
    have hte : out.total_common_earnings.val = out.common_operating_earnings.val := by omega
    refine ⟨hte, ?_, ?_, ?_⟩
    · rw [hteps, hoeps, hte]
    · rw [hpeps, hpi]; simp
    · rw [hpaps, hpa]; simp
  · intro hsn0
    refine ⟨?_, ?_⟩
    · rw [hsh_eq, hsn0]; simp
    · intro pct hpct
      by_cases hpos : 0 < out.common_operating_earnings.val
      · obtain ⟨_, pct', _, hpct', _, _, _, _, _, hpq⟩ := hplpos hpos
        rw [hpct] at hpct'; injection hpct' with e; subst e
        rw [hpq, hsn0]; simp
      · have hnone := (hplle (by omega)).2
        rw [hpct] at hnone; cases hnone

end SecurityAnalysis
