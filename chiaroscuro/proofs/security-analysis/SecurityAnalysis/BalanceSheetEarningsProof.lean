/-
  Machine-checked proofs of multi-year comparative balance-sheet verification
  of reported cumulative earnings ("Where did the reported earnings go?"),
  four-way physical conservation, U.S. Industrial Alcohol masked cumulative
  losses, financing-masked working-capital erosion, Plymouth Cordage
  asset/debt reallocation invariance, and dividend cash-substitution
  invariance (Graham and Dodd, Security Analysis, Ch. 45, pp. 598-607).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.balance_sheet_earnings_proof

namespace SecurityAnalysis

private theorem bse_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem bse_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem bse_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem bse_i128_gt_zero_iff (x : Std.I128) :
    decide (x > 0#i128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem bse_i128_lt_zero_iff (x : Std.I128) :
    decide (x < 0#i128) = true ↔ x.val < 0 := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem bse_i128_eq_zero_iff (x : Std.I128) :
    decide (x = 0#i128) = true ↔ x.val = 0 := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; subst h; decide
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem bse_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem bse_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem bse_zero_acc_val : accVal wide.SignedAcc256.ZERO = 0 := by
  have h : wide.SignedAcc256.ZERO =
      { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } } := by
    unfold wide.SignedAcc256.ZERO; rfl
  rw [h]; unfold accVal u256Val; decide

private theorem bse_coprime_zero_den {n : ℤ} {d : ℕ}
    (hcop : Nat.Coprime n.natAbs d) (hn : n = 0) : d = 1 := by
  simpa [hn, Nat.Coprime] using hcop

private theorem bse_cross_eq {n1 d1 n2 d2 v1 v2 c : ℤ}
    (hc : c ≠ 0) (h1 : n1 * c = v1 * d1) (h2 : n2 * c = v2 * d2) (hv : v1 = v2) :
    n1 * d2 = n2 * d1 := by
  apply mul_right_cancel₀ hc
  calc (n1 * d2) * c
      = (n1 * c) * d2 := by ring
    _ = (v1 * d1) * d2 := by rw [h1]
    _ = (v2 * d2) * d1 := by rw [hv]; ring
    _ = (n2 * c) * d1 := by rw [← h2]
    _ = (n2 * d1) * c := by ring

private theorem bse_cross_diff {n1 d1 n2 d2 v1 v2 c : ℤ}
    (h1 : n1 * c = v1 * d1) (h2 : n2 * c = v2 * d2) :
    (n1 * d2 - n2 * d1) * c = (v1 - v2) * (d1 * d2) := by
  calc (n1 * d2 - n2 * d1) * c
      = (n1 * c) * d2 - (n2 * c) * d1 := by ring
    _ = (v1 * d1) * d2 - (v2 * d2) * d1 := by rw [h1, h2]
    _ = (v1 - v2) * (d1 * d2) := by ring

private theorem bse_cross_le {n1 d1 n2 d2 v1 v2 c : ℤ}
    (hc : 0 < c) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h1 : n1 * c = v1 * d1) (h2 : n2 * c = v2 * d2) (hv : v1 ≤ v2) :
    n1 * d2 ≤ n2 * d1 := by
  apply le_of_mul_le_mul_right _ hc
  have hL : (n1 * d2) * c = v1 * (d1 * d2) := by
    calc (n1 * d2) * c = (n1 * c) * d2 := by ring
      _ = (v1 * d1) * d2 := by rw [h1]
      _ = v1 * (d1 * d2) := by ring
  have hR : (n2 * d1) * c = v2 * (d1 * d2) := by
    calc (n2 * d1) * c = (n2 * c) * d1 := by ring
      _ = (v2 * d2) * d1 := by rw [h2]
      _ = v2 * (d1 * d2) := by ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

private theorem bse_acc_sub_i128_spec (acc : wide.SignedAcc256) (v : Std.I128) :
    balance_sheet_earnings_proof.acc_sub_i128 acc v ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - v.val ⦄ := by
  unfold balance_sheet_earnings_proof.acc_sub_i128
  apply bse_bind_wp (non_negative_i128_to_u128_spec v); intro o ho
  cases o with
  | none =>
    dsimp only at ho
    apply bse_bind_wp (negative_i128_magnitude_spec v); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some v_mag =>
      dsimp only at ho1
      apply bse_bind_wp (add_u256_u128_spec acc.pos v_mag); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some pos =>
        dsimp only at ho2
        rw [WP.spec_ok]
        unfold accVal
        have hpos : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (v_mag.val : ℤ) := by
          exact_mod_cast ho2
        linarith [ho1.1, hpos]
  | some v_u =>
    dsimp only at ho
    apply bse_bind_wp (add_u256_u128_spec acc.neg v_u); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some neg =>
      dsimp only at ho1
      rw [WP.spec_ok]
      unfold accVal
      have hneg : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (v_u.val : ℤ) := by
        exact_mod_cast ho1
      linarith [ho.1, hneg]

private theorem bse_acc_add_u128_pos_spec (acc : wide.SignedAcc256) (v : Std.U128) :
    balance_sheet_earnings_proof.acc_add_u128_pos acc v ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + (v.val : ℤ) ⦄ := by
  unfold balance_sheet_earnings_proof.acc_add_u128_pos
  apply bse_bind_wp (add_u256_u128_spec acc.pos v); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some pos =>
    dsimp only at ho
    rw [WP.spec_ok]
    unfold accVal
    have hpos : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (v.val : ℤ) := by
      exact_mod_cast ho
    linarith

private theorem bse_acc_add_u128_neg_spec (acc : wide.SignedAcc256) (v : Std.U128) :
    balance_sheet_earnings_proof.acc_add_u128_neg acc v ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - (v.val : ℤ) ⦄ := by
  unfold balance_sheet_earnings_proof.acc_add_u128_neg
  apply bse_bind_wp (add_u256_u128_spec acc.neg v); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some neg =>
    dsimp only at ho
    rw [WP.spec_ok]
    unfold accVal
    have hneg : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (v.val : ℤ) := by
      exact_mod_cast ho
    linarith

private theorem bse_equity_from_components_spec
    (wc : Std.I128) (fixed senior : Std.U128) :
    balance_sheet_earnings_proof.equity_from_components wc fixed senior ⦃ o =>
      match o with
      | none => True
      | some eq => eq.val = wc.val + (fixed.val : ℤ) - (senior.val : ℤ) ⦄ := by
  unfold balance_sheet_earnings_proof.equity_from_components
  apply bse_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO wc); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some a1 =>
    dsimp only at ho
    apply bse_bind_wp (bse_acc_add_u128_pos_spec a1 fixed); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some a2 =>
      dsimp only at ho1
      apply bse_bind_wp (bse_acc_add_u128_neg_spec a2 senior); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some a3 =>
        dsimp only at ho2
        apply bse_mono_wp (acc_to_i128_spec a3); intro o3 ho3
        cases o3 with
        | none => trivial
        | some eq =>
          dsimp only at ho3
          linarith [bse_zero_acc_val, ho, ho1, ho2, ho3]

private theorem bse_sub_i128_exact_spec (a b : Std.I128) :
    balance_sheet_earnings_proof.sub_i128_exact a b ⦃ o =>
      match o with
      | none => True
      | some d => d.val = a.val - b.val ⦄ := by
  unfold balance_sheet_earnings_proof.sub_i128_exact
  apply bse_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO a); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some a1 =>
    dsimp only at ho
    apply bse_bind_wp (bse_acc_sub_i128_spec a1 b); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some a2 =>
      dsimp only at ho1
      apply bse_mono_wp (acc_to_i128_spec a2); intro o2 ho2
      cases o2 with
      | none => trivial
      | some d =>
        dsimp only at ho2
        linarith [bse_zero_acc_val, ho, ho1, ho2]

private theorem bse_sub_i128_u128_exact_spec (a : Std.I128) (b : Std.U128) :
    balance_sheet_earnings_proof.sub_i128_u128_exact a b ⦃ o =>
      match o with
      | none => True
      | some d => d.val = a.val - (b.val : ℤ) ⦄ := by
  unfold balance_sheet_earnings_proof.sub_i128_u128_exact
  apply bse_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO a); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some a1 =>
    dsimp only at ho
    apply bse_bind_wp (bse_acc_add_u128_neg_spec a1 b); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some a2 =>
      dsimp only at ho1
      apply bse_mono_wp (acc_to_i128_spec a2); intro o2 ho2
      cases o2 with
      | none => trivial
      | some d =>
        dsimp only at ho2
        linarith [bse_zero_acc_val, ho, ho1, ho2]

private theorem bse_reduce_i128_over_product_spec
    (val : Std.I128) (d1 d2 : Std.U128) :
    balance_sheet_earnings_proof.reduce_i128_over_product val d1 d2 ⦃ o =>
      match o with
      | none => True
      | some r =>
        0 < r.den.val ∧
        r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) = val.val * (r.den.val : ℤ) ∧
        Nat.Coprime r.num.val.natAbs r.den.val ⦄ := by
  unfold balance_sheet_earnings_proof.reduce_i128_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := bse_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := bse_u128_pos hd2
      by_cases hv : val = 0#i128
      · simp only [hv, ↓reduceIte, WP.spec_ok]
        have hzero : (0#i128).val = 0 := by decide
        have hone : (1#u128).val = 1 := by decide
        rw [hzero, hone]
        exact ⟨by omega, by ring, by simp⟩
      · simp only [hv, ↓reduceIte]
        have hv_ne : val.val ≠ 0 := by intro h; apply hv; scalar_tac
        apply bse_bind_wp (abs_i128_to_u128_spec val); intro mag_u hmag
        have hmag_pos : 0 < mag_u.val := by rw [hmag]; exact Int.natAbs_pos.mpr hv_ne
        apply bse_bind_wp (gcd_u128_spec mag_u d1); intro g1 hg1
        have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_left _ hmag_pos
        have hg1_ne : g1.val ≠ 0 := Nat.ne_of_gt hg1_pos
        apply bse_bind_wp (bse_u128_div_wp mag_u g1 hg1_ne); intro m1 hm1
        apply bse_bind_wp (bse_u128_div_wp d1 g1 hg1_ne); intro d1_red hd1_red
        have hg1_dvd_mag : g1.val ∣ mag_u.val := by rw [hg1]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
        have hm1_mul : m1.val * g1.val = mag_u.val := by
          rw [hm1]; exact Nat.div_mul_cancel hg1_dvd_mag
        have hd1_mul : d1_red.val * g1.val = d1.val := by
          rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d1
        have hm1_pos : 0 < m1.val := Nat.pos_of_mul_pos_right (by omega : 0 < m1.val * g1.val)
        have hd1_red_pos : 0 < d1_red.val :=
          Nat.pos_of_mul_pos_right (by omega : 0 < d1_red.val * g1.val)
        have hcop1 : Nat.Coprime m1.val d1_red.val := by
          rw [hm1, hd1_red, hg1]
          exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hmag_pos)
        apply bse_bind_wp (gcd_u128_spec m1 d2); intro g2 hg2
        have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_left _ hm1_pos
        have hg2_ne : g2.val ≠ 0 := Nat.ne_of_gt hg2_pos
        apply bse_bind_wp (bse_u128_div_wp m1 g2 hg2_ne); intro m2 hm2
        apply bse_bind_wp (bse_u128_div_wp d2 g2 hg2_ne); intro d2_red hd2_red
        have hg2_dvd_m1 : g2.val ∣ m1.val := by rw [hg2]; exact Nat.gcd_dvd_left _ _
        have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2]; exact Nat.gcd_dvd_right _ _
        have hm2_mul : m2.val * g2.val = m1.val := by
          rw [hm2]; exact Nat.div_mul_cancel hg2_dvd_m1
        have hd2_mul : d2_red.val * g2.val = d2.val := by
          rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d2
        have hd2_red_pos : 0 < d2_red.val :=
          Nat.pos_of_mul_pos_right (by omega : 0 < d2_red.val * g2.val)
        have hcop2 : Nat.Coprime m2.val d2_red.val := by
          rw [hm2, hd2_red, hg2]
          exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hm1_pos)
        have hm2_dvd_m1 : m2.val ∣ m1.val := ⟨g2.val, hm2_mul.symm⟩
        have hcop_m2_prod : Nat.Coprime m2.val (d1_red.val * d2_red.val) :=
          (hcop1.coprime_dvd_left hm2_dvd_m1).mul_right hcop2
        have hnat_cross : m2.val * (d1.val * d2.val) = mag_u.val * (d1_red.val * d2_red.val) := by
          calc m2.val * (d1.val * d2.val)
              = m2.val * ((d1_red.val * g1.val) * (d2_red.val * g2.val)) := by
                  rw [hd1_mul, hd2_mul]
            _ = (m2.val * g2.val * g1.val) * (d1_red.val * d2_red.val) := by ring
            _ = (m1.val * g1.val) * (d1_red.val * d2_red.val) := by rw [hm2_mul]
            _ = mag_u.val * (d1_red.val * d2_red.val) := by rw [hm1_mul]
        apply bse_bind_wp (bse_checked_mul_wp d1_red d2_red); intro o ho
        cases o with
        | none => rw [WP.spec_ok]; trivial
        | some den =>
          dsimp only at ho
          have hden_pos : 0 < den.val := by rw [ho]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
          have hcross_z : (m2.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
              (mag_u.val : ℤ) * (den.val : ℤ) := by
            rw [ho]; exact_mod_cast hnat_cross
          by_cases hlt : val < 0#i128
          · simp only [hlt, ↓reduceIte]
            have hv_neg : val.val < 0 := by scalar_tac
            have hmag_z : (mag_u.val : ℤ) = -val.val := by
              rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
            apply bse_bind_wp (negate_u128_to_i128_spec m2); intro o1 ho1
            cases o1 with
            | none => rw [WP.spec_ok]; trivial
            | some n =>
              dsimp only at ho1
              rw [WP.spec_ok]
              have hn_abs : n.val.natAbs = m2.val := by
                rw [ho1, Int.natAbs_neg, Int.natAbs_natCast]
              refine ⟨hden_pos, ?_, ?_⟩
              · calc n.val * ((d1.val : ℤ) * (d2.val : ℤ))
                    = -((m2.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ))) := by rw [ho1]; ring
                  _ = -((mag_u.val : ℤ) * (den.val : ℤ)) := by rw [hcross_z]
                  _ = val.val * (den.val : ℤ) := by rw [hmag_z]; ring
              · rw [hn_abs, ho]; exact hcop_m2_prod
          · simp only [hlt, ↓reduceIte]
            have hv_nonneg : 0 ≤ val.val := by scalar_tac
            have hmag_z : (mag_u.val : ℤ) = val.val := by
              rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nonneg]
            apply bse_bind_wp (u128_to_non_negative_i128_spec m2); intro o1 ho1
            cases o1 with
            | none => rw [WP.spec_ok]; trivial
            | some n =>
              dsimp only at ho1
              rw [WP.spec_ok]
              have hn_abs : n.val.natAbs = m2.val := by
                rw [ho1.1, Int.natAbs_natCast]
              refine ⟨hden_pos, ?_, ?_⟩
              · rw [ho1.1, hcross_z, hmag_z]
              · rw [hn_abs, ho]; exact hcop_m2_prod

private theorem bse_compute_verified_deltas_spec
    (input : KernelBalanceSheetEarningsInput) :
    balance_sheet_earnings_proof.compute_verified_deltas input ⦃ o =>
      match o with
      | none => True
      | some d =>
        d.opening_common_equity.val =
          input.opening_net_working_capital.val +
            (input.opening_net_fixed_and_other_assets.val : ℤ) -
            (input.opening_senior_obligations.val : ℤ) ∧
        d.ending_common_equity.val =
          input.ending_net_working_capital.val +
            (input.ending_net_fixed_and_other_assets.val : ℤ) -
            (input.ending_senior_obligations.val : ℤ) ∧
        d.net_external_equity_inflow.val =
          (input.new_capital_stock_proceeds.val : ℤ) -
            (input.stock_repurchase_outlays.val : ℤ) ∧
        d.nominal_working_capital_change.val =
          input.ending_net_working_capital.val -
            input.opening_net_working_capital.val ∧
        d.real_working_capital_change.val =
          d.nominal_working_capital_change.val -
            d.net_external_equity_inflow.val ∧
        d.net_fixed_asset_change.val =
          (input.ending_net_fixed_and_other_assets.val : ℤ) -
            (input.opening_net_fixed_and_other_assets.val : ℤ) ∧
        d.senior_obligation_reduction.val =
          (input.opening_senior_obligations.val : ℤ) -
            (input.ending_senior_obligations.val : ℤ) ∧
        d.reported_retained_earnings.val =
          input.reported_cumulative_earnings.val -
            (input.cumulative_dividends_paid.val : ℤ) ∧
        d.verified_cumulative_earnings.val =
          d.ending_common_equity.val - d.opening_common_equity.val +
            (input.cumulative_dividends_paid.val : ℤ) -
            d.net_external_equity_inflow.val ∧
        d.verified_retained_earnings.val =
          d.verified_cumulative_earnings.val -
            (input.cumulative_dividends_paid.val : ℤ) ∧
        d.unaccounted_earnings_gap.val =
          input.reported_cumulative_earnings.val -
            d.verified_cumulative_earnings.val ⦄ := by
  unfold balance_sheet_earnings_proof.compute_verified_deltas
  apply bse_bind_wp (bse_equity_from_components_spec
    input.opening_net_working_capital input.opening_net_fixed_and_other_assets
    input.opening_senior_obligations); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some opening_eq =>
    dsimp only at ho
    apply bse_bind_wp (bse_equity_from_components_spec
      input.ending_net_working_capital input.ending_net_fixed_and_other_assets
      input.ending_senior_obligations); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some ending_eq =>
      dsimp only at ho1
      apply bse_bind_wp (checked_sub_u128_to_i128_spec
        input.new_capital_stock_proceeds input.stock_repurchase_outlays); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some net_inflow =>
        dsimp only at ho2
        apply bse_bind_wp (bse_sub_i128_exact_spec
          input.ending_net_working_capital input.opening_net_working_capital); intro o3 ho3
        cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some nom_wc =>
          dsimp only at ho3
          apply bse_bind_wp (bse_sub_i128_exact_spec nom_wc net_inflow); intro o4 ho4
          cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some real_wc =>
            dsimp only at ho4
            apply bse_bind_wp (checked_sub_u128_to_i128_spec
              input.ending_net_fixed_and_other_assets
              input.opening_net_fixed_and_other_assets); intro o5 ho5
            cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some net_fix =>
              dsimp only at ho5
              apply bse_bind_wp (checked_sub_u128_to_i128_spec
                input.opening_senior_obligations
                input.ending_senior_obligations); intro o6 ho6
              cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some sen_red =>
                dsimp only at ho6
                apply bse_bind_wp (bse_sub_i128_u128_exact_spec
                  input.reported_cumulative_earnings
                  input.cumulative_dividends_paid); intro o7 ho7
                cases o7 with
                | none => rw [WP.spec_ok]; trivial
                | some rep_ret =>
                  dsimp only at ho7
                  apply bse_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO ending_eq)
                  intro o8 ho8
                  cases o8 with
                  | none => rw [WP.spec_ok]; trivial
                  | some v1 =>
                    dsimp only at ho8
                    apply bse_bind_wp (bse_acc_sub_i128_spec v1 opening_eq); intro o9 ho9
                    cases o9 with
                    | none => rw [WP.spec_ok]; trivial
                    | some v2 =>
                      dsimp only at ho9
                      apply bse_bind_wp (bse_acc_add_u128_pos_spec v2
                        input.cumulative_dividends_paid); intro o10 ho10
                      cases o10 with
                      | none => rw [WP.spec_ok]; trivial
                      | some v3 =>
                        dsimp only at ho10
                        apply bse_bind_wp (bse_acc_sub_i128_spec v3 net_inflow); intro o11 ho11
                        cases o11 with
                        | none => rw [WP.spec_ok]; trivial
                        | some v4 =>
                          dsimp only at ho11
                          apply bse_bind_wp (acc_to_i128_spec v4); intro o12 ho12
                          cases o12 with
                          | none => rw [WP.spec_ok]; trivial
                          | some ver_cum =>
                            dsimp only at ho12
                            apply bse_bind_wp (bse_sub_i128_u128_exact_spec ver_cum
                              input.cumulative_dividends_paid); intro o13 ho13
                            cases o13 with
                            | none => rw [WP.spec_ok]; trivial
                            | some ver_ret =>
                              dsimp only at ho13
                              apply bse_bind_wp (bse_sub_i128_exact_spec
                                input.reported_cumulative_earnings ver_cum); intro o14 ho14
                              cases o14 with
                              | none => rw [WP.spec_ok]; trivial
                              | some gap =>
                                dsimp only at ho14
                                rw [WP.spec_ok]
                                refine ⟨ho, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ?_, ho13, ho14⟩
                                linarith [bse_zero_acc_val, ho8, ho9, ho10, ho11, ho12]

private theorem bse_reduced_i128_eq {a b : RationalI128}
    (ha_den : 0 < a.den.val) (hb_den : 0 < b.den.val)
    (ha_cop : Nat.Coprime a.num.val.natAbs a.den.val)
    (hb_cop : Nat.Coprime b.num.val.natAbs b.den.val)
    (hcross : a.num.val * (b.den.val : ℤ) = b.num.val * (a.den.val : ℤ)) :
    a.num.val = b.num.val ∧ a.den.val = b.den.val := by
  by_cases ha0 : a.num.val = 0
  · have hb0 : b.num.val = 0 := by
      rw [ha0, zero_mul] at hcross
      exact (mul_eq_zero.mp hcross.symm).resolve_right (by omega)
    exact ⟨by omega, by rw [bse_coprime_zero_den ha_cop ha0, bse_coprime_zero_den hb_cop hb0]⟩
  · have hnat : a.num.val.natAbs * b.den.val = b.num.val.natAbs * a.den.val := by
      have h1 := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul] using h1
    have hda : a.den.val ∣ b.den.val := by
      have hdiv : a.den.val ∣ a.num.val.natAbs * b.den.val :=
        ⟨b.num.val.natAbs, by linarith⟩
      exact ha_cop.symm.dvd_of_dvd_mul_left hdiv
    have hdb : b.den.val ∣ a.den.val := by
      have hdiv : b.den.val ∣ b.num.val.natAbs * a.den.val :=
        ⟨a.num.val.natAbs, by linarith⟩
      exact hb_cop.symm.dvd_of_dvd_mul_left hdiv
    have hden_eq : a.den.val = b.den.val := Nat.dvd_antisymm hda hdb
    have hnum_eq : a.num.val = b.num.val := by
      have h1 : a.num.val * (b.den.val : ℤ) = b.num.val * (b.den.val : ℤ) := by
        simpa [hden_eq] using hcross
      exact mul_right_cancel₀ (by positivity) h1
    exact ⟨hnum_eq, hden_eq⟩

/-- Theorem 1: Complete functional specification and strict error precedence for
    `evaluate_balance_sheet_earnings_proof` (`ZeroCommonShares` < `ZeroPeriodCount` < `Overflow`). -/
theorem evaluate_balance_sheet_earnings_proof_spec
    (input : KernelBalanceSheetEarningsInput) :
    evaluate_balance_sheet_earnings_proof input ⦃ res =>
      match res with
      | core.result.Result.Err BalanceSheetEarningsKernelError.ZeroCommonShares =>
        input.common_shares.val = 0
      | core.result.Result.Err BalanceSheetEarningsKernelError.ZeroPeriodCount =>
        0 < input.common_shares.val ∧ input.period_count.val = 0
      | core.result.Result.Err BalanceSheetEarningsKernelError.Overflow =>
        0 < input.common_shares.val ∧ 0 < input.period_count.val
      | core.result.Result.Ok audit =>
        0 < input.common_shares.val ∧
        0 < input.period_count.val ∧
        audit.opening_common_equity.val =
          input.opening_net_working_capital.val +
            (input.opening_net_fixed_and_other_assets.val : ℤ) -
            (input.opening_senior_obligations.val : ℤ) ∧
        audit.ending_common_equity.val =
          input.ending_net_working_capital.val +
            (input.ending_net_fixed_and_other_assets.val : ℤ) -
            (input.ending_senior_obligations.val : ℤ) ∧
        audit.net_external_equity_inflow.val =
          (input.new_capital_stock_proceeds.val : ℤ) -
            (input.stock_repurchase_outlays.val : ℤ) ∧
        audit.nominal_working_capital_change.val =
          input.ending_net_working_capital.val -
            input.opening_net_working_capital.val ∧
        audit.real_working_capital_change.val =
          audit.nominal_working_capital_change.val -
            audit.net_external_equity_inflow.val ∧
        audit.net_fixed_asset_change.val =
          (input.ending_net_fixed_and_other_assets.val : ℤ) -
            (input.opening_net_fixed_and_other_assets.val : ℤ) ∧
        audit.senior_obligation_reduction.val =
          (input.opening_senior_obligations.val : ℤ) -
            (input.ending_senior_obligations.val : ℤ) ∧
        audit.reported_retained_earnings.val =
          input.reported_cumulative_earnings.val -
            (input.cumulative_dividends_paid.val : ℤ) ∧
        audit.verified_cumulative_earnings.val =
          audit.ending_common_equity.val - audit.opening_common_equity.val +
            (input.cumulative_dividends_paid.val : ℤ) -
            audit.net_external_equity_inflow.val ∧
        audit.verified_retained_earnings.val =
          audit.verified_cumulative_earnings.val -
            (input.cumulative_dividends_paid.val : ℤ) ∧
        audit.unaccounted_earnings_gap.val =
          input.reported_cumulative_earnings.val -
            audit.verified_cumulative_earnings.val ∧
        0 < audit.reported_annual_earnings.den.val ∧
        audit.reported_annual_earnings.num.val * (input.period_count.val : ℤ) =
          input.reported_cumulative_earnings.val * (audit.reported_annual_earnings.den.val : ℤ) ∧
        Nat.Coprime audit.reported_annual_earnings.num.val.natAbs
          audit.reported_annual_earnings.den.val ∧
        0 < audit.verified_annual_earnings.den.val ∧
        audit.verified_annual_earnings.num.val * (input.period_count.val : ℤ) =
          audit.verified_cumulative_earnings.val * (audit.verified_annual_earnings.den.val : ℤ) ∧
        Nat.Coprime audit.verified_annual_earnings.num.val.natAbs
          audit.verified_annual_earnings.den.val ∧
        0 < audit.unaccounted_gap_per_share.den.val ∧
        audit.unaccounted_gap_per_share.num.val * (input.common_shares.val : ℤ) =
          audit.unaccounted_earnings_gap.val * (audit.unaccounted_gap_per_share.den.val : ℤ) ∧
        Nat.Coprime audit.unaccounted_gap_per_share.num.val.natAbs
          audit.unaccounted_gap_per_share.den.val ∧
        0 < audit.reported_annual_eps.den.val ∧
        audit.reported_annual_eps.num.val *
            ((input.period_count.val : ℤ) * (input.common_shares.val : ℤ)) =
          input.reported_cumulative_earnings.val * (audit.reported_annual_eps.den.val : ℤ) ∧
        Nat.Coprime audit.reported_annual_eps.num.val.natAbs
          audit.reported_annual_eps.den.val ∧
        0 < audit.verified_annual_eps.den.val ∧
        audit.verified_annual_eps.num.val *
            ((input.period_count.val : ℤ) * (input.common_shares.val : ℤ)) =
          audit.verified_cumulative_earnings.val * (audit.verified_annual_eps.den.val : ℤ) ∧
        Nat.Coprime audit.verified_annual_eps.num.val.natAbs
          audit.verified_annual_eps.den.val ∧
        (audit.reported_earnings_overstated = true ↔ 0 < audit.unaccounted_earnings_gap.val) ∧
        (audit.masked_cumulative_loss = true ↔
          0 ≤ input.reported_cumulative_earnings.val ∧
            audit.verified_cumulative_earnings.val < 0) ∧
        (audit.working_capital_eroded_ex_financing = true ↔
          audit.real_working_capital_change.val < 0) ∧
        (audit.earnings_fully_corroborated = true ↔
          audit.unaccounted_earnings_gap.val = 0) ⦄ := by
  unfold evaluate_balance_sheet_earnings_proof
  by_cases hsh : input.common_shares = 0#u128
  · simp only [hsh, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hsh, ↓reduceIte]
    have hsh_pos : 0 < input.common_shares.val := bse_u128_pos hsh
    by_cases hper : input.period_count = 0#u128
    · simp only [hper, ↓reduceIte, WP.spec_ok]; exact ⟨hsh_pos, by decide⟩
    · simp only [hper, ↓reduceIte]
      have hper_pos : 0 < input.period_count.val := bse_u128_pos hper
      apply bse_bind_wp (bse_compute_verified_deltas_spec input); intro o ho
      cases o with
      | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hper_pos⟩
      | some d =>
        dsimp only at ho
        apply bse_bind_wp (reduce_rational_i128_spec
          input.reported_cumulative_earnings input.period_count); intro r hr
        cases r with
        | Err _ => rw [WP.spec_ok]; exact ⟨hsh_pos, hper_pos⟩
        | Ok rep_ann =>
          dsimp only at hr
          apply bse_bind_wp (reduce_rational_i128_spec
            d.verified_cumulative_earnings input.period_count); intro r1 hr1
          cases r1 with
          | Err _ => rw [WP.spec_ok]; exact ⟨hsh_pos, hper_pos⟩
          | Ok ver_ann =>
            dsimp only at hr1
            apply bse_bind_wp (reduce_rational_i128_spec
              d.unaccounted_earnings_gap input.common_shares); intro r2 hr2
            cases r2 with
            | Err _ => rw [WP.spec_ok]; exact ⟨hsh_pos, hper_pos⟩
            | Ok gap_ps =>
              dsimp only at hr2
              apply bse_bind_wp (bse_reduce_i128_over_product_spec
                input.reported_cumulative_earnings input.period_count
                input.common_shares); intro o1 ho1
              cases o1 with
              | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hper_pos⟩
              | some rep_eps =>
                dsimp only at ho1
                apply bse_bind_wp (bse_reduce_i128_over_product_spec
                  d.verified_cumulative_earnings input.period_count
                  input.common_shares); intro o2 ho2
                cases o2 with
                | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hper_pos⟩
                | some ver_eps =>
                  dsimp only at ho2
                  have hmasked_wp :
                      (if input.reported_cumulative_earnings >= 0#i128
                       then ok (decide (d.verified_cumulative_earnings < 0#i128))
                       else ok false) ⦃ b =>
                        b = true ↔
                          0 ≤ input.reported_cumulative_earnings.val ∧
                            d.verified_cumulative_earnings.val < 0 ⦄ := by
                    by_cases hrep : input.reported_cumulative_earnings >= 0#i128
                    · simp only [hrep, ↓reduceIte, WP.spec_ok]
                      have hrep_nn : 0 ≤ input.reported_cumulative_earnings.val := by scalar_tac
                      constructor
                      · intro h; exact ⟨hrep_nn, (bse_i128_lt_zero_iff _).mp h⟩
                      · intro ⟨_, hlt⟩; exact (bse_i128_lt_zero_iff _).mpr hlt
                    · simp only [hrep, ↓reduceIte, WP.spec_ok]
                      have hrep_neg : input.reported_cumulative_earnings.val < 0 := by scalar_tac
                      constructor
                      · intro h; exact Bool.noConfusion h
                      · intro ⟨hnn, _⟩; omega
                  apply bse_bind_wp hmasked_wp; intro b hb
                  rw [WP.spec_ok]
                  rcases ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
                  rcases hr with ⟨_, hra_den, hra_cross, hra_cop, _⟩
                  rcases hr1 with ⟨_, hva_den, hva_cross, hva_cop, _⟩
                  rcases hr2 with ⟨_, hgp_den, hgp_cross, hgp_cop, _⟩
                  rcases ho1 with ⟨hre_den, hre_cross, hre_cop⟩
                  rcases ho2 with ⟨hve_den, hve_cross, hve_cop⟩
                  refine ⟨hsh_pos, hper_pos, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                    hra_den, hra_cross, hra_cop,
                    hva_den, hva_cross, hva_cop,
                    hgp_den, hgp_cross, hgp_cop,
                    hre_den, hre_cross, hre_cop,
                    hve_den, hve_cross, hve_cop,
                    bse_i128_gt_zero_iff _, hb, bse_i128_lt_zero_iff _,
                    bse_i128_eq_zero_iff _⟩

/-- Theorem 2: Four-way physical conservation and annualized / per-share identities:
    `verified_cumulative_earnings = real_wc_change + net_fixed_change + senior_reduction + dividends`,
    `verified_retained_earnings = real_wc_change + net_fixed_change + senior_reduction`,
    `reported = verified + unaccounted_gap`, and exact annualized/per-share bridge. -/
theorem balance_sheet_earnings_four_way_conservation
    (input : KernelBalanceSheetEarningsInput)
    (audit : KernelBalanceSheetEarningsAudit)
    (h : evaluate_balance_sheet_earnings_proof input = ok (core.result.Result.Ok audit)) :
    audit.verified_cumulative_earnings.val =
      audit.real_working_capital_change.val +
      audit.net_fixed_asset_change.val +
      audit.senior_obligation_reduction.val +
      (input.cumulative_dividends_paid.val : ℤ) ∧
    audit.verified_retained_earnings.val =
      audit.real_working_capital_change.val +
      audit.net_fixed_asset_change.val +
      audit.senior_obligation_reduction.val ∧
    input.reported_cumulative_earnings.val =
      audit.verified_cumulative_earnings.val + audit.unaccounted_earnings_gap.val ∧
    audit.reported_retained_earnings.val =
      audit.verified_retained_earnings.val + audit.unaccounted_earnings_gap.val ∧
    (audit.reported_annual_earnings.num.val * (audit.verified_annual_earnings.den.val : ℤ) -
      audit.verified_annual_earnings.num.val * (audit.reported_annual_earnings.den.val : ℤ)) *
        (input.period_count.val : ℤ) =
      audit.unaccounted_earnings_gap.val *
        ((audit.reported_annual_earnings.den.val : ℤ) *
          (audit.verified_annual_earnings.den.val : ℤ)) ∧
    (audit.reported_annual_eps.num.val * (audit.verified_annual_eps.den.val : ℤ) -
      audit.verified_annual_eps.num.val * (audit.reported_annual_eps.den.val : ℤ)) *
        ((input.period_count.val : ℤ) * (input.common_shares.val : ℤ)) =
      audit.unaccounted_earnings_gap.val *
        ((audit.reported_annual_eps.den.val : ℤ) *
          (audit.verified_annual_eps.den.val : ℤ)) := by
  have hspec := evaluate_balance_sheet_earnings_proof_spec input
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    _, hra_cross, _, _, hva_cross, _, _, _, _,
    _, hre_cross, _, _, hve_cross, _, _, _, _, _⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [bse_cross_diff hra_cross hva_cross, h11]
  · rw [bse_cross_diff hre_cross hve_cross, h11]

/-- Theorem 3: U.S. Industrial Alcohol (1929-1938) masked cumulative loss law:
    whenever reported earnings are non-negative (`reported >= 0`) while balance-sheet
    equity growth plus dividends falls short of net external equity raised,
    the firm actually suffered a cumulative loss (`verified < 0`), `masked_cumulative_loss = true`,
    `reported_earnings_overstated = true`, `unaccounted_gap > reported >= 0`, and
    `verified_annual_eps < 0 <= reported_annual_eps`. -/
theorem balance_sheet_earnings_us_industrial_alcohol_masked_loss
    (input : KernelBalanceSheetEarningsInput)
    (audit : KernelBalanceSheetEarningsAudit)
    (h : evaluate_balance_sheet_earnings_proof input = ok (core.result.Result.Ok audit))
    (hrep_nn : 0 ≤ input.reported_cumulative_earnings.val)
    (hloss : audit.ending_common_equity.val - audit.opening_common_equity.val +
      (input.cumulative_dividends_paid.val : ℤ) < audit.net_external_equity_inflow.val) :
    audit.verified_cumulative_earnings.val < 0 ∧
    audit.masked_cumulative_loss = true ∧
    audit.reported_earnings_overstated = true ∧
    audit.earnings_fully_corroborated = false ∧
    input.reported_cumulative_earnings.val < audit.unaccounted_earnings_gap.val ∧
    audit.verified_annual_eps.num.val < 0 ∧
    0 ≤ audit.reported_annual_eps.num.val := by
  have hspec := evaluate_balance_sheet_earnings_proof_spec input
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨hsh_pos, hper_pos, _, _, _, _, _, _, _, _, h9, _, h11,
    _, _, _, _, _, _, _, _, _,
    hre_den, hre_cross, _, hve_den, hve_cross, _,
    hover, hmask, _, hcorr⟩
  have hver_neg : audit.verified_cumulative_earnings.val < 0 := by linarith
  have hgap_gt : input.reported_cumulative_earnings.val < audit.unaccounted_earnings_gap.val := by
    linarith
  have hgap_pos : 0 < audit.unaccounted_earnings_gap.val := by linarith
  have hps_pos : (0 : ℤ) < (input.period_count.val : ℤ) * (input.common_shares.val : ℤ) := by
    positivity
  have hve_neg : audit.verified_annual_eps.num.val < 0 := by
    have hprod : audit.verified_annual_eps.num.val *
        ((input.period_count.val : ℤ) * (input.common_shares.val : ℤ)) < 0 := by
      rw [hve_cross]
      exact mul_neg_of_neg_of_pos hver_neg (by positivity)
    exact (mul_neg_iff.mp hprod).resolve_left (by omega) |>.1
  have hre_nn : 0 ≤ audit.reported_annual_eps.num.val := by
    have hprod : 0 ≤ audit.reported_annual_eps.num.val *
        ((input.period_count.val : ℤ) * (input.common_shares.val : ℤ)) := by
      rw [hre_cross]
      exact mul_nonneg hrep_nn (by positivity)
    exact nonneg_of_mul_nonneg_left hprod hps_pos
  have hcorr_false : audit.earnings_fully_corroborated = false := by
    cases hc : audit.earnings_fully_corroborated
    · rfl
    · have := hcorr.mp hc; omega
  exact ⟨hver_neg, hmask.mpr ⟨hrep_nn, hver_neg⟩, hover.mpr hgap_pos, hcorr_false,
    hgap_gt, hve_neg, hre_nn⟩

/-- Theorem 4: Financing-masked working-capital erosion law:
    even when nominal net working capital rises or stays flat (`ending_wc >= opening_wc`),
    if net external equity raised exceeds the nominal working-capital gain,
    real working capital actually eroded (`real_working_capital_change < 0` and
    `working_capital_eroded_ex_financing = true`). -/
theorem balance_sheet_earnings_financing_masked_wc_erosion
    (input : KernelBalanceSheetEarningsInput)
    (audit : KernelBalanceSheetEarningsAudit)
    (h : evaluate_balance_sheet_earnings_proof input = ok (core.result.Result.Ok audit))
    (hnom_nn : 0 ≤ input.ending_net_working_capital.val - input.opening_net_working_capital.val)
    (hfin_exceeds :
      input.ending_net_working_capital.val - input.opening_net_working_capital.val <
        (input.new_capital_stock_proceeds.val : ℤ) - (input.stock_repurchase_outlays.val : ℤ)) :
    0 ≤ audit.nominal_working_capital_change.val ∧
    audit.real_working_capital_change.val < 0 ∧
    audit.working_capital_eroded_ex_financing = true ∧
    audit.real_working_capital_change.val < audit.nominal_working_capital_change.val := by
  have hspec := evaluate_balance_sheet_earnings_proof_spec input
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, h3, h4, h5, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hwc_erod, _⟩
  have hreal_neg : audit.real_working_capital_change.val < 0 := by linarith
  exact ⟨by linarith, hreal_neg, hwc_erod.mpr hreal_neg, by linarith⟩

/-- Theorem 5: Plymouth Cordage balance-sheet reallocation invariance:
    converting ending working capital into fixed assets or debt retirement while preserving
    ending common equity (`ending_wc + ending_fixed - ending_senior`) leaves verified
    cumulative earnings, verified retained earnings, unaccounted gap, annualized earnings,
    annual EPS, and all corroboration/overstatement/masked-loss flags strictly invariant. -/
theorem balance_sheet_earnings_reallocation_invariance
    (in1 in2 : KernelBalanceSheetEarningsInput)
    (a1 a2 : KernelBalanceSheetEarningsAudit)
    (h1 : evaluate_balance_sheet_earnings_proof in1 = ok (core.result.Result.Ok a1))
    (h2 : evaluate_balance_sheet_earnings_proof in2 = ok (core.result.Result.Ok a2))
    (hrep : in1.reported_cumulative_earnings = in2.reported_cumulative_earnings)
    (hdiv : in1.cumulative_dividends_paid = in2.cumulative_dividends_paid)
    (hproc : in1.new_capital_stock_proceeds = in2.new_capital_stock_proceeds)
    (hbuy : in1.stock_repurchase_outlays = in2.stock_repurchase_outlays)
    (hop_wc : in1.opening_net_working_capital = in2.opening_net_working_capital)
    (hop_fix : in1.opening_net_fixed_and_other_assets = in2.opening_net_fixed_and_other_assets)
    (hop_sen : in1.opening_senior_obligations = in2.opening_senior_obligations)
    (hsh : in1.common_shares = in2.common_shares)
    (hper : in1.period_count = in2.period_count)
    (hend_eq :
      in1.ending_net_working_capital.val +
        (in1.ending_net_fixed_and_other_assets.val : ℤ) -
        (in1.ending_senior_obligations.val : ℤ) =
      in2.ending_net_working_capital.val +
        (in2.ending_net_fixed_and_other_assets.val : ℤ) -
        (in2.ending_senior_obligations.val : ℤ)) :
    a1.ending_common_equity.val = a2.ending_common_equity.val ∧
    a1.verified_cumulative_earnings.val = a2.verified_cumulative_earnings.val ∧
    a1.verified_retained_earnings.val = a2.verified_retained_earnings.val ∧
    a1.unaccounted_earnings_gap.val = a2.unaccounted_earnings_gap.val ∧
    a1.verified_annual_earnings.num.val = a2.verified_annual_earnings.num.val ∧
    a1.verified_annual_earnings.den.val = a2.verified_annual_earnings.den.val ∧
    a1.unaccounted_gap_per_share.num.val = a2.unaccounted_gap_per_share.num.val ∧
    a1.unaccounted_gap_per_share.den.val = a2.unaccounted_gap_per_share.den.val ∧
    a1.verified_annual_eps.num.val = a2.verified_annual_eps.num.val ∧
    a1.verified_annual_eps.den.val = a2.verified_annual_eps.den.val ∧
    a1.reported_earnings_overstated = a2.reported_earnings_overstated ∧
    a1.masked_cumulative_loss = a2.masked_cumulative_loss ∧
    a1.earnings_fully_corroborated = a2.earnings_fully_corroborated := by
  have hs1 := evaluate_balance_sheet_earnings_proof_spec in1
  have hs2 := evaluate_balance_sheet_earnings_proof_spec in2
  rw [h1, WP.spec_ok] at hs1
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 with ⟨hsh1_pos, hper1_pos, hop1, hed1, hinf1, _, _, _, _, _, hv1, hvr1, hg1,
    _, _, _, hva1_den, hva1_cross, hva1_cop,
    hgp1_den, hgp1_cross, hgp1_cop,
    _, _, _, hve1_den, hve1_cross, hve1_cop,
    hov1, hmk1, _, hcr1⟩
  rcases hs2 with ⟨_, _, hop2, hed2, hinf2, _, _, _, _, _, hv2, hvr2, hg2,
    _, _, _, hva2_den, hva2_cross, hva2_cop,
    hgp2_den, hgp2_cross, hgp2_cop,
    _, _, _, hve2_den, hve2_cross, hve2_cop,
    hov2, hmk2, _, hcr2⟩
  have hopen_eq : a1.opening_common_equity.val = a2.opening_common_equity.val := by
    rw [hop1, hop2, hop_wc, hop_fix, hop_sen]
  have hend_eq' : a1.ending_common_equity.val = a2.ending_common_equity.val := by
    linarith [hed1, hed2, hend_eq]
  have hinf_eq : a1.net_external_equity_inflow.val = a2.net_external_equity_inflow.val := by
    rw [hinf1, hinf2, hproc, hbuy]
  have hv_eq : a1.verified_cumulative_earnings.val = a2.verified_cumulative_earnings.val := by
    rw [hv1, hv2, hdiv]; linarith
  have hvr_eq : a1.verified_retained_earnings.val = a2.verified_retained_earnings.val := by
    rw [hvr1, hvr2, hdiv]; linarith
  have hg_eq : a1.unaccounted_earnings_gap.val = a2.unaccounted_earnings_gap.val := by
    rw [hg1, hg2, hrep]; linarith
  rw [← hper] at hva2_cross hve2_cross
  rw [← hsh] at hgp2_cross hve2_cross
  have hva_eq := bse_reduced_i128_eq hva1_den hva2_den hva1_cop hva2_cop
    (bse_cross_eq (by omega) hva1_cross hva2_cross hv_eq)
  have hgp_eq := bse_reduced_i128_eq hgp1_den hgp2_den hgp1_cop hgp2_cop
    (bse_cross_eq (by omega) hgp1_cross hgp2_cross hg_eq)
  have hve_eq := bse_reduced_i128_eq hve1_den hve2_den hve1_cop hve2_cop
    (bse_cross_eq (by positivity) hve1_cross hve2_cross hv_eq)
  have hov_eq : a1.reported_earnings_overstated = a2.reported_earnings_overstated := by
    apply Bool.eq_iff_iff.mpr; rw [hov1, hov2, hg_eq]
  have hmk_eq : a1.masked_cumulative_loss = a2.masked_cumulative_loss := by
    apply Bool.eq_iff_iff.mpr; rw [hmk1, hmk2, hrep, hv_eq]
  have hcr_eq : a1.earnings_fully_corroborated = a2.earnings_fully_corroborated := by
    apply Bool.eq_iff_iff.mpr; rw [hcr1, hcr2, hg_eq]
  exact ⟨hend_eq', hv_eq, hvr_eq, hg_eq, hva_eq.1, hva_eq.2, hgp_eq.1, hgp_eq.2,
    hve_eq.1, hve_eq.2, hov_eq, hmk_eq, hcr_eq⟩

/-- Theorem 6: Full corroboration identity:
    `earnings_fully_corroborated = true` iff `reported = verified`, in which case
    annualized earnings and annual EPS match identically, `unaccounted_gap_per_share = 0/1`,
    `reported_earnings_overstated = false`, and `masked_cumulative_loss = false`. -/
theorem balance_sheet_earnings_full_corroboration_identity
    (input : KernelBalanceSheetEarningsInput)
    (audit : KernelBalanceSheetEarningsAudit)
    (h : evaluate_balance_sheet_earnings_proof input = ok (core.result.Result.Ok audit)) :
    (audit.earnings_fully_corroborated = true ↔
      input.reported_cumulative_earnings.val = audit.verified_cumulative_earnings.val) ∧
    (audit.earnings_fully_corroborated = true →
      audit.reported_retained_earnings.val = audit.verified_retained_earnings.val ∧
      audit.reported_annual_earnings.num.val = audit.verified_annual_earnings.num.val ∧
      audit.reported_annual_earnings.den.val = audit.verified_annual_earnings.den.val ∧
      audit.reported_annual_eps.num.val = audit.verified_annual_eps.num.val ∧
      audit.reported_annual_eps.den.val = audit.verified_annual_eps.den.val ∧
      audit.unaccounted_gap_per_share.num.val = 0 ∧
      audit.unaccounted_gap_per_share.den.val = 1 ∧
      audit.reported_earnings_overstated = false ∧
      audit.masked_cumulative_loss = false) := by
  have hspec := evaluate_balance_sheet_earnings_proof_spec input
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨hsh_pos, hper_pos, _, _, _, _, _, _, _, h8, _, h10, h11,
    hra_den, hra_cross, hra_cop,
    hva_den, hva_cross, hva_cop,
    _, hgp_cross, hgp_cop,
    hre_den, hre_cross, hre_cop,
    hve_den, hve_cross, hve_cop,
    hover, hmask, _, hcorr⟩
  constructor
  · rw [hcorr]; omega
  · intro hc
    have hgap0 : audit.unaccounted_earnings_gap.val = 0 := hcorr.mp hc
    have heq : input.reported_cumulative_earnings.val = audit.verified_cumulative_earnings.val := by
      omega
    have hann := bse_reduced_i128_eq hra_den hva_den hra_cop hva_cop
      (bse_cross_eq (by omega) hra_cross hva_cross heq)
    have heps := bse_reduced_i128_eq hre_den hve_den hre_cop hve_cop
      (bse_cross_eq (by positivity) hre_cross hve_cross heq)
    have hgp0 : audit.unaccounted_gap_per_share.num.val = 0 := by
      rw [hgap0, zero_mul] at hgp_cross
      exact (mul_eq_zero.mp hgp_cross).resolve_right (by omega)
    have hover_f : audit.reported_earnings_overstated = false := by
      cases ho : audit.reported_earnings_overstated
      · rfl
      · have := hover.mp ho; omega
    have hmask_f : audit.masked_cumulative_loss = false := by
      cases hm : audit.masked_cumulative_loss
      · rfl
      · have ⟨h1, h2⟩ := hmask.mp hm; omega
    exact ⟨by linarith, hann.1, hann.2, heps.1, heps.2, hgp0,
      bse_coprime_zero_den hgp_cop hgp0, hover_f, hmask_f⟩

/-- Theorem 7: Dividend cash-substitution invariance:
    paying `delta` additional cash dividends directly out of ending working capital
    (`div2 = div1 + delta`, `end_wc2 = end_wc1 - delta`) reduces ending common equity and
    verified retained earnings by `delta` while leaving `verified_cumulative_earnings`,
    `unaccounted_earnings_gap`, `verified_annual_earnings`, `verified_annual_eps`,
    and all corroboration/overstatement/masked-loss flags strictly invariant. -/
theorem balance_sheet_earnings_dividend_cash_substitution_invariance
    (in1 in2 : KernelBalanceSheetEarningsInput)
    (a1 a2 : KernelBalanceSheetEarningsAudit)
    (delta : ℤ)
    (h1 : evaluate_balance_sheet_earnings_proof in1 = ok (core.result.Result.Ok a1))
    (h2 : evaluate_balance_sheet_earnings_proof in2 = ok (core.result.Result.Ok a2))
    (hrep : in1.reported_cumulative_earnings = in2.reported_cumulative_earnings)
    (hproc : in1.new_capital_stock_proceeds = in2.new_capital_stock_proceeds)
    (hbuy : in1.stock_repurchase_outlays = in2.stock_repurchase_outlays)
    (hop_wc : in1.opening_net_working_capital = in2.opening_net_working_capital)
    (hop_fix : in1.opening_net_fixed_and_other_assets = in2.opening_net_fixed_and_other_assets)
    (hed_fix : in1.ending_net_fixed_and_other_assets = in2.ending_net_fixed_and_other_assets)
    (hop_sen : in1.opening_senior_obligations = in2.opening_senior_obligations)
    (hed_sen : in1.ending_senior_obligations = in2.ending_senior_obligations)
    (hsh : in1.common_shares = in2.common_shares)
    (hper : in1.period_count = in2.period_count)
    (hdiv_shift : (in2.cumulative_dividends_paid.val : ℤ) =
      (in1.cumulative_dividends_paid.val : ℤ) + delta)
    (hwc_shift : in2.ending_net_working_capital.val =
      in1.ending_net_working_capital.val - delta) :
    a2.ending_common_equity.val = a1.ending_common_equity.val - delta ∧
    a2.verified_retained_earnings.val = a1.verified_retained_earnings.val - delta ∧
    a2.verified_cumulative_earnings.val = a1.verified_cumulative_earnings.val ∧
    a2.unaccounted_earnings_gap.val = a1.unaccounted_earnings_gap.val ∧
    a2.verified_annual_earnings.num.val = a1.verified_annual_earnings.num.val ∧
    a2.verified_annual_earnings.den.val = a1.verified_annual_earnings.den.val ∧
    a2.verified_annual_eps.num.val = a1.verified_annual_eps.num.val ∧
    a2.verified_annual_eps.den.val = a1.verified_annual_eps.den.val ∧
    a2.reported_earnings_overstated = a1.reported_earnings_overstated ∧
    a2.masked_cumulative_loss = a1.masked_cumulative_loss ∧
    a2.earnings_fully_corroborated = a1.earnings_fully_corroborated := by
  have hs1 := evaluate_balance_sheet_earnings_proof_spec in1
  have hs2 := evaluate_balance_sheet_earnings_proof_spec in2
  rw [h1, WP.spec_ok] at hs1
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 with ⟨hsh1_pos, hper1_pos, hop1, hed1, hinf1, _, _, _, _, _, hv1, hvr1, hg1,
    _, _, _, hva1_den, hva1_cross, hva1_cop,
    _, _, _, _, _, _, hve1_den, hve1_cross, hve1_cop,
    hov1, hmk1, _, hcr1⟩
  rcases hs2 with ⟨_, _, hop2, hed2, hinf2, _, _, _, _, _, hv2, hvr2, hg2,
    _, _, _, hva2_den, hva2_cross, hva2_cop,
    _, _, _, _, _, _, hve2_den, hve2_cross, hve2_cop,
    hov2, hmk2, _, hcr2⟩
  have hopen_eq : a1.opening_common_equity.val = a2.opening_common_equity.val := by
    rw [hop1, hop2, hop_wc, hop_fix, hop_sen]
  have hinf_eq : a1.net_external_equity_inflow.val = a2.net_external_equity_inflow.val := by
    rw [hinf1, hinf2, hproc, hbuy]
  have hend_shift : a2.ending_common_equity.val = a1.ending_common_equity.val - delta := by
    rw [hed1, hed2, hed_fix, hed_sen]; linarith
  have hv_eq : a2.verified_cumulative_earnings.val = a1.verified_cumulative_earnings.val := by
    linarith [hv1, hv2, hopen_eq, hinf_eq, hend_shift, hdiv_shift]
  have hvr_shift : a2.verified_retained_earnings.val = a1.verified_retained_earnings.val - delta := by
    linarith [hvr1, hvr2, hv_eq, hdiv_shift]
  have hg_eq : a2.unaccounted_earnings_gap.val = a1.unaccounted_earnings_gap.val := by
    rw [hg1, hg2, hrep]; linarith
  rw [← hper] at hva2_cross hve2_cross
  rw [← hsh] at hve2_cross
  have hva_eq := bse_reduced_i128_eq hva2_den hva1_den hva2_cop hva1_cop
    (bse_cross_eq (by omega) hva2_cross hva1_cross hv_eq)
  have hve_eq := bse_reduced_i128_eq hve2_den hve1_den hve2_cop hve1_cop
    (bse_cross_eq (by positivity) hve2_cross hve1_cross hv_eq)
  have hov_eq : a2.reported_earnings_overstated = a1.reported_earnings_overstated := by
    apply Bool.eq_iff_iff.mpr; rw [hov1, hov2, hg_eq]
  have hmk_eq : a2.masked_cumulative_loss = a1.masked_cumulative_loss := by
    apply Bool.eq_iff_iff.mpr; rw [hmk1, hmk2, hrep, hv_eq]
  have hcr_eq : a2.earnings_fully_corroborated = a1.earnings_fully_corroborated := by
    apply Bool.eq_iff_iff.mpr; rw [hcr1, hcr2, hg_eq]
  exact ⟨hend_shift, hvr_shift, hv_eq, hg_eq, hva_eq.1, hva_eq.2, hve_eq.1, hve_eq.2,
    hov_eq, hmk_eq, hcr_eq⟩

/-- Theorem 8: Ending-asset and external-financing monotonicity:
    holding opening balance sheet, reported earnings, and dividends fixed,
    a higher ending common equity and lower net external equity inflow
    (a) increases `verified_cumulative_earnings`, `verified_annual_earnings`,
        and `verified_annual_eps` while decreasing `unaccounted_earnings_gap`, and
    (b) for fixed ending working capital, lower `net_external_equity_inflow`
        increases `real_working_capital_change`. -/
theorem balance_sheet_earnings_ending_asset_and_financing_monotonicity
    (in1 in2 : KernelBalanceSheetEarningsInput)
    (a1 a2 : KernelBalanceSheetEarningsAudit)
    (h1 : evaluate_balance_sheet_earnings_proof in1 = ok (core.result.Result.Ok a1))
    (h2 : evaluate_balance_sheet_earnings_proof in2 = ok (core.result.Result.Ok a2))
    (hrep : in1.reported_cumulative_earnings = in2.reported_cumulative_earnings)
    (hdiv : in1.cumulative_dividends_paid = in2.cumulative_dividends_paid)
    (hop_wc : in1.opening_net_working_capital = in2.opening_net_working_capital)
    (hop_fix : in1.opening_net_fixed_and_other_assets = in2.opening_net_fixed_and_other_assets)
    (hop_sen : in1.opening_senior_obligations = in2.opening_senior_obligations)
    (hper : in1.period_count = in2.period_count)
    (hsh : in1.common_shares = in2.common_shares)
    (hend_le :
      in1.ending_net_working_capital.val +
        (in1.ending_net_fixed_and_other_assets.val : ℤ) -
        (in1.ending_senior_obligations.val : ℤ) ≤
      in2.ending_net_working_capital.val +
        (in2.ending_net_fixed_and_other_assets.val : ℤ) -
        (in2.ending_senior_obligations.val : ℤ))
    (hinf_ge :
      (in2.new_capital_stock_proceeds.val : ℤ) - (in2.stock_repurchase_outlays.val : ℤ) ≤
      (in1.new_capital_stock_proceeds.val : ℤ) - (in1.stock_repurchase_outlays.val : ℤ)) :
    a1.verified_cumulative_earnings.val ≤ a2.verified_cumulative_earnings.val ∧
    a2.unaccounted_earnings_gap.val ≤ a1.unaccounted_earnings_gap.val ∧
    a1.verified_annual_earnings.num.val * (a2.verified_annual_earnings.den.val : ℤ) ≤
      a2.verified_annual_earnings.num.val * (a1.verified_annual_earnings.den.val : ℤ) ∧
    a1.verified_annual_eps.num.val * (a2.verified_annual_eps.den.val : ℤ) ≤
      a2.verified_annual_eps.num.val * (a1.verified_annual_eps.den.val : ℤ) ∧
    (in1.ending_net_working_capital = in2.ending_net_working_capital →
      a1.real_working_capital_change.val ≤ a2.real_working_capital_change.val) := by
  have hs1 := evaluate_balance_sheet_earnings_proof_spec in1
  have hs2 := evaluate_balance_sheet_earnings_proof_spec in2
  rw [h1, WP.spec_ok] at hs1
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 with ⟨hsh1_pos, hper1_pos, hop1, hed1, hinf1, hnom1, hreal1, _, _, _, hv1, _, hg1,
    _, _, _, hva1_den, hva1_cross, _, _, _, _, _, _, _, hve1_den, hve1_cross, _,
    _, _, _, _⟩
  rcases hs2 with ⟨_, _, hop2, hed2, hinf2, hnom2, hreal2, _, _, _, hv2, _, hg2,
    _, _, _, hva2_den, hva2_cross, _, _, _, _, _, _, _, hve2_den, hve2_cross, _,
    _, _, _, _⟩
  have hopen_eq : a1.opening_common_equity.val = a2.opening_common_equity.val := by
    rw [hop1, hop2, hop_wc, hop_fix, hop_sen]
  have hv_le : a1.verified_cumulative_earnings.val ≤ a2.verified_cumulative_earnings.val := by
    rw [hv1, hv2, hdiv]; linarith
  have hg_ge : a2.unaccounted_earnings_gap.val ≤ a1.unaccounted_earnings_gap.val := by
    rw [hg1, hg2, hrep]; linarith
  rw [← hper] at hva2_cross hve2_cross
  rw [← hsh] at hve2_cross
  have hva_le := bse_cross_le (by omega) (by positivity) (by positivity) hva1_cross hva2_cross hv_le
  have hve_le := bse_cross_le (by positivity) (by positivity) (by positivity) hve1_cross hve2_cross hv_le
  refine ⟨hv_le, hg_ge, hva_le, hve_le, ?_⟩
  intro hwc_eq
  rw [hreal1, hreal2, hnom1, hnom2, hop_wc, hwc_eq]
  linarith

end SecurityAnalysis
