/-
  Machine-checked proofs of Ch. 29-30 dividend policy, plowback conservation,
  payout/retention/growth identities, dividend coverage reciprocal law,
  stock-dividend zero-wealth ownership invariance, earned-surplus depletion,
  zero-stock-dividend identity, and cash-payout monotonicity (Graham and Dodd,
  Security Analysis, Ch. 29-30, pp. 379-406: Atchison, Union Pacific,
  stock-dividend surplus capitalization).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating
import SecurityAnalysis.LeaseCoverage
import SecurityAnalysis.DebtDiscount

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.participating
open SecurityAnalysis.Generated.lease_coverage
open SecurityAnalysis.Generated.debt_discount
open SecurityAnalysis.Generated.dividend_policy

namespace SecurityAnalysis

private theorem dp_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem dp_signedMagQ_of_i128 (x : Std.I128) :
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

private theorem dp_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have h2 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast hcross

private theorem div_i128_by_pos_rational_u128_spec
    (num : Std.I128) (denom : RationalU128) :
    div_i128_by_pos_rational_u128 num denom ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok out =>
          0 < denom.num.val ∧ 0 < denom.den.val ∧
          0 < out.den.val ∧ Nat.Coprime out.num.val.natAbs out.den.val ∧
          ratVal out = (num.val : ℚ) / ratU128Q denom ⦄ := by
  unfold div_i128_by_pos_rational_u128
  by_cases hn0 : denom.num = 0#u128
  · simp only [hn0, ↓reduceIte, WP.spec_ok]
  · simp only [hn0, ↓reduceIte]
    have hdn_pos : 0 < denom.num.val := by by_contra hle; exact hn0 (by scalar_tac)
    by_cases hd0 : denom.den = 0#u128
    · simp only [hd0, ↓reduceIte, WP.spec_ok]
    · simp only [hd0, ↓reduceIte]
      have hdd_pos : 0 < denom.den.val := by by_contra hle; exact hd0 (by scalar_tac)
      by_cases hnum0 : num = 0#i128
      · simp only [hnum0, ↓reduceIte, WP.spec_ok]
        refine ⟨hdn_pos, hdd_pos, by decide, by decide, ?_⟩
        simp [ratVal]
      · simp only [hnum0, ↓reduceIte]
        step as ⟨mag, hmag⟩
        step as ⟨r, hr⟩
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok quot_u =>
          dsimp only at hr
          rcases hr with ⟨_, _, _, hqd_pos, hq_cop, hq_eq⟩
          have h1u : ((1#u128 : Std.U128).val : ℚ) = 1 := by norm_num
          have hq_rat : ratU128Q quot_u = (mag.val : ℚ) / ratU128Q denom := by
            rw [hq_eq]; unfold ratU128Q; rw [h1u, div_one]
          by_cases hge : num >= 0#i128
          · have hnn : 0 ≤ num.val := by scalar_tac
            simp only [hge, ↓reduceIte]
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some pos =>
              dsimp only at ho
              have hpos_val : pos.val = (quot_u.num.val : Int) := ho.1
              have habs : pos.val.natAbs = quot_u.num.val := by omega
              refine ⟨hdn_pos, hdd_pos, hqd_pos, by rw [habs]; exact hq_cop, ?_⟩
              have hmag_q : (mag.val : ℚ) = (num.val : ℚ) := by
                have hnat : (num.val.natAbs : Int) = num.val := by omega
                have hq : ((num.val.natAbs : Int) : ℚ) = (num.val : ℚ) := by rw [hnat]
                rw [hmag]; simpa [Int.cast_natCast] using hq
              unfold ratVal; rw [hpos_val]; push_cast
              change ratU128Q quot_u = _
              rw [hq_rat, hmag_q]
          · have hneg : num.val < 0 := by scalar_tac
            simp only [hge, ↓reduceIte]
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some neg =>
              dsimp only at ho
              have hneg_val : neg.val = -(quot_u.num.val : Int) := ho
              have habs : neg.val.natAbs = quot_u.num.val := by omega
              refine ⟨hdn_pos, hdd_pos, hqd_pos, by rw [habs]; exact hq_cop, ?_⟩
              have hmag_q : (mag.val : ℚ) = -(num.val : ℚ) := by
                have hnat : (num.val.natAbs : Int) = -num.val := by omega
                have hq : ((num.val.natAbs : Int) : ℚ) = -(num.val : ℚ) := by rw [hnat]; push_cast; rfl
                rw [hmag]; simpa [Int.cast_natCast] using hq
              unfold ratVal; rw [hneg_val]; push_cast
              rw [neg_div]
              change -ratU128Q quot_u = _
              rw [hq_rat, hmag_q, neg_div, neg_neg]

/-- Exact postcondition bundle for a successful `evaluate_dividend_policy` run. -/
structure DividendPolicyOk (input : KernelDividendPolicyInput)
    (a : KernelDividendPolicyAudit) : Prop where
  opening_equity_pos : 0 < input.opening_common_book_equity.val
  opening_shares_pos : 0 < input.opening_common_shares.val
  stock_div_den_pos : 0 < input.stock_dividend_den.val
  holder_le_opening : input.sample_holder_shares.val ≤ input.opening_common_shares.val
  retained_eq :
    a.retained_earnings.val =
      input.net_income_to_common.val - (input.cash_dividends.val : Int)
  ending_equity_eq :
    a.ending_common_book_equity.val =
      (input.opening_common_book_equity.val : Int) + a.retained_earnings.val
  new_shares_den_pos : 0 < a.new_stock_dividend_shares.den.val
  new_shares_eq :
    ratU128Q a.new_stock_dividend_shares =
      (input.opening_common_shares.val : ℚ) *
        ((input.stock_dividend_num.val : ℚ) / (input.stock_dividend_den.val : ℚ))
  ending_shares_den_pos : 0 < a.ending_common_shares.den.val
  ending_shares_eq :
    ratU128Q a.ending_common_shares =
      (input.opening_common_shares.val : ℚ) + ratU128Q a.new_stock_dividend_shares
  surplus_transfer_den_pos : 0 < a.stock_dividend_surplus_transfer.den.val
  surplus_transfer_eq :
    ratU128Q a.stock_dividend_surplus_transfer =
      (input.capitalized_surplus_per_new_share.val : ℚ) *
        ratU128Q a.new_stock_dividend_shares
  net_surplus_change_den_pos : 0 < a.net_earned_surplus_change.den.val
  net_surplus_change_coprime :
    Nat.Coprime a.net_earned_surplus_change.num.val.natAbs
      a.net_earned_surplus_change.den.val
  net_surplus_change_eq :
    ratVal a.net_earned_surplus_change =
      (a.retained_earnings.val : ℚ) - ratU128Q a.stock_dividend_surplus_transfer
  ending_surplus_den_pos : 0 < a.ending_earned_surplus.den.val
  ending_surplus_coprime :
    Nat.Coprime a.ending_earned_surplus.num.val.natAbs a.ending_earned_surplus.den.val
  ending_surplus_eq :
    ratVal a.ending_earned_surplus =
      (input.opening_earned_surplus.val : ℚ) + ratVal a.net_earned_surplus_change
  surplus_depleted_iff :
    a.earned_surplus_depleted = true ↔ ratVal a.net_earned_surplus_change < 0
  roe_den_pos : 0 < a.roe.den.val
  roe_coprime : Nat.Coprime a.roe.num.val.natAbs a.roe.den.val
  roe_eq :
    ratVal a.roe =
      (input.net_income_to_common.val : ℚ) / (input.opening_common_book_equity.val : ℚ)
  payout_spec :
    match a.payout_ratio with
    | none => input.net_income_to_common.val ≤ 0
    | some p =>
        0 < input.net_income_to_common.val ∧ 0 < p.den.val ∧
        Nat.Coprime p.num.val p.den.val ∧
        ratU128Q p = (input.cash_dividends.val : ℚ) / (input.net_income_to_common.val : ℚ)
  retention_spec :
    match a.retention_ratio with
    | none => input.net_income_to_common.val ≤ 0
    | some b =>
        0 < input.net_income_to_common.val ∧ 0 < b.den.val ∧
        Nat.Coprime b.num.val.natAbs b.den.val ∧
        ratVal b = (a.retained_earnings.val : ℚ) / (input.net_income_to_common.val : ℚ)
  coverage_spec :
    match a.dividend_coverage with
    | none => input.cash_dividends.val = 0 ∨ input.net_income_to_common.val < 0
    | some c =>
        0 < input.cash_dividends.val ∧ 0 ≤ input.net_income_to_common.val ∧
        0 < c.den.val ∧ Nat.Coprime c.num.val c.den.val ∧
        ratU128Q c = (input.net_income_to_common.val : ℚ) / (input.cash_dividends.val : ℚ)
  growth_den_pos : 0 < a.sustainable_book_growth_rate.den.val
  growth_coprime :
    Nat.Coprime a.sustainable_book_growth_rate.num.val.natAbs
      a.sustainable_book_growth_rate.den.val
  growth_eq :
    ratVal a.sustainable_book_growth_rate =
      (a.retained_earnings.val : ℚ) / (input.opening_common_book_equity.val : ℚ)
  pre_eps_den_pos : 0 < a.pre_split_eps.den.val
  pre_eps_coprime :
    Nat.Coprime a.pre_split_eps.num.val.natAbs a.pre_split_eps.den.val
  pre_eps_eq :
    ratVal a.pre_split_eps =
      (input.net_income_to_common.val : ℚ) / (input.opening_common_shares.val : ℚ)
  post_eps_den_pos : 0 < a.post_stock_dividend_eps.den.val
  post_eps_coprime :
    Nat.Coprime a.post_stock_dividend_eps.num.val.natAbs a.post_stock_dividend_eps.den.val
  post_eps_eq :
    ratVal a.post_stock_dividend_eps =
      (input.net_income_to_common.val : ℚ) / ratU128Q a.ending_common_shares
  pre_bvps_den_pos : 0 < a.pre_split_ending_bvps.den.val
  pre_bvps_coprime :
    Nat.Coprime a.pre_split_ending_bvps.num.val.natAbs a.pre_split_ending_bvps.den.val
  pre_bvps_eq :
    ratVal a.pre_split_ending_bvps =
      (a.ending_common_book_equity.val : ℚ) / (input.opening_common_shares.val : ℚ)
  post_bvps_den_pos : 0 < a.post_stock_dividend_ending_bvps.den.val
  post_bvps_coprime :
    Nat.Coprime a.post_stock_dividend_ending_bvps.num.val.natAbs
      a.post_stock_dividend_ending_bvps.den.val
  post_bvps_eq :
    ratVal a.post_stock_dividend_ending_bvps =
      (a.ending_common_book_equity.val : ℚ) / ratU128Q a.ending_common_shares
  holder_shares_den_pos : 0 < a.holder_shares_after.den.val
  holder_shares_eq :
    ratU128Q a.holder_shares_after =
      (input.sample_holder_shares.val : ℚ) *
        (1 + (input.stock_dividend_num.val : ℚ) / (input.stock_dividend_den.val : ℚ))
  holder_before_den_pos : 0 < a.holder_ownership_before.den.val
  holder_before_coprime :
    Nat.Coprime a.holder_ownership_before.num.val a.holder_ownership_before.den.val
  holder_before_eq :
    ratU128Q a.holder_ownership_before =
      (input.sample_holder_shares.val : ℚ) / (input.opening_common_shares.val : ℚ)
  holder_after_den_pos : 0 < a.holder_ownership_after.den.val
  holder_after_coprime :
    Nat.Coprime a.holder_ownership_after.num.val a.holder_ownership_after.den.val
  holder_after_eq :
    ratU128Q a.holder_ownership_after =
      ratU128Q a.holder_shares_after / ratU128Q a.ending_common_shares

/-- Shared per-share, growth, and holder-ownership tail evaluated in every
    branch of `finalize_dividend_ratios_and_per_share`. -/
private def evalDivTail
    (input : KernelDividendPolicyInput)
    (retained_earnings ending_common_book_equity : Std.I128)
    (new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer : RationalU128)
    (net_earned_surplus_change ending_earned_surplus roe : RationalI128)
    (payout_ratio : Option RationalU128)
    (retention_ratio : Option RationalI128)
    (dividend_coverage : Option RationalU128) :
    Result (core.result.Result KernelDividendPolicyAudit DividendPolicyKernelError) := do
  let r4 ←
    subsidiary_earnings.reduce_rational_i128 retained_earnings
      input.opening_common_book_equity
  match r4 with
  | core.result.Result.Ok sustainable_book_growth_rate =>
    let r5 ←
      subsidiary_earnings.reduce_rational_i128
        input.net_income_to_common input.opening_common_shares
    match r5 with
    | core.result.Result.Ok pre_split_eps =>
      let r6 ←
        dividend_policy.div_i128_by_pos_rational_u128
          input.net_income_to_common ending_common_shares
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r6
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r7 ←
          subsidiary_earnings.reduce_rational_i128
            ending_common_book_equity input.opening_common_shares
        match r7 with
        | core.result.Result.Ok pre_split_ending_bvps =>
          let r8 ←
            dividend_policy.div_i128_by_pos_rational_u128
              ending_common_book_equity ending_common_shares
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let r9 ←
              participating.scale_u128_by_ratio
                input.sample_holder_shares input.stock_dividend_num
                input.stock_dividend_den
            match r9 with
            | core.result.Result.Ok holder_new_shares =>
              let r10 ←
                participating.add_u128_and_rational
                  input.sample_holder_shares holder_new_shares
              match r10 with
              | core.result.Result.Ok holder_shares_after =>
                let r11 ←
                  antidilution.reduce_rational_u128
                    input.sample_holder_shares input.opening_common_shares
                match r11 with
                | core.result.Result.Ok holder_ownership_before =>
                  let r12 ←
                    lease_coverage.div_rational_u128
                      holder_shares_after ending_common_shares
                  match r12 with
                  | core.result.Result.Ok holder_ownership_after =>
                    ok (core.result.Result.Ok
                      {
                        retained_earnings,
                        ending_common_book_equity,
                        new_stock_dividend_shares,
                        ending_common_shares,
                        stock_dividend_surplus_transfer,
                        net_earned_surplus_change,
                        ending_earned_surplus,
                        earned_surplus_depleted :=
                          (net_earned_surplus_change.num < 0#i128),
                        roe,
                        payout_ratio,
                        retention_ratio,
                        dividend_coverage,
                        sustainable_book_growth_rate,
                        pre_split_eps,
                        post_stock_dividend_eps := val,
                        pre_split_ending_bvps,
                        post_stock_dividend_ending_bvps := val1,
                        holder_shares_after,
                        holder_ownership_before,
                        holder_ownership_after
                      })
                  | core.result.Result.Err _ =>
                    ok (core.result.Result.Err DividendPolicyKernelError.Overflow)
                | core.result.Result.Err _ =>
                  ok (core.result.Result.Err DividendPolicyKernelError.Overflow)
              | core.result.Result.Err _ =>
                ok (core.result.Result.Err DividendPolicyKernelError.Overflow)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err DividendPolicyKernelError.Overflow)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              KernelDividendPolicyAudit
              (core.convert.FromSame DividendPolicyKernelError) residual
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err DividendPolicyKernelError.Overflow)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          KernelDividendPolicyAudit
          (core.convert.FromSame DividendPolicyKernelError) residual
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err DividendPolicyKernelError.Overflow)
  | core.result.Result.Err _ =>
    ok (core.result.Result.Err DividendPolicyKernelError.Overflow)

private theorem evalDivTail_spec
    (input : KernelDividendPolicyInput)
    (retained_earnings ending_common_book_equity : Std.I128)
    (new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer : RationalU128)
    (net_earned_surplus_change ending_earned_surplus roe : RationalI128)
    (payout_ratio : Option RationalU128)
    (retention_ratio : Option RationalI128)
    (dividend_coverage : Option RationalU128)
    (heq_pos : 0 < input.opening_common_book_equity.val)
    (hsh_pos : 0 < input.opening_common_shares.val)
    (hsd_pos : 0 < input.stock_dividend_den.val)
    (hhold_le : input.sample_holder_shares.val ≤ input.opening_common_shares.val)
    (hret : retained_earnings.val = input.net_income_to_common.val - (input.cash_dividends.val : Int))
    (heeq : ending_common_book_equity.val = (input.opening_common_book_equity.val : Int) + retained_earnings.val)
    (hns_den : 0 < new_stock_dividend_shares.den.val)
    (hns_eq : ratU128Q new_stock_dividend_shares =
      (input.opening_common_shares.val : ℚ) *
        ((input.stock_dividend_num.val : ℚ) / (input.stock_dividend_den.val : ℚ)))
    (hes_den : 0 < ending_common_shares.den.val)
    (hes_eq : ratU128Q ending_common_shares =
      (input.opening_common_shares.val : ℚ) + ratU128Q new_stock_dividend_shares)
    (hst_den : 0 < stock_dividend_surplus_transfer.den.val)
    (hst_eq : ratU128Q stock_dividend_surplus_transfer =
      (input.capitalized_surplus_per_new_share.val : ℚ) * ratU128Q new_stock_dividend_shares)
    (hnsc_den : 0 < net_earned_surplus_change.den.val)
    (hnsc_cop : Nat.Coprime net_earned_surplus_change.num.val.natAbs net_earned_surplus_change.den.val)
    (hnsc_eq : ratVal net_earned_surplus_change =
      (retained_earnings.val : ℚ) - ratU128Q stock_dividend_surplus_transfer)
    (hends_den : 0 < ending_earned_surplus.den.val)
    (hends_cop : Nat.Coprime ending_earned_surplus.num.val.natAbs ending_earned_surplus.den.val)
    (hends_eq : ratVal ending_earned_surplus =
      (input.opening_earned_surplus.val : ℚ) + ratVal net_earned_surplus_change)
    (hroe_den : 0 < roe.den.val)
    (hroe_cop : Nat.Coprime roe.num.val.natAbs roe.den.val)
    (hroe_eq : ratVal roe =
      (input.net_income_to_common.val : ℚ) / (input.opening_common_book_equity.val : ℚ))
    (hpayout : match payout_ratio with
      | none => input.net_income_to_common.val ≤ 0
      | some p =>
          0 < input.net_income_to_common.val ∧ 0 < p.den.val ∧
          Nat.Coprime p.num.val p.den.val ∧
          ratU128Q p = (input.cash_dividends.val : ℚ) / (input.net_income_to_common.val : ℚ))
    (hretention : match retention_ratio with
      | none => input.net_income_to_common.val ≤ 0
      | some b =>
          0 < input.net_income_to_common.val ∧ 0 < b.den.val ∧
          Nat.Coprime b.num.val.natAbs b.den.val ∧
          ratVal b = (retained_earnings.val : ℚ) / (input.net_income_to_common.val : ℚ))
    (hcov : match dividend_coverage with
      | none => input.cash_dividends.val = 0 ∨ input.net_income_to_common.val < 0
      | some c =>
          0 < input.cash_dividends.val ∧ 0 ≤ input.net_income_to_common.val ∧
          0 < c.den.val ∧ Nat.Coprime c.num.val c.den.val ∧
          ratU128Q c = (input.net_income_to_common.val : ℚ) / (input.cash_dividends.val : ℚ)) :
    evalDivTail input retained_earnings ending_common_book_equity
      new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer
      net_earned_surplus_change ending_earned_surplus roe
      payout_ratio retention_ratio dividend_coverage ⦃ res =>
        match res with
        | core.result.Result.Err _ => True
        | core.result.Result.Ok a => DividendPolicyOk input a ⦄ := by
  unfold evalDivTail
  step as ⟨r4, hr4⟩
  cases r4 with
  | Err _ => simp only [WP.spec_ok]
  | Ok g_rate =>
    dsimp only at hr4
    rcases hr4 with ⟨_, hg_den, _, hg_cop, hg_eq⟩
    step as ⟨r5, hr5⟩
    cases r5 with
    | Err _ => simp only [WP.spec_ok]
    | Ok pre_eps =>
      dsimp only at hr5
      rcases hr5 with ⟨_, hpe_den, _, hpe_cop, hpe_eq⟩
      apply dp_bind_wp (div_i128_by_pos_rational_u128_spec input.net_income_to_common ending_common_shares)
      intro r6 hr6
      cases r6 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok post_eps =>
        dsimp only at hr6
        rcases hr6 with ⟨_, _, hpoe_den, hpoe_cop, hpoe_eq⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        step as ⟨r7, hr7⟩
        cases r7 with
        | Err _ => simp only [WP.spec_ok]
        | Ok pre_bvps =>
          dsimp only at hr7
          rcases hr7 with ⟨_, hpb_den, _, hpb_cop, hpb_eq⟩
          apply dp_bind_wp (div_i128_by_pos_rational_u128_spec ending_common_book_equity ending_common_shares)
          intro r8 hr8
          cases r8 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok, WP.spec_ok]
          | Ok post_bvps =>
            dsimp only at hr8
            rcases hr8 with ⟨_, _, hpob_den, hpob_cop, hpob_eq⟩
            simp only [bind_tc_ok]
            step as ⟨r9, hr9⟩
            cases r9 with
            | Err _ => simp only [WP.spec_ok]
            | Ok holder_new =>
              dsimp only at hr9
              rcases hr9 with ⟨_, _, hhn_eq⟩
              step as ⟨r10, hr10⟩
              cases r10 with
              | Err _ => simp only [WP.spec_ok]
              | Ok holder_after =>
                dsimp only at hr10
                rcases hr10 with ⟨_, hha_den, hha_eq⟩
                step as ⟨r11, hr11⟩
                cases r11 with
                | Err _ => simp only [WP.spec_ok]
                | Ok holder_before =>
                  dsimp only at hr11
                  rcases hr11 with ⟨_, hhb_den, hhb_cross, hhb_cop⟩
                  step as ⟨r12, hr12⟩
                  cases r12 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok holder_own_after =>
                    dsimp only at hr12
                    rcases hr12 with ⟨_, _, _, hhoa_den, hhoa_cop, hhoa_eq⟩
                    have hdep_iff :
                        decide (net_earned_surplus_change.num < 0#i128) = true ↔
                          ratVal net_earned_surplus_change < 0 := by
                      have hd_q : (0 : ℚ) < (net_earned_surplus_change.den.val : ℚ) := by
                        exact_mod_cast hnsc_den
                      constructor
                      · intro hdec
                        have hlt : net_earned_surplus_change.num < 0#i128 := of_decide_eq_true hdec
                        have hneg_i : net_earned_surplus_change.num.val < 0 := by scalar_tac
                        unfold ratVal
                        rw [div_lt_iff₀ hd_q]
                        have hneg_q : (net_earned_surplus_change.num.val : ℚ) < 0 := by
                          exact_mod_cast hneg_i
                        linarith
                      · intro hlt_q
                        unfold ratVal at hlt_q
                        have hnum_q : (net_earned_surplus_change.num.val : ℚ) < 0 := by
                          by_contra hge
                          have : 0 ≤ (net_earned_surplus_change.num.val : ℚ) /
                              (net_earned_surplus_change.den.val : ℚ) :=
                            div_nonneg (by linarith) (le_of_lt hd_q)
                          linarith
                        have hnum_i : net_earned_surplus_change.num.val < 0 := by exact_mod_cast hnum_q
                        exact decide_eq_true (by scalar_tac)
                    have hha_rat :
                        ratU128Q holder_after =
                          (input.sample_holder_shares.val : ℚ) *
                            (1 + (input.stock_dividend_num.val : ℚ) /
                              (input.stock_dividend_den.val : ℚ)) := by
                      rw [hha_eq, hhn_eq]; ring
                    have hhb_rat :
                        ratU128Q holder_before =
                          (input.sample_holder_shares.val : ℚ) /
                            (input.opening_common_shares.val : ℚ) :=
                      dp_ratU128Q_of_reduce holder_before input.sample_holder_shares.val
                        input.opening_common_shares.val hhb_den hsh_pos hhb_cross
                    refine {
                      opening_equity_pos := heq_pos
                      opening_shares_pos := hsh_pos
                      stock_div_den_pos := hsd_pos
                      holder_le_opening := hhold_le
                      retained_eq := hret
                      ending_equity_eq := heeq
                      new_shares_den_pos := hns_den
                      new_shares_eq := hns_eq
                      ending_shares_den_pos := hes_den
                      ending_shares_eq := hes_eq
                      surplus_transfer_den_pos := hst_den
                      surplus_transfer_eq := hst_eq
                      net_surplus_change_den_pos := hnsc_den
                      net_surplus_change_coprime := hnsc_cop
                      net_surplus_change_eq := hnsc_eq
                      ending_surplus_den_pos := hends_den
                      ending_surplus_coprime := hends_cop
                      ending_surplus_eq := hends_eq
                      surplus_depleted_iff := hdep_iff
                      roe_den_pos := hroe_den
                      roe_coprime := hroe_cop
                      roe_eq := hroe_eq
                      payout_spec := hpayout
                      retention_spec := hretention
                      coverage_spec := hcov
                      growth_den_pos := hg_den
                      growth_coprime := hg_cop
                      growth_eq := hg_eq
                      pre_eps_den_pos := hpe_den
                      pre_eps_coprime := hpe_cop
                      pre_eps_eq := hpe_eq
                      post_eps_den_pos := hpoe_den
                      post_eps_coprime := hpoe_cop
                      post_eps_eq := hpoe_eq
                      pre_bvps_den_pos := hpb_den
                      pre_bvps_coprime := hpb_cop
                      pre_bvps_eq := hpb_eq
                      post_bvps_den_pos := hpob_den
                      post_bvps_coprime := hpob_cop
                      post_bvps_eq := hpob_eq
                      holder_shares_den_pos := hha_den
                      holder_shares_eq := hha_rat
                      holder_before_den_pos := hhb_den
                      holder_before_coprime := hhb_cop
                      holder_before_eq := hhb_rat
                      holder_after_den_pos := hhoa_den
                      holder_after_coprime := hhoa_cop
                      holder_after_eq := hhoa_eq
                    }

private theorem finalize_dividend_ratios_and_per_share_spec
    (input : KernelDividendPolicyInput)
    (retained_earnings ending_common_book_equity : Std.I128)
    (new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer : RationalU128)
    (net_earned_surplus_change ending_earned_surplus : RationalI128)
    (heq_pos : 0 < input.opening_common_book_equity.val)
    (hsh_pos : 0 < input.opening_common_shares.val)
    (hsd_pos : 0 < input.stock_dividend_den.val)
    (hhold_le : input.sample_holder_shares.val ≤ input.opening_common_shares.val)
    (hret : retained_earnings.val = input.net_income_to_common.val - (input.cash_dividends.val : Int))
    (heeq : ending_common_book_equity.val = (input.opening_common_book_equity.val : Int) + retained_earnings.val)
    (hns_den : 0 < new_stock_dividend_shares.den.val)
    (hns_eq : ratU128Q new_stock_dividend_shares =
      (input.opening_common_shares.val : ℚ) *
        ((input.stock_dividend_num.val : ℚ) / (input.stock_dividend_den.val : ℚ)))
    (hes_den : 0 < ending_common_shares.den.val)
    (hes_eq : ratU128Q ending_common_shares =
      (input.opening_common_shares.val : ℚ) + ratU128Q new_stock_dividend_shares)
    (hst_den : 0 < stock_dividend_surplus_transfer.den.val)
    (hst_eq : ratU128Q stock_dividend_surplus_transfer =
      (input.capitalized_surplus_per_new_share.val : ℚ) * ratU128Q new_stock_dividend_shares)
    (hnsc_den : 0 < net_earned_surplus_change.den.val)
    (hnsc_cop : Nat.Coprime net_earned_surplus_change.num.val.natAbs net_earned_surplus_change.den.val)
    (hnsc_eq : ratVal net_earned_surplus_change =
      (retained_earnings.val : ℚ) - ratU128Q stock_dividend_surplus_transfer)
    (hends_den : 0 < ending_earned_surplus.den.val)
    (hends_cop : Nat.Coprime ending_earned_surplus.num.val.natAbs ending_earned_surplus.den.val)
    (hends_eq : ratVal ending_earned_surplus =
      (input.opening_earned_surplus.val : ℚ) + ratVal net_earned_surplus_change) :
    finalize_dividend_ratios_and_per_share input retained_earnings ending_common_book_equity
      new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer
      net_earned_surplus_change ending_earned_surplus ⦃ res =>
        match res with
        | core.result.Result.Err _ => True
        | core.result.Result.Ok a => DividendPolicyOk input a ⦄ := by
  unfold finalize_dividend_ratios_and_per_share
  step as ⟨r, hr⟩
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok roe =>
    dsimp only at hr
    rcases hr with ⟨_, hroe_den, _, hroe_cop, hroe_eq⟩
    by_cases hni_pos : input.net_income_to_common > 0#i128
    · have hni_gt0 : 0 < input.net_income_to_common.val := by scalar_tac
      have hni_ge : input.net_income_to_common >= 0#i128 := by scalar_tac
      simp only [hni_pos, ↓reduceIte]
      step as ⟨o, ho⟩
      cases o with
      | none => simp only [WP.spec_ok]
      | some ni_u =>
        dsimp only at ho
        have hniu_eq : (ni_u.val : Int) = input.net_income_to_common.val := ho.1
        have hniu_pos : 0 < ni_u.val := by omega
        have hniu_q : (ni_u.val : ℚ) = (input.net_income_to_common.val : ℚ) := by
          exact_mod_cast hniu_eq
        step as ⟨r1, hr1⟩
        cases r1 with
        | Err _ => simp only [WP.spec_ok]
        | Ok payout =>
          dsimp only at hr1
          rcases hr1 with ⟨_, hp_den, hp_cross, hp_cop⟩
          have hp_spec :
              0 < input.net_income_to_common.val ∧ 0 < payout.den.val ∧
              Nat.Coprime payout.num.val payout.den.val ∧
              ratU128Q payout =
                (input.cash_dividends.val : ℚ) / (input.net_income_to_common.val : ℚ) := by
            refine ⟨hni_gt0, hp_den, hp_cop, ?_⟩
            rw [← hniu_q]
            exact dp_ratU128Q_of_reduce payout input.cash_dividends.val ni_u.val hp_den hniu_pos hp_cross
          step as ⟨r2, hr2⟩
          cases r2 with
          | Err _ => simp only [WP.spec_ok]
          | Ok retention =>
            dsimp only at hr2
            rcases hr2 with ⟨_, hb_den, _, hb_cop, hb_eq⟩
            have hb_spec :
                0 < input.net_income_to_common.val ∧ 0 < retention.den.val ∧
                Nat.Coprime retention.num.val.natAbs retention.den.val ∧
                ratVal retention =
                  (retained_earnings.val : ℚ) / (input.net_income_to_common.val : ℚ) :=
              ⟨hni_gt0, hb_den, hb_cop, by rw [hb_eq, hniu_q]⟩
            by_cases hcd_pos : input.cash_dividends > 0#u128
            · have hcd_gt0 : 0 < input.cash_dividends.val := by scalar_tac
              simp only [hcd_pos, hni_ge, ↓reduceIte]
              step as ⟨r3, hr3⟩
              cases r3 with
              | Err _ => simp only [WP.spec_ok]
              | Ok cov =>
                dsimp only at hr3
                rcases hr3 with ⟨_, hc_den, hc_cross, hc_cop⟩
                have hc_spec :
                    0 < input.cash_dividends.val ∧ 0 ≤ input.net_income_to_common.val ∧
                    0 < cov.den.val ∧ Nat.Coprime cov.num.val cov.den.val ∧
                    ratU128Q cov =
                      (input.net_income_to_common.val : ℚ) / (input.cash_dividends.val : ℚ) := by
                  refine ⟨hcd_gt0, le_of_lt hni_gt0, hc_den, hc_cop, ?_⟩
                  rw [← hniu_q]
                  exact dp_ratU128Q_of_reduce cov ni_u.val input.cash_dividends.val hc_den hcd_gt0 hc_cross
                exact evalDivTail_spec input retained_earnings ending_common_book_equity
                  new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer
                  net_earned_surplus_change ending_earned_surplus roe
                  (some payout) (some retention) (some cov)
                  heq_pos hsh_pos hsd_pos hhold_le hret heeq
                  hns_den hns_eq hes_den hes_eq hst_den hst_eq
                  hnsc_den hnsc_cop hnsc_eq hends_den hends_cop hends_eq
                  hroe_den hroe_cop hroe_eq hp_spec hb_spec hc_spec
            · have hcd_eq0 : input.cash_dividends.val = 0 := by scalar_tac
              simp only [hcd_pos, ↓reduceIte]
              exact evalDivTail_spec input retained_earnings ending_common_book_equity
                new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer
                net_earned_surplus_change ending_earned_surplus roe
                (some payout) (some retention) none
                heq_pos hsh_pos hsd_pos hhold_le hret heeq
                hns_den hns_eq hes_den hes_eq hst_den hst_eq
                hnsc_den hnsc_cop hnsc_eq hends_den hends_cop hends_eq
                hroe_den hroe_cop hroe_eq hp_spec hb_spec (Or.inl hcd_eq0)
    · have hni_le0 : input.net_income_to_common.val ≤ 0 := by scalar_tac
      simp only [hni_pos, ↓reduceIte]
      by_cases hcd_pos : input.cash_dividends > 0#u128
      · have hcd_gt0 : 0 < input.cash_dividends.val := by scalar_tac
        simp only [hcd_pos, ↓reduceIte]
        by_cases hni_ge : input.net_income_to_common >= 0#i128
        · have hni_nn : 0 ≤ input.net_income_to_common.val := by scalar_tac
          simp only [hni_ge, ↓reduceIte]
          step as ⟨o, ho⟩
          cases o with
          | none => simp only [WP.spec_ok]
          | some ni_u =>
            dsimp only at ho
            have hniu_eq : (ni_u.val : Int) = input.net_income_to_common.val := ho.1
            have hniu_q : (ni_u.val : ℚ) = (input.net_income_to_common.val : ℚ) := by
              exact_mod_cast hniu_eq
            step as ⟨r1, hr1⟩
            cases r1 with
            | Err _ => simp only [WP.spec_ok]
            | Ok cov =>
              dsimp only at hr1
              rcases hr1 with ⟨_, hc_den, hc_cross, hc_cop⟩
              have hc_spec :
                  0 < input.cash_dividends.val ∧ 0 ≤ input.net_income_to_common.val ∧
                  0 < cov.den.val ∧ Nat.Coprime cov.num.val cov.den.val ∧
                  ratU128Q cov =
                    (input.net_income_to_common.val : ℚ) / (input.cash_dividends.val : ℚ) := by
                refine ⟨hcd_gt0, hni_nn, hc_den, hc_cop, ?_⟩
                rw [← hniu_q]
                exact dp_ratU128Q_of_reduce cov ni_u.val input.cash_dividends.val hc_den hcd_gt0 hc_cross
              exact evalDivTail_spec input retained_earnings ending_common_book_equity
                new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer
                net_earned_surplus_change ending_earned_surplus roe
                none none (some cov)
                heq_pos hsh_pos hsd_pos hhold_le hret heeq
                hns_den hns_eq hes_den hes_eq hst_den hst_eq
                hnsc_den hnsc_cop hnsc_eq hends_den hends_cop hends_eq
                hroe_den hroe_cop hroe_eq hni_le0 hni_le0 hc_spec
        · have hni_neg : input.net_income_to_common.val < 0 := by scalar_tac
          simp only [hni_ge, ↓reduceIte]
          exact evalDivTail_spec input retained_earnings ending_common_book_equity
            new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer
            net_earned_surplus_change ending_earned_surplus roe
            none none none
            heq_pos hsh_pos hsd_pos hhold_le hret heeq
            hns_den hns_eq hes_den hes_eq hst_den hst_eq
            hnsc_den hnsc_cop hnsc_eq hends_den hends_cop hends_eq
            hroe_den hroe_cop hroe_eq hni_le0 hni_le0 (Or.inr hni_neg)
      · have hcd_eq0 : input.cash_dividends.val = 0 := by scalar_tac
        simp only [hcd_pos, ↓reduceIte]
        exact evalDivTail_spec input retained_earnings ending_common_book_equity
          new_stock_dividend_shares ending_common_shares stock_dividend_surplus_transfer
          net_earned_surplus_change ending_earned_surplus roe
          none none none
          heq_pos hsh_pos hsd_pos hhold_le hret heeq
          hns_den hns_eq hes_den hes_eq hst_den hst_eq
          hnsc_den hnsc_cop hnsc_eq hends_den hends_cop hends_eq
          hroe_den hroe_cop hroe_eq hni_le0 hni_le0 (Or.inl hcd_eq0)

/-- Exact specification of `evaluate_dividend_policy`. -/
@[step]
theorem evaluate_dividend_policy_spec (input : KernelDividendPolicyInput) :
    evaluate_dividend_policy input ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok a => DividendPolicyOk input a ⦄ := by
  unfold evaluate_dividend_policy
  by_cases heq0 : input.opening_common_book_equity = 0#u128
  · simp only [heq0, ↓reduceIte, WP.spec_ok]
  · simp only [heq0, ↓reduceIte]
    have heq_pos : 0 < input.opening_common_book_equity.val := by
      by_contra hle; exact heq0 (by scalar_tac)
    by_cases hsh0 : input.opening_common_shares = 0#u128
    · simp only [hsh0, ↓reduceIte, WP.spec_ok]
    · simp only [hsh0, ↓reduceIte]
      have hsh_pos : 0 < input.opening_common_shares.val := by
        by_contra hle; exact hsh0 (by scalar_tac)
      by_cases hsd0 : input.stock_dividend_den = 0#u128
      · simp only [hsd0, ↓reduceIte, WP.spec_ok]
      · simp only [hsd0, ↓reduceIte]
        have hsd_pos : 0 < input.stock_dividend_den.val := by
          by_contra hle; exact hsd0 (by scalar_tac)
        by_cases hhold : input.sample_holder_shares > input.opening_common_shares
        · simp only [hhold, ↓reduceIte, WP.spec_ok]
        · simp only [hhold, ↓reduceIte]
          have hhold_le : input.sample_holder_shares.val ≤ input.opening_common_shares.val := by
            scalar_tac
          step as ⟨o, ho⟩
          cases o with
          | none => simp only [WP.spec_ok]
          | some retained =>
            dsimp only at ho
            step as ⟨o1, ho1⟩
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some eq_acc0 =>
              dsimp only at ho1
              step as ⟨o2, ho2⟩
              cases o2 with
              | none => simp only [WP.spec_ok]
              | some eq_pos =>
                dsimp only at ho2
                step as ⟨o3, ho3⟩
                cases o3 with
                | none => simp only [WP.spec_ok]
                | some end_eq =>
                  dsimp only at ho3
                  have heeq : end_eq.val =
                      (input.opening_common_book_equity.val : Int) + retained.val := by
                    have hz : accVal SignedAcc256.ZERO = 0 := by
                      simp [accVal, SignedAcc256.ZERO, u256Val]
                    rw [hz, zero_add] at ho1
                    unfold accVal at ho1 ho3
                    rw [ho2] at ho3
                    push_cast at ho3
                    linarith
                  step as ⟨r, hr⟩
                  cases r with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok new_sh =>
                    dsimp only at hr
                    rcases hr with ⟨_, hns_den, hns_raw⟩
                    have hns_eq : ratU128Q new_sh =
                        (input.opening_common_shares.val : ℚ) *
                          ((input.stock_dividend_num.val : ℚ) / (input.stock_dividend_den.val : ℚ)) := by
                      rw [hns_raw, mul_div_assoc]
                    step as ⟨r1, hr1⟩
                    cases r1 with
                    | Err _ => simp only [WP.spec_ok]
                    | Ok end_sh =>
                      dsimp only at hr1
                      rcases hr1 with ⟨_, hes_den, hes_eq⟩
                      step as ⟨r2, hr2⟩
                      cases r2 with
                      | Err _ => simp only [WP.spec_ok]
                      | Ok transfer =>
                        dsimp only at hr2
                        rcases hr2 with ⟨_, hst_den, hst_raw⟩
                        have hst_eq : ratU128Q transfer =
                            (input.capitalized_surplus_per_new_share.val : ℚ) * ratU128Q new_sh := by
                          unfold ratU128Q at hst_raw ⊢; rw [hst_raw, mul_div_assoc]
                        step as ⟨i, hi⟩
                        step as ⟨o4, ho4⟩
                        cases o4 with
                        | none => simp only [WP.spec_ok]
                        | some net_chg =>
                          dsimp only at ho4
                          rcases ho4 with ⟨_, hnsc_den, hnsc_cop, hnsc_raw⟩
                          have hnsc_eq : ratVal net_chg =
                              (retained.val : ℚ) - ratU128Q transfer := by
                            rw [hnsc_raw, hi, dp_signedMagQ_of_i128]
                            unfold signedMagQ ratU128Q; simp only [↓reduceIte]; ring
                          step as ⟨i1, hi1⟩
                          step as ⟨i2, hi2⟩
                          step as ⟨o5, ho5⟩
                          cases o5 with
                          | none => simp only [WP.spec_ok]
                          | some end_surp =>
                            dsimp only at ho5
                            rcases ho5 with ⟨_, hends_den, hends_cop, hends_raw⟩
                            have hends_eq : ratVal end_surp =
                                (input.opening_earned_surplus.val : ℚ) + ratVal net_chg := by
                              rw [hends_raw, hi1, hi2, dp_signedMagQ_of_i128, dp_signedMagQ_of_i128]
                              unfold ratVal; rfl
                            exact finalize_dividend_ratios_and_per_share_spec
                              input retained end_eq new_sh end_sh transfer net_chg end_surp
                              heq_pos hsh_pos hsd_pos hhold_le ho heeq
                              hns_den hns_eq hes_den hes_eq hst_den hst_eq
                              hnsc_den hnsc_cop hnsc_eq hends_den hends_cop hends_eq

/-- **Earnings and Common Book Equity Conservation** (Ch. 29, pp. 379-388):
    Cash dividends plus retained earnings conserve net income to common, and
    ending common book equity equals opening book equity plus net income minus
    cash dividends, completely invariant to stock dividends or surplus
    capitalization per share. -/
theorem dividend_earnings_and_equity_conservation
    (input : KernelDividendPolicyInput) (a : KernelDividendPolicyAudit)
    (hok : evaluate_dividend_policy input = ok (core.result.Result.Ok a)) :
    (input.cash_dividends.val : Int) + a.retained_earnings.val =
      input.net_income_to_common.val ∧
    a.ending_common_book_equity.val =
      (input.opening_common_book_equity.val : Int) +
        input.net_income_to_common.val - (input.cash_dividends.val : Int) := by
  have hspec := evaluate_dividend_policy_spec input
  rw [hok] at hspec; simp only [WP.spec_ok] at hspec
  have hret := hspec.retained_eq
  have heq := hspec.ending_equity_eq
  omega

/-- **Payout, Retention, and Sustainable Book-Growth Identity** (Ch. 29):
    When net income to common is strictly positive, both `payout_ratio` and
    `retention_ratio` are present, they sum identically to `1`, and
    `sustainable_book_growth_rate = retention_ratio * roe`. -/
theorem dividend_payout_retention_and_growth_identity
    (input : KernelDividendPolicyInput) (a : KernelDividendPolicyAudit)
    (hni : 0 < input.net_income_to_common.val)
    (hok : evaluate_dividend_policy input = ok (core.result.Result.Ok a)) :
    ∃ p b,
      a.payout_ratio = some p ∧
      a.retention_ratio = some b ∧
      ratU128Q p + ratVal b = 1 ∧
      ratVal a.sustainable_book_growth_rate = ratVal b * ratVal a.roe := by
  have hspec := evaluate_dividend_policy_spec input
  rw [hok] at hspec; simp only [WP.spec_ok] at hspec
  have hp := hspec.payout_spec
  have hb := hspec.retention_spec
  cases hpo : a.payout_ratio with
  | none => rw [hpo] at hp; omega
  | some p =>
    cases hbo : a.retention_ratio with
    | none => rw [hbo] at hb; omega
    | some b =>
      rw [hpo] at hp; rw [hbo] at hb
      rcases hp with ⟨_, _, _, hp_eq⟩
      rcases hb with ⟨_, _, _, hb_eq⟩
      have hni_ne : (input.net_income_to_common.val : ℚ) ≠ 0 := by
        exact_mod_cast (Int.ne_of_gt hni)
      have heq_ne : (input.opening_common_book_equity.val : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hspec.opening_equity_pos)
      have hret_q : (a.retained_earnings.val : ℚ) =
          (input.net_income_to_common.val : ℚ) - (input.cash_dividends.val : ℚ) := by
        have := hspec.retained_eq; exact_mod_cast this
      refine ⟨p, b, rfl, rfl, ?_, ?_⟩
      · rw [hp_eq, hb_eq, hret_q]; field_simp [hni_ne]; ring
      · rw [hspec.growth_eq, hb_eq, hspec.roe_eq]; field_simp [hni_ne, heq_ne]

/-- **Dividend Coverage Reciprocal and Surplus Plowback Law** (Ch. 29):
    When cash dividends and net income to common are both strictly positive,
    `dividend_coverage` and `payout_ratio` are exact reciprocals
    (`coverage * payout = 1`), and `1 ≤ coverage` holds if and only if
    `0 ≤ retained_earnings`. -/
theorem dividend_coverage_reciprocal_and_surplus_law
    (input : KernelDividendPolicyInput) (a : KernelDividendPolicyAudit)
    (hcd : 0 < input.cash_dividends.val)
    (hni : 0 < input.net_income_to_common.val)
    (hok : evaluate_dividend_policy input = ok (core.result.Result.Ok a)) :
    ∃ c p,
      a.dividend_coverage = some c ∧
      a.payout_ratio = some p ∧
      ratU128Q c * ratU128Q p = 1 ∧
      (1 ≤ ratU128Q c ↔ 0 ≤ a.retained_earnings.val) := by
  have hspec := evaluate_dividend_policy_spec input
  rw [hok] at hspec; simp only [WP.spec_ok] at hspec
  have hc := hspec.coverage_spec
  have hp := hspec.payout_spec
  cases hco : a.dividend_coverage with
  | none =>
    rw [hco] at hc
    rcases hc with h0 | hneg <;> omega
  | some c =>
    cases hpo : a.payout_ratio with
    | none => rw [hpo] at hp; omega
    | some p =>
      rw [hco] at hc; rw [hpo] at hp
      rcases hc with ⟨_, _, _, _, hc_eq⟩
      rcases hp with ⟨_, _, _, hp_eq⟩
      have hcd_pos_q : (0 : ℚ) < (input.cash_dividends.val : ℚ) := by exact_mod_cast hcd
      have hcd_ne : (input.cash_dividends.val : ℚ) ≠ 0 := ne_of_gt hcd_pos_q
      have hni_ne : (input.net_income_to_common.val : ℚ) ≠ 0 := by
        exact_mod_cast (Int.ne_of_gt hni)
      refine ⟨c, p, rfl, rfl, ?_, ?_⟩
      · rw [hc_eq, hp_eq]; field_simp [hcd_ne, hni_ne]
      · rw [hc_eq, le_div_iff₀ hcd_pos_q, one_mul, hspec.retained_eq]
        constructor
        · intro hle
          have hle_i : (input.cash_dividends.val : Int) ≤ input.net_income_to_common.val := by
            exact_mod_cast hle
          omega
        · intro hnn
          have hle_i : (input.cash_dividends.val : Int) ≤ input.net_income_to_common.val := by
            omega
          exact_mod_cast hle_i

/-- **Stock-Dividend Zero-Wealth Ownership Invariance and Split-Factor Scaling Law**
    (Ch. 30, pp. 398-406):
    A pro-rata stock dividend of rate `s = stock_dividend_num / stock_dividend_den`
    leaves every shareholder's fractional ownership strictly invariant
    (`holder_ownership_after = holder_ownership_before`) and scales both EPS
    and ending BVPS inversely by `(1 + s)`. -/
theorem stock_dividend_zero_wealth_ownership_invariance
    (input : KernelDividendPolicyInput) (a : KernelDividendPolicyAudit)
    (hok : evaluate_dividend_policy input = ok (core.result.Result.Ok a)) :
    let s : ℚ := (input.stock_dividend_num.val : ℚ) / (input.stock_dividend_den.val : ℚ)
    ratU128Q a.holder_ownership_after = ratU128Q a.holder_ownership_before ∧
    (1 + s) * ratVal a.post_stock_dividend_eps = ratVal a.pre_split_eps ∧
    (1 + s) * ratVal a.post_stock_dividend_ending_bvps = ratVal a.pre_split_ending_bvps := by
  have hspec := evaluate_dividend_policy_spec input
  rw [hok] at hspec; simp only [WP.spec_ok] at hspec
  intro s
  have hs_nn : 0 ≤ s := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_ne : 1 + s ≠ 0 := ne_of_gt h1s_pos
  have hsh_ne : (input.opening_common_shares.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hspec.opening_shares_pos)
  have hend_sh : ratU128Q a.ending_common_shares = (input.opening_common_shares.val : ℚ) * (1 + s) := by
    rw [hspec.ending_shares_eq, hspec.new_shares_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hspec.holder_after_eq, hspec.holder_before_eq, hspec.holder_shares_eq, hend_sh]
    field_simp [h1s_ne, hsh_ne]; rfl
  · rw [hspec.post_eps_eq, hspec.pre_eps_eq, hend_sh]
    field_simp [h1s_ne, hsh_ne]
  · rw [hspec.post_bvps_eq, hspec.pre_bvps_eq, hend_sh]
    field_simp [h1s_ne, hsh_ne]

/-- **Stock-Dividend Earned-Surplus Depletion Law** (Ch. 30, pp. 401-405):
    `earned_surplus_depleted = true` if and only if ending earned surplus falls
    strictly below opening earned surplus, which holds if and only if period
    retained earnings are strictly less than the stock-dividend surplus
    capitalization transfer. -/
theorem stock_dividend_surplus_depletion_law
    (input : KernelDividendPolicyInput) (a : KernelDividendPolicyAudit)
    (hok : evaluate_dividend_policy input = ok (core.result.Result.Ok a)) :
    (a.earned_surplus_depleted = true ↔
      ratVal a.ending_earned_surplus < (input.opening_earned_surplus.val : ℚ)) ∧
    (ratVal a.ending_earned_surplus < (input.opening_earned_surplus.val : ℚ) ↔
      (a.retained_earnings.val : ℚ) < ratU128Q a.stock_dividend_surplus_transfer) := by
  have hspec := evaluate_dividend_policy_spec input
  rw [hok] at hspec; simp only [WP.spec_ok] at hspec
  have hdep := hspec.surplus_depleted_iff
  have hend := hspec.ending_surplus_eq
  have hchg := hspec.net_surplus_change_eq
  constructor
  · rw [hdep, hend]; constructor <;> intro h <;> linarith
  · rw [hend, hchg]; constructor <;> intro h <;> linarith

/-- **Zero Stock-Dividend Identity Law** (Ch. 29-30):
    When `stock_dividend_num = 0`, no new shares are issued, the surplus
    transfer is zero, ending shares equal opening shares, post-stock-dividend
    EPS and BVPS equal their pre-split values, and ending earned surplus equals
    opening earned surplus plus retained earnings. -/
theorem dividend_zero_stock_dividend_identity
    (input : KernelDividendPolicyInput) (a : KernelDividendPolicyAudit)
    (hzero : input.stock_dividend_num.val = 0)
    (hok : evaluate_dividend_policy input = ok (core.result.Result.Ok a)) :
    ratU128Q a.new_stock_dividend_shares = 0 ∧
    ratU128Q a.stock_dividend_surplus_transfer = 0 ∧
    ratU128Q a.ending_common_shares = (input.opening_common_shares.val : ℚ) ∧
    ratVal a.post_stock_dividend_eps = ratVal a.pre_split_eps ∧
    ratVal a.post_stock_dividend_ending_bvps = ratVal a.pre_split_ending_bvps ∧
    ratVal a.ending_earned_surplus =
      (input.opening_earned_surplus.val : ℚ) + (a.retained_earnings.val : ℚ) := by
  have hspec := evaluate_dividend_policy_spec input
  rw [hok] at hspec; simp only [WP.spec_ok] at hspec
  have hns0 : ratU128Q a.new_stock_dividend_shares = 0 := by
    rw [hspec.new_shares_eq, hzero]; simp
  have hst0 : ratU128Q a.stock_dividend_surplus_transfer = 0 := by
    rw [hspec.surplus_transfer_eq, hns0]; simp
  have hes0 : ratU128Q a.ending_common_shares = (input.opening_common_shares.val : ℚ) := by
    rw [hspec.ending_shares_eq, hns0]; ring
  refine ⟨hns0, hst0, hes0, ?_, ?_, ?_⟩
  · rw [hspec.post_eps_eq, hspec.pre_eps_eq, hes0]
  · rw [hspec.post_bvps_eq, hspec.pre_bvps_eq, hes0]
  · rw [hspec.ending_surplus_eq, hspec.net_surplus_change_eq, hst0]; ring

/-- **Cash-Payout Monotonicity Law** (Ch. 29):
    Holding opening common book equity, opening shares, and strictly positive
    net income to common fixed, raising cash dividends strictly increases
    `payout_ratio` while strictly reducing `retained_earnings`,
    `retention_ratio`, `ending_common_book_equity`, and
    `sustainable_book_growth_rate`. -/
theorem dividend_cash_payout_monotonicity
    (i₁ i₂ : KernelDividendPolicyInput) (a₁ a₂ : KernelDividendPolicyAudit)
    (heq : i₁.opening_common_book_equity = i₂.opening_common_book_equity)
    (hni_eq : i₁.net_income_to_common = i₂.net_income_to_common)
    (hni_pos : 0 < i₁.net_income_to_common.val)
    (hcd_lt : i₁.cash_dividends.val < i₂.cash_dividends.val)
    (hok₁ : evaluate_dividend_policy i₁ = ok (core.result.Result.Ok a₁))
    (hok₂ : evaluate_dividend_policy i₂ = ok (core.result.Result.Ok a₂)) :
    a₂.retained_earnings.val < a₁.retained_earnings.val ∧
    a₂.ending_common_book_equity.val < a₁.ending_common_book_equity.val ∧
    ratVal a₂.sustainable_book_growth_rate < ratVal a₁.sustainable_book_growth_rate ∧
    (∃ p₁ p₂ b₁ b₂,
      a₁.payout_ratio = some p₁ ∧ a₂.payout_ratio = some p₂ ∧
      a₁.retention_ratio = some b₁ ∧ a₂.retention_ratio = some b₂ ∧
      ratU128Q p₁ < ratU128Q p₂ ∧ ratVal b₂ < ratVal b₁) := by
  have hs₁ := evaluate_dividend_policy_spec i₁
  rw [hok₁] at hs₁; simp only [WP.spec_ok] at hs₁
  have hs₂ := evaluate_dividend_policy_spec i₂
  rw [hok₂] at hs₂; simp only [WP.spec_ok] at hs₂
  have hni_pos₂ : 0 < i₂.net_income_to_common.val := by rw [← hni_eq]; exact hni_pos
  have hret_lt : a₂.retained_earnings.val < a₁.retained_earnings.val := by
    have h1 := hs₁.retained_eq; have h2 := hs₂.retained_eq
    rw [← hni_eq] at h2; omega
  have heeq_lt : a₂.ending_common_book_equity.val < a₁.ending_common_book_equity.val := by
    have h1 := hs₁.ending_equity_eq; have h2 := hs₂.ending_equity_eq
    rw [← heq] at h2; omega
  have heq_pos_q : (0 : ℚ) < (i₁.opening_common_book_equity.val : ℚ) := by
    exact_mod_cast hs₁.opening_equity_pos
  have hni_pos_q : (0 : ℚ) < (i₁.net_income_to_common.val : ℚ) := by
    exact_mod_cast hni_pos
  have hcd_lt_q : (i₁.cash_dividends.val : ℚ) < (i₂.cash_dividends.val : ℚ) := by
    exact_mod_cast hcd_lt
  have hret_lt_q : (a₂.retained_earnings.val : ℚ) < (a₁.retained_earnings.val : ℚ) := by
    exact_mod_cast hret_lt
  have hg_lt : ratVal a₂.sustainable_book_growth_rate < ratVal a₁.sustainable_book_growth_rate := by
    rw [hs₁.growth_eq, hs₂.growth_eq, ← heq]
    exact div_lt_div_of_pos_right hret_lt_q heq_pos_q
  obtain ⟨p₁, b₁, hp₁, hb₁, _, _⟩ := dividend_payout_retention_and_growth_identity i₁ a₁ hni_pos hok₁
  obtain ⟨p₂, b₂, hp₂, hb₂, _, _⟩ := dividend_payout_retention_and_growth_identity i₂ a₂ hni_pos₂ hok₂
  have hp₁s := hs₁.payout_spec; rw [hp₁] at hp₁s
  have hp₂s := hs₂.payout_spec; rw [hp₂] at hp₂s
  have hb₁s := hs₁.retention_spec; rw [hb₁] at hb₁s
  have hb₂s := hs₂.retention_spec; rw [hb₂] at hb₂s
  refine ⟨hret_lt, heeq_lt, hg_lt, p₁, p₂, b₁, b₂, hp₁, hp₂, hb₁, hb₂, ?_, ?_⟩
  · rw [hp₁s.2.2.2, hp₂s.2.2.2, ← hni_eq]
    exact div_lt_div_of_pos_right hcd_lt_q hni_pos_q
  · rw [hb₁s.2.2.2, hb₂s.2.2.2, ← hni_eq]
    exact div_lt_div_of_pos_right hret_lt_q hni_pos_q

end SecurityAnalysis
