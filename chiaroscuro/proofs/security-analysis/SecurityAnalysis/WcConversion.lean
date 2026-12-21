/-
  Machine-checked proofs of Ch. 45 working-capital conversion, conservative
  liquidating-value haircut wedge, clean-surplus discrepancy, and
  Manhattan Shirt / U.S. Rubber paradoxes (Graham and Dodd, Security Analysis,
  Ch. 45, pp. 598-607: Manhattan Shirt 1929-1932, Plymouth Cordage vs.
  H. R. Mallinson, and U.S. Rubber 1919-1920).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.wc_conversion

namespace SecurityAnalysis

private theorem wc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem wc_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

/-- Exact net working capital of a balance-sheet snapshot (`cash + rec + inv - CL`). -/
def snapNwc (s : KernelBalanceSheetSnapshot) : ℤ :=
  (s.cash_and_marketable.val : ℤ) + (s.receivables.val : ℤ) + (s.inventory.val : ℤ) -
    (s.current_liabilities.val : ℤ)

/-- Exact quick net current assets (`cash + rec - CL`, excluding inventory). -/
def snapQuick (s : KernelBalanceSheetSnapshot) : ℤ :=
  (s.cash_and_marketable.val : ℤ) + (s.receivables.val : ℤ) - (s.current_liabilities.val : ℤ)

/-- Exact total debt and prior claims (`CL + LT debt and prior claims`). -/
def snapDebt (s : KernelBalanceSheetSnapshot) : ℤ :=
  (s.current_liabilities.val : ℤ) + (s.long_term_debt_and_prior_claims.val : ℤ)

/-- Exact net cash position (`cash - total debt and prior claims`). -/
def snapNetCash (s : KernelBalanceSheetSnapshot) : ℤ :=
  (s.cash_and_marketable.val : ℤ) - snapDebt s

/-- Exact common book value (`total assets - total debt and prior claims`). -/
def snapBook (s : KernelBalanceSheetSnapshot) : ℤ :=
  (s.cash_and_marketable.val : ℤ) + (s.receivables.val : ℤ) + (s.inventory.val : ℤ) +
    (s.fixed_and_other_assets.val : ℤ) - snapDebt s

/-- Exact scaled conservative liquidating value numerator (before dividing by `den`). -/
def snapLiqNum (s : KernelBalanceSheetSnapshot) (w_rec w_inv w_fixed den : Std.U128) : ℤ :=
  (den.val : ℤ) * (s.cash_and_marketable.val : ℤ) +
    (w_rec.val : ℤ) * (s.receivables.val : ℤ) +
    (w_inv.val : ℤ) * (s.inventory.val : ℤ) +
    (w_fixed.val : ℤ) * (s.fixed_and_other_assets.val : ℤ) -
    (den.val : ℤ) * snapDebt s

/-- Exact conservative liquidating value as a rational number. -/
def snapLiqQ (s : KernelBalanceSheetSnapshot) (w_rec w_inv w_fixed den : Std.U128) : ℚ :=
  (snapLiqNum s w_rec w_inv w_fixed den : ℚ) / (den.val : ℚ)

private theorem sum_four_u256_spec (a b c d : U256) :
    sum_four_u256 a b c d ⦃ opt =>
      match opt with
      | none => True
      | some out => u256Val out = u256Val a + u256Val b + u256Val c + u256Val d ⦄ := by
  unfold sum_four_u256
  apply wc_bind_wp (add_u256_spec a b); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some s1 =>
    dsimp only at ho
    apply wc_bind_wp (add_u256_spec s1 c); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some s2 =>
      dsimp only at ho1
      apply wc_mono_wp (add_u256_spec s2 d); intro o2 ho2
      cases o2 with
      | none => trivial
      | some out =>
        dsimp only at ho2 ⊢
        omega

private theorem sum_three_u256_spec (a b c : U256) :
    sum_three_u256 a b c ⦃ opt =>
      match opt with
      | none => True
      | some out => u256Val out = u256Val a + u256Val b + u256Val c ⦄ := by
  unfold sum_three_u256
  apply wc_bind_wp (add_u256_spec a b); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some s1 =>
    dsimp only at ho
    apply wc_mono_wp (add_u256_spec s1 c); intro o1 ho1
    cases o1 with
    | none => trivial
    | some out =>
      dsimp only at ho1 ⊢
      omega

private theorem acc_sub_spec (lhs rhs : SignedAcc256) :
    acc_sub lhs rhs ⦃ opt =>
      match opt with
      | none => True
      | some out => accVal out = accVal lhs - accVal rhs ⦄ := by
  unfold acc_sub
  apply wc_bind_wp (add_u256_spec lhs.pos rhs.neg); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some pos =>
    dsimp only at ho
    apply wc_bind_wp (add_u256_spec lhs.neg rhs.pos); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some neg =>
      dsimp only at ho1
      simp only [WP.spec_ok]
      unfold accVal
      dsimp only
      have h1 : (u256Val pos : ℤ) = (u256Val lhs.pos : ℤ) + (u256Val rhs.neg : ℤ) := by exact_mod_cast ho
      have h2 : (u256Val neg : ℤ) = (u256Val lhs.neg : ℤ) + (u256Val rhs.pos : ℤ) := by exact_mod_cast ho1
      linarith

private theorem signed_scaled_ratio_spec (pos neg : U256) (den : Std.U128) :
    signed_scaled_ratio pos neg den ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < den.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
          ratVal r = (((u256Val pos : ℤ) - (u256Val neg : ℤ)) : ℚ) / (den.val : ℚ) ⦄ := by
  unfold signed_scaled_ratio
  apply wc_bind_wp (reduce_signed_u256_over_u128_spec pos neg den); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some p =>
    rcases p with ⟨num, red_den⟩
    rcases ho with ⟨hd_pos, hrd_pos, hcop, hcross⟩
    change ok (some ({ num := num, den := red_den } : RationalI128)) ⦃ _ ⦄
    simp only [WP.spec_ok]
    refine ⟨hd_pos, hrd_pos, hcop, ?_⟩
    unfold ratVal
    dsimp only
    have h1 : (red_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
    have h2 : (den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd_pos)
    rw [div_eq_div_iff h1 h2]
    exact_mod_cast hcross

private theorem snapshot_scaled_liquidation_spec
    (s : KernelBalanceSheetSnapshot) (w_rec w_inv w_fixed den : Std.U128) :
    snapshot_scaled_liquidation s w_rec w_inv w_fixed den ⦃ opt =>
      match opt with
      | none => True
      | some acc => accVal acc = snapLiqNum s w_rec w_inv w_fixed den ⦄ := by
  unfold snapshot_scaled_liquidation
  apply wc_bind_wp (mul_u128_wide_spec den s.cash_and_marketable); intro u hu
  apply wc_bind_wp (mul_u128_wide_spec w_rec s.receivables); intro u1 hu1
  apply wc_bind_wp (mul_u128_wide_spec w_inv s.inventory); intro u2 hu2
  apply wc_bind_wp (mul_u128_wide_spec w_fixed s.fixed_and_other_assets); intro u3 hu3
  apply wc_bind_wp (sum_four_u256_spec u u1 u2 u3); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some pos =>
    dsimp only at ho
    apply wc_bind_wp (mul_u128_wide_spec den s.current_liabilities); intro u4 hu4
    apply wc_bind_wp (mul_u128_wide_spec den s.long_term_debt_and_prior_claims); intro u5 hu5
    apply wc_bind_wp (add_u256_spec u4 u5); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some neg =>
      dsimp only at ho1
      simp only [WP.spec_ok]
      unfold accVal snapLiqNum snapDebt
      dsimp only
      have hpos : (u256Val pos : ℤ) =
          (den.val : ℤ) * s.cash_and_marketable.val +
          (w_rec.val : ℤ) * s.receivables.val +
          (w_inv.val : ℤ) * s.inventory.val +
          (w_fixed.val : ℤ) * s.fixed_and_other_assets.val := by
        have hnat : u256Val pos = den.val * s.cash_and_marketable.val +
            w_rec.val * s.receivables.val + w_inv.val * s.inventory.val +
            w_fixed.val * s.fixed_and_other_assets.val := by
          have hu' : u256Val u = den.val * s.cash_and_marketable.val := hu
          have hu1' : u256Val u1 = w_rec.val * s.receivables.val := hu1
          have hu2' : u256Val u2 = w_inv.val * s.inventory.val := hu2
          have hu3' : u256Val u3 = w_fixed.val * s.fixed_and_other_assets.val := hu3
          rw [ho, hu', hu1', hu2', hu3']
        exact_mod_cast hnat
      have hneg : (u256Val neg : ℤ) =
          (den.val : ℤ) * s.current_liabilities.val +
          (den.val : ℤ) * s.long_term_debt_and_prior_claims.val := by
        have hnat : u256Val neg = den.val * s.current_liabilities.val +
            den.val * s.long_term_debt_and_prior_claims.val := by
          have hu4' : u256Val u4 = den.val * s.current_liabilities.val := hu4
          have hu5' : u256Val u5 = den.val * s.long_term_debt_and_prior_claims.val := hu5
          rw [ho1, hu4', hu5']
        exact_mod_cast hnat
      rw [hpos, hneg]
      ring

private theorem snapshot_stocks_acc_spec (s : KernelBalanceSheetSnapshot) :
    snapshot_stocks_acc s ⦃ opt =>
      match opt with
      | none => True
      | some st =>
          accVal st.nwc = snapNwc s ∧
          accVal st.quick = snapQuick s ∧
          accVal st.net_cash = snapNetCash s ∧
          accVal st.book = snapBook s ∧
          accVal st.debt = snapDebt s ⦄ := by
  unfold snapshot_stocks_acc
  have hzero : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
  apply wc_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := 0#u128 } s.cash_and_marketable)
  intro o ho; cases o with | none => simp only [WP.spec_ok] | some cash_u =>
  dsimp only at ho; rw [hzero, zero_add] at ho
  apply wc_bind_wp (add_u256_u128_spec cash_u s.receivables)
  intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some quick_pos =>
  dsimp only at ho1; rw [ho] at ho1
  apply wc_bind_wp (add_u256_u128_spec quick_pos s.inventory)
  intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some nwc_pos =>
  dsimp only at ho2; rw [ho1] at ho2
  apply wc_bind_wp (add_u256_u128_spec nwc_pos s.fixed_and_other_assets)
  intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some book_pos =>
  dsimp only at ho3; rw [ho2] at ho3
  apply wc_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := 0#u128 } s.current_liabilities)
  intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some cl_u =>
  dsimp only at ho4; rw [hzero, zero_add] at ho4
  apply wc_bind_wp (add_u256_u128_spec cl_u s.long_term_debt_and_prior_claims)
  intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok] | some debt_u =>
  dsimp only at ho5; rw [ho4] at ho5
  simp only [WP.spec_ok]
  unfold accVal snapNwc snapQuick snapNetCash snapBook snapDebt
  dsimp only
  rw [ho, ho1, ho2, ho3, ho4, ho5, hzero]
  refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring,
    by push_cast; ring, by push_cast; ring⟩

private theorem diff_u128_to_i128_spec (ending opening : Std.U128) :
    diff_u128_to_i128 ending opening ⦃ opt =>
      match opt with
      | none => True
      | some d => d.val = (ending.val : ℤ) - (opening.val : ℤ) ⦄ := by
  unfold diff_u128_to_i128
  have hzero : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
  apply wc_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := 0#u128 } ending)
  intro o ho; cases o with | none => simp only [WP.spec_ok] | some pos =>
  dsimp only at ho; rw [hzero, zero_add] at ho
  apply wc_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := 0#u128 } opening)
  intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some neg =>
  dsimp only at ho1; rw [hzero, zero_add] at ho1
  apply wc_mono_wp (acc_to_i128_spec { pos, neg })
  intro o2 ho2; cases o2 with | none => trivial | some out =>
  dsimp only at ho2 ⊢
  unfold accVal at ho2
  dsimp only at ho2
  rw [ho, ho1] at ho2
  exact ho2

private theorem compute_liquidity_outputs_spec
    (open_s end_s : SnapshotStocksAcc) (op en : KernelBalanceSheetSnapshot)
    (hop : accVal open_s.nwc = snapNwc op ∧ accVal open_s.quick = snapQuick op ∧
           accVal open_s.net_cash = snapNetCash op ∧ accVal open_s.book = snapBook op ∧
           accVal open_s.debt = snapDebt op)
    (hen : accVal end_s.nwc = snapNwc en ∧ accVal end_s.quick = snapQuick en ∧
           accVal end_s.net_cash = snapNetCash en ∧ accVal end_s.book = snapBook en ∧
           accVal end_s.debt = snapDebt en) :
    compute_liquidity_outputs open_s end_s ⦃ opt =>
      match opt with
      | none => True
      | some l =>
          l.opening_net_working_capital.val = snapNwc op ∧
          l.ending_net_working_capital.val = snapNwc en ∧
          l.delta_net_working_capital.val = snapNwc en - snapNwc op ∧
          l.opening_quick_net_assets.val = snapQuick op ∧
          l.ending_quick_net_assets.val = snapQuick en ∧
          l.delta_quick_net_assets.val = snapQuick en - snapQuick op ∧
          l.opening_net_cash_position.val = snapNetCash op ∧
          l.ending_net_cash_position.val = snapNetCash en ∧
          l.delta_net_cash_position.val = snapNetCash en - snapNetCash op ⦄ := by
  unfold compute_liquidity_outputs
  apply wc_bind_wp (acc_to_i128_spec open_s.nwc); intro o ho
  cases o with | none => simp only [WP.spec_ok] | some onwc =>
  apply wc_bind_wp (acc_to_i128_spec end_s.nwc); intro o1 ho1
  cases o1 with | none => simp only [WP.spec_ok] | some enwc =>
  apply wc_bind_wp (acc_sub_spec end_s.nwc open_s.nwc); intro o2 ho2
  cases o2 with | none => simp only [WP.spec_ok] | some dnwc_acc =>
  apply wc_bind_wp (acc_to_i128_spec dnwc_acc); intro o3 ho3
  cases o3 with | none => simp only [WP.spec_ok] | some dnwc =>
  apply wc_bind_wp (acc_to_i128_spec open_s.quick); intro o4 ho4
  cases o4 with | none => simp only [WP.spec_ok] | some oq =>
  apply wc_bind_wp (acc_to_i128_spec end_s.quick); intro o5 ho5
  cases o5 with | none => simp only [WP.spec_ok] | some eq =>
  apply wc_bind_wp (acc_sub_spec end_s.quick open_s.quick); intro o6 ho6
  cases o6 with | none => simp only [WP.spec_ok] | some dq_acc =>
  apply wc_bind_wp (acc_to_i128_spec dq_acc); intro o7 ho7
  cases o7 with | none => simp only [WP.spec_ok] | some dq =>
  apply wc_bind_wp (acc_to_i128_spec open_s.net_cash); intro o8 ho8
  cases o8 with | none => simp only [WP.spec_ok] | some onc =>
  apply wc_bind_wp (acc_to_i128_spec end_s.net_cash); intro o9 ho9
  cases o9 with | none => simp only [WP.spec_ok] | some enc =>
  apply wc_bind_wp (acc_sub_spec end_s.net_cash open_s.net_cash); intro o10 ho10
  cases o10 with | none => simp only [WP.spec_ok] | some dnc_acc =>
  apply wc_bind_wp (acc_to_i128_spec dnc_acc); intro o11 ho11
  cases o11 with | none => simp only [WP.spec_ok] | some dnc =>
  simp only [WP.spec_ok]
  dsimp only at ho ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 ho10 ho11 ⊢
  exact ⟨by rw [ho, hop.1], by rw [ho1, hen.1], by rw [ho3, ho2, hen.1, hop.1],
    by rw [ho4, hop.2.1], by rw [ho5, hen.2.1], by rw [ho7, ho6, hen.2.1, hop.2.1],
    by rw [ho8, hop.2.2.1], by rw [ho9, hen.2.2.1], by rw [ho11, ho10, hen.2.2.1, hop.2.2.1]⟩

private theorem compute_asset_debt_deltas_spec
    (input : KernelWcConversionInput) (open_s end_s : SnapshotStocksAcc)
    (hop_d : accVal open_s.debt = snapDebt input.opening)
    (hen_d : accVal end_s.debt = snapDebt input.ending) :
    compute_asset_debt_deltas input open_s end_s ⦃ opt =>
      match opt with
      | none => True
      | some d =>
          d.receivables.val = (input.ending.receivables.val : ℤ) - input.opening.receivables.val ∧
          d.inventory.val = (input.ending.inventory.val : ℤ) - input.opening.inventory.val ∧
          d.fixed_and_other.val = (input.ending.fixed_and_other_assets.val : ℤ) -
            input.opening.fixed_and_other_assets.val ∧
          d.current_liabilities.val = (input.ending.current_liabilities.val : ℤ) -
            input.opening.current_liabilities.val ∧
          d.total_debt_and_prior_claims.val = snapDebt input.ending - snapDebt input.opening ⦄ := by
  unfold compute_asset_debt_deltas
  apply wc_bind_wp (diff_u128_to_i128_spec input.ending.receivables input.opening.receivables)
  intro o ho; cases o with | none => simp only [WP.spec_ok] | some rec =>
  apply wc_bind_wp (diff_u128_to_i128_spec input.ending.inventory input.opening.inventory)
  intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some inv =>
  apply wc_bind_wp (diff_u128_to_i128_spec input.ending.fixed_and_other_assets input.opening.fixed_and_other_assets)
  intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some fix =>
  apply wc_bind_wp (diff_u128_to_i128_spec input.ending.current_liabilities input.opening.current_liabilities)
  intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some cl =>
  apply wc_bind_wp (acc_sub_spec end_s.debt open_s.debt)
  intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some dacc =>
  apply wc_bind_wp (acc_to_i128_spec dacc)
  intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok] | some td =>
  simp only [WP.spec_ok]
  dsimp only at ho ho1 ho2 ho3 ho4 ho5 ⊢
  exact ⟨ho, ho1, ho2, ho3, by rw [ho5, ho4, hen_d, hop_d]⟩

private theorem compute_book_surplus_outputs_spec
    (input : KernelWcConversionInput) (open_s end_s : SnapshotStocksAcc)
    (hop_b : accVal open_s.book = snapBook input.opening)
    (hen_b : accVal end_s.book = snapBook input.ending) :
    compute_book_surplus_outputs input open_s end_s ⦃ opt =>
      match opt with
      | none => True
      | some b =>
          b.opening_common_book_value.val = snapBook input.opening ∧
          b.ending_common_book_value.val = snapBook input.ending ∧
          b.delta_common_book_value.val = snapBook input.ending - snapBook input.opening ∧
          b.indicated_book_change_from_income.val =
            input.cumulative_reported_net_income.val - (input.cash_dividends_paid.val : ℤ) +
              input.net_equity_issuance.val ∧
          b.surplus_and_reserve_discrepancy.val =
            (snapBook input.ending - snapBook input.opening) -
              (input.cumulative_reported_net_income.val - (input.cash_dividends_paid.val : ℤ) +
                input.net_equity_issuance.val) ⦄ := by
  unfold compute_book_surplus_outputs
  apply wc_bind_wp (acc_to_i128_spec open_s.book); intro o ho
  cases o with | none => simp only [WP.spec_ok] | some ob =>
  apply wc_bind_wp (acc_to_i128_spec end_s.book); intro o1 ho1
  cases o1 with | none => simp only [WP.spec_ok] | some eb =>
  apply wc_bind_wp (acc_sub_spec end_s.book open_s.book); intro o2 ho2
  cases o2 with | none => simp only [WP.spec_ok] | some db_acc =>
  apply wc_bind_wp (acc_to_i128_spec db_acc); intro o3 ho3
  cases o3 with | none => simp only [WP.spec_ok] | some db =>
  apply wc_bind_wp (acc_add_i128_spec SignedAcc256.ZERO input.cumulative_reported_net_income)
  intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some ind1 =>
  apply wc_bind_wp (add_u256_u128_spec ind1.neg input.cash_dividends_paid)
  intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok] | some ind_neg =>
  apply wc_bind_wp (acc_add_i128_spec { ind1 with neg := ind_neg } input.net_equity_issuance)
  intro o6 ho6; cases o6 with | none => simp only [WP.spec_ok] | some ind_acc =>
  apply wc_bind_wp (acc_to_i128_spec ind_acc); intro o7 ho7
  cases o7 with | none => simp only [WP.spec_ok] | some ind =>
  apply wc_bind_wp (acc_sub_spec db_acc ind_acc); intro o8 ho8
  cases o8 with | none => simp only [WP.spec_ok] | some disc_acc =>
  apply wc_bind_wp (acc_to_i128_spec disc_acc); intro o9 ho9
  cases o9 with | none => simp only [WP.spec_ok] | some disc =>
  simp only [WP.spec_ok]
  dsimp only at ho ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 ⊢
  rw [accVal_zero, zero_add] at ho4
  have hind_neg : accVal { ind1 with neg := ind_neg } =
      input.cumulative_reported_net_income.val - (input.cash_dividends_paid.val : ℤ) := by
    unfold accVal at ho4 ⊢
    dsimp only
    have hneg_i : (u256Val ind_neg : ℤ) = (u256Val ind1.neg : ℤ) + (input.cash_dividends_paid.val : ℤ) := by
      exact_mod_cast ho5
    linarith
  have hind_acc_val : accVal ind_acc =
      input.cumulative_reported_net_income.val - (input.cash_dividends_paid.val : ℤ) +
        input.net_equity_issuance.val := by
    rw [ho6, hind_neg]
  exact ⟨by rw [ho, hop_b], by rw [ho1, hen_b], by rw [ho3, ho2, hen_b, hop_b],
    by rw [ho7, hind_acc_val], by rw [ho9, ho8, ho2, hen_b, hop_b, hind_acc_val]⟩

private theorem compute_haircut_wedge_spec
    (input : KernelWcConversionInput)
    (_hd_pos : 0 < input.weight_den.val)
    (hrec_le : input.receivables_weight_num.val ≤ input.weight_den.val)
    (hinv_le : input.inventory_weight_num.val ≤ input.weight_den.val)
    (hfix_le : input.fixed_weight_num.val ≤ input.weight_den.val)
    (open_r end_r d_r tot_r : RationalI128) :
    (do
      let h_rec ← input.weight_den - input.receivables_weight_num
      let h_inv ← input.weight_den - input.inventory_weight_num
      let h_fixed ← input.weight_den - input.fixed_weight_num
      let u1 ← wide.mul_u128_wide h_rec input.opening.receivables
      let u2 ← wide.mul_u128_wide h_inv input.opening.inventory
      let u3 ← wide.mul_u128_wide h_fixed input.opening.fixed_and_other_assets
      let o11 ← wc_conversion.sum_three_u256 u1 u2 u3
      match o11 with
      | none => ok none
      | some adv_pos =>
        let u4 ← wide.mul_u128_wide h_rec input.ending.receivables
        let u5 ← wide.mul_u128_wide h_inv input.ending.inventory
        let u6 ← wide.mul_u128_wide h_fixed input.ending.fixed_and_other_assets
        let o12 ← wc_conversion.sum_three_u256 u4 u5 u6
        match o12 with
        | none => ok none
        | some adv_neg =>
          let o13 ← wc_conversion.signed_scaled_ratio adv_pos adv_neg input.weight_den
          match o13 with
          | none => ok none
          | some liquidation_conversion_advantage =>
            ok (some
              ({ opening_liquidating_value := open_r,
                 ending_liquidating_value := end_r,
                 delta_liquidating_value := d_r,
                 total_liquidating_gain_including_dividends := tot_r,
                 liquidation_conversion_advantage } : LiquidationOutputs))) ⦃ opt =>
      match opt with
      | none => True
      | some liq =>
          liq.opening_liquidating_value = open_r ∧
          liq.ending_liquidating_value = end_r ∧
          liq.delta_liquidating_value = d_r ∧
          liq.total_liquidating_gain_including_dividends = tot_r ∧
          0 < liq.liquidation_conversion_advantage.den.val ∧
          Nat.Coprime liq.liquidation_conversion_advantage.num.val.natAbs
            liq.liquidation_conversion_advantage.den.val ∧
          ratVal liq.liquidation_conversion_advantage =
            (((input.weight_den.val - input.receivables_weight_num.val : ℕ) : ℚ) *
              ((input.opening.receivables.val : ℚ) - (input.ending.receivables.val : ℚ)) +
             ((input.weight_den.val - input.inventory_weight_num.val : ℕ) : ℚ) *
              ((input.opening.inventory.val : ℚ) - (input.ending.inventory.val : ℚ)) +
             ((input.weight_den.val - input.fixed_weight_num.val : ℕ) : ℚ) *
              ((input.opening.fixed_and_other_assets.val : ℚ) -
                (input.ending.fixed_and_other_assets.val : ℚ))) / (input.weight_den.val : ℚ) ⦄ := by
  have hsub_r := UScalar.sub_spec (x := input.weight_den) (y := input.receivables_weight_num) hrec_le
  obtain ⟨h_rec, hrec_eq, hrec_val⟩ := WP.spec_imp_exists hsub_r
  rw [hrec_eq, bind_tc_ok]
  have hsub_i := UScalar.sub_spec (x := input.weight_den) (y := input.inventory_weight_num) hinv_le
  obtain ⟨h_inv, hinv_eq, hinv_val⟩ := WP.spec_imp_exists hsub_i
  rw [hinv_eq, bind_tc_ok]
  have hsub_f := UScalar.sub_spec (x := input.weight_den) (y := input.fixed_weight_num) hfix_le
  obtain ⟨h_fixed, hfix_eq, hfix_val⟩ := WP.spec_imp_exists hsub_f
  rw [hfix_eq, bind_tc_ok]
  apply wc_bind_wp (mul_u128_wide_spec h_rec input.opening.receivables); intro u1 hu1
  apply wc_bind_wp (mul_u128_wide_spec h_inv input.opening.inventory); intro u2 hu2
  apply wc_bind_wp (mul_u128_wide_spec h_fixed input.opening.fixed_and_other_assets); intro u3 hu3
  apply wc_bind_wp (sum_three_u256_spec u1 u2 u3); intro o11 ho11
  cases o11 with | none => simp only [WP.spec_ok] | some adv_pos =>
  dsimp only at ho11
  apply wc_bind_wp (mul_u128_wide_spec h_rec input.ending.receivables); intro u4 hu4
  apply wc_bind_wp (mul_u128_wide_spec h_inv input.ending.inventory); intro u5 hu5
  apply wc_bind_wp (mul_u128_wide_spec h_fixed input.ending.fixed_and_other_assets); intro u6 hu6
  apply wc_bind_wp (sum_three_u256_spec u4 u5 u6); intro o12 ho12
  cases o12 with | none => simp only [WP.spec_ok] | some adv_neg =>
  dsimp only at ho12
  apply wc_bind_wp (signed_scaled_ratio_spec adv_pos adv_neg input.weight_den); intro o13 ho13
  cases o13 with | none => simp only [WP.spec_ok] | some adv =>
  rcases ho13 with ⟨_, hadv_d, hadv_cop, hadv_val⟩
  simp only [WP.spec_ok]
  refine ⟨trivial, trivial, trivial, trivial, hadv_d, hadv_cop, ?_⟩
  rw [hadv_val]
  have hpos_nat : u256Val adv_pos = h_rec.val * input.opening.receivables.val +
      h_inv.val * input.opening.inventory.val + h_fixed.val * input.opening.fixed_and_other_assets.val := by
    have hu1' : u256Val u1 = h_rec.val * input.opening.receivables.val := hu1
    have hu2' : u256Val u2 = h_inv.val * input.opening.inventory.val := hu2
    have hu3' : u256Val u3 = h_fixed.val * input.opening.fixed_and_other_assets.val := hu3
    rw [ho11, hu1', hu2', hu3']
  have hneg_nat : u256Val adv_neg = h_rec.val * input.ending.receivables.val +
      h_inv.val * input.ending.inventory.val + h_fixed.val * input.ending.fixed_and_other_assets.val := by
    have hu4' : u256Val u4 = h_rec.val * input.ending.receivables.val := hu4
    have hu5' : u256Val u5 = h_inv.val * input.ending.inventory.val := hu5
    have hu6' : u256Val u6 = h_fixed.val * input.ending.fixed_and_other_assets.val := hu6
    rw [ho12, hu4', hu5', hu6']
  rw [hpos_nat, hneg_nat, hrec_val.1, hinv_val.1, hfix_val.1]
  push_cast
  ring

private theorem compute_liquidation_outputs_spec
    (input : KernelWcConversionInput)
    (hd_pos : 0 < input.weight_den.val)
    (hrec_le : input.receivables_weight_num.val ≤ input.weight_den.val)
    (hinv_le : input.inventory_weight_num.val ≤ input.weight_den.val)
    (hfix_le : input.fixed_weight_num.val ≤ input.weight_den.val) :
    compute_liquidation_outputs input ⦃ opt =>
      match opt with
      | none => True
      | some liq =>
          0 < liq.opening_liquidating_value.den.val ∧
          Nat.Coprime liq.opening_liquidating_value.num.val.natAbs liq.opening_liquidating_value.den.val ∧
          ratVal liq.opening_liquidating_value =
            snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den ∧
          0 < liq.ending_liquidating_value.den.val ∧
          Nat.Coprime liq.ending_liquidating_value.num.val.natAbs liq.ending_liquidating_value.den.val ∧
          ratVal liq.ending_liquidating_value =
            snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den ∧
          0 < liq.delta_liquidating_value.den.val ∧
          Nat.Coprime liq.delta_liquidating_value.num.val.natAbs liq.delta_liquidating_value.den.val ∧
          ratVal liq.delta_liquidating_value =
            snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den -
            snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den ∧
          0 < liq.total_liquidating_gain_including_dividends.den.val ∧
          Nat.Coprime liq.total_liquidating_gain_including_dividends.num.val.natAbs
            liq.total_liquidating_gain_including_dividends.den.val ∧
          ratVal liq.total_liquidating_gain_including_dividends =
            (snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den -
             snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den) +
              (input.cash_dividends_paid.val : ℚ) - (input.net_equity_issuance.val : ℚ) ∧
          0 < liq.liquidation_conversion_advantage.den.val ∧
          Nat.Coprime liq.liquidation_conversion_advantage.num.val.natAbs
            liq.liquidation_conversion_advantage.den.val ∧
          ratVal liq.liquidation_conversion_advantage =
            (((input.weight_den.val - input.receivables_weight_num.val : ℕ) : ℚ) *
              ((input.opening.receivables.val : ℚ) - (input.ending.receivables.val : ℚ)) +
             ((input.weight_den.val - input.inventory_weight_num.val : ℕ) : ℚ) *
              ((input.opening.inventory.val : ℚ) - (input.ending.inventory.val : ℚ)) +
             ((input.weight_den.val - input.fixed_weight_num.val : ℕ) : ℚ) *
              ((input.opening.fixed_and_other_assets.val : ℚ) -
                (input.ending.fixed_and_other_assets.val : ℚ))) / (input.weight_den.val : ℚ) ⦄ := by
  have hd_ne : (input.weight_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd_pos)
  unfold compute_liquidation_outputs
  apply wc_bind_wp (snapshot_scaled_liquidation_spec input.opening input.receivables_weight_num
    input.inventory_weight_num input.fixed_weight_num input.weight_den)
  intro o ho; cases o with | none => simp only [WP.spec_ok] | some open_acc =>
  dsimp only at ho
  apply wc_bind_wp (snapshot_scaled_liquidation_spec input.ending input.receivables_weight_num
    input.inventory_weight_num input.fixed_weight_num input.weight_den)
  intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some end_acc =>
  dsimp only at ho1
  apply wc_bind_wp (acc_sub_spec end_acc open_acc)
  intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some d_acc =>
  dsimp only at ho2
  apply wc_bind_wp (signed_scaled_ratio_spec open_acc.pos open_acc.neg input.weight_den)
  intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some open_r =>
  rcases ho3 with ⟨_, hopen_d, hopen_cop, hopen_q⟩
  apply wc_bind_wp (signed_scaled_ratio_spec end_acc.pos end_acc.neg input.weight_den)
  intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some end_r =>
  rcases ho4 with ⟨_, hend_d, hend_cop, hend_q⟩
  apply wc_bind_wp (signed_scaled_ratio_spec d_acc.pos d_acc.neg input.weight_den)
  intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok] | some d_r =>
  rcases ho5 with ⟨_, hd_r_d, hd_r_cop, hd_r_q⟩
  apply wc_bind_wp (mul_u128_wide_spec input.weight_den input.cash_dividends_paid)
  intro div_scaled hdiv_s
  apply wc_bind_wp (add_u256_spec d_acc.pos div_scaled)
  intro o6 ho6; cases o6 with | none => simp only [WP.spec_ok] | some gp1 =>
  dsimp only at ho6
  have hopen_eq : ratVal open_r = snapLiqQ input.opening input.receivables_weight_num
      input.inventory_weight_num input.fixed_weight_num input.weight_den := by
    rw [hopen_q]; unfold snapLiqQ
    have hacc_q : (((u256Val open_acc.pos : ℤ) : ℚ) - ((u256Val open_acc.neg : ℤ) : ℚ)) =
        (snapLiqNum input.opening input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den : ℚ) := by
      have : (u256Val open_acc.pos : ℤ) - (u256Val open_acc.neg : ℤ) =
          snapLiqNum input.opening input.receivables_weight_num input.inventory_weight_num
            input.fixed_weight_num input.weight_den := ho
      exact_mod_cast this
    rw [hacc_q]
  have hend_eq : ratVal end_r = snapLiqQ input.ending input.receivables_weight_num
      input.inventory_weight_num input.fixed_weight_num input.weight_den := by
    rw [hend_q]; unfold snapLiqQ
    have hacc_q : (((u256Val end_acc.pos : ℤ) : ℚ) - ((u256Val end_acc.neg : ℤ) : ℚ)) =
        (snapLiqNum input.ending input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den : ℚ) := by
      have : (u256Val end_acc.pos : ℤ) - (u256Val end_acc.neg : ℤ) =
          snapLiqNum input.ending input.receivables_weight_num input.inventory_weight_num
            input.fixed_weight_num input.weight_den := ho1
      exact_mod_cast this
    rw [hacc_q]
  have hd_acc_eq : ((u256Val d_acc.pos : ℤ) - (u256Val d_acc.neg : ℤ)) =
      snapLiqNum input.ending input.receivables_weight_num input.inventory_weight_num
        input.fixed_weight_num input.weight_den -
      snapLiqNum input.opening input.receivables_weight_num input.inventory_weight_num
        input.fixed_weight_num input.weight_den := by
    have hacc : (u256Val d_acc.pos : ℤ) - (u256Val d_acc.neg : ℤ) = accVal d_acc := rfl
    rw [hacc, ho2, ho1, ho]
  have hd_eq : ratVal d_r =
      snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
        input.fixed_weight_num input.weight_den -
      snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
        input.fixed_weight_num input.weight_den := by
    rw [hd_r_q]; unfold snapLiqQ
    have hacc_q : (((u256Val d_acc.pos : ℤ) : ℚ) - ((u256Val d_acc.neg : ℤ) : ℚ)) =
        (snapLiqNum input.ending input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den : ℚ) -
        (snapLiqNum input.opening input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den : ℚ) := by
      exact_mod_cast hd_acc_eq
    rw [hacc_q]; ring
  have hdiv_nat : u256Val div_scaled = input.weight_den.val * input.cash_dividends_paid.val := hdiv_s
  have hgp1_i : (u256Val gp1 : ℤ) =
      (u256Val d_acc.pos : ℤ) + (input.weight_den.val : ℤ) * (input.cash_dividends_paid.val : ℤ) := by
    have : u256Val gp1 = u256Val d_acc.pos + input.weight_den.val * input.cash_dividends_paid.val := by
      rw [ho6, hdiv_nat]
    exact_mod_cast this
  apply wc_bind_wp (non_negative_i128_to_u128_spec input.net_equity_issuance); intro o7 ho7
  cases o7 with
  | none =>
    apply wc_bind_wp (negative_i128_magnitude_spec input.net_equity_issuance); intro o8 ho8
    cases o8 with | none => simp only [WP.spec_ok] | some ret_mag =>
    rcases ho8 with ⟨_, hret_eq⟩
    apply wc_bind_wp (mul_u128_wide_spec input.weight_den ret_mag); intro u hu
    apply wc_bind_wp (add_u256_spec gp1 u); intro o9 ho9
    cases o9 with | none => simp only [WP.spec_ok] | some pos =>
    dsimp only at ho9
    apply wc_bind_wp (signed_scaled_ratio_spec pos d_acc.neg input.weight_den); intro o10 ho10
    cases o10 with | none => simp only [WP.spec_ok] | some tot_r =>
    rcases ho10 with ⟨_, htot_d, htot_cop, htot_q⟩
    have htot_eq : ratVal tot_r =
        (snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den -
         snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den) +
          (input.cash_dividends_paid.val : ℚ) - (input.net_equity_issuance.val : ℚ) := by
      have hu_nat : u256Val u = input.weight_den.val * ret_mag.val := hu
      have hpos_i : (u256Val pos : ℤ) = (u256Val gp1 : ℤ) + (input.weight_den.val : ℤ) * (ret_mag.val : ℤ) := by
        have : u256Val pos = u256Val gp1 + input.weight_den.val * ret_mag.val := by rw [ho9, hu_nat]
        exact_mod_cast this
      rw [htot_q]
      have hnum_i : (u256Val pos : ℤ) - (u256Val d_acc.neg : ℤ) =
          ((u256Val d_acc.pos : ℤ) - (u256Val d_acc.neg : ℤ)) +
          (input.weight_den.val : ℤ) * ((input.cash_dividends_paid.val : ℤ) - input.net_equity_issuance.val) := by
        rw [hpos_i, hgp1_i, hret_eq]; ring
      have hnum_q : (((u256Val pos : ℤ) : ℚ) - ((u256Val d_acc.neg : ℤ) : ℚ)) =
          ((snapLiqNum input.ending input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den : ℚ) -
           (snapLiqNum input.opening input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den : ℚ)) +
          (input.weight_den.val : ℚ) * ((input.cash_dividends_paid.val : ℚ) - (input.net_equity_issuance.val : ℚ)) := by
        rw [hd_acc_eq] at hnum_i
        exact_mod_cast hnum_i
      rw [hnum_q]
      unfold snapLiqQ
      field_simp [hd_ne]
      ring
    apply wc_mono_wp (compute_haircut_wedge_spec input hd_pos hrec_le hinv_le hfix_le open_r end_r d_r tot_r)
    intro o_liq ho_liq
    cases o_liq with
    | none => trivial
    | some liq =>
      dsimp only at ho_liq ⊢
      rcases ho_liq with ⟨h1, h2, h3, h4, hadv_d, hadv_cop, hadv_q⟩
      rw [h1, h2, h3, h4]
      exact ⟨hopen_d, hopen_cop, hopen_eq, hend_d, hend_cop, hend_eq,
        hd_r_d, hd_r_cop, hd_eq, htot_d, htot_cop, htot_eq, hadv_d, hadv_cop, hadv_q⟩
  | some iss_u =>
    rcases ho7 with ⟨hiss_eq, _⟩
    apply wc_bind_wp (mul_u128_wide_spec input.weight_den iss_u); intro u hu
    apply wc_bind_wp (add_u256_spec d_acc.neg u); intro o8 ho8
    cases o8 with | none => simp only [WP.spec_ok] | some neg =>
    dsimp only at ho8
    apply wc_bind_wp (signed_scaled_ratio_spec gp1 neg input.weight_den); intro o9 ho9
    cases o9 with | none => simp only [WP.spec_ok] | some tot_r =>
    rcases ho9 with ⟨_, htot_d, htot_cop, htot_q⟩
    have htot_eq : ratVal tot_r =
        (snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den -
         snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
          input.fixed_weight_num input.weight_den) +
          (input.cash_dividends_paid.val : ℚ) - (input.net_equity_issuance.val : ℚ) := by
      have hu_nat : u256Val u = input.weight_den.val * iss_u.val := hu
      have hneg_i : (u256Val neg : ℤ) = (u256Val d_acc.neg : ℤ) + (input.weight_den.val : ℤ) * (iss_u.val : ℤ) := by
        have : u256Val neg = u256Val d_acc.neg + input.weight_den.val * iss_u.val := by rw [ho8, hu_nat]
        exact_mod_cast this
      rw [htot_q]
      have hnum_i : (u256Val gp1 : ℤ) - (u256Val neg : ℤ) =
          ((u256Val d_acc.pos : ℤ) - (u256Val d_acc.neg : ℤ)) +
          (input.weight_den.val : ℤ) * ((input.cash_dividends_paid.val : ℤ) - input.net_equity_issuance.val) := by
        rw [hgp1_i, hneg_i, hiss_eq]; ring
      have hnum_q : (((u256Val gp1 : ℤ) : ℚ) - ((u256Val neg : ℤ) : ℚ)) =
          ((snapLiqNum input.ending input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den : ℚ) -
           (snapLiqNum input.opening input.receivables_weight_num input.inventory_weight_num
              input.fixed_weight_num input.weight_den : ℚ)) +
          (input.weight_den.val : ℚ) * ((input.cash_dividends_paid.val : ℚ) - (input.net_equity_issuance.val : ℚ)) := by
        rw [hd_acc_eq] at hnum_i
        exact_mod_cast hnum_i
      rw [hnum_q]
      unfold snapLiqQ
      field_simp [hd_ne]
      ring
    apply wc_mono_wp (compute_haircut_wedge_spec input hd_pos hrec_le hinv_le hfix_le open_r end_r d_r tot_r)
    intro o_liq ho_liq
    cases o_liq with
    | none => trivial
    | some liq =>
      dsimp only at ho_liq ⊢
      rcases ho_liq with ⟨h1, h2, h3, h4, hadv_d, hadv_cop, hadv_q⟩
      rw [h1, h2, h3, h4]
      exact ⟨hopen_d, hopen_cop, hopen_eq, hend_d, hend_cop, hend_eq,
        hd_r_d, hd_r_cop, hd_eq, htot_d, htot_cop, htot_eq, hadv_d, hadv_cop, hadv_q⟩

/-- Postcondition satisfied by every `Ok audit` returned by `evaluate_wc_conversion`. -/
def WcConversionOk (input : KernelWcConversionInput) (a : KernelWcConversionAudit) : Prop :=
  0 < input.weight_den.val ∧
  input.receivables_weight_num.val ≤ input.weight_den.val ∧
  input.inventory_weight_num.val ≤ input.weight_den.val ∧
  input.fixed_weight_num.val ≤ input.weight_den.val ∧
  a.opening_net_working_capital.val = snapNwc input.opening ∧
  a.ending_net_working_capital.val = snapNwc input.ending ∧
  a.delta_net_working_capital.val = snapNwc input.ending - snapNwc input.opening ∧
  a.opening_quick_net_assets.val = snapQuick input.opening ∧
  a.ending_quick_net_assets.val = snapQuick input.ending ∧
  a.delta_quick_net_assets.val = snapQuick input.ending - snapQuick input.opening ∧
  a.opening_net_cash_position.val = snapNetCash input.opening ∧
  a.ending_net_cash_position.val = snapNetCash input.ending ∧
  a.delta_net_cash_position.val = snapNetCash input.ending - snapNetCash input.opening ∧
  a.delta_receivables.val = (input.ending.receivables.val : ℤ) - input.opening.receivables.val ∧
  a.delta_inventory.val = (input.ending.inventory.val : ℤ) - input.opening.inventory.val ∧
  a.delta_fixed_and_other.val =
    (input.ending.fixed_and_other_assets.val : ℤ) - input.opening.fixed_and_other_assets.val ∧
  a.delta_current_liabilities.val =
    (input.ending.current_liabilities.val : ℤ) - input.opening.current_liabilities.val ∧
  a.delta_total_debt_and_prior_claims.val = snapDebt input.ending - snapDebt input.opening ∧
  a.opening_common_book_value.val = snapBook input.opening ∧
  a.ending_common_book_value.val = snapBook input.ending ∧
  a.delta_common_book_value.val = snapBook input.ending - snapBook input.opening ∧
  a.indicated_book_change_from_income.val =
    input.cumulative_reported_net_income.val - (input.cash_dividends_paid.val : ℤ) +
      input.net_equity_issuance.val ∧
  a.surplus_and_reserve_discrepancy.val =
    (snapBook input.ending - snapBook input.opening) -
      (input.cumulative_reported_net_income.val - (input.cash_dividends_paid.val : ℤ) +
        input.net_equity_issuance.val) ∧
  0 < a.opening_liquidating_value.den.val ∧
  Nat.Coprime a.opening_liquidating_value.num.val.natAbs a.opening_liquidating_value.den.val ∧
  ratVal a.opening_liquidating_value =
    snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
      input.fixed_weight_num input.weight_den ∧
  0 < a.ending_liquidating_value.den.val ∧
  Nat.Coprime a.ending_liquidating_value.num.val.natAbs a.ending_liquidating_value.den.val ∧
  ratVal a.ending_liquidating_value =
    snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
      input.fixed_weight_num input.weight_den ∧
  0 < a.delta_liquidating_value.den.val ∧
  Nat.Coprime a.delta_liquidating_value.num.val.natAbs a.delta_liquidating_value.den.val ∧
  ratVal a.delta_liquidating_value =
    snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
      input.fixed_weight_num input.weight_den -
    snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
      input.fixed_weight_num input.weight_den ∧
  0 < a.total_liquidating_gain_including_dividends.den.val ∧
  Nat.Coprime a.total_liquidating_gain_including_dividends.num.val.natAbs
    a.total_liquidating_gain_including_dividends.den.val ∧
  ratVal a.total_liquidating_gain_including_dividends =
    (snapLiqQ input.ending input.receivables_weight_num input.inventory_weight_num
      input.fixed_weight_num input.weight_den -
     snapLiqQ input.opening input.receivables_weight_num input.inventory_weight_num
      input.fixed_weight_num input.weight_den) +
      (input.cash_dividends_paid.val : ℚ) - (input.net_equity_issuance.val : ℚ) ∧
  0 < a.liquidation_conversion_advantage.den.val ∧
  Nat.Coprime a.liquidation_conversion_advantage.num.val.natAbs
    a.liquidation_conversion_advantage.den.val ∧
  ratVal a.liquidation_conversion_advantage =
    (((input.weight_den.val - input.receivables_weight_num.val : ℕ) : ℚ) *
      ((input.opening.receivables.val : ℚ) - (input.ending.receivables.val : ℚ)) +
     ((input.weight_den.val - input.inventory_weight_num.val : ℕ) : ℚ) *
      ((input.opening.inventory.val : ℚ) - (input.ending.inventory.val : ℚ)) +
     ((input.weight_den.val - input.fixed_weight_num.val : ℕ) : ℚ) *
      ((input.opening.fixed_and_other_assets.val : ℚ) -
        (input.ending.fixed_and_other_assets.val : ℚ))) / (input.weight_den.val : ℚ) ∧
  (a.manhattan_shirt_paradox = true ↔
    input.cumulative_reported_net_income.val < 0 ∧ 0 < ratVal a.delta_liquidating_value) ∧
  (a.us_rubber_liquidity_deterioration = true ↔
    0 < input.cumulative_reported_net_income.val ∧ a.delta_quick_net_assets.val < 0) ∧
  (a.us_rubber_liquidating_erosion = true ↔
    0 < input.cumulative_reported_net_income.val ∧ ratVal a.delta_liquidating_value < 0)

private theorem ratVal_pos_iff (r : RationalI128) (hd : 0 < r.den.val) :
    0 < ratVal r ↔ 0 < r.num.val := by
  unfold ratVal
  have hdq : (0 : ℚ) < (r.den.val : ℚ) := by exact_mod_cast hd
  rw [lt_div_iff₀ hdq, zero_mul]
  exact_mod_cast Iff.rfl

private theorem ratVal_neg_iff (r : RationalI128) (hd : 0 < r.den.val) :
    ratVal r < 0 ↔ r.num.val < 0 := by
  unfold ratVal
  have hdq : (0 : ℚ) < (r.den.val : ℚ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hdq, zero_mul]
  exact_mod_cast Iff.rfl

/-- Theorem 1: Full functional specification of `evaluate_wc_conversion`. -/
@[step]
theorem evaluate_wc_conversion_spec (input : KernelWcConversionInput) :
    evaluate_wc_conversion input ⦃ res =>
      match res with
      | core.result.Result.Err .ZeroWeightDenominator => input.weight_den.val = 0
      | core.result.Result.Err .WeightExceedsOne =>
          0 < input.weight_den.val ∧
          (input.weight_den.val < input.receivables_weight_num.val ∨
           input.weight_den.val < input.inventory_weight_num.val ∨
           input.weight_den.val < input.fixed_weight_num.val)
      | core.result.Result.Err .Overflow =>
          0 < input.weight_den.val ∧
          input.receivables_weight_num.val ≤ input.weight_den.val ∧
          input.inventory_weight_num.val ≤ input.weight_den.val ∧
          input.fixed_weight_num.val ≤ input.weight_den.val
      | core.result.Result.Ok audit => WcConversionOk input audit ⦄ := by
  unfold evaluate_wc_conversion
  by_cases hd0 : input.weight_den = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
    scalar_tac
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < input.weight_den.val := by
      by_contra h; apply hd0; scalar_tac
    by_cases hrec : input.receivables_weight_num > input.weight_den
    · simp only [hrec, ↓reduceIte, WP.spec_ok]
      exact ⟨hd_pos, Or.inl (by scalar_tac)⟩
    · simp only [hrec, ↓reduceIte]
      have hrec_le : input.receivables_weight_num.val ≤ input.weight_den.val := by scalar_tac
      by_cases hinv : input.inventory_weight_num > input.weight_den
      · simp only [hinv, ↓reduceIte, WP.spec_ok]
        exact ⟨hd_pos, Or.inr (Or.inl (by scalar_tac))⟩
      · simp only [hinv, ↓reduceIte]
        have hinv_le : input.inventory_weight_num.val ≤ input.weight_den.val := by scalar_tac
        by_cases hfix : input.fixed_weight_num > input.weight_den
        · simp only [hfix, ↓reduceIte, WP.spec_ok]
          exact ⟨hd_pos, Or.inr (Or.inr (by scalar_tac))⟩
        · simp only [hfix, ↓reduceIte]
          have hfix_le : input.fixed_weight_num.val ≤ input.weight_den.val := by scalar_tac
          have hvalid : 0 < input.weight_den.val ∧
              input.receivables_weight_num.val ≤ input.weight_den.val ∧
              input.inventory_weight_num.val ≤ input.weight_den.val ∧
              input.fixed_weight_num.val ≤ input.weight_den.val :=
            ⟨hd_pos, hrec_le, hinv_le, hfix_le⟩
          apply wc_bind_wp (snapshot_stocks_acc_spec input.opening)
          intro o ho; cases o with | none => simp only [WP.spec_ok]; exact hvalid | some open_s =>
          apply wc_bind_wp (snapshot_stocks_acc_spec input.ending)
          intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok]; exact hvalid | some end_s =>
          apply wc_bind_wp (compute_liquidity_outputs_spec open_s end_s input.opening input.ending ho ho1)
          intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok]; exact hvalid | some liquidity =>
          apply wc_bind_wp (compute_asset_debt_deltas_spec input open_s end_s ho.2.2.2.2 ho1.2.2.2.2)
          intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok]; exact hvalid | some deltas =>
          apply wc_bind_wp (compute_book_surplus_outputs_spec input open_s end_s ho.2.2.2.1 ho1.2.2.2.1)
          intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok]; exact hvalid | some book =>
          apply wc_bind_wp (compute_liquidation_outputs_spec input hd_pos hrec_le hinv_le hfix_le)
          intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok]; exact hvalid | some liq =>
          rcases ho2 with ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩
          rcases ho3 with ⟨hd1, hd2, hd3, hd4, hd5⟩
          rcases ho4 with ⟨hb1, hb2, hb3, hb4, hb5⟩
          rcases ho5 with ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15⟩
          have hpar_spec :
              (if input.cumulative_reported_net_income < 0#i128
                then ok (liq.delta_liquidating_value, liq.delta_liquidating_value,
                  decide (liq.delta_liquidating_value.num > 0#i128))
                else ok (liq.delta_liquidating_value, liq.delta_liquidating_value, false)) ⦃ t =>
                t.1 = liq.delta_liquidating_value ∧
                t.2.1 = liq.delta_liquidating_value ∧
                (t.2.2 = true ↔ input.cumulative_reported_net_income.val < 0 ∧
                  0 < ratVal liq.delta_liquidating_value) ⦄ := by
            by_cases hneg : input.cumulative_reported_net_income < 0#i128
            · simp only [hneg, ↓reduceIte, WP.spec_ok]
              have hni : input.cumulative_reported_net_income.val < 0 := by scalar_tac
              refine ⟨trivial, trivial, ?_⟩
              rw [decide_eq_true_iff, ratVal_pos_iff _ hq7]
              constructor
              · intro hgt; exact ⟨hni, by scalar_tac⟩
              · rintro ⟨_, hpos⟩; scalar_tac
            · simp only [hneg, ↓reduceIte, WP.spec_ok]
              have hni : 0 ≤ input.cumulative_reported_net_income.val := by scalar_tac
              refine ⟨trivial, trivial, ?_⟩
              constructor
              · intro h; exact absurd h (by decide)
              · rintro ⟨hlt, _⟩; omega
          dsimp only
          apply wc_bind_wp hpar_spec
          rintro ⟨ri, ri1, b⟩ ⟨hri_eq, hri1_eq, hb_iff⟩
          dsimp only at hri_eq hri1_eq hb_iff ⊢
          have hdet_spec :
              (if input.cumulative_reported_net_income > 0#i128
                then ok (decide (liquidity.delta_quick_net_assets < 0#i128))
                else ok false) ⦃ b1 =>
                b1 = true ↔ 0 < input.cumulative_reported_net_income.val ∧
                  liquidity.delta_quick_net_assets.val < 0 ⦄ := by
            by_cases hpos : input.cumulative_reported_net_income > 0#i128
            · simp only [hpos, ↓reduceIte, WP.spec_ok]
              have hni : 0 < input.cumulative_reported_net_income.val := by scalar_tac
              rw [decide_eq_true_iff]
              constructor
              · intro hlt; exact ⟨hni, by scalar_tac⟩
              · rintro ⟨_, hlt⟩; scalar_tac
            · simp only [hpos, ↓reduceIte, WP.spec_ok]
              have hni : input.cumulative_reported_net_income.val ≤ 0 := by scalar_tac
              constructor
              · intro h; exact absurd h (by decide)
              · rintro ⟨hgt, _⟩; omega
          apply wc_bind_wp hdet_spec; intro b1 hb1_iff
          by_cases hpos : input.cumulative_reported_net_income > 0#i128
          · simp only [hpos, ↓reduceIte, WP.spec_ok]
            have hni : 0 < input.cumulative_reported_net_income.val := by scalar_tac
            unfold WcConversionOk
            dsimp only
            rw [hri_eq, hri1_eq]
            refine ⟨hd_pos, hrec_le, hinv_le, hfix_le,
              hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9,
              hd1, hd2, hd3, hd4, hd5,
              hb1, hb2, hb3, hb4, hb5,
              hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15,
              hb_iff, hb1_iff, ?_⟩
            rw [decide_eq_true_iff, ratVal_neg_iff _ hq7]
            constructor
            · intro hlt; exact ⟨hni, by scalar_tac⟩
            · rintro ⟨_, hlt⟩; scalar_tac
          · simp only [hpos, ↓reduceIte, WP.spec_ok]
            have hni : input.cumulative_reported_net_income.val ≤ 0 := by scalar_tac
            unfold WcConversionOk
            dsimp only
            rw [hri1_eq]
            refine ⟨hd_pos, hrec_le, hinv_le, hfix_le,
              hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9,
              hd1, hd2, hd3, hd4, hd5,
              hb1, hb2, hb3, hb4, hb5,
              hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15,
              hb_iff, hb1_iff, ?_⟩
            constructor
            · intro h; exact absurd h (by decide)
            · rintro ⟨hgt, _⟩; omega

/-- Theorem 2: Exact working-capital, quick-asset, book-value, and clean-surplus
    accounting decompositions. -/
theorem wc_conversion_liquidity_decomposition
    (input : KernelWcConversionInput) (a : KernelWcConversionAudit)
    (hok : WcConversionOk input a) :
    a.delta_net_working_capital.val =
      a.delta_quick_net_assets.val + a.delta_inventory.val ∧
    a.delta_common_book_value.val =
      a.delta_net_cash_position.val + a.delta_receivables.val +
        a.delta_inventory.val + a.delta_fixed_and_other.val ∧
    a.delta_common_book_value.val =
      a.indicated_book_change_from_income.val + a.surplus_and_reserve_discrepancy.val := by
  rcases hok with ⟨_, _, _, _, _, _, hdnwc, _, _, hdq, _, _, hdnc,
    hdrec, hdinv, hdfix, _, _, _, _, hdbook, hind, hdisc, _⟩
  rw [hdnwc, hdq, hdinv, hdbook, hdnc, hdrec, hdfix, hind, hdisc]
  unfold snapNwc snapQuick snapBook snapNetCash snapDebt
  refine ⟨by ring, by ring, by ring⟩

/-- Theorem 3: Exact Ch. 45 liquidating-value haircut wedge identity:
    `liquidation_conversion_advantage = delta_liquidating_value - delta_common_book_value
       = -((1 - w_rec) * Δrec + (1 - w_inv) * Δinv + (1 - w_fixed) * Δfixed)`. -/
theorem wc_conversion_haircut_wedge_identity
    (input : KernelWcConversionInput) (a : KernelWcConversionAudit)
    (hok : WcConversionOk input a) :
    ratVal a.liquidation_conversion_advantage =
      ratVal a.delta_liquidating_value - (a.delta_common_book_value.val : ℚ) ∧
    ratVal a.liquidation_conversion_advantage =
      -(((1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_receivables.val : ℚ)) +
        ((1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_inventory.val : ℚ)) +
        ((1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_fixed_and_other.val : ℚ))) := by
  rcases hok with ⟨hd_pos, hrec_le, hinv_le, hfix_le, _, _, _, _, _, _, _, _, _,
    hdrec, hdinv, hdfix, _, _, _, _, hdbook, _, _,
    _, _, _, _, _, _, _, _, hdliq, _, _, _, _, _, hadv, _⟩
  have hd_ne : (input.weight_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd_pos)
  have hhr : ((input.weight_den.val - input.receivables_weight_num.val : ℕ) : ℚ) =
      (input.weight_den.val : ℚ) - (input.receivables_weight_num.val : ℚ) := by
    rw [Nat.cast_sub hrec_le]
  have hhi : ((input.weight_den.val - input.inventory_weight_num.val : ℕ) : ℚ) =
      (input.weight_den.val : ℚ) - (input.inventory_weight_num.val : ℚ) := by
    rw [Nat.cast_sub hinv_le]
  have hhf : ((input.weight_den.val - input.fixed_weight_num.val : ℕ) : ℚ) =
      (input.weight_den.val : ℚ) - (input.fixed_weight_num.val : ℚ) := by
    rw [Nat.cast_sub hfix_le]
  constructor
  · rw [hadv, hdliq, hdbook, hhr, hhi, hhf]
    unfold snapLiqQ snapLiqNum snapBook snapDebt
    push_cast
    field_simp [hd_ne]
    ring
  · rw [hadv, hdrec, hdinv, hdfix, hhr, hhi, hhf]
    push_cast
    field_simp [hd_ne]
    ring

/-- Theorem 4: Manhattan Shirt paradox law (Ch. 45, pp. 600-603). Shrinking discounted
    assets creates a non-negative conversion advantage (`delta_book ≤ delta_liq`), strict
    whenever any strictly haircutted asset shrinks; and `manhattan_shirt_paradox = true`
    iff cumulative reported net income is negative while liquidating value rises. -/
theorem wc_conversion_manhattan_shirt_paradox_law
    (input : KernelWcConversionInput) (a : KernelWcConversionAudit)
    (hok : WcConversionOk input a) :
    (a.delta_receivables.val ≤ 0 → a.delta_inventory.val ≤ 0 → a.delta_fixed_and_other.val ≤ 0 →
      0 ≤ ratVal a.liquidation_conversion_advantage ∧
      (a.delta_common_book_value.val : ℚ) ≤ ratVal a.delta_liquidating_value) ∧
    (a.delta_receivables.val ≤ 0 → a.delta_inventory.val ≤ 0 → a.delta_fixed_and_other.val ≤ 0 →
      ((input.receivables_weight_num.val < input.weight_den.val ∧ a.delta_receivables.val < 0) ∨
       (input.inventory_weight_num.val < input.weight_den.val ∧ a.delta_inventory.val < 0) ∨
       (input.fixed_weight_num.val < input.weight_den.val ∧ a.delta_fixed_and_other.val < 0)) →
      0 < ratVal a.liquidation_conversion_advantage ∧
      (a.delta_common_book_value.val : ℚ) < ratVal a.delta_liquidating_value) ∧
    (a.manhattan_shirt_paradox = true ↔
      input.cumulative_reported_net_income.val < 0 ∧ 0 < ratVal a.delta_liquidating_value) := by
  have ⟨hwedge_diff, hwedge_form⟩ := wc_conversion_haircut_wedge_identity input a hok
  rcases hok with ⟨hd_pos, hrec_le, hinv_le, hfix_le, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hman, _, _⟩
  have hd_pos_q : (0 : ℚ) < (input.weight_den.val : ℚ) := by exact_mod_cast hd_pos
  have h1r : 0 ≤ 1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
    rw [sub_nonneg, div_le_iff₀ hd_pos_q, one_mul]; exact_mod_cast hrec_le
  have h1i : 0 ≤ 1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
    rw [sub_nonneg, div_le_iff₀ hd_pos_q, one_mul]; exact_mod_cast hinv_le
  have h1f : 0 ≤ 1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
    rw [sub_nonneg, div_le_iff₀ hd_pos_q, one_mul]; exact_mod_cast hfix_le
  refine ⟨?_, ?_, hman⟩
  · intro hr hi hf
    have hrq : (a.delta_receivables.val : ℚ) ≤ 0 := by exact_mod_cast hr
    have hiq : (a.delta_inventory.val : ℚ) ≤ 0 := by exact_mod_cast hi
    have hfq : (a.delta_fixed_and_other.val : ℚ) ≤ 0 := by exact_mod_cast hf
    have t1 : (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_receivables.val : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1r hrq
    have t2 : (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_inventory.val : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1i hiq
    have t3 : (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_fixed_and_other.val : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1f hfq
    have hadv_nn : 0 ≤ ratVal a.liquidation_conversion_advantage := by linarith
    exact ⟨hadv_nn, by linarith⟩
  · intro hr hi hf hstrict
    have hrq : (a.delta_receivables.val : ℚ) ≤ 0 := by exact_mod_cast hr
    have hiq : (a.delta_inventory.val : ℚ) ≤ 0 := by exact_mod_cast hi
    have hfq : (a.delta_fixed_and_other.val : ℚ) ≤ 0 := by exact_mod_cast hf
    have t1 : (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_receivables.val : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1r hrq
    have t2 : (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_inventory.val : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1i hiq
    have t3 : (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_fixed_and_other.val : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1f hfq
    have hneg_sum :
        (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_receivables.val : ℚ) +
        (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_inventory.val : ℚ) +
        (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_fixed_and_other.val : ℚ) < 0 := by
      rcases hstrict with ⟨hw, hd⟩ | ⟨hw, hd⟩ | ⟨hw, hd⟩
      · have hwq : 0 < 1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
          rw [sub_pos, div_lt_iff₀ hd_pos_q, one_mul]; exact_mod_cast hw
        have hdq : (a.delta_receivables.val : ℚ) < 0 := by exact_mod_cast hd
        have : (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
            (a.delta_receivables.val : ℚ) < 0 := mul_neg_of_pos_of_neg hwq hdq
        linarith
      · have hwq : 0 < 1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
          rw [sub_pos, div_lt_iff₀ hd_pos_q, one_mul]; exact_mod_cast hw
        have hdq : (a.delta_inventory.val : ℚ) < 0 := by exact_mod_cast hd
        have : (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
            (a.delta_inventory.val : ℚ) < 0 := mul_neg_of_pos_of_neg hwq hdq
        linarith
      · have hwq : 0 < 1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
          rw [sub_pos, div_lt_iff₀ hd_pos_q, one_mul]; exact_mod_cast hw
        have hdq : (a.delta_fixed_and_other.val : ℚ) < 0 := by exact_mod_cast hd
        have : (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
            (a.delta_fixed_and_other.val : ℚ) < 0 := mul_neg_of_pos_of_neg hwq hdq
        linarith
    have hadv_pos : 0 < ratVal a.liquidation_conversion_advantage := by linarith
    exact ⟨hadv_pos, by linarith⟩

/-- Theorem 5: U.S. Rubber expansion drag and liquidity deterioration law (Ch. 45, pp. 604-606).
    Expanding discounted assets drags liquidating value below book (`delta_liq ≤ delta_book`,
    strictly if any strictly haircutted asset expands); whenever inventory growth outpaces
    net working capital growth (`delta_nwc < delta_inventory`), quick net assets fall; and
    both U.S. Rubber flags match their exact characterizations. -/
theorem wc_conversion_us_rubber_expansion_drag_law
    (input : KernelWcConversionInput) (a : KernelWcConversionAudit)
    (hok : WcConversionOk input a) :
    (0 ≤ a.delta_receivables.val → 0 ≤ a.delta_inventory.val → 0 ≤ a.delta_fixed_and_other.val →
      ratVal a.liquidation_conversion_advantage ≤ 0 ∧
      ratVal a.delta_liquidating_value ≤ (a.delta_common_book_value.val : ℚ)) ∧
    (0 ≤ a.delta_receivables.val → 0 ≤ a.delta_inventory.val → 0 ≤ a.delta_fixed_and_other.val →
      ((input.receivables_weight_num.val < input.weight_den.val ∧ 0 < a.delta_receivables.val) ∨
       (input.inventory_weight_num.val < input.weight_den.val ∧ 0 < a.delta_inventory.val) ∨
       (input.fixed_weight_num.val < input.weight_den.val ∧ 0 < a.delta_fixed_and_other.val)) →
      ratVal a.liquidation_conversion_advantage < 0 ∧
      ratVal a.delta_liquidating_value < (a.delta_common_book_value.val : ℚ)) ∧
    (a.delta_net_working_capital.val < a.delta_inventory.val → a.delta_quick_net_assets.val < 0) ∧
    (a.us_rubber_liquidity_deterioration = true ↔
      0 < input.cumulative_reported_net_income.val ∧ a.delta_quick_net_assets.val < 0) ∧
    (a.us_rubber_liquidating_erosion = true ↔
      0 < input.cumulative_reported_net_income.val ∧ ratVal a.delta_liquidating_value < 0) := by
  have ⟨hwedge_diff, hwedge_form⟩ := wc_conversion_haircut_wedge_identity input a hok
  have ⟨hnwc_decomp, _, _⟩ := wc_conversion_liquidity_decomposition input a hok
  rcases hok with ⟨hd_pos, hrec_le, hinv_le, hfix_le, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdet, hero⟩
  have hd_pos_q : (0 : ℚ) < (input.weight_den.val : ℚ) := by exact_mod_cast hd_pos
  have h1r : 0 ≤ 1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
    rw [sub_nonneg, div_le_iff₀ hd_pos_q, one_mul]; exact_mod_cast hrec_le
  have h1i : 0 ≤ 1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
    rw [sub_nonneg, div_le_iff₀ hd_pos_q, one_mul]; exact_mod_cast hinv_le
  have h1f : 0 ≤ 1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
    rw [sub_nonneg, div_le_iff₀ hd_pos_q, one_mul]; exact_mod_cast hfix_le
  refine ⟨?_, ?_, by omega, hdet, hero⟩
  · intro hr hi hf
    have hrq : (0 : ℚ) ≤ (a.delta_receivables.val : ℚ) := by exact_mod_cast hr
    have hiq : (0 : ℚ) ≤ (a.delta_inventory.val : ℚ) := by exact_mod_cast hi
    have hfq : (0 : ℚ) ≤ (a.delta_fixed_and_other.val : ℚ) := by exact_mod_cast hf
    have t1 : 0 ≤ (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_receivables.val : ℚ) := mul_nonneg h1r hrq
    have t2 : 0 ≤ (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_inventory.val : ℚ) := mul_nonneg h1i hiq
    have t3 : 0 ≤ (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_fixed_and_other.val : ℚ) := mul_nonneg h1f hfq
    exact ⟨by linarith, by linarith⟩
  · intro hr hi hf hstrict
    have hrq : (0 : ℚ) ≤ (a.delta_receivables.val : ℚ) := by exact_mod_cast hr
    have hiq : (0 : ℚ) ≤ (a.delta_inventory.val : ℚ) := by exact_mod_cast hi
    have hfq : (0 : ℚ) ≤ (a.delta_fixed_and_other.val : ℚ) := by exact_mod_cast hf
    have t1 : 0 ≤ (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_receivables.val : ℚ) := mul_nonneg h1r hrq
    have t2 : 0 ≤ (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_inventory.val : ℚ) := mul_nonneg h1i hiq
    have t3 : 0 ≤ (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
        (a.delta_fixed_and_other.val : ℚ) := mul_nonneg h1f hfq
    have hpos_sum :
        0 < (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_receivables.val : ℚ) +
        (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_inventory.val : ℚ) +
        (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
          (a.delta_fixed_and_other.val : ℚ) := by
      rcases hstrict with ⟨hw, hd⟩ | ⟨hw, hd⟩ | ⟨hw, hd⟩
      · have hwq : 0 < 1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
          rw [sub_pos, div_lt_iff₀ hd_pos_q, one_mul]; exact_mod_cast hw
        have hdq : (0 : ℚ) < (a.delta_receivables.val : ℚ) := by exact_mod_cast hd
        have : 0 < (1 - (input.receivables_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
            (a.delta_receivables.val : ℚ) := mul_pos hwq hdq
        linarith
      · have hwq : 0 < 1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
          rw [sub_pos, div_lt_iff₀ hd_pos_q, one_mul]; exact_mod_cast hw
        have hdq : (0 : ℚ) < (a.delta_inventory.val : ℚ) := by exact_mod_cast hd
        have : 0 < (1 - (input.inventory_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
            (a.delta_inventory.val : ℚ) := mul_pos hwq hdq
        linarith
      · have hwq : 0 < 1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ) := by
          rw [sub_pos, div_lt_iff₀ hd_pos_q, one_mul]; exact_mod_cast hw
        have hdq : (0 : ℚ) < (a.delta_fixed_and_other.val : ℚ) := by exact_mod_cast hd
        have : 0 < (1 - (input.fixed_weight_num.val : ℚ) / (input.weight_den.val : ℚ)) *
            (a.delta_fixed_and_other.val : ℚ) := mul_pos hwq hdq
        linarith
    exact ⟨by linarith, by linarith⟩

/-- Theorem 6: Total liquidating-value return conservation:
    `total_liquidating_gain_including_dividends =
       cumulative_reported_net_income + surplus_and_reserve_discrepancy + liquidation_conversion_advantage`. -/
theorem wc_conversion_liquidating_total_return_conservation
    (input : KernelWcConversionInput) (a : KernelWcConversionAudit)
    (hok : WcConversionOk input a) :
    ratVal a.total_liquidating_gain_including_dividends =
      (input.cumulative_reported_net_income.val : ℚ) +
        (a.surplus_and_reserve_discrepancy.val : ℚ) +
        ratVal a.liquidation_conversion_advantage := by
  have ⟨hwedge_diff, _⟩ := wc_conversion_haircut_wedge_identity input a hok
  have ⟨_, _, hbook_clean⟩ := wc_conversion_liquidity_decomposition input a hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hind, _,
    _, _, _, _, _, _, _, _, hdliq, _, _, htot, _⟩
  have hbook_q : (a.delta_common_book_value.val : ℚ) =
      (a.indicated_book_change_from_income.val : ℚ) + (a.surplus_and_reserve_discrepancy.val : ℚ) := by
    exact_mod_cast hbook_clean
  have hind_q : (a.indicated_book_change_from_income.val : ℚ) =
      (input.cumulative_reported_net_income.val : ℚ) - (input.cash_dividends_paid.val : ℚ) +
        (input.net_equity_issuance.val : ℚ) := by
    exact_mod_cast hind
  linarith

/-- Theorem 7: Full realization collapse (100% weights on all asset classes).
    When `w_rec = w_inv = w_fixed = weight_den`, conservative liquidating value
    collapses identically to common book value and the conversion wedge vanishes. -/
theorem wc_conversion_full_realization_collapse
    (input : KernelWcConversionInput) (a : KernelWcConversionAudit)
    (hok : WcConversionOk input a)
    (hr : input.receivables_weight_num = input.weight_den)
    (hi : input.inventory_weight_num = input.weight_den)
    (hf : input.fixed_weight_num = input.weight_den) :
    ratVal a.opening_liquidating_value = (a.opening_common_book_value.val : ℚ) ∧
    ratVal a.ending_liquidating_value = (a.ending_common_book_value.val : ℚ) ∧
    ratVal a.delta_liquidating_value = (a.delta_common_book_value.val : ℚ) ∧
    ratVal a.liquidation_conversion_advantage = 0 := by
  rcases hok with ⟨hd_pos, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hobook, hebook, hdbook, _, _,
    _, _, holiq, _, _, heliq, _, _, hdliq, _, _, _, _, _, hadv, _⟩
  have hd_ne : (input.weight_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd_pos)
  rw [holiq, hobook, heliq, hebook, hdliq, hdbook, hadv, hr, hi, hf]
  unfold snapLiqQ snapLiqNum snapBook snapDebt
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, zero_div]
  refine ⟨?_, ?_, ?_, trivial⟩
  · push_cast; field_simp [hd_ne]
  · push_cast; field_simp [hd_ne]
  · push_cast; field_simp [hd_ne]

/-- Theorem 8: Inventory-to-cash conversion dominance. Converting `Δ` from ending
    inventory into ending cash (holding all other fields identical) leaves common
    book value and net working capital invariant, increases quick net assets by
    exactly `Δ`, and increases conservative liquidating value by `(1 - w_inv) * Δ`. -/
theorem wc_conversion_inventory_to_cash_dominance
    (input1 input2 : KernelWcConversionInput)
    (a1 a2 : KernelWcConversionAudit) (delta : ℕ)
    (hok1 : WcConversionOk input1 a1) (hok2 : WcConversionOk input2 a2)
    (hopen : input2.opening = input1.opening)
    (hni : input2.cumulative_reported_net_income = input1.cumulative_reported_net_income)
    (hdiv : input2.cash_dividends_paid = input1.cash_dividends_paid)
    (hiss : input2.net_equity_issuance = input1.net_equity_issuance)
    (hwr : input2.receivables_weight_num = input1.receivables_weight_num)
    (hwi : input2.inventory_weight_num = input1.inventory_weight_num)
    (hwf : input2.fixed_weight_num = input1.fixed_weight_num)
    (hwd : input2.weight_den = input1.weight_den)
    (hcash : input2.ending.cash_and_marketable.val = input1.ending.cash_and_marketable.val + delta)
    (hinv : input2.ending.inventory.val + delta = input1.ending.inventory.val)
    (hrec : input2.ending.receivables = input1.ending.receivables)
    (hfix : input2.ending.fixed_and_other_assets = input1.ending.fixed_and_other_assets)
    (hcl : input2.ending.current_liabilities = input1.ending.current_liabilities)
    (hlt : input2.ending.long_term_debt_and_prior_claims = input1.ending.long_term_debt_and_prior_claims) :
    a2.delta_common_book_value.val = a1.delta_common_book_value.val ∧
    a2.delta_net_working_capital.val = a1.delta_net_working_capital.val ∧
    a2.delta_quick_net_assets.val = a1.delta_quick_net_assets.val + (delta : ℤ) ∧
    ratVal a2.delta_liquidating_value =
      ratVal a1.delta_liquidating_value +
        (1 - (input1.inventory_weight_num.val : ℚ) / (input1.weight_den.val : ℚ)) * (delta : ℚ) := by
  have _ := hni; have _ := hdiv; have _ := hiss
  rcases hok1 with ⟨hd_pos, _, _, _, _, _, hdnwc1, _, _, hdq1, _, _, _,
    _, _, _, _, _, _, _, hdbook1, _, _,
    _, _, _, _, _, _, _, _, hdliq1, _⟩
  rcases hok2 with ⟨_, _, _, _, _, _, hdnwc2, _, _, hdq2, _, _, _,
    _, _, _, _, _, _, _, hdbook2, _, _,
    _, _, _, _, _, _, _, _, hdliq2, _⟩
  have hd_ne : (input1.weight_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd_pos)
  have hcash_i : (input2.ending.cash_and_marketable.val : ℤ) =
      (input1.ending.cash_and_marketable.val : ℤ) + (delta : ℤ) := by exact_mod_cast hcash
  have hinv_i : (input2.ending.inventory.val : ℤ) =
      (input1.ending.inventory.val : ℤ) - (delta : ℤ) := by
    have : (input2.ending.inventory.val : ℤ) + (delta : ℤ) = (input1.ending.inventory.val : ℤ) := by
      exact_mod_cast hinv
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdbook2, hdbook1, hopen]
    unfold snapBook snapDebt
    rw [hcash_i, hinv_i, hrec, hfix, hcl, hlt]; ring
  · rw [hdnwc2, hdnwc1, hopen]
    unfold snapNwc
    rw [hcash_i, hinv_i, hrec, hcl]; ring
  · rw [hdq2, hdq1, hopen]
    unfold snapQuick
    rw [hcash_i, hrec, hcl]; ring
  · rw [hdliq2, hdliq1, hopen, hwr, hwi, hwf, hwd]
    unfold snapLiqQ snapLiqNum snapDebt
    rw [hcash_i, hinv_i, hrec, hfix, hcl, hlt]
    push_cast
    field_simp [hd_ne]
    ring

end SecurityAnalysis
