/-
  Machine-checked proofs of Ch. 42-43 working-capital liquidity ladder,
  current-ratio threshold law, acid-test inventory equivalence, inventory-share
  bounds, current-ratio window-dressing law, voluntary-reserve tangible book
  value per share, and current-liability monotonicity
  (Graham and Dodd, Security Analysis, Ch. 42-43, pp. 548-568).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.working_capital

namespace SecurityAnalysis

private theorem wc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem wc_u128_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | some c => c.val = a.val + b.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

private theorem wc_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

private theorem wc_ratVal_of_reduce (r : RationalI128) (n : Int) (d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d)
    (hcross : r.num.val * (d : Int) = n * (r.den.val : Int)) :
    ratVal r = (n : ℚ) / (d : ℚ) := by
  unfold ratVal
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

/-- Exact postcondition bundle for a successful `evaluate_working_capital` run. -/
structure WorkingCapitalOk (input : KernelWorkingCapitalInput)
    (a : KernelWorkingCapitalAudit) : Prop where
  common_shares_pos : 0 < input.common_shares.val
  quick_assets_eq :
    a.quick_assets.val = input.cash_and_marketable.val + input.receivables.val
  total_ca_eq :
    a.total_current_assets.val =
      input.cash_and_marketable.val + input.receivables.val +
      input.inventory.val + input.other_current_assets.val
  nwc_eq :
    a.net_working_capital.val =
      (a.total_current_assets.val : Int) - (input.current_liabilities.val : Int)
  cash_ratio_spec :
    match a.cash_ratio with
    | none => input.current_liabilities.val = 0
    | some r =>
      0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      ratU128Q r = (input.cash_and_marketable.val : ℚ) / (input.current_liabilities.val : ℚ)
  quick_ratio_spec :
    match a.quick_ratio with
    | none => input.current_liabilities.val = 0
    | some r =>
      0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      ratU128Q r = (a.quick_assets.val : ℚ) / (input.current_liabilities.val : ℚ)
  current_ratio_spec :
    match a.current_ratio with
    | none => input.current_liabilities.val = 0
    | some r =>
      0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      ratU128Q r = (a.total_current_assets.val : ℚ) / (input.current_liabilities.val : ℚ)
  inv_share_spec :
    match a.inventory_share_of_current_assets with
    | none => a.total_current_assets.val = 0
    | some r =>
      0 < a.total_current_assets.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      ratU128Q r = (input.inventory.val : ℚ) / (a.total_current_assets.val : ℚ)
  inv_to_wc_spec :
    match a.inventory_to_working_capital with
    | none => a.net_working_capital.val ≤ 0
    | some r =>
      0 < a.net_working_capital.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      ratU128Q r = (input.inventory.val : ℚ) / (a.net_working_capital.val : ℚ)
  tbe_eq :
    a.graham_dodd_tangible_book_equity.val =
      input.common_capital_and_surplus.val + (input.voluntary_reserves.val : Int) -
      (input.intangibles.val : Int)
  tbvps_den_pos : 0 < a.tangible_book_value_per_share.den.val
  tbvps_coprime :
    Nat.Coprime a.tangible_book_value_per_share.num.val.natAbs
      a.tangible_book_value_per_share.den.val
  tbvps_eq :
    ratVal a.tangible_book_value_per_share =
      (a.graham_dodd_tangible_book_equity.val : ℚ) / (input.common_shares.val : ℚ)

/-- Shared tangible book-value tail evaluated in every branch of `evaluate_working_capital`. -/
private def evalWcTail
    (input : KernelWorkingCapitalInput)
    (total_current_assets quick_assets : Std.U128)
    (net_working_capital : Std.I128)
    (cash_ratio quick_ratio current_ratio
      inventory_share_of_current_assets inventory_to_working_capital :
      Option RationalU128) :
    Result (core.result.Result KernelWorkingCapitalAudit WorkingCapitalKernelError) := do
  let o4 ← wide.acc_add_i128 wide.SignedAcc256.ZERO input.common_capital_and_surplus
  match o4 with
  | none => ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)
  | some eq_acc0 =>
    let o5 ← wide.add_u256_u128 eq_acc0.pos input.voluntary_reserves
    match o5 with
    | none => ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)
    | some eq_pos =>
      let o6 ← wide.add_u256_u128 eq_acc0.neg input.intangibles
      match o6 with
      | none => ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)
      | some eq_neg =>
        let o7 ← wide.acc_to_i128 { pos := eq_pos, neg := eq_neg }
        match o7 with
        | none => ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)
        | some graham_dodd_tangible_book_equity =>
          let r ← subsidiary_earnings.reduce_rational_i128
            graham_dodd_tangible_book_equity input.common_shares
          match r with
          | core.result.Result.Ok tangible_book_value_per_share =>
            ok (core.result.Result.Ok {
              total_current_assets,
              quick_assets,
              net_working_capital,
              cash_ratio,
              quick_ratio,
              current_ratio,
              inventory_share_of_current_assets,
              inventory_to_working_capital,
              graham_dodd_tangible_book_equity,
              tangible_book_value_per_share
            })
          | core.result.Result.Err _ =>
            ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)

private theorem evalWcTail_spec
    (input : KernelWorkingCapitalInput)
    (tca qa : Std.U128) (nwc : Std.I128)
    (cr qr cur ish iwc : Option RationalU128)
    (hsh_pos : 0 < input.common_shares.val)
    (hqa : qa.val = input.cash_and_marketable.val + input.receivables.val)
    (htca : tca.val = input.cash_and_marketable.val + input.receivables.val +
      input.inventory.val + input.other_current_assets.val)
    (hnwc : nwc.val = (tca.val : Int) - (input.current_liabilities.val : Int))
    (hcr : match cr with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (input.cash_and_marketable.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hqr : match qr with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (qa.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hcur : match cur with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (tca.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hish : match ish with
      | none => tca.val = 0
      | some r => 0 < tca.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (input.inventory.val : ℚ) / (tca.val : ℚ))
    (hiwc : match iwc with
      | none => nwc.val ≤ 0
      | some r => 0 < nwc.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (input.inventory.val : ℚ) / (nwc.val : ℚ)) :
    evalWcTail input tca qa nwc cr qr cur ish iwc ⦃ res =>
      match res with
      | .Ok a => WorkingCapitalOk input a
      | .Err _ => True ⦄ := by
  unfold evalWcTail
  apply wc_bind_wp (acc_add_i128_spec SignedAcc256.ZERO input.common_capital_and_surplus)
  intro o4 ho4
  cases o4 with
  | none => simp only [WP.spec_ok]
  | some eq_acc0 =>
    dsimp only at ho4 ⊢
    have hacc0 : accVal eq_acc0 = input.common_capital_and_surplus.val := by
      rw [ho4, accVal_zero, zero_add]
    clear ho4
    apply wc_bind_wp (add_u256_u128_spec eq_acc0.pos input.voluntary_reserves)
    intro o5 ho5
    cases o5 with
    | none => simp only [WP.spec_ok]
    | some eq_pos =>
      dsimp only at ho5 ⊢
      apply wc_bind_wp (add_u256_u128_spec eq_acc0.neg input.intangibles)
      intro o6 ho6
      cases o6 with
      | none => simp only [WP.spec_ok]
      | some eq_neg =>
        dsimp only at ho6 ⊢
        apply wc_bind_wp (acc_to_i128_spec { pos := eq_pos, neg := eq_neg })
        intro o7 ho7
        cases o7 with
        | none => simp only [WP.spec_ok]
        | some tbe =>
          dsimp only at ho7 ⊢
          have htbe :
              tbe.val =
                input.common_capital_and_surplus.val +
                (input.voluntary_reserves.val : Int) -
                (input.intangibles.val : Int) := by
            simp only [accVal] at hacc0 ho7
            omega
          clear ho5 ho6 ho7 hacc0 eq_acc0 eq_pos eq_neg
          apply wc_bind_wp (reduce_rational_i128_spec tbe input.common_shares)
          intro r hr
          cases r with
          | Err _ => simp only [WP.spec_ok]
          | Ok tbvps =>
            simp only [WP.spec_ok]
            rcases hr with ⟨_, hden_pos, hcross, hcop, _⟩
            refine ⟨hsh_pos, hqa, htca, hnwc, hcr, hqr, hcur, hish, hiwc, htbe,
              hden_pos, hcop, ?_⟩
            exact wc_ratVal_of_reduce tbvps tbe.val input.common_shares.val hden_pos hsh_pos hcross

/-- Branch helper for `net_working_capital <= 0` vs `> 0`. -/
private def evalWcIwcBranch
    (input : KernelWorkingCapitalInput)
    (tca qa : Std.U128) (nwc : Std.I128)
    (cr qr cur ish : Option RationalU128) :
    Result (core.result.Result KernelWorkingCapitalAudit WorkingCapitalKernelError) :=
  if nwc <= 0#i128 then
    evalWcTail input tca qa nwc cr qr cur ish none
  else do
    let o4 ← wide.non_negative_i128_to_u128 nwc
    match o4 with
    | none => ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)
    | some nwc_u =>
      let r ← antidilution.reduce_rational_u128 input.inventory nwc_u
      match r with
      | core.result.Result.Ok iwc =>
        evalWcTail input tca qa nwc cr qr cur ish (some iwc)
      | core.result.Result.Err _ =>
        ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)

private theorem evalWcIwcBranch_spec
    (input : KernelWorkingCapitalInput)
    (tca qa : Std.U128) (nwc : Std.I128)
    (cr qr cur ish : Option RationalU128)
    (hsh_pos : 0 < input.common_shares.val)
    (hqa : qa.val = input.cash_and_marketable.val + input.receivables.val)
    (htca : tca.val = input.cash_and_marketable.val + input.receivables.val +
      input.inventory.val + input.other_current_assets.val)
    (hnwc : nwc.val = (tca.val : Int) - (input.current_liabilities.val : Int))
    (hcr : match cr with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (input.cash_and_marketable.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hqr : match qr with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (qa.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hcur : match cur with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (tca.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hish : match ish with
      | none => tca.val = 0
      | some r => 0 < tca.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (input.inventory.val : ℚ) / (tca.val : ℚ)) :
    evalWcIwcBranch input tca qa nwc cr qr cur ish ⦃ res =>
      match res with
      | .Ok a => WorkingCapitalOk input a
      | .Err _ => True ⦄ := by
  unfold evalWcIwcBranch
  by_cases hnwc_le : nwc <= 0#i128
  · rw [if_pos hnwc_le]
    have hle : nwc.val ≤ 0 := by
      have := (IScalar.le_equiv (x := nwc) (y := 0#i128)).mp hnwc_le
      simpa using this
    exact evalWcTail_spec input tca qa nwc cr qr cur ish none
      hsh_pos hqa htca hnwc hcr hqr hcur hish hle
  · rw [if_neg hnwc_le]
    have hgt : 0 < nwc.val := by
      by_contra h
      apply hnwc_le
      exact (IScalar.le_equiv (x := nwc) (y := 0#i128)).mpr (by simp; omega)
    apply wc_bind_wp (non_negative_i128_to_u128_spec nwc)
    intro o4 ho4
    cases o4 with
    | none => simp only [WP.spec_ok]
    | some nwc_u =>
      dsimp only at ho4 ⊢
      have hnwc_u : (nwc_u.val : Int) = nwc.val := ho4.1
      have hnwc_u_pos : 0 < nwc_u.val := by omega
      apply wc_bind_wp (reduce_rational_u128_spec input.inventory nwc_u)
      intro r hr
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok iwc =>
        dsimp only at hr ⊢
        rcases hr with ⟨_, hden_pos, hcross, hcop⟩
        have hrat : ratU128Q iwc = (input.inventory.val : ℚ) / (nwc.val : ℚ) := by
          have h1 := wc_ratU128Q_of_reduce iwc input.inventory.val nwc_u.val hden_pos hnwc_u_pos hcross
          have h2 : (nwc_u.val : ℚ) = (nwc.val : ℚ) := by exact_mod_cast hnwc_u
          rw [h1, h2]
        exact evalWcTail_spec input tca qa nwc cr qr cur ish (some iwc)
          hsh_pos hqa htca hnwc hcr hqr hcur hish ⟨hgt, hden_pos, hcop, hrat⟩

/-- Branch helper for `total_current_assets = 0` vs `> 0`. -/
private def evalWcIshBranch
    (input : KernelWorkingCapitalInput)
    (tca qa : Std.U128) (nwc : Std.I128)
    (cr qr cur : Option RationalU128) :
    Result (core.result.Result KernelWorkingCapitalAudit WorkingCapitalKernelError) :=
  if tca = 0#u128 then
    evalWcIwcBranch input tca qa nwc cr qr cur none
  else do
    let r ← antidilution.reduce_rational_u128 input.inventory tca
    match r with
    | core.result.Result.Ok ish =>
      evalWcIwcBranch input tca qa nwc cr qr cur (some ish)
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err WorkingCapitalKernelError.Overflow)

private theorem evalWcIshBranch_spec
    (input : KernelWorkingCapitalInput)
    (tca qa : Std.U128) (nwc : Std.I128)
    (cr qr cur : Option RationalU128)
    (hsh_pos : 0 < input.common_shares.val)
    (hqa : qa.val = input.cash_and_marketable.val + input.receivables.val)
    (htca : tca.val = input.cash_and_marketable.val + input.receivables.val +
      input.inventory.val + input.other_current_assets.val)
    (hnwc : nwc.val = (tca.val : Int) - (input.current_liabilities.val : Int))
    (hcr : match cr with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (input.cash_and_marketable.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hqr : match qr with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (qa.val : ℚ) / (input.current_liabilities.val : ℚ))
    (hcur : match cur with
      | none => input.current_liabilities.val = 0
      | some r => 0 < input.current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (tca.val : ℚ) / (input.current_liabilities.val : ℚ)) :
    evalWcIshBranch input tca qa nwc cr qr cur ⦃ res =>
      match res with
      | .Ok a => WorkingCapitalOk input a
      | .Err _ => True ⦄ := by
  unfold evalWcIshBranch
  by_cases htca0 : tca = 0#u128
  · rw [if_pos htca0]
    have ht0 : tca.val = 0 := by rw [htca0]; rfl
    exact evalWcIwcBranch_spec input tca qa nwc cr qr cur none
      hsh_pos hqa htca hnwc hcr hqr hcur ht0
  · rw [if_neg htca0]
    have ht_pos : 0 < tca.val := by
      by_contra h
      exact htca0 (UScalar.eq_of_val_eq (by simp; omega))
    apply wc_bind_wp (reduce_rational_u128_spec input.inventory tca)
    intro r hr
    cases r with
    | Err _ => simp only [WP.spec_ok]
    | Ok ish =>
      dsimp only at hr ⊢
      rcases hr with ⟨_, hden_pos, hcross, hcop⟩
      have hrat := wc_ratU128Q_of_reduce ish input.inventory.val tca.val hden_pos ht_pos hcross
      exact evalWcIwcBranch_spec input tca qa nwc cr qr cur (some ish)
        hsh_pos hqa htca hnwc hcr hqr hcur ⟨ht_pos, hden_pos, hcop, hrat⟩

/-- Exact functional specification of `evaluate_working_capital`. -/
@[step]
theorem evaluate_working_capital_spec (input : KernelWorkingCapitalInput) :
    evaluate_working_capital input ⦃ res =>
      match res with
      | .Ok a => WorkingCapitalOk input a
      | .Err _ => True ⦄ := by
  unfold evaluate_working_capital
  by_cases hsh0 : input.common_shares = 0#u128
  · rw [if_pos hsh0]; simp only [WP.spec_ok]
  · rw [if_neg hsh0]
    have hsh_pos : 0 < input.common_shares.val := by
      by_contra h
      exact hsh0 (UScalar.eq_of_val_eq (by simp; omega))
    apply wc_bind_wp (wc_u128_checked_add_wp input.cash_and_marketable input.receivables)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some quick_assets =>
      dsimp only at ho ⊢
      apply wc_bind_wp (wc_u128_checked_add_wp quick_assets input.inventory)
      intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some ca_with_inv =>
        dsimp only at ho1 ⊢
        apply wc_bind_wp (wc_u128_checked_add_wp ca_with_inv input.other_current_assets)
        intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some total_current_assets =>
          dsimp only at ho2 ⊢
          have htca :
              total_current_assets.val =
                input.cash_and_marketable.val + input.receivables.val +
                input.inventory.val + input.other_current_assets.val := by
            omega
          clear ho1 ho2 ca_with_inv
          apply wc_bind_wp
            (checked_sub_u128_to_i128_spec total_current_assets input.current_liabilities)
          intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some net_working_capital =>
            dsimp only at ho3 ⊢
            by_cases hcl0 : input.current_liabilities = 0#u128
            · rw [if_pos hcl0]
              have hcl_val : input.current_liabilities.val = 0 := by rw [hcl0]; rfl
              exact evalWcIshBranch_spec input total_current_assets quick_assets
                net_working_capital none none none
                hsh_pos ho htca ho3 hcl_val hcl_val hcl_val
            · rw [if_neg hcl0]
              have hcl_pos : 0 < input.current_liabilities.val := by
                by_contra h
                exact hcl0 (UScalar.eq_of_val_eq (by simp; omega))
              apply wc_bind_wp
                (reduce_rational_u128_spec input.cash_and_marketable input.current_liabilities)
              intro r hr
              cases r with
              | Err _ => simp only [WP.spec_ok]
              | Ok cr =>
                dsimp only at hr ⊢
                rcases hr with ⟨_, hcr_pos, hcr_cross, hcr_cop⟩
                have hcr_q := wc_ratU128Q_of_reduce cr input.cash_and_marketable.val
                  input.current_liabilities.val hcr_pos hcl_pos hcr_cross
                apply wc_bind_wp
                  (reduce_rational_u128_spec quick_assets input.current_liabilities)
                intro r1 hr1
                cases r1 with
                | Err _ => simp only [WP.spec_ok]
                | Ok qr =>
                  dsimp only at hr1 ⊢
                  rcases hr1 with ⟨_, hqr_pos, hqr_cross, hqr_cop⟩
                  have hqr_q := wc_ratU128Q_of_reduce qr quick_assets.val
                    input.current_liabilities.val hqr_pos hcl_pos hqr_cross
                  apply wc_bind_wp
                    (reduce_rational_u128_spec total_current_assets input.current_liabilities)
                  intro r2 hr2
                  cases r2 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok cur =>
                    dsimp only at hr2 ⊢
                    rcases hr2 with ⟨_, hcur_pos, hcur_cross, hcur_cop⟩
                    have hcur_q := wc_ratU128Q_of_reduce cur total_current_assets.val
                      input.current_liabilities.val hcur_pos hcl_pos hcur_cross
                    exact evalWcIshBranch_spec input total_current_assets quick_assets
                      net_working_capital (some cr) (some qr) (some cur)
                      hsh_pos ho htca ho3
                      ⟨hcl_pos, hcr_pos, hcr_cop, hcr_q⟩
                      ⟨hcl_pos, hqr_pos, hqr_cop, hqr_q⟩
                      ⟨hcl_pos, hcur_pos, hcur_cop, hcur_q⟩

/-- **Liquidity Ladder Law (Ch. 43, pp. 556-568)**: whenever
    `current_liabilities > 0` on an `.Ok` outcome, `cash_ratio`, `quick_ratio`,
    and `current_ratio` are all `some`, satisfy
    `0 ≤ cash_ratio ≤ quick_ratio ≤ current_ratio`, with strict inequalities
    `cash_ratio < quick_ratio ↔ receivables > 0` and
    `quick_ratio < current_ratio ↔ inventory + other_current_assets > 0`. -/
theorem working_capital_liquidity_ladder
    (input : KernelWorkingCapitalInput) (a : KernelWorkingCapitalAudit)
    (hok : evaluate_working_capital input = ok (.Ok a))
    (hcl : 0 < input.current_liabilities.val) :
    ∃ cr qr cur,
      a.cash_ratio = some cr ∧
      a.quick_ratio = some qr ∧
      a.current_ratio = some cur ∧
      0 ≤ ratU128Q cr ∧
      ratU128Q cr ≤ ratU128Q qr ∧
      ratU128Q qr ≤ ratU128Q cur ∧
      (ratU128Q cr < ratU128Q qr ↔ 0 < input.receivables.val) ∧
      (ratU128Q qr < ratU128Q cur ↔ 0 < input.inventory.val + input.other_current_assets.val) := by
  have hspec := evaluate_working_capital_spec input
  rw [hok, WP.spec_ok] at hspec
  have hcr_spec := hspec.cash_ratio_spec
  have hqr_spec := hspec.quick_ratio_spec
  have hcur_spec := hspec.current_ratio_spec
  cases hcr_eq : a.cash_ratio with
  | none => rw [hcr_eq] at hcr_spec; omega
  | some cr =>
    cases hqr_eq : a.quick_ratio with
    | none => rw [hqr_eq] at hqr_spec; omega
    | some qr =>
      cases hcur_eq : a.current_ratio with
      | none => rw [hcur_eq] at hcur_spec; omega
      | some cur =>
        rw [hcr_eq] at hcr_spec
        rw [hqr_eq] at hqr_spec
        rw [hcur_eq] at hcur_spec
        have hcl_q : (0 : ℚ) < (input.current_liabilities.val : ℚ) := by exact_mod_cast hcl
        have hqa_q : (a.quick_assets.val : ℚ) =
            (input.cash_and_marketable.val : ℚ) + (input.receivables.val : ℚ) := by
          exact_mod_cast hspec.quick_assets_eq
        have htca_q : (a.total_current_assets.val : ℚ) =
            (a.quick_assets.val : ℚ) + (input.inventory.val : ℚ) +
            (input.other_current_assets.val : ℚ) := by
          have h1 : a.total_current_assets.val =
              a.quick_assets.val + input.inventory.val + input.other_current_assets.val := by
            have := hspec.total_ca_eq; have := hspec.quick_assets_eq; omega
          exact_mod_cast h1
        refine ⟨cr, qr, cur, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcr_spec.2.2.2]
          exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hcl_q)
        · rw [hcr_spec.2.2.2, hqr_spec.2.2.2, hqa_q]
          apply div_le_div_of_nonneg_right _ (le_of_lt hcl_q)
          have : (0 : ℚ) ≤ (input.receivables.val : ℚ) := Nat.cast_nonneg _
          linarith
        · rw [hqr_spec.2.2.2, hcur_spec.2.2.2, htca_q]
          apply div_le_div_of_nonneg_right _ (le_of_lt hcl_q)
          have hi : (0 : ℚ) ≤ (input.inventory.val : ℚ) := Nat.cast_nonneg _
          have ho : (0 : ℚ) ≤ (input.other_current_assets.val : ℚ) := Nat.cast_nonneg _
          linarith
        · rw [hcr_spec.2.2.2, hqr_spec.2.2.2, hqa_q, div_lt_div_iff_of_pos_right hcl_q]
          constructor
          · intro hlt
            have hpos : (0 : ℚ) < (input.receivables.val : ℚ) := by linarith
            exact_mod_cast hpos
          · intro hpos
            have hpos_q : (0 : ℚ) < (input.receivables.val : ℚ) := by exact_mod_cast hpos
            linarith
        · rw [hqr_spec.2.2.2, hcur_spec.2.2.2, htca_q, div_lt_div_iff_of_pos_right hcl_q]
          constructor
          · intro hlt
            have hpos : (0 : ℚ) <
                ((input.inventory.val + input.other_current_assets.val : ℕ) : ℚ) := by
              push_cast; linarith
            exact_mod_cast hpos
          · intro hpos
            have hpos_q : (0 : ℚ) <
                ((input.inventory.val + input.other_current_assets.val : ℕ) : ℚ) := by
              exact_mod_cast hpos
            push_cast at hpos_q
            linarith

/-- **Current-Ratio Threshold Law (Ch. 43)**: whenever `current_liabilities > 0`
    on an `.Ok` outcome, `current_ratio = 1 + net_working_capital / current_liabilities`,
    so `current_ratio > 1 ↔ net_working_capital > 0`,
    `current_ratio = 1 ↔ net_working_capital = 0`, and
    `current_ratio < 1 ↔ net_working_capital < 0`. -/
theorem working_capital_current_ratio_threshold_law
    (input : KernelWorkingCapitalInput) (a : KernelWorkingCapitalAudit)
    (hok : evaluate_working_capital input = ok (.Ok a))
    (hcl : 0 < input.current_liabilities.val) :
    ∃ cur,
      a.current_ratio = some cur ∧
      ratU128Q cur = 1 + (a.net_working_capital.val : ℚ) / (input.current_liabilities.val : ℚ) ∧
      (1 < ratU128Q cur ↔ 0 < a.net_working_capital.val) ∧
      (ratU128Q cur = 1 ↔ a.net_working_capital.val = 0) ∧
      (ratU128Q cur < 1 ↔ a.net_working_capital.val < 0) := by
  have hspec := evaluate_working_capital_spec input
  rw [hok, WP.spec_ok] at hspec
  have hcur_spec := hspec.current_ratio_spec
  cases hcur_eq : a.current_ratio with
  | none => rw [hcur_eq] at hcur_spec; omega
  | some cur =>
    rw [hcur_eq] at hcur_spec
    have hcl_q : (0 : ℚ) < (input.current_liabilities.val : ℚ) := by exact_mod_cast hcl
    have hcl_ne : (input.current_liabilities.val : ℚ) ≠ 0 := ne_of_gt hcl_q
    have hnwc_q : (a.net_working_capital.val : ℚ) =
        (a.total_current_assets.val : ℚ) - (input.current_liabilities.val : ℚ) := by
      exact_mod_cast hspec.nwc_eq
    have hdecomp :
        ratU128Q cur = 1 + (a.net_working_capital.val : ℚ) / (input.current_liabilities.val : ℚ) := by
      rw [hcur_spec.2.2.2, hnwc_q]
      field_simp [hcl_ne]
      ring
    refine ⟨cur, rfl, hdecomp, ?_, ?_, ?_⟩
    · rw [hdecomp]
      constructor
      · intro h
        have hpos : (0 : ℚ) < (a.net_working_capital.val : ℚ) / (input.current_liabilities.val : ℚ) := by
          linarith
        rw [lt_div_iff₀ hcl_q, zero_mul] at hpos
        exact_mod_cast hpos
      · intro h
        have hnum : (0 : ℚ) < (a.net_working_capital.val : ℚ) := by exact_mod_cast h
        have hpos : (0 : ℚ) < (a.net_working_capital.val : ℚ) / (input.current_liabilities.val : ℚ) := by
          rw [lt_div_iff₀ hcl_q, zero_mul]; exact hnum
        linarith
    · rw [hdecomp]
      constructor
      · intro h
        have hz : (a.net_working_capital.val : ℚ) / (input.current_liabilities.val : ℚ) = 0 := by
          linarith
        have hnum : (a.net_working_capital.val : ℚ) = 0 := (div_eq_zero_iff.mp hz).resolve_right hcl_ne
        exact_mod_cast hnum
      · intro h
        have hnum : (a.net_working_capital.val : ℚ) = 0 := by exact_mod_cast h
        rw [hnum, zero_div, add_zero]
    · rw [hdecomp]
      constructor
      · intro h
        have hneg : (a.net_working_capital.val : ℚ) / (input.current_liabilities.val : ℚ) < 0 := by
          linarith
        rw [div_lt_iff₀ hcl_q, zero_mul] at hneg
        exact_mod_cast hneg
      · intro h
        have hnum : (a.net_working_capital.val : ℚ) < 0 := by exact_mod_cast h
        have hneg : (a.net_working_capital.val : ℚ) / (input.current_liabilities.val : ℚ) < 0 := by
          rw [div_lt_iff₀ hcl_q, zero_mul]; exact hnum
        linarith

/-- **Acid-Test / Inventory-to-Working-Capital Equivalence (Ch. 43, p. 556)**:
    when `current_liabilities > 0` and `other_current_assets = 0` on an `.Ok`
    outcome, `current_ratio - quick_ratio = inventory / current_liabilities`;
    and when in addition `net_working_capital > 0`, the acid-test threshold
    `quick_ratio ≥ 1` holds if and only if `inventory_to_working_capital ≤ 1`. -/
theorem working_capital_acid_test_inventory_equivalence
    (input : KernelWorkingCapitalInput) (a : KernelWorkingCapitalAudit)
    (hok : evaluate_working_capital input = ok (.Ok a))
    (hcl : 0 < input.current_liabilities.val)
    (hother0 : input.other_current_assets.val = 0) :
    ∃ qr cur,
      a.quick_ratio = some qr ∧
      a.current_ratio = some cur ∧
      ratU128Q cur - ratU128Q qr =
        (input.inventory.val : ℚ) / (input.current_liabilities.val : ℚ) ∧
      (0 < a.net_working_capital.val →
        ∃ iwc,
          a.inventory_to_working_capital = some iwc ∧
          (1 ≤ ratU128Q qr ↔ ratU128Q iwc ≤ 1)) := by
  have hspec := evaluate_working_capital_spec input
  rw [hok, WP.spec_ok] at hspec
  have hqr_spec := hspec.quick_ratio_spec
  have hcur_spec := hspec.current_ratio_spec
  cases hqr_eq : a.quick_ratio with
  | none => rw [hqr_eq] at hqr_spec; omega
  | some qr =>
    cases hcur_eq : a.current_ratio with
    | none => rw [hcur_eq] at hcur_spec; omega
    | some cur =>
      rw [hqr_eq] at hqr_spec
      rw [hcur_eq] at hcur_spec
      have hcl_q : (0 : ℚ) < (input.current_liabilities.val : ℚ) := by exact_mod_cast hcl
      have htca_eq_qa_inv : a.total_current_assets.val = a.quick_assets.val + input.inventory.val := by
        have := hspec.total_ca_eq; have := hspec.quick_assets_eq; omega
      have htca_q : (a.total_current_assets.val : ℚ) =
          (a.quick_assets.val : ℚ) + (input.inventory.val : ℚ) := by
        exact_mod_cast htca_eq_qa_inv
      refine ⟨qr, cur, rfl, rfl, ?_, ?_⟩
      · rw [hcur_spec.2.2.2, hqr_spec.2.2.2, htca_q]
        field_simp [ne_of_gt hcl_q]
        ring
      · intro hnwc_pos
        have hiwc_spec := hspec.inv_to_wc_spec
        cases hiwc_eq : a.inventory_to_working_capital with
        | none => rw [hiwc_eq] at hiwc_spec; omega
        | some iwc =>
          rw [hiwc_eq] at hiwc_spec
          have hnwc_q_pos : (0 : ℚ) < (a.net_working_capital.val : ℚ) := by exact_mod_cast hnwc_pos
          have hnwc_q : (a.net_working_capital.val : ℚ) =
              (a.quick_assets.val : ℚ) + (input.inventory.val : ℚ) -
              (input.current_liabilities.val : ℚ) := by
            have := hspec.nwc_eq
            have h1 : a.net_working_capital.val =
                (a.quick_assets.val : Int) + (input.inventory.val : Int) -
                (input.current_liabilities.val : Int) := by omega
            exact_mod_cast h1
          refine ⟨iwc, rfl, ?_⟩
          rw [hqr_spec.2.2.2, hiwc_spec.2.2.2, le_div_iff₀ hcl_q, div_le_iff₀ hnwc_q_pos]
          rw [one_mul, one_mul, hnwc_q]
          constructor <;> intro h <;> linarith

/-- **Inventory-Share Unit Interval Bounds (Ch. 43)**: whenever
    `total_current_assets > 0` on an `.Ok` outcome, `inventory_share_of_current_assets`
    is `some ish` with `0 ≤ ish ≤ 1`, and `ish = 1` iff cash, receivables, and
    other current assets are all zero. -/
theorem working_capital_inventory_share_bounds
    (input : KernelWorkingCapitalInput) (a : KernelWorkingCapitalAudit)
    (hok : evaluate_working_capital input = ok (.Ok a))
    (hca : 0 < a.total_current_assets.val) :
    ∃ ish,
      a.inventory_share_of_current_assets = some ish ∧
      0 ≤ ratU128Q ish ∧
      ratU128Q ish ≤ 1 ∧
      (ratU128Q ish = 1 ↔
        input.cash_and_marketable.val = 0 ∧
        input.receivables.val = 0 ∧
        input.other_current_assets.val = 0) := by
  have hspec := evaluate_working_capital_spec input
  rw [hok, WP.spec_ok] at hspec
  have hish_spec := hspec.inv_share_spec
  cases hish_eq : a.inventory_share_of_current_assets with
  | none => rw [hish_eq] at hish_spec; omega
  | some ish =>
    rw [hish_eq] at hish_spec
    have hca_q : (0 : ℚ) < (a.total_current_assets.val : ℚ) := by exact_mod_cast hca
    have htca_q : (a.total_current_assets.val : ℚ) =
        (input.cash_and_marketable.val : ℚ) + (input.receivables.val : ℚ) +
        (input.inventory.val : ℚ) + (input.other_current_assets.val : ℚ) := by
      exact_mod_cast hspec.total_ca_eq
    refine ⟨ish, rfl, ?_, ?_, ?_⟩
    · rw [hish_spec.2.2.2]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hca_q)
    · rw [hish_spec.2.2.2, div_le_iff₀ hca_q, one_mul, htca_q]
      have h1 : (0 : ℚ) ≤ (input.cash_and_marketable.val : ℚ) := Nat.cast_nonneg _
      have h2 : (0 : ℚ) ≤ (input.receivables.val : ℚ) := Nat.cast_nonneg _
      have h3 : (0 : ℚ) ≤ (input.other_current_assets.val : ℚ) := Nat.cast_nonneg _
      linarith
    · rw [hish_spec.2.2.2, div_eq_one_iff_eq (ne_of_gt hca_q)]
      constructor
      · intro heq
        have heq_nat : input.inventory.val = a.total_current_assets.val := by exact_mod_cast heq
        have := hspec.total_ca_eq
        omega
      · rintro ⟨hc0, hr0, ho0⟩
        have heq_nat : input.inventory.val = a.total_current_assets.val := by
          have := hspec.total_ca_eq; omega
        exact_mod_cast heq_nat

/-- **Current-Ratio Window-Dressing Law (Ch. 43)**: paying down `k > 0` of
    current liabilities out of cash (`k ≤ cash`, `k < current_liabilities`)
    leaves `net_working_capital` strictly invariant while strictly increasing
    `current_ratio` iff `total_current_assets > current_liabilities`, preserving
    `current_ratio = 1` iff `total_current_assets = current_liabilities`, and
    strictly decreasing `current_ratio` iff `total_current_assets < current_liabilities`. -/
theorem working_capital_window_dressing_law
    (input1 input2 : KernelWorkingCapitalInput)
    (a1 a2 : KernelWorkingCapitalAudit) (k : ℕ)
    (hok1 : evaluate_working_capital input1 = ok (.Ok a1))
    (hok2 : evaluate_working_capital input2 = ok (.Ok a2))
    (hk_pos : 0 < k)
    (hk_cash : k ≤ input1.cash_and_marketable.val)
    (hk_cl : k < input1.current_liabilities.val)
    (hcash : input2.cash_and_marketable.val = input1.cash_and_marketable.val - k)
    (hrec : input2.receivables = input1.receivables)
    (hinv : input2.inventory = input1.inventory)
    (hoth : input2.other_current_assets = input1.other_current_assets)
    (hcl : input2.current_liabilities.val = input1.current_liabilities.val - k) :
    a2.net_working_capital.val = a1.net_working_capital.val ∧
    ∃ cur1 cur2,
      a1.current_ratio = some cur1 ∧
      a2.current_ratio = some cur2 ∧
      (a1.total_current_assets.val > input1.current_liabilities.val →
        ratU128Q cur1 < ratU128Q cur2) ∧
      (a1.total_current_assets.val = input1.current_liabilities.val →
        ratU128Q cur1 = 1 ∧ ratU128Q cur2 = 1) ∧
      (a1.total_current_assets.val < input1.current_liabilities.val →
        ratU128Q cur2 < ratU128Q cur1) := by
  have hs1 := evaluate_working_capital_spec input1
  have hs2 := evaluate_working_capital_spec input2
  rw [hok1, WP.spec_ok] at hs1
  rw [hok2, WP.spec_ok] at hs2
  have htca2 : a2.total_current_assets.val + k = a1.total_current_assets.val := by
    have h1 := hs1.total_ca_eq
    have h2 := hs2.total_ca_eq
    rw [hrec, hinv, hoth] at h2
    omega
  have hnwc_eq : a2.net_working_capital.val = a1.net_working_capital.val := by
    have h1 := hs1.nwc_eq
    have h2 := hs2.nwc_eq
    omega
  have hcl1_pos : 0 < input1.current_liabilities.val := by omega
  have hcl2_pos : 0 < input2.current_liabilities.val := by omega
  have hc1 := hs1.current_ratio_spec
  have hc2 := hs2.current_ratio_spec
  cases hcur1 : a1.current_ratio with
  | none => rw [hcur1] at hc1; omega
  | some cur1 =>
    cases hcur2 : a2.current_ratio with
    | none => rw [hcur2] at hc2; omega
    | some cur2 =>
      rw [hcur1] at hc1
      rw [hcur2] at hc2
      have hcl1_q : (0 : ℚ) < (input1.current_liabilities.val : ℚ) := by exact_mod_cast hcl1_pos
      have hcl2_q : (0 : ℚ) < (input2.current_liabilities.val : ℚ) := by exact_mod_cast hcl2_pos
      have hk_q : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
      have htca2_q : (a2.total_current_assets.val : ℚ) = (a1.total_current_assets.val : ℚ) - (k : ℚ) := by
        have : (a2.total_current_assets.val : ℚ) + (k : ℚ) = (a1.total_current_assets.val : ℚ) := by
          exact_mod_cast htca2
        linarith
      have hcl2_sub_q : (input2.current_liabilities.val : ℚ) =
          (input1.current_liabilities.val : ℚ) - (k : ℚ) := by
        have hnat : input2.current_liabilities.val + k = input1.current_liabilities.val := by omega
        have : (input2.current_liabilities.val : ℚ) + (k : ℚ) =
            (input1.current_liabilities.val : ℚ) := by exact_mod_cast hnat
        linarith
      refine ⟨hnwc_eq, cur1, cur2, rfl, rfl, ?_, ?_, ?_⟩
      · intro hgt
        rw [hc1.2.2.2, hc2.2.2.2, div_lt_div_iff₀ hcl1_q hcl2_q, htca2_q, hcl2_sub_q]
        have hgt_q : (input1.current_liabilities.val : ℚ) < (a1.total_current_assets.val : ℚ) := by
          exact_mod_cast hgt
        nlinarith
      · intro heq
        have heq_q : (a1.total_current_assets.val : ℚ) = (input1.current_liabilities.val : ℚ) := by
          exact_mod_cast heq
        constructor
        · rw [hc1.2.2.2, heq_q, div_self (ne_of_gt hcl1_q)]
        · rw [hc2.2.2.2, htca2_q, hcl2_sub_q, heq_q, div_self (ne_of_gt (by linarith))]
      · intro hlt
        rw [hc1.2.2.2, hc2.2.2.2, div_lt_div_iff₀ hcl2_q hcl1_q, htca2_q, hcl2_sub_q]
        have hlt_q : (a1.total_current_assets.val : ℚ) < (input1.current_liabilities.val : ℚ) := by
          exact_mod_cast hlt
        nlinarith

/-- **Voluntary-Reserve Tangible Book Value Law (Ch. 42, p. 549, U.S. Steel)**:
    `tangible_book_value_per_share = (common_capital_and_surplus + voluntary_reserves - intangibles) / common_shares`,
    and holding capital, surplus, and shares fixed, higher voluntary reserves
    and lower intangibles weakly increase tangible book value per share. -/
theorem working_capital_voluntary_reserve_book_value_law
    (input1 input2 : KernelWorkingCapitalInput)
    (a1 a2 : KernelWorkingCapitalAudit)
    (hok1 : evaluate_working_capital input1 = ok (.Ok a1))
    (hok2 : evaluate_working_capital input2 = ok (.Ok a2))
    (hcap : input1.common_capital_and_surplus = input2.common_capital_and_surplus)
    (hsh : input1.common_shares = input2.common_shares)
    (hres : input1.voluntary_reserves.val ≤ input2.voluntary_reserves.val)
    (hint : input2.intangibles.val ≤ input1.intangibles.val) :
    ratVal a1.tangible_book_value_per_share =
      ((input1.common_capital_and_surplus.val + (input1.voluntary_reserves.val : Int) -
        (input1.intangibles.val : Int) : Int) : ℚ) / (input1.common_shares.val : ℚ) ∧
    ratVal a1.tangible_book_value_per_share ≤ ratVal a2.tangible_book_value_per_share := by
  have hs1 := evaluate_working_capital_spec input1
  have hs2 := evaluate_working_capital_spec input2
  rw [hok1, WP.spec_ok] at hs1
  rw [hok2, WP.spec_ok] at hs2
  have hsh_q : (0 : ℚ) < (input1.common_shares.val : ℚ) := by exact_mod_cast hs1.common_shares_pos
  refine ⟨by rw [hs1.tbvps_eq, hs1.tbe_eq], ?_⟩
  rw [hs1.tbvps_eq, hs2.tbvps_eq, ← hsh]
  apply div_le_div_of_nonneg_right _ (le_of_lt hsh_q)
  have htbe_le : a1.graham_dodd_tangible_book_equity.val ≤ a2.graham_dodd_tangible_book_equity.val := by
    have h1 := hs1.tbe_eq
    have h2 := hs2.tbe_eq
    rw [← hcap] at h2
    omega
  exact_mod_cast htbe_le

/-- **Current-Liability Monotonicity (Ch. 43)**: holding all current asset
    components fixed, higher positive current liabilities `0 < CL1 ≤ CL2`
    weakly lower `net_working_capital`, `cash_ratio`, `quick_ratio`, and
    `current_ratio`. -/
theorem working_capital_liability_monotonicity
    (input1 input2 : KernelWorkingCapitalInput)
    (a1 a2 : KernelWorkingCapitalAudit)
    (hok1 : evaluate_working_capital input1 = ok (.Ok a1))
    (hok2 : evaluate_working_capital input2 = ok (.Ok a2))
    (hcash : input1.cash_and_marketable = input2.cash_and_marketable)
    (hrec : input1.receivables = input2.receivables)
    (hinv : input1.inventory = input2.inventory)
    (hoth : input1.other_current_assets = input2.other_current_assets)
    (hcl1_pos : 0 < input1.current_liabilities.val)
    (hcl_le : input1.current_liabilities.val ≤ input2.current_liabilities.val) :
    a2.net_working_capital.val ≤ a1.net_working_capital.val ∧
    ∃ cr1 cr2 qr1 qr2 cur1 cur2,
      a1.cash_ratio = some cr1 ∧ a2.cash_ratio = some cr2 ∧
      a1.quick_ratio = some qr1 ∧ a2.quick_ratio = some qr2 ∧
      a1.current_ratio = some cur1 ∧ a2.current_ratio = some cur2 ∧
      ratU128Q cr2 ≤ ratU128Q cr1 ∧
      ratU128Q qr2 ≤ ratU128Q qr1 ∧
      ratU128Q cur2 ≤ ratU128Q cur1 := by
  have hs1 := evaluate_working_capital_spec input1
  have hs2 := evaluate_working_capital_spec input2
  rw [hok1, WP.spec_ok] at hs1
  rw [hok2, WP.spec_ok] at hs2
  have hcl2_pos : 0 < input2.current_liabilities.val := by omega
  have hqa_eq : a1.quick_assets.val = a2.quick_assets.val := by
    have h1 := hs1.quick_assets_eq; have h2 := hs2.quick_assets_eq
    rw [hcash, hrec] at h1; omega
  have htca_eq : a1.total_current_assets.val = a2.total_current_assets.val := by
    have h1 := hs1.total_ca_eq; have h2 := hs2.total_ca_eq
    rw [hcash, hrec, hinv, hoth] at h1; omega
  have hnwc_le : a2.net_working_capital.val ≤ a1.net_working_capital.val := by
    have h1 := hs1.nwc_eq; have h2 := hs2.nwc_eq; omega
  have hcl1_q : (0 : ℚ) < (input1.current_liabilities.val : ℚ) := by exact_mod_cast hcl1_pos
  have hcl_le_q : (input1.current_liabilities.val : ℚ) ≤ (input2.current_liabilities.val : ℚ) := by
    exact_mod_cast hcl_le
  have hcr1_s := hs1.cash_ratio_spec; have hcr2_s := hs2.cash_ratio_spec
  have hqr1_s := hs1.quick_ratio_spec; have hqr2_s := hs2.quick_ratio_spec
  have hcur1_s := hs1.current_ratio_spec; have hcur2_s := hs2.current_ratio_spec
  cases hcr1 : a1.cash_ratio with
  | none => rw [hcr1] at hcr1_s; omega
  | some cr1 =>
    cases hcr2 : a2.cash_ratio with
    | none => rw [hcr2] at hcr2_s; omega
    | some cr2 =>
      cases hqr1 : a1.quick_ratio with
      | none => rw [hqr1] at hqr1_s; omega
      | some qr1 =>
        cases hqr2 : a2.quick_ratio with
        | none => rw [hqr2] at hqr2_s; omega
        | some qr2 =>
          cases hcur1 : a1.current_ratio with
          | none => rw [hcur1] at hcur1_s; omega
          | some cur1 =>
            cases hcur2 : a2.current_ratio with
            | none => rw [hcur2] at hcur2_s; omega
            | some cur2 =>
              rw [hcr1] at hcr1_s; rw [hcr2] at hcr2_s
              rw [hqr1] at hqr1_s; rw [hqr2] at hqr2_s
              rw [hcur1] at hcur1_s; rw [hcur2] at hcur2_s
              refine ⟨hnwc_le, cr1, cr2, qr1, qr2, cur1, cur2,
                rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
              · rw [hcr1_s.2.2.2, hcr2_s.2.2.2, hcash]
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcl1_q hcl_le_q
              · rw [hqr1_s.2.2.2, hqr2_s.2.2.2, hqa_eq]
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcl1_q hcl_le_q
              · rw [hcur1_s.2.2.2, hcur2_s.2.2.2, htca_eq]
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcl1_q hcl_le_q

end SecurityAnalysis
