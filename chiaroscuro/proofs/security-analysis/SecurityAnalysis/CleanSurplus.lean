import SecurityAnalysis.Wide

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated Generated.wide Generated.clean_surplus

/-- Signed surplus-bypass total for one period: OCI + reclassifications + corrections. -/
def periodBypass (p : KernelCleanSurplusPeriod) : Int :=
  p.other_comprehensive_income.val + p.reclassifications.val + p.corrections.val

/-- Exact integer sum of a period field over a list of periods. -/
def fieldSum (f : KernelCleanSurplusPeriod → Int) : List KernelCleanSurplusPeriod → Int
  | [] => 0
  | p :: ps => f p + fieldSum f ps

private theorem fieldSum_take_succ (f : KernelCleanSurplusPeriod → Int)
    (l : List KernelCleanSurplusPeriod) (k : Nat) (hk : k < l.length) :
    fieldSum f (l.take (k + 1)) = fieldSum f (l.take k) + f l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [fieldSum]
  | cons x xs ih => simp [fieldSum, ih]; omega

private theorem fieldSum_add (f g : KernelCleanSurplusPeriod → Int)
    (l : List KernelCleanSurplusPeriod) :
    fieldSum (fun p => f p + g p) l = fieldSum f l + fieldSum g l := by
  induction l with
  | nil => simp [fieldSum]
  | cons x xs ih => simp [fieldSum, ih]; omega

private theorem fieldSum_bypass (l : List KernelCleanSurplusPeriod) :
    fieldSum periodBypass l =
      fieldSum (fun p => p.other_comprehensive_income.val) l +
      fieldSum (fun p => p.reclassifications.val) l +
      fieldSum (fun p => p.corrections.val) l := by
  have h1 : fieldSum periodBypass l =
      fieldSum (fun p => (p.other_comprehensive_income.val + p.reclassifications.val) +
        p.corrections.val) l := rfl
  rw [h1, fieldSum_add, fieldSum_add]

private theorem natAbs_fieldSum_le (f : KernelCleanSurplusPeriod → Int) (M : Nat) :
    ∀ (l : List KernelCleanSurplusPeriod),
      (∀ (k : Nat) (hk : k < l.length), Int.natAbs (f l[k]) ≤ M) →
      Int.natAbs (fieldSum f l) ≤ l.length * M
  | [], _ => by simp [fieldSum]
  | x :: xs, hbound => by
    have hx : Int.natAbs (f x) ≤ M := hbound 0 (by simp)
    have hxs : Int.natAbs (fieldSum f xs) ≤ xs.length * M :=
      natAbs_fieldSum_le f M xs (fun k hk => hbound (k + 1) (by simp; omega))
    simp only [fieldSum, List.length_cons]
    have htri : Int.natAbs (f x + fieldSum f xs) ≤ Int.natAbs (f x) + Int.natAbs (fieldSum f xs) :=
      Int.natAbs_add_le _ _
    have hmul : (xs.length + 1) * M = M + xs.length * M := by ring
    omega

private structure CleanSurplusInv (periods : List KernelCleanSurplusPeriod)
    (beginning_equity prev_ending : Std.I128)
    (cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc : SignedAcc256)
    (max_abs_bypass : Std.U128) (all_clean : Bool) (idx : Nat) : Prop where
  nonempty : 0 < periods.length
  idx_le : idx ≤ periods.length
  beg_eq : beginning_equity = (periods[0]'nonempty).beginning_equity
  prev_zero : idx = 0 → prev_ending = beginning_equity
  prev_pos : ∀ (hpos : 0 < idx), prev_ending = (periods[idx - 1]'(by omega)).ending_equity
  ni_eq : accVal cum_ni_acc = fieldSum (fun p => p.net_income.val) (periods.take idx)
  owner_eq : accVal cum_owner_acc = fieldSum (fun p => p.owner_transactions.val) (periods.take idx)
  oci_eq : accVal cum_oci_acc =
    fieldSum (fun p => p.other_comprehensive_income.val) (periods.take idx)
  reclass_eq : accVal cum_reclass_acc =
    fieldSum (fun p => p.reclassifications.val) (periods.take idx)
  corr_eq : accVal cum_corr_acc = fieldSum (fun p => p.corrections.val) (periods.take idx)
  telescope :
    prev_ending.val - beginning_equity.val =
      accVal cum_ni_acc + accVal cum_owner_acc +
      accVal cum_oci_acc + accVal cum_reclass_acc + accVal cum_corr_acc
  max_ge : ∀ (k : Nat) (hk : k < idx),
    Int.natAbs (periodBypass (periods[k]'(by omega))) ≤ max_abs_bypass.val
  max_attained : (idx = 0 → max_abs_bypass.val = 0) ∧
    (0 < idx → ∃ (k : Nat), ∃ (hk : k < idx),
      Int.natAbs (periodBypass (periods[k]'(by omega))) = max_abs_bypass.val)
  max_zero_of_clean : all_clean = true → max_abs_bypass.val = 0
  clean_iff : all_clean = true ↔
    ∀ (k : Nat) (hk : k < idx), periodBypass (periods[k]'(by omega)) = 0
  balanced : ∀ (k : Nat) (hk : k < idx),
    (periods[k]'(by omega)).ending_equity.val =
      (periods[k]'(by omega)).beginning_equity.val +
      (periods[k]'(by omega)).net_income.val +
      (periods[k]'(by omega)).owner_transactions.val +
      periodBypass (periods[k]'(by omega))
  contiguous : ∀ (k : Nat) (hk : k + 1 < idx),
    (periods[k + 1]'(by omega)).beginning_equity = (periods[k]'(by omega)).ending_equity

private def CleanSurplusPost (periods : List KernelCleanSurplusPeriod)
    (res : core.result.Result KernelCleanSurplusSummary CleanSurplusKernelError) : Prop :=
  match res with
  | .Ok summary =>
    ∃ (hne : 0 < periods.length),
      summary.period_count.val = periods.length ∧
      summary.beginning_equity = (periods[0]'hne).beginning_equity ∧
      summary.ending_equity = (periods[periods.length - 1]'(by omega)).ending_equity ∧
      summary.actual_equity_change.val =
        summary.ending_equity.val - summary.beginning_equity.val ∧
      summary.cumulative_reported_net_income.val =
        fieldSum (fun p => p.net_income.val) periods ∧
      summary.cumulative_owner_transactions.val =
        fieldSum (fun p => p.owner_transactions.val) periods ∧
      summary.indicated_surplus_change.val =
        summary.cumulative_reported_net_income.val + summary.cumulative_owner_transactions.val ∧
      summary.cumulative_other_comprehensive_income.val =
        fieldSum (fun p => p.other_comprehensive_income.val) periods ∧
      summary.cumulative_reclassifications.val =
        fieldSum (fun p => p.reclassifications.val) periods ∧
      summary.cumulative_corrections.val =
        fieldSum (fun p => p.corrections.val) periods ∧
      summary.bypass_surplus_discrepancy.val =
        summary.actual_equity_change.val - summary.indicated_surplus_change.val ∧
      summary.balance_sheet_adjusted_earnings.val =
        summary.actual_equity_change.val - summary.cumulative_owner_transactions.val ∧
      summary.actual_equity_change.val =
        summary.cumulative_reported_net_income.val +
        summary.cumulative_owner_transactions.val +
        summary.cumulative_other_comprehensive_income.val +
        summary.cumulative_reclassifications.val +
        summary.cumulative_corrections.val ∧
      (∀ (k : Nat) (hk : k < periods.length),
        Int.natAbs (periodBypass (periods[k]'hk)) ≤ summary.max_abs_period_bypass.val) ∧
      (∃ (k : Nat), ∃ (hk : k < periods.length),
        Int.natAbs (periodBypass (periods[k]'hk)) = summary.max_abs_period_bypass.val) ∧
      (summary.all_periods_clean = true → summary.max_abs_period_bypass.val = 0) ∧
      (summary.all_periods_clean = true ↔
        ∀ (k : Nat) (hk : k < periods.length), periodBypass (periods[k]'hk) = 0) ∧
      (∀ (k : Nat) (hk : k < periods.length),
        (periods[k]'hk).ending_equity.val =
          (periods[k]'hk).beginning_equity.val +
          (periods[k]'hk).net_income.val +
          (periods[k]'hk).owner_transactions.val +
          periodBypass (periods[k]'hk)) ∧
      (∀ (k : Nat) (hk : k + 1 < periods.length),
        (periods[k + 1]'hk).beginning_equity = (periods[k]'(by omega)).ending_equity)
  | .Err _ => True

private theorem step_inv_advance
    (periods : List KernelCleanSurplusPeriod)
    (beginning_equity prev_ending : Std.I128)
    (cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc : SignedAcc256)
    (next_ni next_owner next_oci next_reclass next_corr : SignedAcc256)
    (max_abs_bypass max_abs_bypass1 abs_bypass : Std.U128)
    (all_clean all_clean1 : Bool)
    (idx : Nat) (hidx_lt : idx < periods.length)
    (hinv : CleanSurplusInv periods beginning_equity prev_ending
      cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
      max_abs_bypass all_clean idx)
    (hlink : (periods[idx]'hidx_lt).beginning_equity = prev_ending)
    (habs : abs_bypass.val = Int.natAbs (periodBypass (periods[idx]'hidx_lt)))
    (hbal : (periods[idx]'hidx_lt).ending_equity.val =
      (periods[idx]'hidx_lt).beginning_equity.val +
      (periods[idx]'hidx_lt).net_income.val +
      (periods[idx]'hidx_lt).owner_transactions.val +
      periodBypass (periods[idx]'hidx_lt))
    (hmax_step : max_abs_bypass1 = if abs_bypass > max_abs_bypass then abs_bypass else max_abs_bypass)
    (hclean_step : all_clean1 = if abs_bypass != 0#u128 then false else all_clean)
    (hni : accVal next_ni = accVal cum_ni_acc + (periods[idx]'hidx_lt).net_income.val)
    (howner : accVal next_owner = accVal cum_owner_acc + (periods[idx]'hidx_lt).owner_transactions.val)
    (hoci : accVal next_oci = accVal cum_oci_acc + (periods[idx]'hidx_lt).other_comprehensive_income.val)
    (hreclass : accVal next_reclass = accVal cum_reclass_acc + (periods[idx]'hidx_lt).reclassifications.val)
    (hcorr : accVal next_corr = accVal cum_corr_acc + (periods[idx]'hidx_lt).corrections.val) :
    CleanSurplusInv periods beginning_equity (periods[idx]'hidx_lt).ending_equity
      next_ni next_owner next_oci next_reclass next_corr
      max_abs_bypass1 all_clean1 (idx + 1) := by
  have hmax_ge_old : max_abs_bypass.val ≤ max_abs_bypass1.val := by
    rw [hmax_step]; split_ifs with h
    · exact Nat.le_of_lt h
    · exact le_refl _
  have hmax_ge_cur : abs_bypass.val ≤ max_abs_bypass1.val := by
    rw [hmax_step]; split_ifs with h
    · exact le_refl _
    · exact Nat.le_of_not_lt h
  have h0v : (0#u128 : Std.U128).val = 0 := rfl
  refine
    { nonempty := hinv.nonempty
      idx_le := by omega
      beg_eq := hinv.beg_eq
      prev_zero := by omega
      prev_pos := fun _ => by simp
      ni_eq := by rw [fieldSum_take_succ _ _ idx hidx_lt, ← hinv.ni_eq, hni]
      owner_eq := by rw [fieldSum_take_succ _ _ idx hidx_lt, ← hinv.owner_eq, howner]
      oci_eq := by rw [fieldSum_take_succ _ _ idx hidx_lt, ← hinv.oci_eq, hoci]
      reclass_eq := by rw [fieldSum_take_succ _ _ idx hidx_lt, ← hinv.reclass_eq, hreclass]
      corr_eq := by rw [fieldSum_take_succ _ _ idx hidx_lt, ← hinv.corr_eq, hcorr]
      telescope := by
        have htele := hinv.telescope
        have hlink_val : (periods[idx]'hidx_lt).beginning_equity.val = prev_ending.val :=
          congrArg IScalar.val hlink
        unfold periodBypass at hbal
        linarith
      max_ge := fun k hk => by
        by_cases hki : k < idx
        · exact le_trans (hinv.max_ge k hki) hmax_ge_old
        · have hk_eq : k = idx := by omega
          subst hk_eq
          linarith
      max_attained := ⟨by omega, fun _ => by
        rw [hmax_step]
        split_ifs with hgt
        · exact ⟨idx, by omega, habs.symm⟩
        · by_cases hidx0 : idx = 0
          · have h0m : max_abs_bypass.val = 0 := hinv.max_attained.1 hidx0
            have habs_le : abs_bypass.val ≤ max_abs_bypass.val := Nat.le_of_not_lt hgt
            exact ⟨idx, by omega, by omega⟩
          · obtain ⟨k, hk, hkeq⟩ := hinv.max_attained.2 (by omega)
            exact ⟨k, by omega, hkeq⟩⟩
      max_zero_of_clean := fun hc => by
        rw [hclean_step] at hc
        have habs0 : abs_bypass.val = 0 := by
          split_ifs at hc with hne
          have h0 : abs_bypass = 0#u128 := by
            by_contra h
            apply hne
            simp [bne_iff_ne, h]
          have h0_eq : abs_bypass.val = (0#u128 : Std.U128).val := congrArg UScalar.val h0
          rw [h0_eq, h0v]
        have hold_clean : all_clean = true := by
          split_ifs at hc with hne
          exact hc
        have hold0 : max_abs_bypass.val = 0 := hinv.max_zero_of_clean hold_clean
        rw [hmax_step]; split_ifs <;> assumption
      clean_iff := by
        constructor
        · intro hc k hk
          rw [hclean_step] at hc
          split_ifs at hc with hne
          by_cases hki : k < idx
          · exact hinv.clean_iff.mp hc k hki
          · have hk_eq : k = idx := by omega
            subst hk_eq
            have h0 : abs_bypass = 0#u128 := by
              by_contra h
              apply hne
              simp [bne_iff_ne, h]
            have h0_eq : abs_bypass.val = (0#u128 : Std.U128).val := congrArg UScalar.val h0
            have hna : Int.natAbs (periodBypass (periods[k]'(by omega))) = 0 := by
              rw [← habs, h0_eq, h0v]
            exact Int.natAbs_eq_zero.mp hna
        · intro hall
          have hold : all_clean = true :=
            hinv.clean_iff.mpr (fun k hk => hall k (by omega))
          have hcur : periodBypass (periods[idx]'hidx_lt) = 0 := hall idx (by omega)
          have habs0 : abs_bypass = 0#u128 := by
            apply UScalar.eq_of_val_eq
            rw [habs, hcur, h0v]; rfl
          rw [hclean_step]
          simp [habs0, hold]
      balanced := fun k hk => by
        by_cases hki : k < idx
        · exact hinv.balanced k hki
        · have hk_eq : k = idx := by omega
          subst hk_eq
          exact hbal
      contiguous := fun k hk => by
        by_cases hki : k + 1 < idx
        · exact hinv.contiguous k hki
        · have hk_eq : k + 1 = idx := by omega
          have hk_pos : 0 < idx := by omega
          have hprev := hinv.prev_pos hk_pos
          have hidx_sub : idx - 1 = k := by omega
          have h1 : (periods[k + 1]'(by omega)).beginning_equity = prev_ending := by
            simpa [hk_eq] using hlink
          rw [h1, hprev]
          simp [hidx_sub] }

private theorem bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem clean_surplus_period_step_spec
    (periods : List KernelCleanSurplusPeriod)
    (beginning_equity prev_ending : Std.I128)
    (cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc : SignedAcc256)
    (max_abs_bypass : Std.U128) (all_clean : Bool) (idx : Std.Usize)
    (hidx_lt : idx.val < periods.length)
    (hidx_bound : idx.val + 1 ≤ Usize.max)
    (hinv : CleanSurplusInv periods beginning_equity prev_ending
      cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
      max_abs_bypass all_clean idx.val)
    (period : KernelCleanSurplusPeriod)
    (hper_eq : period = periods[idx.val]'hidx_lt)
    (hlink : (periods[idx.val]'hidx_lt).beginning_equity = prev_ending) :
    (do
      let o ← acc_add_i128 SignedAcc256.ZERO period.other_comprehensive_income
      match o with
      | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
      | some b1 =>
        let o1 ← acc_add_i128 b1 period.reclassifications
        match o1 with
        | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
        | some b2 =>
          let o2 ← acc_add_i128 b2 period.corrections
          match o2 with
          | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
          | some b3 =>
            let o3 ← acc_abs_u128 b3
            match o3 with
            | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
            | some abs_bypass =>
              let o4 ← acc_add_i128 b3 period.beginning_equity
              match o4 with
              | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
              | some e1 =>
                let o5 ← acc_add_i128 e1 period.net_income
                match o5 with
                | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
                | some e2 =>
                  let o6 ← acc_add_i128 e2 period.owner_transactions
                  match o6 with
                  | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
                  | some e3 =>
                    let o7 ← acc_to_i128 e3
                    match o7 with
                    | none => ok (done (core.result.Result.Err (CleanSurplusKernelError.UnbalancedPeriod idx)))
                    | some expected_ending =>
                      if expected_ending != period.ending_equity
                      then ok (done (core.result.Result.Err (CleanSurplusKernelError.UnbalancedPeriod idx)))
                      else
                        let max_abs_bypass1 ←
                          if abs_bypass > max_abs_bypass then ok abs_bypass else ok max_abs_bypass
                        let all_clean1 ←
                          if abs_bypass != 0#u128 then ok false else ok all_clean
                        let o8 ← acc_add_i128 cum_ni_acc period.net_income
                        match o8 with
                        | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
                        | some next_ni =>
                          let o9 ← acc_add_i128 cum_owner_acc period.owner_transactions
                          match o9 with
                          | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
                          | some next_owner =>
                            let o10 ← acc_add_i128 cum_oci_acc period.other_comprehensive_income
                            match o10 with
                            | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
                            | some next_oci =>
                              let o11 ← acc_add_i128 cum_reclass_acc period.reclassifications
                              match o11 with
                              | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
                              | some next_reclass =>
                                let o12 ← acc_add_i128 cum_corr_acc period.corrections
                                match o12 with
                                | none => ok (done (core.result.Result.Err CleanSurplusKernelError.Overflow))
                                | some next_corr =>
                                  let idx1 ← idx + 1#usize
                                  ok (cont (period.ending_equity, next_ni, next_owner, next_oci,
                                    next_reclass, next_corr, max_abs_bypass1, all_clean1, idx1))) ⦃ cf =>
      match cf with
      | done res => CleanSurplusPost periods res
      | cont (pe1, ni1, ow1, oc1, rc1, cr1, mab1, ac1, idx1) =>
          idx1.val = idx.val + 1 ∧
          CleanSurplusInv periods beginning_equity pe1
            ni1 ow1 oc1 rc1 cr1 mab1 ac1 idx1.val ⦄ := by
  apply bind_wp (acc_add_i128_spec SignedAcc256.ZERO period.other_comprehensive_income)
  intro o hb1; cases o with | none => simp only [WP.spec_ok, CleanSurplusPost] | some b1 =>
  dsimp only at hb1 ⊢
  apply bind_wp (acc_add_i128_spec b1 period.reclassifications)
  intro o1 hb2; cases o1 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some b2 =>
  dsimp only at hb2 ⊢
  apply bind_wp (acc_add_i128_spec b2 period.corrections)
  intro o2 hb3; cases o2 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some b3 =>
  dsimp only at hb3 ⊢
  apply bind_wp (acc_abs_u128_spec b3)
  intro o3 habs; cases o3 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some abs_bypass =>
  dsimp only at habs ⊢
  apply bind_wp (acc_add_i128_spec b3 period.beginning_equity)
  intro o4 he1; cases o4 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some e1 =>
  dsimp only at he1 ⊢
  apply bind_wp (acc_add_i128_spec e1 period.net_income)
  intro o5 he2; cases o5 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some e2 =>
  dsimp only at he2 ⊢
  apply bind_wp (acc_add_i128_spec e2 period.owner_transactions)
  intro o6 he3; cases o6 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some e3 =>
  dsimp only at he3 ⊢
  apply bind_wp (acc_to_i128_spec e3)
  intro o7 hexp; cases o7 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some expected_ending =>
  dsimp only at hexp ⊢
  by_cases hunbal : (expected_ending != period.ending_equity) = true
  · simp only [hunbal, ↓reduceIte, WP.spec_ok, CleanSurplusPost]
  · simp only [hunbal, Bool.false_eq_true, ↓reduceIte]
    have hexp_eq : expected_ending = period.ending_equity := by
      by_contra hne
      apply hunbal
      simp [bne_iff_ne, hne]
    have hzero := accVal_zero
    have hb3_val : accVal b3 = periodBypass (periods[idx.val]'hidx_lt) := by
      rw [← hper_eq]; unfold periodBypass; linarith
    have habs_val : abs_bypass.val =
        Int.natAbs (periodBypass (periods[idx.val]'hidx_lt)) := by
      rw [habs, hb3_val]
    have hbal_val : (periods[idx.val]'hidx_lt).ending_equity.val =
        (periods[idx.val]'hidx_lt).beginning_equity.val +
        (periods[idx.val]'hidx_lt).net_income.val +
        (periods[idx.val]'hidx_lt).owner_transactions.val +
        periodBypass (periods[idx.val]'hidx_lt) := by
      have : expected_ending.val = period.ending_equity.val :=
        congrArg IScalar.val hexp_eq
      rw [← hper_eq]; rw [← hper_eq] at hb3_val; linarith
    let mab1 := if abs_bypass > max_abs_bypass then abs_bypass else max_abs_bypass
    let ac1 := if abs_bypass != 0#u128 then false else all_clean
    have hmab_eq : (if abs_bypass > max_abs_bypass then ok abs_bypass else ok max_abs_bypass) = ok mab1 := by
      dsimp only [mab1]; split_ifs <;> rfl
    have hac_eq : (if abs_bypass != 0#u128 then ok false else ok all_clean) = ok ac1 := by
      dsimp only [ac1]; split_ifs <;> rfl
    rw [hmab_eq, bind_tc_ok, hac_eq, bind_tc_ok]
    apply bind_wp (acc_add_i128_spec cum_ni_acc period.net_income)
    intro o8 hni; cases o8 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some next_ni =>
    dsimp only at hni ⊢
    apply bind_wp (acc_add_i128_spec cum_owner_acc period.owner_transactions)
    intro o9 how; cases o9 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some next_owner =>
    dsimp only at how ⊢
    apply bind_wp (acc_add_i128_spec cum_oci_acc period.other_comprehensive_income)
    intro o10 hoc; cases o10 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some next_oci =>
    dsimp only at hoc ⊢
    apply bind_wp (acc_add_i128_spec cum_reclass_acc period.reclassifications)
    intro o11 hrc; cases o11 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some next_reclass =>
    dsimp only at hrc ⊢
    apply bind_wp (acc_add_i128_spec cum_corr_acc period.corrections)
    intro o12 hcr; cases o12 with | none => simp only [WP.spec_ok, CleanSurplusPost] | some next_corr =>
    dsimp only at hcr ⊢
    step as ⟨idx1, hidx1⟩
    refine ⟨hidx1, ?_⟩
    rw [hidx1, hper_eq]
    exact step_inv_advance periods beginning_equity prev_ending
      cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
      next_ni next_owner next_oci next_reclass next_corr
      max_abs_bypass mab1 abs_bypass all_clean ac1
      idx.val hidx_lt hinv hlink habs_val hbal_val rfl rfl
      (by rw [← hper_eq]; exact hni)
      (by rw [← hper_eq]; exact how)
      (by rw [← hper_eq]; exact hoc)
      (by rw [← hper_eq]; exact hrc)
      (by rw [← hper_eq]; exact hcr)

private theorem evaluate_clean_surplus_loop_aux :
    ∀ (fuel : Nat) (periods : Slice KernelCleanSurplusPeriod)
      (beginning_equity prev_ending : Std.I128)
      (cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc : SignedAcc256)
      (max_abs_bypass : Std.U128) (all_clean : Bool) (idx : Std.Usize),
    periods.val.length - idx.val ≤ fuel →
    CleanSurplusInv periods.val beginning_equity prev_ending
      cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
      max_abs_bypass all_clean idx.val →
    evaluate_clean_surplus_loop periods beginning_equity prev_ending
      cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
      max_abs_bypass all_clean idx ⦃ res => CleanSurplusPost periods.val res ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro periods beginning_equity prev_ending
      cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
      max_abs_bypass all_clean idx hfuel hinv
    unfold evaluate_clean_surplus_loop
    rw [loop]
    dsimp only
    have hge : ¬(idx < Slice.len periods) := by
      have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
      have hidx_le := hinv.idx_le
      scalar_tac
    have hidx_eq : idx.val = periods.val.length := by
      have := hinv.idx_le; omega
    have hbody_spec :
        evaluate_clean_surplus_loop.body periods beginning_equity prev_ending
          cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
          max_abs_bypass all_clean idx ⦃ cf =>
            match cf with
            | done res => CleanSurplusPost periods.val res
            | cont _ => False ⦄ := by
      unfold evaluate_clean_surplus_loop.body
      simp only [hge, ↓reduceIte]
      apply bind_wp (acc_to_i128_spec cum_ni_acc)
      intro o_ni hni; cases o_ni with | none => simp only [WP.spec_ok, CleanSurplusPost] | some cum_ni =>
      dsimp only at hni ⊢
      apply bind_wp (acc_to_i128_spec cum_owner_acc)
      intro o_ow how; cases o_ow with | none => simp only [WP.spec_ok, CleanSurplusPost] | some cum_owner =>
      dsimp only at how ⊢
      apply bind_wp (acc_to_i128_spec cum_oci_acc)
      intro o_oc hoc; cases o_oc with | none => simp only [WP.spec_ok, CleanSurplusPost] | some cum_oci =>
      dsimp only at hoc ⊢
      apply bind_wp (acc_to_i128_spec cum_reclass_acc)
      intro o_rc hrc; cases o_rc with | none => simp only [WP.spec_ok, CleanSurplusPost] | some cum_reclass =>
      dsimp only at hrc ⊢
      apply bind_wp (acc_to_i128_spec cum_corr_acc)
      intro o_cr hcr; cases o_cr with | none => simp only [WP.spec_ok, CleanSurplusPost] | some cum_corr =>
      dsimp only at hcr ⊢
      have hact_spec := core.num.checked_sub_IScalar_bv_spec prev_ending beginning_equity
      cases hact_eq : I128.checked_sub prev_ending beginning_equity with
      | none => simp only [lift, bind_tc_ok, WP.spec_ok, CleanSurplusPost]
      | some actual_equity_change =>
        simp only [lift, bind_tc_ok]
        have hact_v : actual_equity_change.val = prev_ending.val - beginning_equity.val := by
          simp only [I128.checked_sub] at hact_eq; rw [hact_eq] at hact_spec; exact hact_spec.2.2.1
        have hind_spec := core.num.checked_add_IScalar_bv_spec cum_ni cum_owner
        cases hind_eq : I128.checked_add cum_ni cum_owner with
        | none => simp only [WP.spec_ok, CleanSurplusPost]
        | some indicated_surplus_change =>
          dsimp only
          have hind_v : indicated_surplus_change.val = cum_ni.val + cum_owner.val := by
            simp only [I128.checked_add] at hind_eq; rw [hind_eq] at hind_spec; exact hind_spec.2.2.1
          have hbyp_spec := core.num.checked_sub_IScalar_bv_spec actual_equity_change indicated_surplus_change
          cases hbyp_eq : I128.checked_sub actual_equity_change indicated_surplus_change with
          | none => simp only [WP.spec_ok, CleanSurplusPost]
          | some bypass_surplus_discrepancy =>
            dsimp only
            have hbyp_v : bypass_surplus_discrepancy.val =
                actual_equity_change.val - indicated_surplus_change.val := by
              simp only [I128.checked_sub] at hbyp_eq; rw [hbyp_eq] at hbyp_spec; exact hbyp_spec.2.2.1
            have hadj_spec := core.num.checked_sub_IScalar_bv_spec actual_equity_change cum_owner
            cases hadj_eq : I128.checked_sub actual_equity_change cum_owner with
            | none => simp only [WP.spec_ok, CleanSurplusPost]
            | some balance_sheet_adjusted_earnings =>
              dsimp only
              have hadj_v : balance_sheet_adjusted_earnings.val =
                  actual_equity_change.val - cum_owner.val := by
                simp only [I128.checked_sub] at hadj_eq; rw [hadj_eq] at hadj_spec; exact hadj_spec.2.2.1
              simp only [WP.spec_ok, CleanSurplusPost]
              have hlen_val : (Slice.len periods).val = periods.val.length := by scalar_tac
              have htake : periods.val.take idx.val = periods.val := by
                rw [hidx_eq, List.take_length]
              have hni_s : cum_ni.val = fieldSum (fun p => p.net_income.val) periods.val := by
                rw [hni, hinv.ni_eq, htake]
              have how_s : cum_owner.val =
                  fieldSum (fun p => p.owner_transactions.val) periods.val := by
                rw [how, hinv.owner_eq, htake]
              have hoc_s : cum_oci.val =
                  fieldSum (fun p => p.other_comprehensive_income.val) periods.val := by
                rw [hoc, hinv.oci_eq, htake]
              have hrc_s : cum_reclass.val =
                  fieldSum (fun p => p.reclassifications.val) periods.val := by
                rw [hrc, hinv.reclass_eq, htake]
              have hcr_s : cum_corr.val =
                  fieldSum (fun p => p.corrections.val) periods.val := by
                rw [hcr, hinv.corr_eq, htake]
              have hpos : 0 < idx.val := by have := hinv.nonempty; omega
              have hend : prev_ending =
                  (periods.val[periods.val.length - 1]'(by have := hinv.nonempty; omega)).ending_equity := by
                simpa [hidx_eq] using hinv.prev_pos hpos
              have htele := hinv.telescope
              refine ⟨hinv.nonempty, hlen_val, hinv.beg_eq, hend, hact_v,
                hni_s, how_s, hind_v, hoc_s, hrc_s, hcr_s, hbyp_v, hadj_v, ?_,
                ?_, ?_, hinv.max_zero_of_clean, ?_, ?_, ?_⟩
              · linarith
              · intro k hk; exact hinv.max_ge k (by omega)
              · obtain ⟨k, hk, hkeq⟩ := hinv.max_attained.2 hpos
                exact ⟨k, by omega, hkeq⟩
              · simpa [hidx_eq] using hinv.clean_iff
              · intro k hk; exact hinv.balanced k (by omega)
              · intro k hk; exact hinv.contiguous k (by omega)
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done res => simpa using hcf_post
  | succ n ih =>
    intro periods beginning_equity prev_ending
      cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
      max_abs_bypass all_clean idx hfuel hinv
    by_cases hlt : idx < Slice.len periods
    · unfold evaluate_clean_surplus_loop
      rw [loop]
      dsimp only
      have hidx_lt : idx.val < periods.val.length := by
        have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          evaluate_clean_surplus_loop.body periods beginning_equity prev_ending
            cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
            max_abs_bypass all_clean idx ⦃ cf =>
              match cf with
              | done res => CleanSurplusPost periods.val res
              | cont (pe1, ni1, ow1, oc1, rc1, cr1, mab1, ac1, idx1) =>
                  idx1.val = idx.val + 1 ∧
                  CleanSurplusInv periods.val beginning_equity pe1
                    ni1 ow1 oc1 rc1 cr1 mab1 ac1 idx1.val ⦄ := by
        unfold evaluate_clean_surplus_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨period, hperiod⟩
        have hper_eq : period = periods.val[idx.val]'hidx_lt := by
          simpa using hperiod
        by_cases hgt0 : idx > 0#usize
        · simp only [hgt0, ↓reduceIte]
          by_cases hdisc : (period.beginning_equity != prev_ending) = true
          · simp only [hdisc, ↓reduceIte, WP.spec_ok, CleanSurplusPost]
          · simp only [hdisc, Bool.false_eq_true, ↓reduceIte]
            have hlink : (periods.val[idx.val]'hidx_lt).beginning_equity = prev_ending := by
              rw [← hper_eq]
              by_contra hne
              apply hdisc
              simp [bne_iff_ne, hne]
            exact clean_surplus_period_step_spec periods.val beginning_equity prev_ending
              cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
              max_abs_bypass all_clean idx hidx_lt (by scalar_tac) hinv period hper_eq hlink
        · simp only [hgt0, ↓reduceIte]
          have hidx0 : idx.val = 0 := by scalar_tac
          have hlink : (periods.val[idx.val]'hidx_lt).beginning_equity = prev_ending := by
            rw [hinv.prev_zero hidx0, hinv.beg_eq]
            simp [hidx0]
          exact clean_surplus_period_step_spec periods.val beginning_equity prev_ending
            cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
            max_abs_bypass all_clean idx hidx_lt (by scalar_tac) hinv period hper_eq hlink
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨pe1, ni1, ow1, oc1, rc1, cr1, mab1, ac1, idx1⟩
        exact ih periods beginning_equity pe1 ni1 ow1 oc1 rc1 cr1 mab1 ac1 idx1
          (by omega) hcf_post.2
    · have hidx_eq : idx.val = periods.val.length := by
        have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
        have := hinv.idx_le
        scalar_tac
      exact ih periods beginning_equity prev_ending
        cum_ni_acc cum_owner_acc cum_oci_acc cum_reclass_acc cum_corr_acc
        max_abs_bypass all_clean idx (by omega) hinv

/-- Soundness specification for `evaluate_clean_surplus` on `.Ok` outcomes
    (returning `.Err _` is unconstrained). Binds exact telescoping equity
    reconciliation, per-period contiguity and balance, and bypass diagnostics
    (Graham and Dodd, *Security Analysis*, Ch. 32-33 and Ch. 45). -/
@[step]
theorem evaluate_clean_surplus_spec (periods : Slice KernelCleanSurplusPeriod) :
    evaluate_clean_surplus periods ⦃ res => CleanSurplusPost periods.val res ⦄ := by
  unfold evaluate_clean_surplus
  step as ⟨is_empty, hempty⟩
  by_cases he : is_empty = true
  · simp only [he, ↓reduceIte, WP.spec_ok, CleanSurplusPost]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hne : 0 < periods.val.length := by
      have : periods.val.length ≠ 0 := by
        intro h0
        apply he
        exact hempty.mpr (by simpa using h0)
      omega
    by_cases htoo : Slice.len periods > MAX_CLEAN_SURPLUS_PERIODS
    · simp only [htoo, ↓reduceIte, WP.spec_ok, CleanSurplusPost]
    · simp only [htoo, ↓reduceIte]
      step as ⟨first, hfirst⟩
      have hfirst_eq : first = periods.val[0]'hne := by simpa using hfirst
      have h0v : (0#usize : Std.Usize).val = 0 := by scalar_tac
      have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
      have hinv0 : CleanSurplusInv periods.val first.beginning_equity first.beginning_equity
          SignedAcc256.ZERO SignedAcc256.ZERO SignedAcc256.ZERO SignedAcc256.ZERO SignedAcc256.ZERO
          0#u128 true (0#usize : Std.Usize).val :=
        { nonempty := hne
          idx_le := by omega
          beg_eq := by rw [hfirst_eq]
          prev_zero := fun _ => rfl
          prev_pos := by omega
          ni_eq := by simp [h0v, accVal_zero, fieldSum]
          owner_eq := by simp [h0v, accVal_zero, fieldSum]
          oci_eq := by simp [h0v, accVal_zero, fieldSum]
          reclass_eq := by simp [h0v, accVal_zero, fieldSum]
          corr_eq := by simp [h0v, accVal_zero, fieldSum]
          telescope := by simp [accVal_zero]
          max_ge := fun k hk => by omega
          max_attained := ⟨fun _ => h0u, by omega⟩
          max_zero_of_clean := fun _ => h0u
          clean_iff := ⟨fun _ k hk => by omega, fun _ => rfl⟩
          balanced := fun k hk => by omega
          contiguous := fun k hk => by omega }
      exact evaluate_clean_surplus_loop_aux periods.val.length periods
        first.beginning_equity first.beginning_equity
        SignedAcc256.ZERO SignedAcc256.ZERO SignedAcc256.ZERO SignedAcc256.ZERO SignedAcc256.ZERO
        0#u128 true 0#usize (by omega) hinv0

/-- **Graham and Dodd Ch. 45 Clean-Surplus Telescoping Conservation**:
    For every admitted multi-period equity sequence, the observed change in
    book equity telescopes into cumulative net income, owner transactions, and
    the exact sum of surplus-bypass items (`OCI + reclassifications +
    corrections`), and balance-sheet-adjusted earnings equal reported net
    income plus that bypass discrepancy. -/
theorem clean_surplus_telescoping_conservation (periods : Slice KernelCleanSurplusPeriod) :
    evaluate_clean_surplus periods ⦃ res =>
      match res with
      | .Ok s =>
        s.actual_equity_change.val = s.ending_equity.val - s.beginning_equity.val ∧
        s.bypass_surplus_discrepancy.val =
          s.cumulative_other_comprehensive_income.val +
          s.cumulative_reclassifications.val +
          s.cumulative_corrections.val ∧
        s.bypass_surplus_discrepancy.val = fieldSum periodBypass periods.val ∧
        s.balance_sheet_adjusted_earnings.val =
          s.cumulative_reported_net_income.val + s.bypass_surplus_discrepancy.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok s =>
    rcases hres with ⟨_, _, _, _, hact, _, _, hind, hoc, hrc, hcr, hbyp, hadj, htele, _, _, _, _, _, _⟩
    refine ⟨hact, ?_, ?_, ?_⟩
    · omega
    · rw [fieldSum_bypass]; omega
    · omega

/-- **Zero-Bypass Exact Articulation**:
    When every period in an admitted sequence has zero surplus bypass
    (`all_periods_clean = true`), the cumulative bypass discrepancy and peak
    per-period bypass both vanish, balance-sheet-adjusted earnings equal
    cumulative reported net income, and book equity articulates purely via
    `beginning + net_income + owner_transactions`. -/
theorem clean_surplus_zero_bypass_exact_articulation (periods : Slice KernelCleanSurplusPeriod) :
    evaluate_clean_surplus periods ⦃ res =>
      match res with
      | .Ok s =>
        s.all_periods_clean = true →
        s.bypass_surplus_discrepancy.val = 0 ∧
        s.max_abs_period_bypass.val = 0 ∧
        s.balance_sheet_adjusted_earnings.val = s.cumulative_reported_net_income.val ∧
        s.ending_equity.val =
          s.beginning_equity.val +
          s.cumulative_reported_net_income.val +
          s.cumulative_owner_transactions.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok s =>
    intro hclean
    rcases hres with ⟨_, _, _, _, hact, _, _, hind, hoc, hrc, hcr, hbyp, hadj, htele, hmax_ge, _, hmax0, hclean_iff, _, _⟩
    have hm0 : s.max_abs_period_bypass.val = 0 := hmax0 hclean
    have hbound : Int.natAbs (fieldSum periodBypass periods.val) ≤
        periods.val.length * s.max_abs_period_bypass.val :=
      natAbs_fieldSum_le periodBypass s.max_abs_period_bypass.val periods.val hmax_ge
    rw [hm0, Nat.mul_zero] at hbound
    have hsum0 : fieldSum periodBypass periods.val = 0 := by omega
    rw [fieldSum_bypass] at hsum0
    refine ⟨by omega, hm0, by omega, by omega⟩

/-- **L1 / L-infinity Bypass Bound**:
    The magnitude of the cumulative surplus-bypass discrepancy across `n`
    periods never exceeds `n * max_abs_period_bypass`. -/
theorem clean_surplus_bypass_l1_linf_bound (periods : Slice KernelCleanSurplusPeriod) :
    evaluate_clean_surplus periods ⦃ res =>
      match res with
      | .Ok s =>
        Int.natAbs s.bypass_surplus_discrepancy.val ≤
          periods.val.length * s.max_abs_period_bypass.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok s =>
    dsimp only
    rcases hres with ⟨_, _, _, _, hact, _, _, hind, hoc, hrc, hcr, hbyp, _, htele, hmax_ge, _, _, _, _, _⟩
    have hsum : s.bypass_surplus_discrepancy.val = fieldSum periodBypass periods.val := by
      rw [fieldSum_bypass]; omega
    rw [hsum]
    exact natAbs_fieldSum_le periodBypass s.max_abs_period_bypass.val periods.val hmax_ge

/-- **Peak Bypass Attainment**:
    In any admitted multi-period clean-surplus sequence, `max_abs_period_bypass`
    is attained by at least one period in the sequence (not merely an upper
    bound). -/
theorem clean_surplus_max_bypass_attained (periods : Slice KernelCleanSurplusPeriod) :
    evaluate_clean_surplus periods ⦃ res =>
      match res with
      | .Ok s =>
        ∃ (k : Nat), ∃ (hk : k < periods.val.length),
          Int.natAbs (periodBypass (periods.val[k]'hk)) = s.max_abs_period_bypass.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok s =>
    dsimp only at hres ⊢
    rcases hres with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hatt, _, _, _, _⟩
    exact hatt

end SecurityAnalysis
