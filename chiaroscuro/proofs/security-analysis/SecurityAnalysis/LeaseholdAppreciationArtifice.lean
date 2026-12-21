/-
  Machine-checked proofs of Ch. 33 leasehold appreciation income-padding
  artifice, reverse appraisal amortization paradox, and par stock-dividend
  absorption audit (Graham and Dodd, Security Analysis, Ch. 33, pp. 438-441:
  United Cigar Stores Co. of America, 1924-1927).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.leasehold_appreciation_artifice

namespace SecurityAnalysis

private theorem laa_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem laa_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem laa_u256_zero_wp :
    leasehold_appreciation_artifice.u256_zero ⦃ out => u256Val out = 0 ⦄ := by
  unfold leasehold_appreciation_artifice.u256_zero
  rw [WP.spec_ok]; unfold u256Val; scalar_tac

private theorem laa_u256_of_u128_wp (v : Std.U128) :
    leasehold_appreciation_artifice.u256_of_u128 v ⦃ out =>
      out.hi = 0#u128 ∧ out.lo = v ∧ u256Val out = v.val ⦄ := by
  unfold leasehold_appreciation_artifice.u256_of_u128
  rw [WP.spec_ok]; refine ⟨rfl, rfl, ?_⟩; unfold u256Val; scalar_tac

private theorem laa_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem laa_add_u256_u128_wp (acc : U256) (rhs : Std.U128) :
    wide.add_u256_u128 acc rhs ⦃ out =>
      match out with
      | none => 2 ^ 256 ≤ u256Val acc + rhs.val
      | some s => u256Val s = u256Val acc + rhs.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (add_u256_u128_spec acc rhs)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => exact hout_prop
  | some s => exact hout_prop

private theorem laa_sub_u256_wp (lhs rhs : U256) :
    wide.sub_u256 lhs rhs ⦃ out =>
      match out with
      | none => u256Val lhs < u256Val rhs
      | some d => u256Val d + u256Val rhs = u256Val lhs ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (sub_u256_spec lhs rhs)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => exact hout_prop
  | some d => exact hout_prop

private theorem laa_cmp_u256_wp (lhs rhs : U256) :
    wide.cmp_u256 lhs rhs ⦃ ro =>
      match ro with
      | RatioOrdering.Less => u256Val lhs < u256Val rhs
      | RatioOrdering.Equal => u256Val lhs = u256Val rhs
      | RatioOrdering.Greater => u256Val rhs < u256Val lhs ⦄ := by
  obtain ⟨ro, hro_eq, hlt, heq, hgt⟩ := WP.spec_imp_exists (cmp_u256_spec lhs rhs)
  rw [hro_eq, WP.spec_ok]
  cases ro with
  | Less => unfold u256Val; exact hlt.mp rfl
  | Equal => unfold u256Val; exact heq.mp rfl
  | Greater => unfold u256Val; exact hgt.mp rfl

private theorem laa_reduce_u256_over_u128_wp (x : U256) (d : Std.U128) :
    wide.reduce_u256_over_u128 x d ⦃ out =>
      match out with
      | none => True
      | some p =>
        0 < d.val ∧ 0 < p.2.val ∧
        p.1.val * d.val = u256Val x * p.2.val ∧
        Nat.Coprime p.1.val p.2.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (reduce_u256_over_u128_spec x d)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some p =>
    rcases hout_prop with ⟨hd, hrden, hcop, hcr⟩
    exact ⟨hd, hrden, hcr, hcop⟩

private theorem laa_reduce_signed_u256_over_u128_wp (pos neg : U256) (d : Std.U128) :
    wide.reduce_signed_u256_over_u128 pos neg d ⦃ out =>
      match out with
      | none => True
      | some p =>
        0 < d.val ∧ 0 < p.2.val ∧
        p.1.val * (d.val : ℤ) = ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (p.2.val : ℤ) ∧
        Nat.Coprime p.1.val.natAbs p.2.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ :=
    WP.spec_imp_exists (reduce_signed_u256_over_u128_spec pos neg d)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some p =>
    rcases hout_prop with ⟨hd, hrden, hcop, hcr⟩
    exact ⟨hd, hrden, hcr, hcop⟩

private theorem laa_abs_i128_wp (v : Std.I128) :
    wide.abs_i128_to_u128 v ⦃ mag => (mag.val : ℤ) = |v.val| ⦄ := by
  obtain ⟨mag, hmag_eq, hmag_prop⟩ := WP.spec_imp_exists (abs_i128_to_u128_spec v)
  rw [hmag_eq, WP.spec_ok]
  rw [hmag_prop, Int.natCast_natAbs]

private theorem laa_checked_sub_u128_to_i128_wp (lhs rhs : Std.U128) :
    wide.checked_sub_u128_to_i128 lhs rhs ⦃ out =>
      match out with
      | none => True
      | some d => d.val = (lhs.val : ℤ) - (rhs.val : ℤ) ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (checked_sub_u128_to_i128_spec lhs rhs)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some d => exact hout_prop

private theorem laa_checked_sub_i128_u128_wp (lhs : Std.I128) (rhs : Std.U128) :
    wide.checked_sub_i128_u128 lhs rhs ⦃ out =>
      match out with
      | none => True
      | some d => d.val = lhs.val - (rhs.val : ℤ) ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (checked_sub_i128_u128_spec lhs rhs)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some d => exact hout_prop

private theorem laa_checked_add_u128_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ out =>
      match out with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem laa_checked_mul_u128_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ out =>
      match out with
      | none => True
      | some p => p.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some p => scalar_tac

private theorem laa_reduce_i128_over_u128_spec (value : Std.I128) (den : Std.U128) :
    leasehold_appreciation_artifice.reduce_i128_over_u128 value den ⦃ res =>
      match res with
      | core.result.Result.Err LeaseholdAppreciationKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok r =>
        0 < den.val ∧ 0 < r.den.val ∧
        r.num.val * (den.val : ℤ) = value.val * (r.den.val : ℤ) ∧
        Nat.Coprime r.num.val.natAbs r.den.val ⦄ := by
  unfold leasehold_appreciation_artifice.reduce_i128_over_u128
  apply laa_bind_wp (laa_abs_i128_wp value)
  intro mag hmag
  have hpair :
      (if value < 0#i128 then do
        let u ← leasehold_appreciation_artifice.u256_zero
        let u1 ← leasehold_appreciation_artifice.u256_of_u128 mag
        ok (u, u1)
      else do
        let u ← leasehold_appreciation_artifice.u256_of_u128 mag
        let u1 ← leasehold_appreciation_artifice.u256_zero
        ok (u, u1)) ⦃ p => (u256Val p.1 : ℤ) - (u256Val p.2 : ℤ) = value.val ⦄ := by
    split
    · rename_i hlt
      have hneg : value.val < 0 := by scalar_tac
      apply laa_bind_wp laa_u256_zero_wp; intro u hu
      apply laa_bind_wp (laa_u256_of_u128_wp mag); intro u1 ⟨_, _, hu1⟩
      rw [WP.spec_ok]; dsimp only
      rw [hu, hu1, hmag, abs_of_neg hneg]; omega
    · rename_i hge
      have hnonneg : 0 ≤ value.val := by scalar_tac
      apply laa_bind_wp (laa_u256_of_u128_wp mag); intro u ⟨_, _, hu⟩
      apply laa_bind_wp laa_u256_zero_wp; intro u1 hu1
      rw [WP.spec_ok]; dsimp only
      rw [hu, hu1, hmag, abs_of_nonneg hnonneg]; omega
  apply laa_bind_wp hpair
  intro pn hpn
  apply laa_bind_wp (laa_reduce_signed_u256_over_u128_wp pn.1 pn.2 den)
  intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some p =>
    change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
    rcases ho with ⟨hd, hrden, hcr, hcop⟩
    rw [hpn] at hcr
    exact ⟨hd, hrden, hcr, hcop⟩

private theorem laa_compute_omitted_spec
    (appraised_value actual_amort remaining_years : Std.U128) :
    leasehold_appreciation_artifice.compute_omitted_amortization_numerator
      appraised_value actual_amort remaining_years ⦃ res =>
      match res with
      | core.result.Result.Err LeaseholdAppreciationKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok v =>
        v.val = appraised_value.val - actual_amort.val * remaining_years.val ∧
        (v.val > 0 ↔ actual_amort.val * remaining_years.val < appraised_value.val) ⦄ := by
  unfold leasehold_appreciation_artifice.compute_omitted_amortization_numerator
  apply laa_bind_wp (laa_u256_of_u128_wp appraised_value)
  intro app_u256 ⟨_, _, happ⟩
  apply laa_bind_wp (laa_mul_u128_wide_wp actual_amort remaining_years)
  intro charged_total hch
  apply laa_bind_wp (laa_cmp_u256_wp app_u256 charged_total)
  intro ro hro
  cases ro with
  | Less =>
    rw [WP.spec_ok]; dsimp only
    have h0 : (0#u128).val = 0 := by scalar_tac
    rw [happ, hch] at hro
    rw [h0]; constructor <;> omega
  | Equal =>
    rw [WP.spec_ok]; dsimp only
    have h0 : (0#u128).val = 0 := by scalar_tac
    rw [happ, hch] at hro
    rw [h0]; constructor <;> omega
  | Greater =>
    rw [happ, hch] at hro
    apply laa_bind_wp (laa_sub_u256_wp app_u256 charged_total)
    intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some diff =>
      rw [WP.spec_ok]; dsimp only
      rw [happ, hch] at ho
      have hhi0 : diff.hi.val = 0 := by
        unfold u256Val at ho
        have happ_lt : appraised_value.val < 2 ^ 128 := by scalar_tac
        by_contra hne
        have hge1 : 1 ≤ diff.hi.val := by omega
        have : 2 ^ 128 ≤ diff.hi.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ hge1
        omega
      have hlo_eq : diff.lo.val = appraised_value.val - actual_amort.val * remaining_years.val := by
        unfold u256Val at ho; omega
      exact ⟨hlo_eq, by omega⟩

private theorem laa_compute_appraisal_pos_neg_spec
    (cost_corr : Std.I128) (remaining_years omitted_num : Std.U128) :
    leasehold_appreciation_artifice.compute_appraisal_earnings_pos_neg
      cost_corr remaining_years omitted_num ⦃ res =>
      match res with
      | core.result.Result.Err LeaseholdAppreciationKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok pn =>
        (u256Val pn.1 : ℤ) - (u256Val pn.2 : ℤ) =
          cost_corr.val * (remaining_years.val : ℤ) - (omitted_num.val : ℤ) ⦄ := by
  unfold leasehold_appreciation_artifice.compute_appraisal_earnings_pos_neg
  apply laa_bind_wp (laa_abs_i128_wp cost_corr)
  intro cost_mag hmag
  apply laa_bind_wp (laa_mul_u128_wide_wp cost_mag remaining_years)
  intro scaled_cost hsc
  split
  · rename_i hlt
    have hneg : cost_corr.val < 0 := by scalar_tac
    apply laa_bind_wp (laa_add_u256_u128_wp scaled_cost omitted_num)
    intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some neg =>
      apply laa_bind_wp laa_u256_zero_wp; intro u hu
      rw [WP.spec_ok]; dsimp only
      have habs : (cost_mag.val : ℤ) = -cost_corr.val := by rw [hmag, abs_of_neg hneg]
      have hsc_z : (u256Val scaled_cost : ℤ) = (-cost_corr.val) * (remaining_years.val : ℤ) := by
        rw [hsc]; push_cast; rw [habs]
      rw [hu, ho]; push_cast; linarith
  · rename_i hge
    have hnonneg : 0 ≤ cost_corr.val := by scalar_tac
    apply laa_bind_wp (laa_u256_of_u128_wp omitted_num)
    intro u ⟨_, _, hu⟩
    change ok _ ⦃ _ ⦄; rw [WP.spec_ok]; dsimp only
    have habs : (cost_mag.val : ℤ) = cost_corr.val := by rw [hmag, abs_of_nonneg hnonneg]
    have hsc_z : (u256Val scaled_cost : ℤ) = cost_corr.val * (remaining_years.val : ℤ) := by
      rw [hsc]; push_cast; rw [habs]
    rw [hu, hsc_z]

/-- Exact mathematical specification for a valid Ch. 33 leasehold appreciation
    artifice audit output. -/
def LeaseholdAppreciationAuditSpec
    (input : KernelLeaseholdAppreciationInput)
    (out : KernelLeaseholdAppreciationAudit) : Prop :=
  0 < input.opening_common_shares.val ∧
  0 < input.remaining_lease_years.val ∧
  input.historical_leasehold_cost.val ≤ input.appraised_leasehold_value.val ∧
  input.prior_booked_appreciation.val + input.leasehold_appreciation_credited_to_income.val ≤
    input.appraised_leasehold_value.val - input.historical_leasehold_cost.val ∧
  out.ending_common_shares.val =
    input.opening_common_shares.val + input.stock_dividend_shares.val ∧
  out.appraisal_writeup_above_cost.val =
    input.appraised_leasehold_value.val - input.historical_leasehold_cost.val ∧
  out.unbooked_appraisal_balance.val =
    (input.appraised_leasehold_value.val - input.historical_leasehold_cost.val) -
      (input.prior_booked_appreciation.val + input.leasehold_appreciation_credited_to_income.val) ∧
  out.appraisal_absorption_discrepancy.val =
    (input.stock_dividend_par_capitalized.val : ℤ) -
      (input.leasehold_appreciation_credited_to_income.val : ℤ) ∧
  out.cost_basis_corrected_earnings.val =
    input.reported_earnings.val - (input.leasehold_appreciation_credited_to_income.val : ℤ) ∧
  (0 < out.required_appraisal_amortization.den.val ∧
    Nat.Coprime out.required_appraisal_amortization.num.val out.required_appraisal_amortization.den.val ∧
    out.required_appraisal_amortization.num.val * input.remaining_lease_years.val =
      input.appraised_leasehold_value.val * out.required_appraisal_amortization.den.val) ∧
  (0 < out.omitted_appraisal_amortization.den.val ∧
    Nat.Coprime out.omitted_appraisal_amortization.num.val out.omitted_appraisal_amortization.den.val ∧
    out.omitted_appraisal_amortization.num.val * input.remaining_lease_years.val =
      (input.appraised_leasehold_value.val -
        input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val) *
      out.omitted_appraisal_amortization.den.val) ∧
  (0 < out.appraisal_amortized_earnings.den.val ∧
    Nat.Coprime out.appraisal_amortized_earnings.num.val.natAbs out.appraisal_amortized_earnings.den.val ∧
    out.appraisal_amortized_earnings.num.val * (input.remaining_lease_years.val : ℤ) =
      (out.cost_basis_corrected_earnings.val * (input.remaining_lease_years.val : ℤ) -
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ)) *
      (out.appraisal_amortized_earnings.den.val : ℤ)) ∧
  (0 < out.total_appraisal_consistent_overstatement.den.val ∧
    Nat.Coprime out.total_appraisal_consistent_overstatement.num.val
      out.total_appraisal_consistent_overstatement.den.val ∧
    out.total_appraisal_consistent_overstatement.num.val * input.remaining_lease_years.val =
      (input.leasehold_appreciation_credited_to_income.val * input.remaining_lease_years.val +
        (input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val)) *
      out.total_appraisal_consistent_overstatement.den.val) ∧
  (0 < out.reported_eps.den.val ∧
    Nat.Coprime out.reported_eps.num.val.natAbs out.reported_eps.den.val ∧
    out.reported_eps.num.val * (out.ending_common_shares.val : ℤ) =
      input.reported_earnings.val * (out.reported_eps.den.val : ℤ)) ∧
  (0 < out.cost_basis_eps.den.val ∧
    Nat.Coprime out.cost_basis_eps.num.val.natAbs out.cost_basis_eps.den.val ∧
    out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ) =
      out.cost_basis_corrected_earnings.val * (out.cost_basis_eps.den.val : ℤ)) ∧
  (0 < out.pre_dividend_cost_basis_eps.den.val ∧
    Nat.Coprime out.pre_dividend_cost_basis_eps.num.val.natAbs out.pre_dividend_cost_basis_eps.den.val ∧
    out.pre_dividend_cost_basis_eps.num.val * (input.opening_common_shares.val : ℤ) =
      out.cost_basis_corrected_earnings.val * (out.pre_dividend_cost_basis_eps.den.val : ℤ)) ∧
  (0 < out.appraisal_amortized_eps.den.val ∧
    Nat.Coprime out.appraisal_amortized_eps.num.val.natAbs out.appraisal_amortized_eps.den.val ∧
    out.appraisal_amortized_eps.num.val *
        ((out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ)) =
      (out.cost_basis_corrected_earnings.val * (input.remaining_lease_years.val : ℤ) -
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ)) *
      (out.appraisal_amortized_eps.den.val : ℤ)) ∧
  (0 < out.total_overstatement_per_share.den.val ∧
    Nat.Coprime out.total_overstatement_per_share.num.val out.total_overstatement_per_share.den.val ∧
    out.total_overstatement_per_share.num.val *
        (out.ending_common_shares.val * input.remaining_lease_years.val) =
      (input.leasehold_appreciation_credited_to_income.val * input.remaining_lease_years.val +
        (input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val)) *
      out.total_overstatement_per_share.den.val) ∧
  (out.leasehold_appreciation_padded = true ↔
    0 < input.leasehold_appreciation_credited_to_income.val) ∧
  (out.appraisal_amortization_undercharged = true ↔
    input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val <
      input.appraised_leasehold_value.val) ∧
  (out.reverse_sign_paradox_active = true ↔
    0 < input.leasehold_appreciation_credited_to_income.val ∧
    input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val <
      input.appraised_leasehold_value.val) ∧
  (out.unexplained_stock_dividend_gap_detected = true ↔
    input.stock_dividend_par_capitalized.val ≠
      input.leasehold_appreciation_credited_to_income.val) ∧
  (out.masked_cost_basis_loss = true ↔
    0 ≤ input.reported_earnings.val ∧ out.cost_basis_corrected_earnings.val < 0) ∧
  (out.masked_appraisal_basis_loss = true ↔
    0 ≤ input.reported_earnings.val ∧ out.appraisal_amortized_earnings.num.val < 0)

/-- Postcondition for `evaluate_leasehold_appreciation_artifice`, capturing
    strict validation precedence across all error variants and full arithmetic
    semantics on `.Ok`. -/
def LeaseholdAppreciationPost
    (input : KernelLeaseholdAppreciationInput)
    (res : core.result.Result KernelLeaseholdAppreciationAudit LeaseholdAppreciationKernelError) :
    Prop :=
  match res with
  | core.result.Result.Err LeaseholdAppreciationKernelError.ZeroOpeningCommonShares =>
    input.opening_common_shares.val = 0
  | core.result.Result.Err LeaseholdAppreciationKernelError.ZeroRemainingLeaseYears =>
    0 < input.opening_common_shares.val ∧ input.remaining_lease_years.val = 0
  | core.result.Result.Err LeaseholdAppreciationKernelError.AppraisedValueBelowCost =>
    0 < input.opening_common_shares.val ∧
    0 < input.remaining_lease_years.val ∧
    input.appraised_leasehold_value.val < input.historical_leasehold_cost.val
  | core.result.Result.Err LeaseholdAppreciationKernelError.BookedExceedsAppraisalWriteup =>
    0 < input.opening_common_shares.val ∧
    0 < input.remaining_lease_years.val ∧
    input.historical_leasehold_cost.val ≤ input.appraised_leasehold_value.val ∧
    input.appraised_leasehold_value.val - input.historical_leasehold_cost.val <
      input.prior_booked_appreciation.val + input.leasehold_appreciation_credited_to_income.val
  | core.result.Result.Err LeaseholdAppreciationKernelError.Overflow =>
    0 < input.opening_common_shares.val ∧
    0 < input.remaining_lease_years.val ∧
    input.historical_leasehold_cost.val ≤ input.appraised_leasehold_value.val ∧
    input.prior_booked_appreciation.val + input.leasehold_appreciation_credited_to_income.val ≤
      input.appraised_leasehold_value.val - input.historical_leasehold_cost.val
  | core.result.Result.Ok out => LeaseholdAppreciationAuditSpec input out

private theorem laa_tail_wp
    (input : KernelLeaseholdAppreciationInput)
    (appraisal_writeup_above_cost : Std.U128)
    (total_booked_u256 : U256)
    (hsh_pos : 0 < input.opening_common_shares.val)
    (hyr_pos : 0 < input.remaining_lease_years.val)
    (hcost_le : input.historical_leasehold_cost.val ≤ input.appraised_leasehold_value.val)
    (hwu_eq : appraisal_writeup_above_cost.val =
      input.appraised_leasehold_value.val - input.historical_leasehold_cost.val)
    (hbook_val : u256Val total_booked_u256 =
      input.prior_booked_appreciation.val + input.leasehold_appreciation_credited_to_income.val)
    (hbook_le : u256Val total_booked_u256 ≤ appraisal_writeup_above_cost.val) :
    (do
      let o1 ← lift (U128.checked_add input.opening_common_shares input.stock_dividend_shares)
      match o1 with
      | none =>
        ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
      | some ending_common_shares =>
        let appraised_u256 ←
          leasehold_appreciation_artifice.u256_of_u128 input.appraised_leasehold_value
        let unbooked_appraisal_balance ←
          appraisal_writeup_above_cost - total_booked_u256.lo
        let o2 ←
          wide.checked_sub_u128_to_i128
            input.stock_dividend_par_capitalized
            input.leasehold_appreciation_credited_to_income
        match o2 with
        | none =>
          ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
        | some appraisal_absorption_discrepancy =>
          let o3 ←
            wide.checked_sub_i128_u128 input.reported_earnings
              input.leasehold_appreciation_credited_to_income
          match o3 with
          | none =>
            ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
          | some cost_basis_corrected_earnings =>
            let o4 ←
              wide.reduce_u256_over_u128 appraised_u256 input.remaining_lease_years
            match o4 with
            | none =>
              ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
            | some p =>
              let (req_num, req_den) := p
              let r ←
                leasehold_appreciation_artifice.compute_omitted_amortization_numerator
                  input.appraised_leasehold_value
                  input.actual_leasehold_amortization_charged
                  input.remaining_lease_years
              match r with
              | core.result.Result.Ok v =>
                let u1 ← leasehold_appreciation_artifice.u256_of_u128 v
                let o5 ←
                  wide.reduce_u256_over_u128 u1 input.remaining_lease_years
                match o5 with
                | none =>
                  ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
                | some p1 =>
                  let (om_num, om_den) := p1
                  let r1 ←
                    leasehold_appreciation_artifice.compute_appraisal_earnings_pos_neg
                      cost_basis_corrected_earnings input.remaining_lease_years v
                  match r1 with
                  | core.result.Result.Ok v1 =>
                    let (app_pos, app_neg) := v1
                    let o6 ←
                      wide.reduce_signed_u256_over_u128 app_pos app_neg
                        input.remaining_lease_years
                    match o6 with
                    | none =>
                      ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
                    | some p2 =>
                      let (ae_num, ae_den) := p2
                      let app_income_scaled ←
                        wide.mul_u128_wide
                          input.leasehold_appreciation_credited_to_income
                          input.remaining_lease_years
                      let o7 ← wide.add_u256_u128 app_income_scaled v
                      match o7 with
                      | none =>
                        ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
                      | some tot_over_num =>
                        let o8 ←
                          wide.reduce_u256_over_u128 tot_over_num
                            input.remaining_lease_years
                        match o8 with
                        | none =>
                          ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
                        | some p3 =>
                          let (to_num, to_den) := p3
                          let r2 ←
                            leasehold_appreciation_artifice.reduce_i128_over_u128
                              input.reported_earnings ending_common_shares
                          match r2 with
                          | core.result.Result.Ok v2 =>
                            let r3 ←
                              leasehold_appreciation_artifice.reduce_i128_over_u128
                                cost_basis_corrected_earnings ending_common_shares
                            match r3 with
                            | core.result.Result.Ok v3 =>
                              let r4 ←
                                leasehold_appreciation_artifice.reduce_i128_over_u128
                                  cost_basis_corrected_earnings input.opening_common_shares
                              match r4 with
                              | core.result.Result.Ok v4 =>
                                let o9 ←
                                  lift (U128.checked_mul ending_common_shares
                                    input.remaining_lease_years)
                                match o9 with
                                | none =>
                                  ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
                                | some shares_times_years =>
                                  let o10 ←
                                    wide.reduce_signed_u256_over_u128 app_pos app_neg
                                      shares_times_years
                                  match o10 with
                                  | none =>
                                    ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
                                  | some p4 =>
                                    let (aeps_num, aeps_den) := p4
                                    let o11 ←
                                      wide.reduce_u256_over_u128 tot_over_num
                                        shares_times_years
                                    match o11 with
                                    | none =>
                                      ok (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow)
                                    | some p5 =>
                                      let (tops_num, tops_den) := p5
                                      let (leasehold_appreciation_padded,
                                        reverse_sign_paradox_active) ←
                                        if input.leasehold_appreciation_credited_to_income > 0#u128
                                        then ok (true, v > 0#u128)
                                        else ok (false, false)
                                      let masked_cost_basis_loss ←
                                        if input.reported_earnings >= 0#i128
                                        then ok (cost_basis_corrected_earnings < 0#i128)
                                        else ok false
                                      if input.reported_earnings >= 0#i128
                                      then
                                        ok (core.result.Result.Ok ({
                                          ending_common_shares,
                                          appraisal_writeup_above_cost,
                                          unbooked_appraisal_balance,
                                          appraisal_absorption_discrepancy,
                                          required_appraisal_amortization :=
                                            { num := req_num, den := req_den },
                                          omitted_appraisal_amortization :=
                                            { num := om_num, den := om_den },
                                          cost_basis_corrected_earnings,
                                          appraisal_amortized_earnings :=
                                            { num := ae_num, den := ae_den },
                                          total_appraisal_consistent_overstatement :=
                                            { num := to_num, den := to_den },
                                          reported_eps := v2,
                                          cost_basis_eps := v3,
                                          pre_dividend_cost_basis_eps := v4,
                                          appraisal_amortized_eps :=
                                            { num := aeps_num, den := aeps_den },
                                          total_overstatement_per_share :=
                                            { num := tops_num, den := tops_den },
                                          leasehold_appreciation_padded,
                                          appraisal_amortization_undercharged := (v > 0#u128),
                                          reverse_sign_paradox_active,
                                          unexplained_stock_dividend_gap_detected :=
                                            (input.stock_dividend_par_capitalized !=
                                              input.leasehold_appreciation_credited_to_income),
                                          masked_cost_basis_loss,
                                          masked_appraisal_basis_loss := (ae_num < 0#i128)
                                        } : KernelLeaseholdAppreciationAudit))
                                      else
                                        ok (core.result.Result.Ok ({
                                          ending_common_shares,
                                          appraisal_writeup_above_cost,
                                          unbooked_appraisal_balance,
                                          appraisal_absorption_discrepancy,
                                          required_appraisal_amortization :=
                                            { num := req_num, den := req_den },
                                          omitted_appraisal_amortization :=
                                            { num := om_num, den := om_den },
                                          cost_basis_corrected_earnings,
                                          appraisal_amortized_earnings :=
                                            { num := ae_num, den := ae_den },
                                          total_appraisal_consistent_overstatement :=
                                            { num := to_num, den := to_den },
                                          reported_eps := v2,
                                          cost_basis_eps := v3,
                                          pre_dividend_cost_basis_eps := v4,
                                          appraisal_amortized_eps :=
                                            { num := aeps_num, den := aeps_den },
                                          total_overstatement_per_share :=
                                            { num := tops_num, den := tops_den },
                                          leasehold_appreciation_padded,
                                          appraisal_amortization_undercharged := (v > 0#u128),
                                          reverse_sign_paradox_active,
                                          unexplained_stock_dividend_gap_detected :=
                                            (input.stock_dividend_par_capitalized !=
                                              input.leasehold_appreciation_credited_to_income),
                                          masked_cost_basis_loss,
                                          masked_appraisal_basis_loss := false
                                        } : KernelLeaseholdAppreciationAudit))
                              | core.result.Result.Err e => ok (core.result.Result.Err e)
                            | core.result.Result.Err e => ok (core.result.Result.Err e)
                          | core.result.Result.Err e => ok (core.result.Result.Err e)
                  | core.result.Result.Err e => ok (core.result.Result.Err e)
              | core.result.Result.Err e => ok (core.result.Result.Err e))
      ⦃ res => LeaseholdAppreciationPost input res ⦄ := by
  have hbook_le' :
      input.prior_booked_appreciation.val + input.leasehold_appreciation_credited_to_income.val ≤
        input.appraised_leasehold_value.val - input.historical_leasehold_cost.val := by omega
  have hov :
      LeaseholdAppreciationPost input
        (core.result.Result.Err LeaseholdAppreciationKernelError.Overflow) :=
    ⟨hsh_pos, hyr_pos, hcost_le, hbook_le'⟩
  have hhi0 : total_booked_u256.hi.val = 0 := by
    have hwu_lt : appraisal_writeup_above_cost.val < 2 ^ 128 := by scalar_tac
    unfold u256Val at hbook_le
    by_contra hne
    have hge1 : 1 ≤ total_booked_u256.hi.val := by omega
    have : 2 ^ 128 ≤ total_booked_u256.hi.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ hge1
    omega
  have hlo_eq : total_booked_u256.lo.val =
      input.prior_booked_appreciation.val + input.leasehold_appreciation_credited_to_income.val := by
    unfold u256Val at hbook_val; rw [hhi0] at hbook_val; omega
  have hlo_le : total_booked_u256.lo.val ≤ appraisal_writeup_above_cost.val := by omega
  apply laa_bind_wp (laa_checked_add_u128_wp input.opening_common_shares input.stock_dividend_shares)
  intro o1 ho1
  cases o1 with
  | none => rw [WP.spec_ok]; exact hov
  | some ending_common_shares =>
    apply laa_bind_wp (laa_u256_of_u128_wp input.appraised_leasehold_value)
    intro appraised_u256 ⟨_, _, happ_u⟩
    have hsub_unb : appraisal_writeup_above_cost - total_booked_u256.lo ⦃ unb =>
        unb.val = appraisal_writeup_above_cost.val - total_booked_u256.lo.val ⦄ := by
      step as ⟨unb, hunb⟩; omega
    apply laa_bind_wp hsub_unb; intro unbooked_appraisal_balance hunb_val
    apply laa_bind_wp (laa_checked_sub_u128_to_i128_wp
      input.stock_dividend_par_capitalized input.leasehold_appreciation_credited_to_income)
    intro o2 ho2
    cases o2 with
    | none => rw [WP.spec_ok]; exact hov
    | some appraisal_absorption_discrepancy =>
      apply laa_bind_wp (laa_checked_sub_i128_u128_wp
        input.reported_earnings input.leasehold_appreciation_credited_to_income)
      intro o3 ho3
      cases o3 with
      | none => rw [WP.spec_ok]; exact hov
      | some cost_basis_corrected_earnings =>
        apply laa_bind_wp (laa_reduce_u256_over_u128_wp appraised_u256 input.remaining_lease_years)
        intro o4 ho4
        cases o4 with
        | none => rw [WP.spec_ok]; exact hov
        | some p =>
          rcases ho4 with ⟨_, hreq_den, hreq_cr, hreq_cop⟩
          rw [happ_u] at hreq_cr
          apply laa_bind_wp (laa_compute_omitted_spec
            input.appraised_leasehold_value
            input.actual_leasehold_amortization_charged
            input.remaining_lease_years)
          intro r hr
          cases r with
          | Err err =>
            cases err with
            | Overflow => rw [WP.spec_ok]; exact hov
            | _ => exact False.elim hr
          | Ok v =>
            rcases hr with ⟨hv_eq, hv_pos⟩
            apply laa_bind_wp (laa_u256_of_u128_wp v); intro u1 ⟨_, _, hu1⟩
            apply laa_bind_wp (laa_reduce_u256_over_u128_wp u1 input.remaining_lease_years)
            intro o5 ho5
            cases o5 with
            | none => rw [WP.spec_ok]; exact hov
            | some p1 =>
              rcases ho5 with ⟨_, hom_den, hom_cr, hom_cop⟩
              rw [hu1, hv_eq] at hom_cr
              apply laa_bind_wp (laa_compute_appraisal_pos_neg_spec
                cost_basis_corrected_earnings input.remaining_lease_years v)
              intro r1 hr1
              cases r1 with
              | Err err =>
                cases err with
                | Overflow => rw [WP.spec_ok]; exact hov
                | _ => exact False.elim hr1
              | Ok v1 =>
                apply laa_bind_wp (laa_reduce_signed_u256_over_u128_wp v1.1 v1.2
                  input.remaining_lease_years)
                intro o6 ho6
                cases o6 with
                | none => rw [WP.spec_ok]; exact hov
                | some p2 =>
                  rcases ho6 with ⟨_, hae_den, hae_cr, hae_cop⟩
                  rw [hr1, hv_eq] at hae_cr
                  apply laa_bind_wp (laa_mul_u128_wide_wp
                    input.leasehold_appreciation_credited_to_income input.remaining_lease_years)
                  intro app_income_scaled hais
                  apply laa_bind_wp (laa_add_u256_u128_wp app_income_scaled v)
                  intro o7 ho7
                  cases o7 with
                  | none => rw [WP.spec_ok]; exact hov
                  | some tot_over_num =>
                    rw [hais, hv_eq] at ho7
                    apply laa_bind_wp (laa_reduce_u256_over_u128_wp tot_over_num
                      input.remaining_lease_years)
                    intro o8 ho8
                    cases o8 with
                    | none => rw [WP.spec_ok]; exact hov
                    | some p3 =>
                      rcases ho8 with ⟨_, hto_den, hto_cr, hto_cop⟩
                      rw [ho7] at hto_cr
                      apply laa_bind_wp (laa_reduce_i128_over_u128_spec
                        input.reported_earnings ending_common_shares)
                      intro r2 hr2
                      cases r2 with
                      | Err err =>
                        cases err with
                        | Overflow => rw [WP.spec_ok]; exact hov
                        | _ => exact False.elim hr2
                      | Ok v2 =>
                        rcases hr2 with ⟨_, hre_den, hre_cr, hre_cop⟩
                        apply laa_bind_wp (laa_reduce_i128_over_u128_spec
                          cost_basis_corrected_earnings ending_common_shares)
                        intro r3 hr3
                        cases r3 with
                        | Err err =>
                          cases err with
                          | Overflow => rw [WP.spec_ok]; exact hov
                          | _ => exact False.elim hr3
                        | Ok v3 =>
                          rcases hr3 with ⟨_, hce_den, hce_cr, hce_cop⟩
                          apply laa_bind_wp (laa_reduce_i128_over_u128_spec
                            cost_basis_corrected_earnings input.opening_common_shares)
                          intro r4 hr4
                          cases r4 with
                          | Err err =>
                            cases err with
                            | Overflow => rw [WP.spec_ok]; exact hov
                            | _ => exact False.elim hr4
                          | Ok v4 =>
                            rcases hr4 with ⟨_, hpe_den, hpe_cr, hpe_cop⟩
                            apply laa_bind_wp (laa_checked_mul_u128_wp
                              ending_common_shares input.remaining_lease_years)
                            intro o9 ho9
                            cases o9 with
                            | none => rw [WP.spec_ok]; exact hov
                            | some shares_times_years =>
                              apply laa_bind_wp (laa_reduce_signed_u256_over_u128_wp
                                v1.1 v1.2 shares_times_years)
                              intro o10 ho10
                              cases o10 with
                              | none => rw [WP.spec_ok]; exact hov
                              | some p4 =>
                                rcases ho10 with ⟨_, haeps_den, haeps_cr, haeps_cop⟩
                                rw [hr1, hv_eq, ho9] at haeps_cr
                                apply laa_bind_wp (laa_reduce_u256_over_u128_wp
                                  tot_over_num shares_times_years)
                                intro o11 ho11
                                cases o11 with
                                | none => rw [WP.spec_ok]; exact hov
                                | some p5 =>
                                  rcases ho11 with ⟨_, htops_den, htops_cr, htops_cop⟩
                                  rw [ho7, ho9] at htops_cr
                                  have hflags :
                                      (if input.leasehold_appreciation_credited_to_income > 0#u128
                                       then ok (true, decide (v > 0#u128))
                                       else ok (false, false)) ⦃ f =>
                                        (f.1 = true ↔ 0 < input.leasehold_appreciation_credited_to_income.val) ∧
                                        (f.2 = true ↔
                                          0 < input.leasehold_appreciation_credited_to_income.val ∧
                                          input.actual_leasehold_amortization_charged.val *
                                            input.remaining_lease_years.val <
                                            input.appraised_leasehold_value.val) ⦄ := by
                                    split
                                    · rename_i hgt
                                      have hpos : 0 < input.leasehold_appreciation_credited_to_income.val := by
                                        clear * - hgt; scalar_tac
                                      rw [WP.spec_ok]; dsimp only
                                      refine ⟨⟨fun _ => hpos, fun _ => rfl⟩, ?_⟩
                                      simp only [decide_eq_true_eq]
                                      constructor
                                      · intro hvgt
                                        have hvgt' : 0 < v.val := by clear * - hvgt; scalar_tac
                                        exact ⟨hpos, hv_pos.mp hvgt'⟩
                                      · rintro ⟨_, hlt⟩
                                        have hvgt' : 0 < v.val := hv_pos.mpr hlt
                                        clear * - hvgt'; scalar_tac
                                    · rename_i hng
                                      have hz : input.leasehold_appreciation_credited_to_income.val = 0 := by
                                        clear * - hng; scalar_tac
                                      rw [WP.spec_ok]; dsimp only
                                      exact ⟨⟨fun h => (by cases h), fun h => (by omega)⟩,
                                        ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by omega)⟩⟩
                                  dsimp only
                                  apply laa_bind_wp hflags; intro f ⟨hf1, hf2⟩
                                  have hmc :
                                      (if input.reported_earnings >= 0#i128
                                       then ok (decide (cost_basis_corrected_earnings < 0#i128))
                                       else ok false) ⦃ mc =>
                                        mc = true ↔
                                          0 ≤ input.reported_earnings.val ∧
                                          cost_basis_corrected_earnings.val < 0 ⦄ := by
                                    split
                                    · rename_i hge
                                      have hge' : 0 ≤ input.reported_earnings.val := by
                                        clear * - hge; scalar_tac
                                      rw [WP.spec_ok]; simp only [decide_eq_true_eq]
                                      constructor
                                      · intro hlt; exact ⟨hge', by clear * - hlt; scalar_tac⟩
                                      · rintro ⟨_, hlt⟩; clear * - hlt; scalar_tac
                                    · rename_i hlt
                                      have hlt' : input.reported_earnings.val < 0 := by
                                        clear * - hlt; scalar_tac
                                      rw [WP.spec_ok]
                                      exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by omega)⟩
                                  apply laa_bind_wp hmc; intro mc hmc_iff
                                  have hgap_iff :
                                      (input.stock_dividend_par_capitalized !=
                                        input.leasehold_appreciation_credited_to_income) = true ↔
                                      input.stock_dividend_par_capitalized.val ≠
                                        input.leasehold_appreciation_credited_to_income.val := by
                                    simp only [bne_iff_ne]
                                    constructor
                                    · intro hne heq; apply hne; clear * - heq; scalar_tac
                                    · intro hne heq; apply hne; rw [heq]
                                  have hunder_iff :
                                      decide (v > 0#u128) = true ↔
                                      input.actual_leasehold_amortization_charged.val *
                                        input.remaining_lease_years.val <
                                        input.appraised_leasehold_value.val := by
                                    simp only [decide_eq_true_eq]
                                    constructor
                                    · intro hvgt
                                      have hvgt' : 0 < v.val := by clear * - hvgt; scalar_tac
                                      exact hv_pos.mp hvgt'
                                    · intro hlt
                                      have hvgt' : 0 < v.val := hv_pos.mpr hlt
                                      clear * - hvgt'; scalar_tac
                                  have haeps_cr' :
                                      p4.1.val * ((ending_common_shares.val : ℤ) *
                                        (input.remaining_lease_years.val : ℤ)) =
                                      (cost_basis_corrected_earnings.val * (input.remaining_lease_years.val : ℤ) -
                                        ((input.appraised_leasehold_value.val -
                                          input.actual_leasehold_amortization_charged.val *
                                            input.remaining_lease_years.val : ℕ) : ℤ)) *
                                      (p4.2.val : ℤ) := by
                                    push_cast at haeps_cr; exact haeps_cr
                                  have hunb' :
                                      unbooked_appraisal_balance.val =
                                        (input.appraised_leasehold_value.val -
                                          input.historical_leasehold_cost.val) -
                                        (input.prior_booked_appreciation.val +
                                          input.leasehold_appreciation_credited_to_income.val) := by
                                    omega
                                  split
                                  · rename_i hrep_ge
                                    have hrep_ge' : 0 ≤ input.reported_earnings.val := by
                                      clear * - hrep_ge; scalar_tac
                                    rw [WP.spec_ok]
                                    refine ⟨hsh_pos, hyr_pos, hcost_le, hbook_le', ho1, hwu_eq,
                                      hunb', ho2, ho3,
                                      ⟨hreq_den, hreq_cop, hreq_cr⟩,
                                      ⟨hom_den, hom_cop, hom_cr⟩,
                                      ⟨hae_den, hae_cop, hae_cr⟩,
                                      ⟨hto_den, hto_cop, hto_cr⟩,
                                      ⟨hre_den, hre_cop, hre_cr⟩,
                                      ⟨hce_den, hce_cop, hce_cr⟩,
                                      ⟨hpe_den, hpe_cop, hpe_cr⟩,
                                      ⟨haeps_den, haeps_cop, haeps_cr'⟩,
                                      ⟨htops_den, htops_cop, htops_cr⟩,
                                      hf1, hunder_iff, hf2, hgap_iff, hmc_iff, ?_⟩
                                    simp only [decide_eq_true_eq]
                                    constructor
                                    · intro hlt; exact ⟨hrep_ge', by clear * - hlt; scalar_tac⟩
                                    · rintro ⟨_, hlt⟩; clear * - hlt; scalar_tac
                                  · rename_i hrep_lt
                                    have hrep_lt' : input.reported_earnings.val < 0 := by
                                      clear * - hrep_lt; scalar_tac
                                    rw [WP.spec_ok]
                                    refine ⟨hsh_pos, hyr_pos, hcost_le, hbook_le', ho1, hwu_eq,
                                      hunb', ho2, ho3,
                                      ⟨hreq_den, hreq_cop, hreq_cr⟩,
                                      ⟨hom_den, hom_cop, hom_cr⟩,
                                      ⟨hae_den, hae_cop, hae_cr⟩,
                                      ⟨hto_den, hto_cop, hto_cr⟩,
                                      ⟨hre_den, hre_cop, hre_cr⟩,
                                      ⟨hce_den, hce_cop, hce_cr⟩,
                                      ⟨hpe_den, hpe_cop, hpe_cr⟩,
                                      ⟨haeps_den, haeps_cop, haeps_cr'⟩,
                                      ⟨htops_den, htops_cop, htops_cr⟩,
                                      hf1, hunder_iff, hf2, hgap_iff, hmc_iff, ?_⟩
                                    exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by omega)⟩

/-- Theorem 1: Full WP specification and strict validation precedence of
    `evaluate_leasehold_appreciation_artifice`, including enforcing all four
    validation invariants on `Overflow`. -/
theorem evaluate_leasehold_appreciation_artifice_spec
    (input : KernelLeaseholdAppreciationInput) :
    leasehold_appreciation_artifice.evaluate_leasehold_appreciation_artifice input
      ⦃ res => LeaseholdAppreciationPost input res ⦄ := by
  unfold leasehold_appreciation_artifice.evaluate_leasehold_appreciation_artifice
  split
  · rename_i hz
    rw [WP.spec_ok]; unfold LeaseholdAppreciationPost; dsimp only; rw [hz]; scalar_tac
  · rename_i hne
    have hsh_pos : 0 < input.opening_common_shares.val := laa_u128_pos hne
    split
    · rename_i hyz
      rw [WP.spec_ok]; unfold LeaseholdAppreciationPost; dsimp only; exact ⟨hsh_pos, by rw [hyz]; scalar_tac⟩
    · rename_i hyne
      have hyr_pos : 0 < input.remaining_lease_years.val := laa_u128_pos hyne
      split
      · rename_i hlt
        rw [WP.spec_ok]; exact ⟨hsh_pos, hyr_pos, by clear * - hlt; scalar_tac⟩
      · rename_i hge
        have hcost_le : input.historical_leasehold_cost.val ≤ input.appraised_leasehold_value.val := by
          clear * - hge; scalar_tac
        have hsub_wu :
            input.appraised_leasehold_value - input.historical_leasehold_cost ⦃ wu =>
              wu.val = input.appraised_leasehold_value.val - input.historical_leasehold_cost.val ⦄ := by
          step as ⟨wu, hwu⟩; omega
        apply laa_bind_wp hsub_wu
        intro appraisal_writeup_above_cost hwu_eq
        apply laa_bind_wp (laa_u256_of_u128_wp input.prior_booked_appreciation)
        intro u ⟨_, _, hu_val⟩
        apply laa_bind_wp (laa_add_u256_u128_wp u input.leasehold_appreciation_credited_to_income)
        intro o ho
        cases o with
        | none =>
          exfalso
          have h1 : input.prior_booked_appreciation.val < 2 ^ 128 := by scalar_tac
          have h2 : input.leasehold_appreciation_credited_to_income.val < 2 ^ 128 := by scalar_tac
          have hpow : 2 ^ 128 + 2 ^ 128 < 2 ^ 256 := by decide
          rw [hu_val] at ho
          omega
        | some total_booked_u256 =>
          rw [hu_val] at ho
          apply laa_bind_wp (laa_u256_of_u128_wp appraisal_writeup_above_cost)
          intro writeup_u256 ⟨_, _, hwu_u⟩
          apply laa_bind_wp (laa_cmp_u256_wp total_booked_u256 writeup_u256)
          intro ro hro
          cases ro with
          | Less =>
            rw [hwu_u] at hro
            apply laa_tail_wp input appraisal_writeup_above_cost total_booked_u256
              hsh_pos hyr_pos hcost_le hwu_eq ho (by omega)
          | Equal =>
            rw [hwu_u] at hro
            apply laa_tail_wp input appraisal_writeup_above_cost total_booked_u256
              hsh_pos hyr_pos hcost_le hwu_eq ho (by omega)
          | Greater =>
            rw [WP.spec_ok]
            rw [hwu_u, ho, hwu_eq] at hro
            exact ⟨hsh_pos, hyr_pos, hcost_le, hro⟩

private theorem laa_coprime_rat_i128_eq (a b : RationalI128)
    (had : 0 < a.den.val) (hbd : 0 < b.den.val)
    (hac : Nat.Coprime a.num.val.natAbs a.den.val)
    (hbc : Nat.Coprime b.num.val.natAbs b.den.val)
    (hcr : a.num.val * (b.den.val : ℤ) = b.num.val * (a.den.val : ℤ)) : a = b := by
  have hnat : a.num.val.natAbs * b.den.val = b.num.val.natAbs * a.den.val := by
    have h := congrArg Int.natAbs hcr
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  have hd1 : a.den.val ∣ b.den.val := hac.symm.dvd_of_dvd_mul_left ⟨b.num.val.natAbs, by linarith⟩
  have hd2 : b.den.val ∣ a.den.val := hbc.symm.dvd_of_dvd_mul_left ⟨a.num.val.natAbs, by linarith⟩
  have hden : a.den.val = b.den.val := Nat.dvd_antisymm hd1 hd2
  have hnum : a.num.val = b.num.val := by
    rw [hden] at hcr
    exact mul_right_cancel₀ (by positivity : (b.den.val : ℤ) ≠ 0) hcr
  cases a; cases b
  simp only [RationalI128.mk.injEq]
  exact ⟨by clear * - hnum; scalar_tac, by clear * - hden; scalar_tac⟩

private theorem laa_coprime_rat_u128_eq (a b : RationalU128)
    (had : 0 < a.den.val) (hbd : 0 < b.den.val)
    (hac : Nat.Coprime a.num.val a.den.val)
    (hbc : Nat.Coprime b.num.val b.den.val)
    (hcr : a.num.val * b.den.val = b.num.val * a.den.val) : a = b := by
  have hd1 : a.den.val ∣ b.den.val := hac.symm.dvd_of_dvd_mul_left ⟨b.num.val, by linarith⟩
  have hd2 : b.den.val ∣ a.den.val := hbc.symm.dvd_of_dvd_mul_left ⟨a.num.val, by linarith⟩
  have hden : a.den.val = b.den.val := Nat.dvd_antisymm hd1 hd2
  have hnum : a.num.val = b.num.val := by
    rw [hden] at hcr
    exact Nat.eq_of_mul_eq_mul_right hbd hcr
  cases a; cases b
  simp only [RationalU128.mk.injEq]
  exact ⟨by clear * - hnum; scalar_tac, by clear * - hden; scalar_tac⟩

/-- Theorem 2: Three-tier earnings and EPS ladder conservation.
    1. Reserve conservation: `unbooked_appraisal_balance + prior_booked + current_booked = appraisal_writeup_above_cost`.
    2. Exact two-layer earnings bridge:
       `reported_earnings - cost_basis_corrected_earnings = leasehold_appreciation_credited_to_income`,
       `cost_basis_corrected_earnings - appraisal_amortized_earnings = omitted_appraisal_amortization`,
       `reported_earnings - appraisal_amortized_earnings = total_appraisal_consistent_overstatement`.
    3. Monotone three-tier ladder in both total earnings and ending-share EPS:
       `appraisal_amortized <= cost_basis_corrected <= reported`. -/
theorem leasehold_appreciation_three_tier_ladder_conservation
    (input : KernelLeaseholdAppreciationInput)
    (out : KernelLeaseholdAppreciationAudit)
    (hspec : LeaseholdAppreciationAuditSpec input out) :
    out.unbooked_appraisal_balance.val + input.prior_booked_appreciation.val +
        input.leasehold_appreciation_credited_to_income.val =
      out.appraisal_writeup_above_cost.val ∧
    out.cost_basis_corrected_earnings.val +
        (input.leasehold_appreciation_credited_to_income.val : ℤ) =
      input.reported_earnings.val ∧
    out.appraisal_amortized_earnings.num.val * (out.omitted_appraisal_amortization.den.val : ℤ) +
        (out.omitted_appraisal_amortization.num.val : ℤ) * (out.appraisal_amortized_earnings.den.val : ℤ) =
      out.cost_basis_corrected_earnings.val *
        ((out.appraisal_amortized_earnings.den.val : ℤ) * (out.omitted_appraisal_amortization.den.val : ℤ)) ∧
    out.appraisal_amortized_earnings.num.val * (out.total_appraisal_consistent_overstatement.den.val : ℤ) +
        (out.total_appraisal_consistent_overstatement.num.val : ℤ) *
          (out.appraisal_amortized_earnings.den.val : ℤ) =
      input.reported_earnings.val *
        ((out.appraisal_amortized_earnings.den.val : ℤ) *
          (out.total_appraisal_consistent_overstatement.den.val : ℤ)) ∧
    out.appraisal_amortized_earnings.num.val ≤
      out.cost_basis_corrected_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) ∧
    out.cost_basis_corrected_earnings.val ≤ input.reported_earnings.val ∧
    out.appraisal_amortized_eps.num.val * (out.cost_basis_eps.den.val : ℤ) ≤
      out.cost_basis_eps.num.val * (out.appraisal_amortized_eps.den.val : ℤ) ∧
    out.cost_basis_eps.num.val * (out.reported_eps.den.val : ℤ) ≤
      out.reported_eps.num.val * (out.cost_basis_eps.den.val : ℤ) := by
  rcases hspec with ⟨hsh, hyr, hcost, hbook, hend, hwu, hunb, _, hcorr, _,
    ⟨hom_d, _, hom_x⟩, ⟨hae_d, _, hae_x⟩, ⟨hto_d, _, hto_x⟩,
    ⟨hre_d, _, hre_x⟩, ⟨hce_d, _, hce_x⟩, _, ⟨haeps_d, _, haeps_x⟩, _, _, _, _, _, _, _⟩
  have hyr_z : (0 : ℤ) < (input.remaining_lease_years.val : ℤ) := by omega
  have hend_z : (0 : ℤ) < (out.ending_common_shares.val : ℤ) := by omega
  have hbridge1 :
      out.appraisal_amortized_earnings.num.val * (out.omitted_appraisal_amortization.den.val : ℤ) +
          (out.omitted_appraisal_amortization.num.val : ℤ) * (out.appraisal_amortized_earnings.den.val : ℤ) =
        out.cost_basis_corrected_earnings.val *
          ((out.appraisal_amortized_earnings.den.val : ℤ) * (out.omitted_appraisal_amortization.den.val : ℤ)) := by
    have hom_z : (out.omitted_appraisal_amortization.num.val : ℤ) * (input.remaining_lease_years.val : ℤ) =
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ) *
        (out.omitted_appraisal_amortization.den.val : ℤ) := by
      exact_mod_cast hom_x
    apply mul_right_cancel₀ (ne_of_gt hyr_z)
    calc
      (out.appraisal_amortized_earnings.num.val * (out.omitted_appraisal_amortization.den.val : ℤ) +
          (out.omitted_appraisal_amortization.num.val : ℤ) * (out.appraisal_amortized_earnings.den.val : ℤ)) *
        (input.remaining_lease_years.val : ℤ)
        = (out.appraisal_amortized_earnings.num.val * (input.remaining_lease_years.val : ℤ)) *
            (out.omitted_appraisal_amortization.den.val : ℤ) +
          ((out.omitted_appraisal_amortization.num.val : ℤ) * (input.remaining_lease_years.val : ℤ)) *
            (out.appraisal_amortized_earnings.den.val : ℤ) := by ring
      _ = out.cost_basis_corrected_earnings.val *
            ((out.appraisal_amortized_earnings.den.val : ℤ) * (out.omitted_appraisal_amortization.den.val : ℤ)) *
            (input.remaining_lease_years.val : ℤ) := by rw [hae_x, hom_z]; ring
  have hbridge2 :
      out.appraisal_amortized_earnings.num.val * (out.total_appraisal_consistent_overstatement.den.val : ℤ) +
          (out.total_appraisal_consistent_overstatement.num.val : ℤ) *
            (out.appraisal_amortized_earnings.den.val : ℤ) =
        input.reported_earnings.val *
          ((out.appraisal_amortized_earnings.den.val : ℤ) *
            (out.total_appraisal_consistent_overstatement.den.val : ℤ)) := by
    have hto_z : (out.total_appraisal_consistent_overstatement.num.val : ℤ) *
        (input.remaining_lease_years.val : ℤ) =
        ((input.leasehold_appreciation_credited_to_income.val : ℤ) *
          (input.remaining_lease_years.val : ℤ) +
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ)) *
        (out.total_appraisal_consistent_overstatement.den.val : ℤ) := by
      exact_mod_cast hto_x
    apply mul_right_cancel₀ (ne_of_gt hyr_z)
    calc
      (out.appraisal_amortized_earnings.num.val * (out.total_appraisal_consistent_overstatement.den.val : ℤ) +
          (out.total_appraisal_consistent_overstatement.num.val : ℤ) *
            (out.appraisal_amortized_earnings.den.val : ℤ)) *
        (input.remaining_lease_years.val : ℤ)
        = (out.appraisal_amortized_earnings.num.val * (input.remaining_lease_years.val : ℤ)) *
            (out.total_appraisal_consistent_overstatement.den.val : ℤ) +
          ((out.total_appraisal_consistent_overstatement.num.val : ℤ) *
            (input.remaining_lease_years.val : ℤ)) *
            (out.appraisal_amortized_earnings.den.val : ℤ) := by ring
      _ = input.reported_earnings.val *
            ((out.appraisal_amortized_earnings.den.val : ℤ) *
              (out.total_appraisal_consistent_overstatement.den.val : ℤ)) *
            (input.remaining_lease_years.val : ℤ) := by rw [hae_x, hto_z, hcorr]; ring
  have htier3_le :
      out.appraisal_amortized_earnings.num.val ≤
        out.cost_basis_corrected_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) := by
    have hnn : (0 : ℤ) ≤
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ) *
        (out.appraisal_amortized_earnings.den.val : ℤ) := by positivity
    nlinarith only [hae_x, hyr_z, hnn]
  have heps3_le :
      out.appraisal_amortized_eps.num.val * (out.cost_basis_eps.den.val : ℤ) ≤
        out.cost_basis_eps.num.val * (out.appraisal_amortized_eps.den.val : ℤ) := by
    have hprod_pos : (0 : ℤ) < (out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ) := by
      positivity
    have hnn : (0 : ℤ) ≤
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ) *
        ((out.appraisal_amortized_eps.den.val : ℤ) * (out.cost_basis_eps.den.val : ℤ)) := by
      positivity
    have hdiff :
        (out.cost_basis_eps.num.val * (out.appraisal_amortized_eps.den.val : ℤ) -
          out.appraisal_amortized_eps.num.val * (out.cost_basis_eps.den.val : ℤ)) *
          ((out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ)) =
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ) *
        ((out.appraisal_amortized_eps.den.val : ℤ) * (out.cost_basis_eps.den.val : ℤ)) := by
      calc
        (out.cost_basis_eps.num.val * (out.appraisal_amortized_eps.den.val : ℤ) -
          out.appraisal_amortized_eps.num.val * (out.cost_basis_eps.den.val : ℤ)) *
          ((out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ))
          = (out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ)) *
              ((out.appraisal_amortized_eps.den.val : ℤ) * (input.remaining_lease_years.val : ℤ)) -
            (out.appraisal_amortized_eps.num.val *
              ((out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ))) *
              (out.cost_basis_eps.den.val : ℤ) := by ring
        _ = ((input.appraised_leasehold_value.val -
              input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ) *
            ((out.appraisal_amortized_eps.den.val : ℤ) * (out.cost_basis_eps.den.val : ℤ)) := by
          rw [hce_x, haeps_x]; ring
    nlinarith only [hdiff, hprod_pos, hnn]
  have heps2_le :
      out.cost_basis_eps.num.val * (out.reported_eps.den.val : ℤ) ≤
        out.reported_eps.num.val * (out.cost_basis_eps.den.val : ℤ) := by
    have hnn : (0 : ℤ) ≤ (input.leasehold_appreciation_credited_to_income.val : ℤ) *
        ((out.cost_basis_eps.den.val : ℤ) * (out.reported_eps.den.val : ℤ)) := by positivity
    have hdiff :
        (out.reported_eps.num.val * (out.cost_basis_eps.den.val : ℤ) -
          out.cost_basis_eps.num.val * (out.reported_eps.den.val : ℤ)) *
          (out.ending_common_shares.val : ℤ) =
        (input.leasehold_appreciation_credited_to_income.val : ℤ) *
          ((out.cost_basis_eps.den.val : ℤ) * (out.reported_eps.den.val : ℤ)) := by
      calc
        (out.reported_eps.num.val * (out.cost_basis_eps.den.val : ℤ) -
          out.cost_basis_eps.num.val * (out.reported_eps.den.val : ℤ)) *
          (out.ending_common_shares.val : ℤ)
          = (out.reported_eps.num.val * (out.ending_common_shares.val : ℤ)) * (out.cost_basis_eps.den.val : ℤ) -
            (out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ)) * (out.reported_eps.den.val : ℤ) := by ring
        _ = (input.leasehold_appreciation_credited_to_income.val : ℤ) *
              ((out.cost_basis_eps.den.val : ℤ) * (out.reported_eps.den.val : ℤ)) := by
          rw [hre_x, hce_x, hcorr]; ring
    nlinarith only [hdiff, hend_z, hnn]
  exact ⟨by omega, by omega, hbridge1, hbridge2, htier3_le, by omega, heps3_le, heps2_le⟩

/-- Theorem 3: United Cigar Stores (1924-1927) Point 6 reverse-sign paradox law.
    Whenever leasehold appreciation is credited to income AND appraised value
    exceeds `actual_amort * remaining_years`, BOTH layers of distortion are
    strictly positive: `reverse_sign_paradox_active = true`,
    `appraisal_amortized_earnings < cost_basis_corrected_earnings < reported_earnings`,
    and `total_appraisal_consistent_overstatement > leasehold_appreciation_credited_to_income`. -/
theorem leasehold_appreciation_united_cigar_reverse_sign_paradox_law
    (input : KernelLeaseholdAppreciationInput)
    (out : KernelLeaseholdAppreciationAudit)
    (hspec : LeaseholdAppreciationAuditSpec input out)
    (hpad : 0 < input.leasehold_appreciation_credited_to_income.val)
    (hunder : input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val <
      input.appraised_leasehold_value.val) :
    out.reverse_sign_paradox_active = true ∧
    0 < out.omitted_appraisal_amortization.num.val ∧
    out.appraisal_amortized_earnings.num.val <
      out.cost_basis_corrected_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) ∧
    out.cost_basis_corrected_earnings.val < input.reported_earnings.val ∧
    input.leasehold_appreciation_credited_to_income.val *
        out.total_appraisal_consistent_overstatement.den.val <
      out.total_appraisal_consistent_overstatement.num.val := by
  rcases hspec with ⟨_, hyr, _, _, _, _, _, _, hcorr, _,
    ⟨hom_d, _, hom_x⟩, ⟨hae_d, _, hae_x⟩, ⟨hto_d, _, hto_x⟩,
    _, _, _, _, _, _, _, hrev, _, _, _⟩
  have hom_pos : 0 < input.appraised_leasehold_value.val -
      input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val := by omega
  have hom_num_pos : 0 < out.omitted_appraisal_amortization.num.val := by
    have hpos : 0 < (input.appraised_leasehold_value.val -
        input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val) *
        out.omitted_appraisal_amortization.den.val := Nat.mul_pos hom_pos hom_d
    nlinarith only [hom_x, hpos, hyr]
  have hyr_z : (0 : ℤ) < (input.remaining_lease_years.val : ℤ) := by omega
  have hae_lt :
      out.appraisal_amortized_earnings.num.val <
        out.cost_basis_corrected_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) := by
    have hpos : (0 : ℤ) <
        ((input.appraised_leasehold_value.val -
          input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val : ℕ) : ℤ) *
        (out.appraisal_amortized_earnings.den.val : ℤ) := by positivity
    nlinarith only [hae_x, hyr_z, hpos]
  have hto_gt :
      input.leasehold_appreciation_credited_to_income.val *
          out.total_appraisal_consistent_overstatement.den.val <
        out.total_appraisal_consistent_overstatement.num.val := by
    have hpos : 0 < (input.appraised_leasehold_value.val -
        input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val) *
        out.total_appraisal_consistent_overstatement.den.val := Nat.mul_pos hom_pos hto_d
    nlinarith only [hto_x, hpos, hyr]
  exact ⟨hrev.mpr ⟨hpad, hunder⟩, hom_num_pos, hae_lt, by omega, hto_gt⟩

/-- Theorem 4: Leasehold appreciation padding invariance law.
    Raising `reported_earnings` and `leasehold_appreciation_credited_to_income`
    by the same `+delta` (holding shares, historical cost, appraised value,
    prior bookings, actual amortization, and remaining life unchanged) leaves
    `cost_basis_corrected_earnings`, `cost_basis_eps`, `pre_dividend_cost_basis_eps`,
    `omitted_appraisal_amortization`, `appraisal_amortized_earnings`, and
    `appraisal_amortized_eps` identically invariant, while raising
    `total_appraisal_consistent_overstatement` by `+delta` and reducing
    `unbooked_appraisal_balance` by `delta`. -/
theorem leasehold_appreciation_padding_invariance_law
    (i1 i2 : KernelLeaseholdAppreciationInput)
    (o1 o2 : KernelLeaseholdAppreciationAudit)
    (h1 : LeaseholdAppreciationAuditSpec i1 o1)
    (h2 : LeaseholdAppreciationAuditSpec i2 o2)
    (delta : ℕ)
    (hosh : i2.opening_common_shares = i1.opening_common_shares)
    (hdsh : i2.stock_dividend_shares = i1.stock_dividend_shares)
    (hcost : i2.historical_leasehold_cost = i1.historical_leasehold_cost)
    (happ : i2.appraised_leasehold_value = i1.appraised_leasehold_value)
    (hprior : i2.prior_booked_appreciation = i1.prior_booked_appreciation)
    (hamort : i2.actual_leasehold_amortization_charged = i1.actual_leasehold_amortization_charged)
    (hyr : i2.remaining_lease_years = i1.remaining_lease_years)
    (hrep : i2.reported_earnings.val = i1.reported_earnings.val + (delta : ℤ))
    (hinc : i2.leasehold_appreciation_credited_to_income.val =
      i1.leasehold_appreciation_credited_to_income.val + delta) :
    o2.cost_basis_corrected_earnings = o1.cost_basis_corrected_earnings ∧
    o2.cost_basis_eps = o1.cost_basis_eps ∧
    o2.pre_dividend_cost_basis_eps = o1.pre_dividend_cost_basis_eps ∧
    o2.omitted_appraisal_amortization = o1.omitted_appraisal_amortization ∧
    o2.appraisal_amortized_earnings = o1.appraisal_amortized_earnings ∧
    o2.appraisal_amortized_eps = o1.appraisal_amortized_eps ∧
    o2.unbooked_appraisal_balance.val + delta = o1.unbooked_appraisal_balance.val ∧
    o2.total_appraisal_consistent_overstatement.num.val *
        o1.total_appraisal_consistent_overstatement.den.val =
      (o1.total_appraisal_consistent_overstatement.num.val +
        delta * o1.total_appraisal_consistent_overstatement.den.val) *
        o2.total_appraisal_consistent_overstatement.den.val := by
  rcases h1 with ⟨hsh1, hyr1, _, hbook1, hend1, _, hunb1, _, hcorr1, _,
    ⟨hom1_d, hom1_c, hom1_x⟩, ⟨hae1_d, hae1_c, hae1_x⟩, ⟨hto1_d, _, hto1_x⟩,
    _, ⟨hce1_d, hce1_c, hce1_x⟩, ⟨hpe1_d, hpe1_c, hpe1_x⟩,
    ⟨haeps1_d, haeps1_c, haeps1_x⟩, _, _, _, _, _, _, _⟩
  rcases h2 with ⟨_, _, _, hbook2, hend2, _, hunb2, _, hcorr2, _,
    ⟨hom2_d, hom2_c, hom2_x⟩, ⟨hae2_d, hae2_c, hae2_x⟩, ⟨hto2_d, _, hto2_x⟩,
    _, ⟨hce2_d, hce2_c, hce2_x⟩, ⟨hpe2_d, hpe2_c, hpe2_x⟩,
    ⟨haeps2_d, haeps2_c, haeps2_x⟩, _, _, _, _, _, _, _⟩
  have hcorr_eq : o2.cost_basis_corrected_earnings.val = o1.cost_basis_corrected_earnings.val := by
    omega
  have hend_eq : o2.ending_common_shares.val = o1.ending_common_shares.val := by
    rw [hend2, hend1, hosh, hdsh]
  have hyr_z_ne : (i1.remaining_lease_years.val : ℤ) ≠ 0 := by omega
  have hend_z_ne : (o1.ending_common_shares.val : ℤ) ≠ 0 := by omega
  have hsh_z_ne : (i1.opening_common_shares.val : ℤ) ≠ 0 := by omega
  have hce_eq : o2.cost_basis_eps = o1.cost_basis_eps := by
    apply laa_coprime_rat_i128_eq _ _ hce2_d hce1_d hce2_c hce1_c
    rw [hend_eq, hcorr_eq] at hce2_x
    apply mul_right_cancel₀ hend_z_ne
    calc
      o2.cost_basis_eps.num.val * (o1.cost_basis_eps.den.val : ℤ) * (o1.ending_common_shares.val : ℤ)
        = (o2.cost_basis_eps.num.val * (o1.ending_common_shares.val : ℤ)) * (o1.cost_basis_eps.den.val : ℤ) := by ring
      _ = (o1.cost_basis_eps.num.val * (o1.ending_common_shares.val : ℤ)) * (o2.cost_basis_eps.den.val : ℤ) := by
          rw [hce2_x, hce1_x]; ring
      _ = o1.cost_basis_eps.num.val * (o2.cost_basis_eps.den.val : ℤ) * (o1.ending_common_shares.val : ℤ) := by ring
  have hpe_eq : o2.pre_dividend_cost_basis_eps = o1.pre_dividend_cost_basis_eps := by
    apply laa_coprime_rat_i128_eq _ _ hpe2_d hpe1_d hpe2_c hpe1_c
    rw [hosh, hcorr_eq] at hpe2_x
    apply mul_right_cancel₀ hsh_z_ne
    calc
      o2.pre_dividend_cost_basis_eps.num.val * (o1.pre_dividend_cost_basis_eps.den.val : ℤ) *
          (i1.opening_common_shares.val : ℤ)
        = (o2.pre_dividend_cost_basis_eps.num.val * (i1.opening_common_shares.val : ℤ)) *
            (o1.pre_dividend_cost_basis_eps.den.val : ℤ) := by ring
      _ = (o1.pre_dividend_cost_basis_eps.num.val * (i1.opening_common_shares.val : ℤ)) *
            (o2.pre_dividend_cost_basis_eps.den.val : ℤ) := by rw [hpe2_x, hpe1_x]; ring
      _ = o1.pre_dividend_cost_basis_eps.num.val * (o2.pre_dividend_cost_basis_eps.den.val : ℤ) *
            (i1.opening_common_shares.val : ℤ) := by ring
  have hom_eq : o2.omitted_appraisal_amortization = o1.omitted_appraisal_amortization := by
    apply laa_coprime_rat_u128_eq _ _ hom2_d hom1_d hom2_c hom1_c
    rw [happ, hamort, hyr] at hom2_x
    apply Nat.eq_of_mul_eq_mul_right hyr1
    calc
      o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val *
          i1.remaining_lease_years.val
        = (o2.omitted_appraisal_amortization.num.val * i1.remaining_lease_years.val) *
            o1.omitted_appraisal_amortization.den.val := by ring
      _ = (o1.omitted_appraisal_amortization.num.val * i1.remaining_lease_years.val) *
            o2.omitted_appraisal_amortization.den.val := by rw [hom2_x, hom1_x]; ring
      _ = o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val *
            i1.remaining_lease_years.val := by ring
  have hae_eq : o2.appraisal_amortized_earnings = o1.appraisal_amortized_earnings := by
    apply laa_coprime_rat_i128_eq _ _ hae2_d hae1_d hae2_c hae1_c
    rw [happ, hamort, hyr, hcorr_eq] at hae2_x
    apply mul_right_cancel₀ hyr_z_ne
    calc
      o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ) *
          (i1.remaining_lease_years.val : ℤ)
        = (o2.appraisal_amortized_earnings.num.val * (i1.remaining_lease_years.val : ℤ)) *
            (o1.appraisal_amortized_earnings.den.val : ℤ) := by ring
      _ = (o1.appraisal_amortized_earnings.num.val * (i1.remaining_lease_years.val : ℤ)) *
            (o2.appraisal_amortized_earnings.den.val : ℤ) := by rw [hae2_x, hae1_x]; ring
      _ = o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ) *
            (i1.remaining_lease_years.val : ℤ) := by ring
  have haeps_eq : o2.appraisal_amortized_eps = o1.appraisal_amortized_eps := by
    apply laa_coprime_rat_i128_eq _ _ haeps2_d haeps1_d haeps2_c haeps1_c
    rw [happ, hamort, hyr, hend_eq, hcorr_eq] at haeps2_x
    have hprod_ne : (o1.ending_common_shares.val : ℤ) * (i1.remaining_lease_years.val : ℤ) ≠ 0 :=
      mul_ne_zero hend_z_ne hyr_z_ne
    apply mul_right_cancel₀ hprod_ne
    calc
      o2.appraisal_amortized_eps.num.val * (o1.appraisal_amortized_eps.den.val : ℤ) *
          ((o1.ending_common_shares.val : ℤ) * (i1.remaining_lease_years.val : ℤ))
        = (o2.appraisal_amortized_eps.num.val *
            ((o1.ending_common_shares.val : ℤ) * (i1.remaining_lease_years.val : ℤ))) *
            (o1.appraisal_amortized_eps.den.val : ℤ) := by ring
      _ = (o1.appraisal_amortized_eps.num.val *
            ((o1.ending_common_shares.val : ℤ) * (i1.remaining_lease_years.val : ℤ))) *
            (o2.appraisal_amortized_eps.den.val : ℤ) := by rw [haeps2_x, haeps1_x]; ring
      _ = o1.appraisal_amortized_eps.num.val * (o2.appraisal_amortized_eps.den.val : ℤ) *
            ((o1.ending_common_shares.val : ℤ) * (i1.remaining_lease_years.val : ℤ)) := by ring
  have hto_delta :
      o2.total_appraisal_consistent_overstatement.num.val *
          o1.total_appraisal_consistent_overstatement.den.val =
        (o1.total_appraisal_consistent_overstatement.num.val +
          delta * o1.total_appraisal_consistent_overstatement.den.val) *
          o2.total_appraisal_consistent_overstatement.den.val := by
    rw [happ, hamort, hyr, hinc] at hto2_x
    apply Nat.eq_of_mul_eq_mul_right hyr1
    calc
      o2.total_appraisal_consistent_overstatement.num.val *
          o1.total_appraisal_consistent_overstatement.den.val * i1.remaining_lease_years.val
        = (o2.total_appraisal_consistent_overstatement.num.val * i1.remaining_lease_years.val) *
            o1.total_appraisal_consistent_overstatement.den.val := by ring
      _ = (o1.total_appraisal_consistent_overstatement.num.val * i1.remaining_lease_years.val +
            delta * o1.total_appraisal_consistent_overstatement.den.val * i1.remaining_lease_years.val) *
            o2.total_appraisal_consistent_overstatement.den.val := by
          rw [hto2_x, hto1_x]; ring
      _ = (o1.total_appraisal_consistent_overstatement.num.val +
            delta * o1.total_appraisal_consistent_overstatement.den.val) *
            o2.total_appraisal_consistent_overstatement.den.val * i1.remaining_lease_years.val := by
          ring
  have hunb_delta : o2.unbooked_appraisal_balance.val + delta = o1.unbooked_appraisal_balance.val := by
    rw [happ, hcost, hprior, hinc] at hunb2 hbook2
    clear * - hunb1 hunb2 hbook2
    omega
  exact ⟨by clear * - hcorr_eq; scalar_tac, hce_eq, hpe_eq, hom_eq, hae_eq, haeps_eq,
    hunb_delta, hto_delta⟩

/-- Theorem 5: Zero-cost full-amortization omission law (United Cigar Stores'
    actual near-zero-cost books, Ch. 33, p. 440).
    When `actual_leasehold_amortization_charged = 0`, `omitted_appraisal_amortization`
    equals `required_appraisal_amortization` (`appraised_leasehold_value / remaining_lease_years`)
    identically, and `appraisal_amortized_earnings` deducts the full annual
    appraisal amortization from `cost_basis_corrected_earnings`. -/
theorem leasehold_appreciation_zero_cost_full_amortization_omission_law
    (input : KernelLeaseholdAppreciationInput)
    (out : KernelLeaseholdAppreciationAudit)
    (hspec : LeaseholdAppreciationAuditSpec input out)
    (hamort0 : input.actual_leasehold_amortization_charged.val = 0) :
    out.omitted_appraisal_amortization = out.required_appraisal_amortization ∧
    out.appraisal_amortized_earnings.num.val * (input.remaining_lease_years.val : ℤ) =
      (out.cost_basis_corrected_earnings.val * (input.remaining_lease_years.val : ℤ) -
        (input.appraised_leasehold_value.val : ℤ)) *
      (out.appraisal_amortized_earnings.den.val : ℤ) := by
  rcases hspec with ⟨_, hyr, _, _, _, _, _, _, _,
    ⟨hreq_d, hreq_c, hreq_x⟩, ⟨hom_d, hom_c, hom_x⟩, ⟨_, _, hae_x⟩,
    _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [hamort0, Nat.zero_mul, Nat.sub_zero] at hom_x hae_x
  have hom_eq : out.omitted_appraisal_amortization = out.required_appraisal_amortization := by
    apply laa_coprime_rat_u128_eq _ _ hom_d hreq_d hom_c hreq_c
    apply Nat.eq_of_mul_eq_mul_right hyr
    calc
      out.omitted_appraisal_amortization.num.val * out.required_appraisal_amortization.den.val *
          input.remaining_lease_years.val
        = (out.omitted_appraisal_amortization.num.val * input.remaining_lease_years.val) *
            out.required_appraisal_amortization.den.val := by ring
      _ = (out.required_appraisal_amortization.num.val * input.remaining_lease_years.val) *
            out.omitted_appraisal_amortization.den.val := by rw [hom_x, hreq_x]; ring
      _ = out.required_appraisal_amortization.num.val * out.omitted_appraisal_amortization.den.val *
            input.remaining_lease_years.val := by ring
  exact ⟨hom_eq, hae_x⟩

/-- Theorem 6: Masked operating-loss ladder law.
    1. A masked cost-basis loss always implies a masked appraisal-basis loss.
    2. A masked cost-basis loss implies `reported_earnings < leasehold_appreciation_credited_to_income`.
    3. A masked appraisal-basis loss implies `reported_earnings < total_appraisal_consistent_overstatement`. -/
theorem leasehold_appreciation_masked_loss_ladder_law
    (input : KernelLeaseholdAppreciationInput)
    (out : KernelLeaseholdAppreciationAudit)
    (hspec : LeaseholdAppreciationAuditSpec input out) :
    (out.masked_cost_basis_loss = true →
      out.masked_appraisal_basis_loss = true ∧
      input.reported_earnings.val < (input.leasehold_appreciation_credited_to_income.val : ℤ)) ∧
    (out.masked_appraisal_basis_loss = true →
      input.reported_earnings.val * (out.total_appraisal_consistent_overstatement.den.val : ℤ) <
        (out.total_appraisal_consistent_overstatement.num.val : ℤ)) := by
  have hcons := leasehold_appreciation_three_tier_ladder_conservation input out hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, hcorr, _, _, ⟨hae_d, _, _⟩, ⟨hto_d, _, _⟩,
    _, _, _, _, _, _, _, _, _, hmc, hma⟩
  rcases hcons with ⟨_, _, _, hbridge2, htier3_le, _, _, _⟩
  constructor
  · intro hmc_t
    rcases hmc.mp hmc_t with ⟨hrep_nn, hcorr_neg⟩
    have hae_neg : out.appraisal_amortized_earnings.num.val < 0 := by
      have : out.cost_basis_corrected_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) < 0 := by
        nlinarith only [hcorr_neg, hae_d]
      omega
    exact ⟨hma.mpr ⟨hrep_nn, hae_neg⟩, by omega⟩
  · intro hma_t
    rcases hma.mp hma_t with ⟨_, hae_neg⟩
    have hprod_neg : out.appraisal_amortized_earnings.num.val *
        (out.total_appraisal_consistent_overstatement.den.val : ℤ) < 0 := by
      nlinarith only [hae_neg, hto_d]
    have hden_pos : (0 : ℤ) < (out.appraisal_amortized_earnings.den.val : ℤ) := by omega
    nlinarith only [hbridge2, hprod_neg, hden_pos]

/-- Theorem 7: Exact stock-dividend absorption and clean cost-accounting identities.
    1. When `stock_dividend_par_capitalized = leasehold_appreciation_credited_to_income`,
       `appraisal_absorption_discrepancy = 0` and `unexplained_stock_dividend_gap_detected = false`.
    2. When `leasehold_appreciation_credited_to_income = 0` and
       `appraised_leasehold_value ≤ actual_leasehold_amortization_charged * remaining_lease_years`,
       all three earnings tiers and ending-share EPS tiers collapse identically,
       `total_appraisal_consistent_overstatement = 0`, and all distortion and
       masked-loss flags are `false`. -/
theorem leasehold_appreciation_exact_absorption_and_clean_cost_identities
    (input : KernelLeaseholdAppreciationInput)
    (out : KernelLeaseholdAppreciationAudit)
    (hspec : LeaseholdAppreciationAuditSpec input out) :
    (input.stock_dividend_par_capitalized.val =
        input.leasehold_appreciation_credited_to_income.val →
      out.appraisal_absorption_discrepancy.val = 0 ∧
      out.unexplained_stock_dividend_gap_detected = false) ∧
    (input.leasehold_appreciation_credited_to_income.val = 0 →
      input.appraised_leasehold_value.val ≤
        input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val →
      out.cost_basis_corrected_earnings = input.reported_earnings ∧
      out.omitted_appraisal_amortization.num.val = 0 ∧
      out.total_appraisal_consistent_overstatement.num.val = 0 ∧
      out.appraisal_amortized_earnings.num.val =
        input.reported_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) ∧
      out.appraisal_amortized_eps = out.reported_eps ∧
      out.cost_basis_eps = out.reported_eps ∧
      out.leasehold_appreciation_padded = false ∧
      out.appraisal_amortization_undercharged = false ∧
      out.reverse_sign_paradox_active = false ∧
      out.masked_cost_basis_loss = false ∧
      out.masked_appraisal_basis_loss = false) := by
  rcases hspec with ⟨hsh, hyr, _, _, hend, _, _, hdisc, hcorr, _,
    ⟨hom_d, _, hom_x⟩, ⟨hae_d, _, hae_x⟩, ⟨hto_d, _, hto_x⟩,
    ⟨hre_d, hre_c, hre_x⟩, ⟨hce_d, hce_c, hce_x⟩, _, ⟨haeps_d, haeps_c, haeps_x⟩, _,
    hpad, hunder, hrev, hgap, hmc, hma⟩
  constructor
  · intro heq
    have hgap_f : out.unexplained_stock_dividend_gap_detected = false := by
      cases h : out.unexplained_stock_dividend_gap_detected
      · rfl
      · exact False.elim ((hgap.mp h) heq)
    exact ⟨by omega, hgap_f⟩
  · intro hinc0 hfull_amort
    have hom0 : input.appraised_leasehold_value.val -
        input.actual_leasehold_amortization_charged.val * input.remaining_lease_years.val = 0 := by
      omega
    have hcorr_eq : out.cost_basis_corrected_earnings.val = input.reported_earnings.val := by omega
    rw [hom0, Nat.zero_mul] at hom_x
    have hom_num0 : out.omitted_appraisal_amortization.num.val = 0 := by
      nlinarith only [hom_x, hyr]
    rw [hinc0, hom0, Nat.zero_mul, Nat.add_zero, Nat.zero_mul] at hto_x
    have hto_num0 : out.total_appraisal_consistent_overstatement.num.val = 0 := by
      nlinarith only [hto_x, hyr]
    rw [hom0] at hae_x haeps_x
    have hyr_z_ne : (input.remaining_lease_years.val : ℤ) ≠ 0 := by omega
    have hend_z_ne : (out.ending_common_shares.val : ℤ) ≠ 0 := by omega
    have hae_num_eq : out.appraisal_amortized_earnings.num.val =
        input.reported_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) := by
      apply mul_right_cancel₀ hyr_z_ne
      calc
        out.appraisal_amortized_earnings.num.val * (input.remaining_lease_years.val : ℤ)
          = (out.cost_basis_corrected_earnings.val * (input.remaining_lease_years.val : ℤ) - 0) *
              (out.appraisal_amortized_earnings.den.val : ℤ) := hae_x
        _ = input.reported_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) *
              (input.remaining_lease_years.val : ℤ) := by rw [hcorr_eq]; ring
    have hce_eq : out.cost_basis_eps = out.reported_eps := by
      apply laa_coprime_rat_i128_eq _ _ hce_d hre_d hce_c hre_c
      apply mul_right_cancel₀ hend_z_ne
      calc
        out.cost_basis_eps.num.val * (out.reported_eps.den.val : ℤ) * (out.ending_common_shares.val : ℤ)
          = (out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ)) * (out.reported_eps.den.val : ℤ) := by ring
        _ = (out.reported_eps.num.val * (out.ending_common_shares.val : ℤ)) * (out.cost_basis_eps.den.val : ℤ) := by
            rw [hce_x, hre_x, hcorr_eq]; ring
        _ = out.reported_eps.num.val * (out.cost_basis_eps.den.val : ℤ) * (out.ending_common_shares.val : ℤ) := by ring
    have haeps_eq : out.appraisal_amortized_eps = out.reported_eps := by
      apply laa_coprime_rat_i128_eq _ _ haeps_d hre_d haeps_c hre_c
      have hprod_ne : (out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ) ≠ 0 :=
        mul_ne_zero hend_z_ne hyr_z_ne
      apply mul_right_cancel₀ hprod_ne
      calc
        out.appraisal_amortized_eps.num.val * (out.reported_eps.den.val : ℤ) *
            ((out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ))
          = (out.appraisal_amortized_eps.num.val *
              ((out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ))) *
              (out.reported_eps.den.val : ℤ) := by ring
        _ = (out.reported_eps.num.val * (out.ending_common_shares.val : ℤ)) *
              ((out.appraisal_amortized_eps.den.val : ℤ) * (input.remaining_lease_years.val : ℤ)) := by
            rw [haeps_x, hre_x, hcorr_eq]; ring
        _ = out.reported_eps.num.val * (out.appraisal_amortized_eps.den.val : ℤ) *
              ((out.ending_common_shares.val : ℤ) * (input.remaining_lease_years.val : ℤ)) := by ring
    have hpad_f : out.leasehold_appreciation_padded = false := by
      cases h : out.leasehold_appreciation_padded
      · rfl
      · have := hpad.mp h; omega
    have hunder_f : out.appraisal_amortization_undercharged = false := by
      cases h : out.appraisal_amortization_undercharged
      · rfl
      · have := hunder.mp h; omega
    have hrev_f : out.reverse_sign_paradox_active = false := by
      cases h : out.reverse_sign_paradox_active
      · rfl
      · have := (hrev.mp h).1; omega
    have hmc_f : out.masked_cost_basis_loss = false := by
      cases h : out.masked_cost_basis_loss
      · rfl
      · rcases hmc.mp h with ⟨h1, h2⟩; omega
    have hma_f : out.masked_appraisal_basis_loss = false := by
      cases h : out.masked_appraisal_basis_loss
      · rfl
      · rcases hma.mp h with ⟨h1, h2⟩
        have : 0 ≤ input.reported_earnings.val * (out.appraisal_amortized_earnings.den.val : ℤ) := by
          positivity
        omega
    exact ⟨by clear * - hcorr_eq; scalar_tac, hom_num0, hto_num0, hae_num_eq, haeps_eq, hce_eq,
      hpad_f, hunder_f, hrev_f, hmc_f, hma_f⟩

/-- Theorem 8: Appraisal-value, lease-life, and stock-dividend dilution monotonicity.
    1. Raising `appraised_leasehold_value` (with earnings, credited appreciation,
       actual amortization, and remaining lease life fixed) raises
       `omitted_appraisal_amortization` and `total_appraisal_consistent_overstatement`
       and lowers `appraisal_amortized_earnings`.
    2. Shortening `remaining_lease_years` (`T2 ≤ T1`, approaching expiration)
       raises `required_appraisal_amortization` and `omitted_appraisal_amortization`
       and lowers `appraisal_amortized_earnings`.
    3. Issuing `stock_dividend_shares` compresses positive cost-basis EPS according
       to the exact ownership-dilution identity
       `cost_basis_eps * ending_common_shares = pre_dividend_cost_basis_eps * opening_common_shares`. -/
theorem leasehold_appreciation_appraisal_life_and_dilution_monotonicity :
    (∀ i1 i2 o1 o2,
      LeaseholdAppreciationAuditSpec i1 o1 →
      LeaseholdAppreciationAuditSpec i2 o2 →
      i2.reported_earnings = i1.reported_earnings →
      i2.leasehold_appreciation_credited_to_income = i1.leasehold_appreciation_credited_to_income →
      i2.actual_leasehold_amortization_charged = i1.actual_leasehold_amortization_charged →
      i2.remaining_lease_years = i1.remaining_lease_years →
      i1.appraised_leasehold_value.val ≤ i2.appraised_leasehold_value.val →
      o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val ≤
        o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val ∧
      o1.total_appraisal_consistent_overstatement.num.val *
          o2.total_appraisal_consistent_overstatement.den.val ≤
        o2.total_appraisal_consistent_overstatement.num.val *
          o1.total_appraisal_consistent_overstatement.den.val ∧
      o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ) ≤
        o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ)) ∧
    (∀ i1 i2 o1 o2,
      LeaseholdAppreciationAuditSpec i1 o1 →
      LeaseholdAppreciationAuditSpec i2 o2 →
      i2.reported_earnings = i1.reported_earnings →
      i2.leasehold_appreciation_credited_to_income = i1.leasehold_appreciation_credited_to_income →
      i2.appraised_leasehold_value = i1.appraised_leasehold_value →
      i2.actual_leasehold_amortization_charged = i1.actual_leasehold_amortization_charged →
      i2.remaining_lease_years.val ≤ i1.remaining_lease_years.val →
      o1.required_appraisal_amortization.num.val * o2.required_appraisal_amortization.den.val ≤
        o2.required_appraisal_amortization.num.val * o1.required_appraisal_amortization.den.val ∧
      o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val ≤
        o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val ∧
      o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ) ≤
        o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ)) ∧
    (∀ input out,
      LeaseholdAppreciationAuditSpec input out →
      out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ) *
          (out.pre_dividend_cost_basis_eps.den.val : ℤ) =
        out.pre_dividend_cost_basis_eps.num.val * (input.opening_common_shares.val : ℤ) *
          (out.cost_basis_eps.den.val : ℤ) ∧
      (0 ≤ out.cost_basis_corrected_earnings.val →
        out.cost_basis_eps.num.val * (out.pre_dividend_cost_basis_eps.den.val : ℤ) ≤
          out.pre_dividend_cost_basis_eps.num.val * (out.cost_basis_eps.den.val : ℤ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i1 i2 o1 o2 h1 h2 hrep hinc hamort hyr happ_le
    rcases h1 with ⟨_, hyr1, _, _, _, _, _, _, hcorr1, _,
      ⟨hom1_d, _, hom1_x⟩, ⟨hae1_d, _, hae1_x⟩, ⟨hto1_d, _, hto1_x⟩, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h2 with ⟨_, _, _, _, _, _, _, _, hcorr2, _,
      ⟨hom2_d, _, hom2_x⟩, ⟨hae2_d, _, hae2_x⟩, ⟨hto2_d, _, hto2_x⟩, _, _, _, _, _, _, _, _, _, _, _⟩
    rw [hrep, hinc] at hcorr2
    rw [hamort, hyr] at hom2_x hae2_x hto2_x
    rw [hinc] at hto2_x
    have hcorr_eq : o2.cost_basis_corrected_earnings.val = o1.cost_basis_corrected_earnings.val := by
      omega
    have hom_le : i1.appraised_leasehold_value.val -
        i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val ≤
        i2.appraised_leasehold_value.val -
        i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val := by omega
    have h1_res : o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val ≤
        o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val := by
      have hmul : (o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val) *
          i1.remaining_lease_years.val ≤
          (o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val) *
          i1.remaining_lease_years.val := by
        calc
          o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val *
              i1.remaining_lease_years.val
            = (o1.omitted_appraisal_amortization.num.val * i1.remaining_lease_years.val) *
                o2.omitted_appraisal_amortization.den.val := by ring
          _ ≤ (o2.omitted_appraisal_amortization.num.val * i1.remaining_lease_years.val) *
                o1.omitted_appraisal_amortization.den.val := by
              rw [hom1_x, hom2_x]
              have hmul1 :
                  (i1.appraised_leasehold_value.val -
                    i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) *
                  (o1.omitted_appraisal_amortization.den.val * o2.omitted_appraisal_amortization.den.val) ≤
                  (i2.appraised_leasehold_value.val -
                    i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) *
                  (o1.omitted_appraisal_amortization.den.val * o2.omitted_appraisal_amortization.den.val) :=
                Nat.mul_le_mul_right _ hom_le
              calc
                (i1.appraised_leasehold_value.val -
                  i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) *
                  o1.omitted_appraisal_amortization.den.val * o2.omitted_appraisal_amortization.den.val
                  = (i1.appraised_leasehold_value.val -
                      i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) *
                    (o1.omitted_appraisal_amortization.den.val * o2.omitted_appraisal_amortization.den.val) := by ring
                _ ≤ (i2.appraised_leasehold_value.val -
                      i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) *
                    (o1.omitted_appraisal_amortization.den.val * o2.omitted_appraisal_amortization.den.val) := hmul1
                _ = (i2.appraised_leasehold_value.val -
                      i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) *
                    o2.omitted_appraisal_amortization.den.val * o1.omitted_appraisal_amortization.den.val := by ring
          _ = o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val *
                i1.remaining_lease_years.val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hyr1
    have h2_res :
        o1.total_appraisal_consistent_overstatement.num.val *
            o2.total_appraisal_consistent_overstatement.den.val ≤
          o2.total_appraisal_consistent_overstatement.num.val *
            o1.total_appraisal_consistent_overstatement.den.val := by
      have hmul :
          (o1.total_appraisal_consistent_overstatement.num.val *
            o2.total_appraisal_consistent_overstatement.den.val) * i1.remaining_lease_years.val ≤
          (o2.total_appraisal_consistent_overstatement.num.val *
            o1.total_appraisal_consistent_overstatement.den.val) * i1.remaining_lease_years.val := by
        calc
          o1.total_appraisal_consistent_overstatement.num.val *
              o2.total_appraisal_consistent_overstatement.den.val * i1.remaining_lease_years.val
            = (o1.total_appraisal_consistent_overstatement.num.val * i1.remaining_lease_years.val) *
                o2.total_appraisal_consistent_overstatement.den.val := by ring
          _ ≤ (o2.total_appraisal_consistent_overstatement.num.val * i1.remaining_lease_years.val) *
                o1.total_appraisal_consistent_overstatement.den.val := by
              rw [hto1_x, hto2_x]
              have hsum_le :
                  i1.leasehold_appreciation_credited_to_income.val * i1.remaining_lease_years.val +
                    (i1.appraised_leasehold_value.val -
                      i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) ≤
                  i1.leasehold_appreciation_credited_to_income.val * i1.remaining_lease_years.val +
                    (i2.appraised_leasehold_value.val -
                      i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) := by
                omega
              have hmul2 := Nat.mul_le_mul_right
                (o1.total_appraisal_consistent_overstatement.den.val *
                  o2.total_appraisal_consistent_overstatement.den.val) hsum_le
              calc
                (i1.leasehold_appreciation_credited_to_income.val * i1.remaining_lease_years.val +
                    (i1.appraised_leasehold_value.val -
                      i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val)) *
                  o1.total_appraisal_consistent_overstatement.den.val *
                  o2.total_appraisal_consistent_overstatement.den.val
                  = (i1.leasehold_appreciation_credited_to_income.val * i1.remaining_lease_years.val +
                      (i1.appraised_leasehold_value.val -
                        i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val)) *
                    (o1.total_appraisal_consistent_overstatement.den.val *
                      o2.total_appraisal_consistent_overstatement.den.val) := by ring
                _ ≤ (i1.leasehold_appreciation_credited_to_income.val * i1.remaining_lease_years.val +
                      (i2.appraised_leasehold_value.val -
                        i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val)) *
                    (o1.total_appraisal_consistent_overstatement.den.val *
                      o2.total_appraisal_consistent_overstatement.den.val) := hmul2
                _ = (i1.leasehold_appreciation_credited_to_income.val * i1.remaining_lease_years.val +
                      (i2.appraised_leasehold_value.val -
                        i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val)) *
                    o2.total_appraisal_consistent_overstatement.den.val *
                    o1.total_appraisal_consistent_overstatement.den.val := by ring
          _ = o2.total_appraisal_consistent_overstatement.num.val *
                o1.total_appraisal_consistent_overstatement.den.val * i1.remaining_lease_years.val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hyr1
    have h3_res :
        o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ) ≤
          o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ) := by
      have hyr_z : (0 : ℤ) < (i1.remaining_lease_years.val : ℤ) := by omega
      have hdiff :
          (o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ) -
            o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ)) *
            (i1.remaining_lease_years.val : ℤ) =
          (((i2.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) -
            ((i1.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ)) *
            ((o1.appraisal_amortized_earnings.den.val : ℤ) * (o2.appraisal_amortized_earnings.den.val : ℤ)) := by
        calc
          (o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ) -
            o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ)) *
            (i1.remaining_lease_years.val : ℤ)
            = (o1.appraisal_amortized_earnings.num.val * (i1.remaining_lease_years.val : ℤ)) *
                (o2.appraisal_amortized_earnings.den.val : ℤ) -
              (o2.appraisal_amortized_earnings.num.val * (i1.remaining_lease_years.val : ℤ)) *
                (o1.appraisal_amortized_earnings.den.val : ℤ) := by ring
          _ = (((i2.appraised_leasehold_value.val -
                i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) -
              ((i1.appraised_leasehold_value.val -
                i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ)) *
              ((o1.appraisal_amortized_earnings.den.val : ℤ) * (o2.appraisal_amortized_earnings.den.val : ℤ)) := by
            rw [hae1_x, hae2_x, hcorr_eq]; ring
      have hnn : (0 : ℤ) ≤
          (((i2.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) -
            ((i1.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ)) *
            ((o1.appraisal_amortized_earnings.den.val : ℤ) * (o2.appraisal_amortized_earnings.den.val : ℤ)) := by
        have hsub_z :
            ((i1.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) ≤
            ((i2.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) := by
          exact_mod_cast hom_le
        have hden_nn : (0 : ℤ) ≤ (o1.appraisal_amortized_earnings.den.val : ℤ) *
            (o2.appraisal_amortized_earnings.den.val : ℤ) := by positivity
        nlinarith only [hsub_z, hden_nn]
      nlinarith only [hdiff, hyr_z, hnn]
    exact ⟨h1_res, h2_res, h3_res⟩
  · intro i1 i2 o1 o2 h1 h2 hrep hinc happ hamort hyr_le
    rcases h1 with ⟨_, hyr1, _, _, _, _, _, _, hcorr1, ⟨hreq1_d, _, hreq1_x⟩,
      ⟨hom1_d, _, hom1_x⟩, ⟨hae1_d, _, hae1_x⟩, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h2 with ⟨_, hyr2, _, _, _, _, _, _, hcorr2, ⟨hreq2_d, _, hreq2_x⟩,
      ⟨hom2_d, _, hom2_x⟩, ⟨hae2_d, _, hae2_x⟩, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rw [hrep, hinc] at hcorr2
    rw [happ] at hreq2_x hom2_x hae2_x
    rw [hamort] at hom2_x hae2_x
    have hcorr_eq : o2.cost_basis_corrected_earnings.val = o1.cost_basis_corrected_earnings.val := by
      omega
    have hprod_pos : 0 < i1.remaining_lease_years.val * i2.remaining_lease_years.val :=
      Nat.mul_pos hyr1 hyr2
    have hreq_mono :
        o1.required_appraisal_amortization.num.val * o2.required_appraisal_amortization.den.val ≤
          o2.required_appraisal_amortization.num.val * o1.required_appraisal_amortization.den.val := by
      have hmul :
          (o1.required_appraisal_amortization.num.val * o2.required_appraisal_amortization.den.val) *
            (i1.remaining_lease_years.val * i2.remaining_lease_years.val) ≤
          (o2.required_appraisal_amortization.num.val * o1.required_appraisal_amortization.den.val) *
            (i1.remaining_lease_years.val * i2.remaining_lease_years.val) := by
        calc
          o1.required_appraisal_amortization.num.val * o2.required_appraisal_amortization.den.val *
              (i1.remaining_lease_years.val * i2.remaining_lease_years.val)
            = (o1.required_appraisal_amortization.num.val * i1.remaining_lease_years.val) *
                (o2.required_appraisal_amortization.den.val * i2.remaining_lease_years.val) := by ring
          _ ≤ (o2.required_appraisal_amortization.num.val * i2.remaining_lease_years.val) *
                (o1.required_appraisal_amortization.den.val * i1.remaining_lease_years.val) := by
              rw [hreq1_x, hreq2_x]
              have hden_p : 0 ≤ i1.appraised_leasehold_value.val *
                  (o1.required_appraisal_amortization.den.val * o2.required_appraisal_amortization.den.val) :=
                Nat.zero_le _
              nlinarith only [hyr_le, hden_p]
          _ = o2.required_appraisal_amortization.num.val * o1.required_appraisal_amortization.den.val *
                (i1.remaining_lease_years.val * i2.remaining_lease_years.val) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hprod_pos
    have hcross_om :
        (i1.appraised_leasehold_value.val -
          i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val) *
          i2.remaining_lease_years.val ≤
        (i1.appraised_leasehold_value.val -
          i1.actual_leasehold_amortization_charged.val * i2.remaining_lease_years.val) *
          i1.remaining_lease_years.val := by
      by_cases hlt1 : i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val <
          i1.appraised_leasehold_value.val
      · have hlt2 : i1.actual_leasehold_amortization_charged.val * i2.remaining_lease_years.val <
            i1.appraised_leasehold_value.val := by
          have : i1.actual_leasehold_amortization_charged.val * i2.remaining_lease_years.val ≤
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val :=
            Nat.mul_le_mul_left _ hyr_le
          omega
        zify [le_of_lt hlt1, le_of_lt hlt2]
        have hyr_z_le : (i2.remaining_lease_years.val : ℤ) ≤ (i1.remaining_lease_years.val : ℤ) := by
          exact_mod_cast hyr_le
        have happ_nn : (0 : ℤ) ≤ (i1.appraised_leasehold_value.val : ℤ) := by positivity
        nlinarith only [hyr_z_le, happ_nn]
      · have hz1 : i1.appraised_leasehold_value.val -
            i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val = 0 := by omega
        rw [hz1, Nat.zero_mul]; exact Nat.zero_le _
    have hom_mono :
        o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val ≤
          o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val := by
      have hmul :
          (o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val) *
            (i1.remaining_lease_years.val * i2.remaining_lease_years.val) ≤
          (o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val) *
            (i1.remaining_lease_years.val * i2.remaining_lease_years.val) := by
        calc
          o1.omitted_appraisal_amortization.num.val * o2.omitted_appraisal_amortization.den.val *
              (i1.remaining_lease_years.val * i2.remaining_lease_years.val)
            = (o1.omitted_appraisal_amortization.num.val * i1.remaining_lease_years.val) *
                (o2.omitted_appraisal_amortization.den.val * i2.remaining_lease_years.val) := by ring
          _ ≤ (o2.omitted_appraisal_amortization.num.val * i2.remaining_lease_years.val) *
                (o1.omitted_appraisal_amortization.den.val * i1.remaining_lease_years.val) := by
              rw [hom1_x, hom2_x]
              have hden_p : 0 < o1.omitted_appraisal_amortization.den.val *
                  o2.omitted_appraisal_amortization.den.val := Nat.mul_pos hom1_d hom2_d
              nlinarith only [hcross_om, hden_p]
          _ = o2.omitted_appraisal_amortization.num.val * o1.omitted_appraisal_amortization.den.val *
                (i1.remaining_lease_years.val * i2.remaining_lease_years.val) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hprod_pos
    have hae_mono :
        o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ) ≤
          o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ) := by
      have hprod_z : (0 : ℤ) < (i1.remaining_lease_years.val : ℤ) * (i2.remaining_lease_years.val : ℤ) := by
        positivity
      have hcross_z :
          ((i1.appraised_leasehold_value.val -
            i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) *
            (i2.remaining_lease_years.val : ℤ) ≤
          ((i1.appraised_leasehold_value.val -
            i1.actual_leasehold_amortization_charged.val * i2.remaining_lease_years.val : ℕ) : ℤ) *
            (i1.remaining_lease_years.val : ℤ) := by
        exact_mod_cast hcross_om
      have hden_nn : (0 : ℤ) ≤ (o1.appraisal_amortized_earnings.den.val : ℤ) *
          (o2.appraisal_amortized_earnings.den.val : ℤ) := by positivity
      have hdiff :
          (o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ) -
            o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ)) *
            ((i1.remaining_lease_years.val : ℤ) * (i2.remaining_lease_years.val : ℤ)) =
          (((i1.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i2.remaining_lease_years.val : ℕ) : ℤ) *
              (i1.remaining_lease_years.val : ℤ) -
            ((i1.appraised_leasehold_value.val -
              i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) *
              (i2.remaining_lease_years.val : ℤ)) *
            ((o1.appraisal_amortized_earnings.den.val : ℤ) * (o2.appraisal_amortized_earnings.den.val : ℤ)) := by
        calc
          (o1.appraisal_amortized_earnings.num.val * (o2.appraisal_amortized_earnings.den.val : ℤ) -
            o2.appraisal_amortized_earnings.num.val * (o1.appraisal_amortized_earnings.den.val : ℤ)) *
            ((i1.remaining_lease_years.val : ℤ) * (i2.remaining_lease_years.val : ℤ))
            = (o1.appraisal_amortized_earnings.num.val * (i1.remaining_lease_years.val : ℤ)) *
                ((o2.appraisal_amortized_earnings.den.val : ℤ) * (i2.remaining_lease_years.val : ℤ)) -
              (o2.appraisal_amortized_earnings.num.val * (i2.remaining_lease_years.val : ℤ)) *
                ((o1.appraisal_amortized_earnings.den.val : ℤ) * (i1.remaining_lease_years.val : ℤ)) := by ring
          _ = (((i1.appraised_leasehold_value.val -
                i1.actual_leasehold_amortization_charged.val * i2.remaining_lease_years.val : ℕ) : ℤ) *
                (i1.remaining_lease_years.val : ℤ) -
              ((i1.appraised_leasehold_value.val -
                i1.actual_leasehold_amortization_charged.val * i1.remaining_lease_years.val : ℕ) : ℤ) *
                (i2.remaining_lease_years.val : ℤ)) *
              ((o1.appraisal_amortized_earnings.den.val : ℤ) * (o2.appraisal_amortized_earnings.den.val : ℤ)) := by
            rw [hae1_x, hae2_x, hcorr_eq]; ring
      nlinarith only [hdiff, hprod_z, hcross_z, hden_nn]
    exact ⟨hreq_mono, hom_mono, hae_mono⟩
  · intro input out hspec
    rcases hspec with ⟨hsh, _, _, _, hend, _, _, _, _, _, _, _, _, _,
      ⟨hce_d, _, hce_x⟩, ⟨hpe_d, _, hpe_x⟩, _, _, _, _, _, _, _, _⟩
    have hid :
        out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ) *
            (out.pre_dividend_cost_basis_eps.den.val : ℤ) =
          out.pre_dividend_cost_basis_eps.num.val * (input.opening_common_shares.val : ℤ) *
            (out.cost_basis_eps.den.val : ℤ) := by
      calc
        out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ) *
            (out.pre_dividend_cost_basis_eps.den.val : ℤ)
          = (out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ)) *
              (out.pre_dividend_cost_basis_eps.den.val : ℤ) := by ring
        _ = (out.pre_dividend_cost_basis_eps.num.val * (input.opening_common_shares.val : ℤ)) *
              (out.cost_basis_eps.den.val : ℤ) := by rw [hce_x, hpe_x]; ring
        _ = out.pre_dividend_cost_basis_eps.num.val * (input.opening_common_shares.val : ℤ) *
              (out.cost_basis_eps.den.val : ℤ) := by ring
    refine ⟨hid, ?_⟩
    intro hnn
    have hprod_pos : (0 : ℤ) < (out.ending_common_shares.val : ℤ) * (input.opening_common_shares.val : ℤ) := by
      have : 0 < out.ending_common_shares.val := by omega
      positivity
    have hsh_le : (input.opening_common_shares.val : ℤ) ≤ (out.ending_common_shares.val : ℤ) := by
      omega
    have hden_nn : (0 : ℤ) ≤ (out.cost_basis_eps.den.val : ℤ) *
        (out.pre_dividend_cost_basis_eps.den.val : ℤ) := by positivity
    have hdiff :
        (out.pre_dividend_cost_basis_eps.num.val * (out.cost_basis_eps.den.val : ℤ) -
          out.cost_basis_eps.num.val * (out.pre_dividend_cost_basis_eps.den.val : ℤ)) *
          ((out.ending_common_shares.val : ℤ) * (input.opening_common_shares.val : ℤ)) =
        out.cost_basis_corrected_earnings.val *
          ((out.ending_common_shares.val : ℤ) - (input.opening_common_shares.val : ℤ)) *
          ((out.cost_basis_eps.den.val : ℤ) * (out.pre_dividend_cost_basis_eps.den.val : ℤ)) := by
      calc
        (out.pre_dividend_cost_basis_eps.num.val * (out.cost_basis_eps.den.val : ℤ) -
          out.cost_basis_eps.num.val * (out.pre_dividend_cost_basis_eps.den.val : ℤ)) *
          ((out.ending_common_shares.val : ℤ) * (input.opening_common_shares.val : ℤ))
          = (out.pre_dividend_cost_basis_eps.num.val * (input.opening_common_shares.val : ℤ)) *
              ((out.cost_basis_eps.den.val : ℤ) * (out.ending_common_shares.val : ℤ)) -
            (out.cost_basis_eps.num.val * (out.ending_common_shares.val : ℤ)) *
              ((out.pre_dividend_cost_basis_eps.den.val : ℤ) * (input.opening_common_shares.val : ℤ)) := by ring
        _ = out.cost_basis_corrected_earnings.val *
              ((out.ending_common_shares.val : ℤ) - (input.opening_common_shares.val : ℤ)) *
              ((out.cost_basis_eps.den.val : ℤ) * (out.pre_dividend_cost_basis_eps.den.val : ℤ)) := by
          rw [hpe_x, hce_x]; ring
    have hterm_nn : (0 : ℤ) ≤ out.cost_basis_corrected_earnings.val *
        ((out.ending_common_shares.val : ℤ) - (input.opening_common_shares.val : ℤ)) *
        ((out.cost_basis_eps.den.val : ℤ) * (out.pre_dividend_cost_basis_eps.den.val : ℤ)) := by
      have h1 : (0 : ℤ) ≤ out.cost_basis_corrected_earnings.val *
          ((out.ending_common_shares.val : ℤ) - (input.opening_common_shares.val : ℤ)) :=
        mul_nonneg hnn (by omega)
      exact mul_nonneg h1 hden_nn
    nlinarith only [hdiff, hprod_pos, hterm_nn]

end SecurityAnalysis
