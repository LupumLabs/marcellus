/-
  Machine-checked proofs of Ch. 38 contractual earnings ceilings,
  holding-company leverage cliffs, and exhausting temporary preferential
  accruals (Graham and Dodd, Security Analysis, Ch. 38, pp. 492-495:
  Interborough Rapid Transit Co. and Interborough Consolidated Corp.,
  1917 and 1928).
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
open SecurityAnalysis.Generated.contractual_earnings_ceiling

namespace SecurityAnalysis

private theorem cec_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem cec_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem cec_u256_zero_wp :
    contractual_earnings_ceiling.u256_zero ⦃ out => u256Val out = 0 ⦄ := by
  unfold contractual_earnings_ceiling.u256_zero
  rw [WP.spec_ok]; unfold u256Val; scalar_tac

private theorem cec_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem cec_add_u256_wp (a b : U256) :
    wide.add_u256 a b ⦃ out =>
      match out with
      | none => True
      | some s => u256Val s = u256Val a + u256Val b ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (add_u256_spec a b)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some s => exact hout_prop

private theorem cec_abs_i128_wp (v : Std.I128) :
    wide.abs_i128_to_u128 v ⦃ mag => (mag.val : ℤ) = |v.val| ⦄ := by
  obtain ⟨mag, hmag_eq, hmag_prop⟩ := WP.spec_imp_exists (abs_i128_to_u128_spec v)
  rw [hmag_eq, WP.spec_ok, hmag_prop, Int.natCast_natAbs]

private theorem cec_checked_sub_i128_u128_wp (a : Std.I128) (b : Std.U128) :
    wide.checked_sub_i128_u128 a b ⦃ out =>
      match out with
      | none => True
      | some r => r.val = a.val - (b.val : ℤ) ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (checked_sub_i128_u128_spec a b)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some r => exact hout_prop

private theorem cec_acc_add_i128_wp (acc : SignedAcc256) (v : Std.I128) :
    wide.acc_add_i128 acc v ⦃ out =>
      match out with
      | none => True
      | some s => accVal s = accVal acc + v.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (acc_add_i128_spec acc v)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some s => exact hout_prop

private theorem cec_acc_abs_u128_wp (acc : SignedAcc256) :
    wide.acc_abs_u128 acc ⦃ out =>
      match out with
      | none => True
      | some m => (m.val : ℤ) = |accVal acc| ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (acc_abs_u128_spec acc)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some m =>
    dsimp only at hout_prop ⊢
    rw [hout_prop, Int.natCast_natAbs]

private theorem cec_reduce_signed_wp (pos neg : U256) (d : Std.U128) :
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

private theorem cec_checked_mul_u128_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ out =>
      match out with
      | none => True
      | some p => p.val = a.val * b.val ⦄ := by
  rw [lift, WP.spec_ok]
  cases h : U128.checked_mul a b with
  | none => trivial
  | some p =>
    have hs := core.num.checked_mul_UScalar_bv_spec a b
    change core.num.checked_mul_UScalar a b = some p at h
    rw [h] at hs
    exact hs.2.1

private theorem cec_scale_i128_acc_wp (v : Std.I128) (f : Std.U128) :
    contractual_earnings_ceiling.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold contractual_earnings_ceiling.scale_i128_acc
  refine cec_bind_wp (cec_abs_i128_wp v) fun mag hmag => ?_
  refine cec_bind_wp (cec_mul_u128_wide_wp mag f) fun prod hprod => ?_
  by_cases hneg : v < 0#i128
  · simp only [hneg, ↓reduceIte]
    refine cec_bind_wp cec_u256_zero_wp fun u hu => ?_
    rw [WP.spec_ok]
    have hv : v.val < 0 := by scalar_tac
    have habs : |v.val| = -v.val := abs_of_neg hv
    have hm : (mag.val : ℤ) = -v.val := by linarith
    have hp : (u256Val prod : ℤ) = (mag.val : ℤ) * (f.val : ℤ) := by exact_mod_cast hprod
    rw [hu]; push_cast; nlinarith
  · simp only [hneg, ↓reduceIte]
    refine cec_bind_wp cec_u256_zero_wp fun u hu => ?_
    rw [WP.spec_ok]
    have hv : 0 ≤ v.val := by scalar_tac
    have habs : |v.val| = v.val := abs_of_nonneg hv
    have hm : (mag.val : ℤ) = v.val := by linarith
    have hp : (u256Val prod : ℤ) = (mag.val : ℤ) * (f.val : ℤ) := by exact_mod_cast hprod
    rw [hu]; push_cast; nlinarith

private theorem cec_acc_sub_u256_wp (acc : SignedAcc256) (rhs : U256) :
    contractual_earnings_ceiling.acc_sub_u256 acc rhs ⦃ out =>
      match out with
      | none => True
      | some next =>
        (u256Val next.pos : ℤ) - (u256Val next.neg : ℤ) =
          ((u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ)) - (u256Val rhs : ℤ) ⦄ := by
  unfold contractual_earnings_ceiling.acc_sub_u256
  refine cec_bind_wp (cec_add_u256_wp acc.neg rhs) fun o ho => ?_
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some neg =>
    rw [WP.spec_ok]
    have h : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (u256Val rhs : ℤ) := by
      exact_mod_cast ho
    linarith

private theorem cec_compute_haircut_wp (op ceil : Std.I128) :
    contractual_earnings_ceiling.compute_ceiling_haircut op ceil ⦃ res =>
      match res with
      | core.result.Result.Err e => e = ContractualCeilingKernelError.Overflow
      | core.result.Result.Ok diff =>
        (diff.val : ℤ) = if op.val > ceil.val then op.val - ceil.val else 0 ⦄ := by
  unfold contractual_earnings_ceiling.compute_ceiling_haircut
  by_cases hle : op ≤ ceil
  · simp only [hle, ↓reduceIte]
    rw [WP.spec_ok]
    have h : ¬(op.val > ceil.val) := by scalar_tac
    simp [h]
  · simp only [hle, ↓reduceIte]
    have hgt : op.val > ceil.val := by scalar_tac
    refine cec_bind_wp (cec_acc_add_i128_wp SignedAcc256.ZERO op) fun o ho => ?_
    cases o with
    | none => rw [WP.spec_ok]
    | some a0 =>
      have ha0 : accVal a0 = op.val := by
        have hz : accVal SignedAcc256.ZERO = 0 := by
          unfold accVal SignedAcc256.ZERO u256Val; scalar_tac
        linarith
      refine cec_bind_wp (cec_abs_i128_wp ceil) fun ceil_mag hcmag => ?_
      by_cases hcneg : ceil < 0#i128
      · simp only [hcneg, ↓reduceIte]
        have hc : ceil.val < 0 := by clear * - hcneg; scalar_tac
        have hcm : (ceil_mag.val : ℤ) = -ceil.val := by
          rw [abs_of_neg hc] at hcmag; exact hcmag
        refine cec_bind_wp (cec_add_u256_wp a0.pos { hi := 0#u128, lo := ceil_mag })
          fun o1 ho1 => ?_
        cases o1 with
        | none => rw [WP.spec_ok]
        | some pos =>
          refine cec_bind_wp (cec_acc_abs_u128_wp { a0 with pos }) fun o2 ho2 => ?_
          cases o2 with
          | none => rw [WP.spec_ok]
          | some diff =>
            rw [WP.spec_ok]
            have hlo : u256Val { hi := 0#u128, lo := ceil_mag } = ceil_mag.val := by
              unfold u256Val; dsimp only
              have hz : (0#u128).val = 0 := rfl
              rw [hz]; omega
            have hpos : (u256Val pos : ℤ) = (u256Val a0.pos : ℤ) + (ceil_mag.val : ℤ) := by
              rw [hlo] at ho1; exact_mod_cast ho1
            have hval : accVal { a0 with pos } = op.val - ceil.val := by
              unfold accVal at ha0 ⊢; linarith
            have hpos_diff : 0 < op.val - ceil.val := by clear * - hgt; omega
            rw [hval, abs_of_pos hpos_diff] at ho2
            dsimp only; rw [if_pos hgt]; exact ho2
      · simp only [hcneg, ↓reduceIte]
        have hc : 0 ≤ ceil.val := by clear * - hcneg; scalar_tac
        have hcm : (ceil_mag.val : ℤ) = ceil.val := by
          rw [abs_of_nonneg hc] at hcmag; exact hcmag
        refine cec_bind_wp (cec_add_u256_wp a0.neg { hi := 0#u128, lo := ceil_mag })
          fun o1 ho1 => ?_
        cases o1 with
        | none => rw [WP.spec_ok]
        | some neg =>
          refine cec_bind_wp (cec_acc_abs_u128_wp { a0 with neg }) fun o2 ho2 => ?_
          cases o2 with
          | none => rw [WP.spec_ok]
          | some diff =>
            rw [WP.spec_ok]
            have hlo : u256Val { hi := 0#u128, lo := ceil_mag } = ceil_mag.val := by
              unfold u256Val; dsimp only
              have hz : (0#u128).val = 0 := rfl
              rw [hz]; omega
            have hneg : (u256Val neg : ℤ) = (u256Val a0.neg : ℤ) + (ceil_mag.val : ℤ) := by
              rw [hlo] at ho1; exact_mod_cast ho1
            have hval : accVal { a0 with neg } = op.val - ceil.val := by
              unfold accVal at ha0 ⊢; linarith
            have hpos_diff : 0 < op.val - ceil.val := by clear * - hgt; omega
            rw [hval, abs_of_pos hpos_diff] at ho2
            dsimp only; rw [if_pos hgt]; exact ho2

/-- Exact rational relation for a single holding-company waterfall regime. -/
structure RegimeSpec (op : ℤ) (ownNum ownDen bond pdiv psh csh : ℕ)
    (r : RegimeOutputs) : Prop where
  share_den_pos : 0 < r.holding_share.den.val
  share_coprime : Nat.Coprime r.holding_share.num.val.natAbs r.holding_share.den.val
  share_eq : r.holding_share.num.val * (ownDen : ℤ) =
    (op * (ownNum : ℤ)) * (r.holding_share.den.val : ℤ)
  pref_den_pos : 0 < r.balance_for_preferred.den.val
  pref_coprime : Nat.Coprime r.balance_for_preferred.num.val.natAbs r.balance_for_preferred.den.val
  pref_eq : r.balance_for_preferred.num.val * (ownDen : ℤ) =
    (op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ)) * (r.balance_for_preferred.den.val : ℤ)
  com_den_pos : 0 < r.balance_for_common.den.val
  com_coprime : Nat.Coprime r.balance_for_common.num.val.natAbs r.balance_for_common.den.val
  com_eq : r.balance_for_common.num.val * (ownDen : ℤ) =
    (op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ) - (pdiv : ℤ) * (ownDen : ℤ)) *
      (r.balance_for_common.den.val : ℤ)
  peps_den_pos : 0 < r.preferred_eps.den.val
  peps_coprime : Nat.Coprime r.preferred_eps.num.val.natAbs r.preferred_eps.den.val
  peps_eq : r.preferred_eps.num.val * ((ownDen : ℤ) * (psh : ℤ)) =
    (op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ)) * (r.preferred_eps.den.val : ℤ)
  ceps_den_pos : 0 < r.common_eps.den.val
  ceps_coprime : Nat.Coprime r.common_eps.num.val.natAbs r.common_eps.den.val
  ceps_eq : r.common_eps.num.val * ((ownDen : ℤ) * (csh : ℤ)) =
    (op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ) - (pdiv : ℤ) * (ownDen : ℤ)) *
      (r.common_eps.den.val : ℤ)

private theorem cec_regime_wp (op : Std.I128) (ownNum ownDen bond pdiv psh csh : Std.U128) :
    contractual_earnings_ceiling.compute_regime_waterfall
      op ownNum ownDen bond pdiv psh csh ⦃ res =>
      match res with
      | core.result.Result.Err e => e = ContractualCeilingKernelError.Overflow
      | core.result.Result.Ok r =>
        RegimeSpec op.val ownNum.val ownDen.val bond.val pdiv.val psh.val csh.val r ⦄ := by
  unfold contractual_earnings_ceiling.compute_regime_waterfall
  refine cec_bind_wp (cec_scale_i128_acc_wp op ownNum) fun share_acc hshare => ?_
  refine cec_bind_wp (cec_reduce_signed_wp share_acc.pos share_acc.neg ownDen) fun o ho => ?_
  cases o with
  | none => rw [WP.spec_ok]
  | some p =>
    rcases p with ⟨snum, sden⟩
    rcases ho with ⟨_, hsden_pos, hs_cr, hs_cop⟩
    refine cec_bind_wp (cec_mul_u128_wide_wp bond ownDen) fun bond_s hbond_s => ?_
    refine cec_bind_wp (cec_acc_sub_u256_wp share_acc bond_s) fun o1 ho1 => ?_
    cases o1 with
    | none => rw [WP.spec_ok]
    | some pref_acc =>
      have hpref_val : (u256Val pref_acc.pos : ℤ) - (u256Val pref_acc.neg : ℤ) =
          op.val * (ownNum.val : ℤ) - (bond.val : ℤ) * (ownDen.val : ℤ) := by
        have hb : (u256Val bond_s : ℤ) = (bond.val : ℤ) * (ownDen.val : ℤ) := by
          exact_mod_cast hbond_s
        linarith
      refine cec_bind_wp (cec_reduce_signed_wp pref_acc.pos pref_acc.neg ownDen) fun o2 ho2 => ?_
      cases o2 with
      | none => rw [WP.spec_ok]
      | some p1 =>
        rcases p1 with ⟨pnum, pden⟩
        rcases ho2 with ⟨_, hpden_pos, hp_cr, hp_cop⟩
        refine cec_bind_wp (cec_mul_u128_wide_wp pdiv ownDen) fun pdiv_s hpdiv_s => ?_
        refine cec_bind_wp (cec_acc_sub_u256_wp pref_acc pdiv_s) fun o3 ho3 => ?_
        cases o3 with
        | none => rw [WP.spec_ok]
        | some com_acc =>
          have hcom_val : (u256Val com_acc.pos : ℤ) - (u256Val com_acc.neg : ℤ) =
              op.val * (ownNum.val : ℤ) - (bond.val : ℤ) * (ownDen.val : ℤ) -
                (pdiv.val : ℤ) * (ownDen.val : ℤ) := by
            have hpd : (u256Val pdiv_s : ℤ) = (pdiv.val : ℤ) * (ownDen.val : ℤ) := by
              exact_mod_cast hpdiv_s
            linarith
          refine cec_bind_wp (cec_reduce_signed_wp com_acc.pos com_acc.neg ownDen) fun o4 ho4 => ?_
          cases o4 with
          | none => rw [WP.spec_ok]
          | some p2 =>
            rcases p2 with ⟨cnum, cden⟩
            rcases ho4 with ⟨_, hcden_pos, hc_cr, hc_cop⟩
            refine cec_bind_wp (cec_checked_mul_u128_wp ownDen psh) fun o5 ho5 => ?_
            cases o5 with
            | none => rw [WP.spec_ok]
            | some peps_den =>
              refine cec_bind_wp (cec_reduce_signed_wp pref_acc.pos pref_acc.neg peps_den)
                fun o6 ho6 => ?_
              cases o6 with
              | none => rw [WP.spec_ok]
              | some p3 =>
                rcases p3 with ⟨penum, peden⟩
                rcases ho6 with ⟨_, hpeden_pos, hpe_cr, hpe_cop⟩
                refine cec_bind_wp (cec_checked_mul_u128_wp ownDen csh) fun o7 ho7 => ?_
                cases o7 with
                | none => rw [WP.spec_ok]
                | some ceps_den =>
                  refine cec_bind_wp (cec_reduce_signed_wp com_acc.pos com_acc.neg ceps_den)
                    fun o8 ho8 => ?_
                  cases o8 with
                  | none => rw [WP.spec_ok]
                  | some p4 =>
                    rcases p4 with ⟨cenum, ceden⟩
                    rcases ho8 with ⟨_, hceden_pos, hce_cr, hce_cop⟩
                    have hpd_z : (peps_den.val : ℤ) = (ownDen.val : ℤ) * (psh.val : ℤ) := by
                      exact_mod_cast ho5
                    have hcd_z : (ceps_den.val : ℤ) = (ownDen.val : ℤ) * (csh.val : ℤ) := by
                      exact_mod_cast ho7
                    exact (WP.spec_ok _).mpr {
                      share_den_pos := hsden_pos
                      share_coprime := hs_cop
                      share_eq := by rw [hshare] at hs_cr; exact hs_cr
                      pref_den_pos := hpden_pos
                      pref_coprime := hp_cop
                      pref_eq := by rw [hpref_val] at hp_cr; exact hp_cr
                      com_den_pos := hcden_pos
                      com_coprime := hc_cop
                      com_eq := by rw [hcom_val] at hc_cr; exact hc_cr
                      peps_den_pos := hpeden_pos
                      peps_coprime := hpe_cop
                      peps_eq := by rw [hpref_val, hpd_z] at hpe_cr; exact hpe_cr
                      ceps_den_pos := hceden_pos
                      ceps_coprime := hce_cop
                      ceps_eq := by rw [hcom_val, hcd_z] at hce_cr; exact hce_cr
                    }

/-- Exact specification of a successful Ch. 38 contractual earnings ceiling audit. -/
structure ContractualCeilingAuditSpec (input : KernelContractualCeilingInput)
    (out : KernelContractualCeilingAudit) : Prop where
  own_den_pos : 0 < input.ownership_den.val
  own_num_pos : 0 < input.ownership_num.val
  own_le_one : input.ownership_num.val ≤ input.ownership_den.val
  pref_sh_pos : 0 < input.holding_preferred_shares.val
  com_sh_pos : 0 < input.holding_common_shares.val
  recurring_eq : out.recurring_operating_earnings.val =
    input.operating_earnings.val - (input.temporary_preferential_accruals.val : ℤ)
  capped_eq : out.capped_operating_earnings.val =
    if input.operating_earnings.val > input.contractual_operating_ceiling.val
    then input.contractual_operating_ceiling.val
    else input.operating_earnings.val
  capped_rec_eq : out.capped_recurring_operating_earnings.val =
    if out.recurring_operating_earnings.val > input.contractual_operating_ceiling.val
    then input.contractual_operating_ceiling.val
    else out.recurring_operating_earnings.val
  haircut_eq : (out.ceiling_haircut_amount.val : ℤ) =
    if input.operating_earnings.val > input.contractual_operating_ceiling.val
    then input.operating_earnings.val - input.contractual_operating_ceiling.val
    else 0
  actual_regime : RegimeSpec input.operating_earnings.val
    input.ownership_num.val input.ownership_den.val
    input.holding_bond_interest.val input.holding_preferred_dividends.val
    input.holding_preferred_shares.val input.holding_common_shares.val
    { holding_share := out.actual_holding_share
      balance_for_preferred := out.actual_balance_for_preferred
      balance_for_common := out.actual_balance_for_common
      preferred_eps := out.actual_preferred_eps
      common_eps := out.actual_common_eps }
  ceiling_regime : RegimeSpec input.contractual_operating_ceiling.val
    input.ownership_num.val input.ownership_den.val
    input.holding_bond_interest.val input.holding_preferred_dividends.val
    input.holding_preferred_shares.val input.holding_common_shares.val
    { holding_share := out.ceiling_max_holding_share
      balance_for_preferred := out.ceiling_max_balance_for_preferred
      balance_for_common := out.ceiling_max_balance_for_common
      preferred_eps := out.ceiling_max_preferred_eps
      common_eps := out.ceiling_max_common_eps }
  capped_rec_regime : RegimeSpec out.capped_recurring_operating_earnings.val
    input.ownership_num.val input.ownership_den.val
    input.holding_bond_interest.val input.holding_preferred_dividends.val
    input.holding_preferred_shares.val input.holding_common_shares.val
    { holding_share := out.capped_recurring_holding_share
      balance_for_preferred := out.capped_recurring_balance_for_preferred
      balance_for_common := out.capped_recurring_balance_for_common
      preferred_eps := out.capped_recurring_preferred_eps
      common_eps := out.capped_recurring_common_eps }
  binding_iff : out.ceiling_binding_on_actual = true ↔
    input.operating_earnings.val > input.contractual_operating_ceiling.val
  extinguishes_iff : out.ceiling_extinguishes_common_earnings = true ↔
    out.ceiling_max_balance_for_common.num.val ≤ 0
  impairs_iff : out.ceiling_impairs_preferred_dividend = true ↔
    out.ceiling_max_balance_for_common.num.val < 0
  defaults_iff : out.ceiling_defaults_holding_bonds = true ↔
    out.ceiling_max_balance_for_preferred.num.val < 0
  illusion_iff : out.illusion_of_positive_actual_common = true ↔
    (0 < out.actual_balance_for_common.num.val ∧
      out.ceiling_max_balance_for_common.num.val ≤ 0)
  masks_deficit_iff : out.preferential_exhaustion_masks_operating_deficit = true ↔
    (0 ≤ input.operating_earnings.val ∧ out.recurring_operating_earnings.val < 0)

/-- Full weakest-precondition specification and strict validation precedence
    for `evaluate_contractual_earnings_ceiling`. -/
theorem evaluate_contractual_earnings_ceiling_spec
    (input : KernelContractualCeilingInput) :
    contractual_earnings_ceiling.evaluate_contractual_earnings_ceiling input ⦃ res =>
      match res with
      | core.result.Result.Err ContractualCeilingKernelError.ZeroOwnershipDen =>
        input.ownership_den.val = 0
      | core.result.Result.Err ContractualCeilingKernelError.ZeroOwnershipNum =>
        0 < input.ownership_den.val ∧ input.ownership_num.val = 0
      | core.result.Result.Err ContractualCeilingKernelError.OwnershipExceedsOne =>
        0 < input.ownership_den.val ∧ 0 < input.ownership_num.val ∧
        input.ownership_den.val < input.ownership_num.val
      | core.result.Result.Err ContractualCeilingKernelError.ZeroPreferredShares =>
        0 < input.ownership_den.val ∧ 0 < input.ownership_num.val ∧
        input.ownership_num.val ≤ input.ownership_den.val ∧
        input.holding_preferred_shares.val = 0
      | core.result.Result.Err ContractualCeilingKernelError.ZeroCommonShares =>
        0 < input.ownership_den.val ∧ 0 < input.ownership_num.val ∧
        input.ownership_num.val ≤ input.ownership_den.val ∧
        0 < input.holding_preferred_shares.val ∧
        input.holding_common_shares.val = 0
      | core.result.Result.Err ContractualCeilingKernelError.Overflow =>
        0 < input.ownership_den.val ∧ 0 < input.ownership_num.val ∧
        input.ownership_num.val ≤ input.ownership_den.val ∧
        0 < input.holding_preferred_shares.val ∧
        0 < input.holding_common_shares.val
      | core.result.Result.Ok out =>
        ContractualCeilingAuditSpec input out ⦄ := by
  unfold contractual_earnings_ceiling.evaluate_contractual_earnings_ceiling
  by_cases hden : input.ownership_den = 0#u128
  · simp only [hden, ↓reduceIte]; rw [WP.spec_ok]; scalar_tac
  · simp only [hden, ↓reduceIte]
    have hden_pos : 0 < input.ownership_den.val := cec_u128_pos hden
    by_cases hnum : input.ownership_num = 0#u128
    · simp only [hnum, ↓reduceIte]; rw [WP.spec_ok]; exact ⟨hden_pos, by scalar_tac⟩
    · simp only [hnum, ↓reduceIte]
      have hnum_pos : 0 < input.ownership_num.val := cec_u128_pos hnum
      by_cases hgt : input.ownership_num > input.ownership_den
      · simp only [hgt, ↓reduceIte]; rw [WP.spec_ok]
        exact ⟨hden_pos, hnum_pos, by scalar_tac⟩
      · simp only [hgt, ↓reduceIte]
        have hown_le : input.ownership_num.val ≤ input.ownership_den.val := by scalar_tac
        by_cases hpsh : input.holding_preferred_shares = 0#u128
        · simp only [hpsh, ↓reduceIte]; rw [WP.spec_ok]
          exact ⟨hden_pos, hnum_pos, hown_le, by scalar_tac⟩
        · simp only [hpsh, ↓reduceIte]
          have hpsh_pos : 0 < input.holding_preferred_shares.val := cec_u128_pos hpsh
          by_cases hcsh : input.holding_common_shares = 0#u128
          · simp only [hcsh, ↓reduceIte]; rw [WP.spec_ok]
            exact ⟨hden_pos, hnum_pos, hown_le, hpsh_pos, by scalar_tac⟩
          · simp only [hcsh, ↓reduceIte]
            have hcsh_pos : 0 < input.holding_common_shares.val := cec_u128_pos hcsh
            have hvalid : 0 < input.ownership_den.val ∧ 0 < input.ownership_num.val ∧
                input.ownership_num.val ≤ input.ownership_den.val ∧
                0 < input.holding_preferred_shares.val ∧
                0 < input.holding_common_shares.val :=
              ⟨hden_pos, hnum_pos, hown_le, hpsh_pos, hcsh_pos⟩
            refine cec_bind_wp
              (cec_checked_sub_i128_u128_wp input.operating_earnings
                input.temporary_preferential_accruals) fun o ho => ?_
            cases o with
            | none => rw [WP.spec_ok]; exact hvalid
            | some rec_op =>
              have hbind_step :
                  (if input.operating_earnings > input.contractual_operating_ceiling
                   then ok (true, input.contractual_operating_ceiling)
                   else ok (false, input.operating_earnings)) ⦃ p =>
                    (p.1 = true ↔
                      input.operating_earnings.val > input.contractual_operating_ceiling.val) ∧
                    p.2.val =
                      (if input.operating_earnings.val > input.contractual_operating_ceiling.val
                       then input.contractual_operating_ceiling.val
                       else input.operating_earnings.val) ⦄ := by
                by_cases hb : input.operating_earnings > input.contractual_operating_ceiling
                · simp only [hb, ↓reduceIte]; rw [WP.spec_ok]
                  have hgt' : input.operating_earnings.val >
                      input.contractual_operating_ceiling.val := by scalar_tac
                  simp [hgt']
                · simp only [hb, ↓reduceIte]; rw [WP.spec_ok]
                  have hle' : ¬(input.operating_earnings.val >
                      input.contractual_operating_ceiling.val) := by scalar_tac
                  simp [hle']
              refine cec_bind_wp hbind_step fun p hp => ?_
              rcases p with ⟨binding, capped_op⟩
              rcases hp with ⟨hbind_iff, hcapped_eq⟩
              have hcap_rec_step :
                  (if rec_op > input.contractual_operating_ceiling
                   then ok input.contractual_operating_ceiling
                   else ok rec_op) ⦃ cr =>
                    cr.val =
                      (if rec_op.val > input.contractual_operating_ceiling.val
                       then input.contractual_operating_ceiling.val
                       else rec_op.val) ⦄ := by
                by_cases hrc : rec_op > input.contractual_operating_ceiling
                · simp only [hrc, ↓reduceIte]; rw [WP.spec_ok]
                  have hgt' : rec_op.val > input.contractual_operating_ceiling.val := by scalar_tac
                  simp [hgt']
                · simp only [hrc, ↓reduceIte]; rw [WP.spec_ok]
                  have hle' : ¬(rec_op.val > input.contractual_operating_ceiling.val) := by
                    scalar_tac
                  simp [hle']
              refine cec_bind_wp hcap_rec_step fun capped_rec hcapped_rec => ?_
              refine cec_bind_wp
                (cec_compute_haircut_wp input.operating_earnings
                  input.contractual_operating_ceiling) fun r hr => ?_
              cases r with
              | Err e => rw [WP.spec_ok]; rw [hr]; exact hvalid
              | Ok haircut =>
                refine cec_bind_wp
                  (cec_regime_wp input.operating_earnings input.ownership_num input.ownership_den
                    input.holding_bond_interest input.holding_preferred_dividends
                    input.holding_preferred_shares input.holding_common_shares) fun r1 hr1 => ?_
                cases r1 with
                | Err e => rw [WP.spec_ok]; rw [hr1]; exact hvalid
                | Ok v1 =>
                  refine cec_bind_wp
                    (cec_regime_wp input.contractual_operating_ceiling input.ownership_num
                      input.ownership_den input.holding_bond_interest
                      input.holding_preferred_dividends input.holding_preferred_shares
                      input.holding_common_shares) fun r2 hr2 => ?_
                  cases r2 with
                  | Err e => rw [WP.spec_ok]; rw [hr2]; exact hvalid
                  | Ok v2 =>
                    refine cec_bind_wp
                      (cec_regime_wp capped_rec input.ownership_num input.ownership_den
                        input.holding_bond_interest input.holding_preferred_dividends
                        input.holding_preferred_shares input.holding_common_shares)
                      fun r3 hr3 => ?_
                    cases r3 with
                    | Err e => rw [WP.spec_ok]; rw [hr3]; exact hvalid
                    | Ok v3 =>
                      have hill_step :
                          (if v1.balance_for_common.num > 0#i128
                           then ok (decide (v2.balance_for_common.num ≤ 0#i128))
                           else ok false) ⦃ ill =>
                            ill = true ↔
                              (0 < v1.balance_for_common.num.val ∧
                                v2.balance_for_common.num.val ≤ 0) ⦄ := by
                        by_cases ha : v1.balance_for_common.num > 0#i128
                        · simp only [ha, ↓reduceIte]; rw [WP.spec_ok]
                          have ha' : 0 < v1.balance_for_common.num.val := by scalar_tac
                          simp only [decide_eq_true_eq, ha', true_and]
                          constructor <;> intro h <;> scalar_tac
                        · simp only [ha, ↓reduceIte]; rw [WP.spec_ok]
                          have ha' : ¬(0 < v1.balance_for_common.num.val) := by scalar_tac
                          simp [ha']
                      refine cec_bind_wp hill_step fun ill hill => ?_
                      by_cases hop_nn : input.operating_earnings ≥ 0#i128
                      · simp only [hop_nn, ↓reduceIte]; rw [WP.spec_ok]
                        have hop' : 0 ≤ input.operating_earnings.val := by scalar_tac
                        exact {
                          own_den_pos := hden_pos
                          own_num_pos := hnum_pos
                          own_le_one := hown_le
                          pref_sh_pos := hpsh_pos
                          com_sh_pos := hcsh_pos
                          recurring_eq := ho
                          capped_eq := hcapped_eq
                          capped_rec_eq := hcapped_rec
                          haircut_eq := hr
                          actual_regime := hr1
                          ceiling_regime := hr2
                          capped_rec_regime := hr3
                          binding_iff := hbind_iff
                          extinguishes_iff := by
                            simp only [decide_eq_true_eq]
                            constructor <;> intro h <;> scalar_tac
                          impairs_iff := by
                            simp only [decide_eq_true_eq]
                            constructor <;> intro h <;> scalar_tac
                          defaults_iff := by
                            simp only [decide_eq_true_eq]
                            constructor <;> intro h <;> scalar_tac
                          illusion_iff := hill
                          masks_deficit_iff := by
                            simp only [decide_eq_true_eq, hop', true_and]
                            constructor <;> intro h <;> scalar_tac
                        }
                      · simp only [hop_nn, ↓reduceIte]; rw [WP.spec_ok]
                        have hop' : ¬(0 ≤ input.operating_earnings.val) := by scalar_tac
                        exact {
                          own_den_pos := hden_pos
                          own_num_pos := hnum_pos
                          own_le_one := hown_le
                          pref_sh_pos := hpsh_pos
                          com_sh_pos := hcsh_pos
                          recurring_eq := ho
                          capped_eq := hcapped_eq
                          capped_rec_eq := hcapped_rec
                          haircut_eq := hr
                          actual_regime := hr1
                          ceiling_regime := hr2
                          capped_rec_regime := hr3
                          binding_iff := hbind_iff
                          extinguishes_iff := by
                            simp only [decide_eq_true_eq]
                            constructor <;> intro h <;> scalar_tac
                          impairs_iff := by
                            simp only [decide_eq_true_eq]
                            constructor <;> intro h <;> scalar_tac
                          defaults_iff := by
                            simp only [decide_eq_true_eq]
                            constructor <;> intro h <;> scalar_tac
                          illusion_iff := hill
                          masks_deficit_iff := by simp [hop']
                        }

private def ratQ (r : RationalI128) : ℚ := (r.num.val : ℚ) / (r.den.val : ℚ)

private theorem ratQ_of_cross {r : RationalI128} {num : ℤ} {den : ℤ}
    (hrden : 0 < r.den.val) (hden : (0 : ℤ) < den)
    (hcr : r.num.val * den = num * (r.den.val : ℤ)) :
    ratQ r = (num : ℚ) / (den : ℚ) := by
  unfold ratQ
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrden)
  have h2 : (den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hden)
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast hcr

private theorem regime_ratQ {op : ℤ} {ownNum ownDen bond pdiv psh csh : ℕ} {r : RegimeOutputs}
    (hden : 0 < ownDen) (hpsh : 0 < psh) (hcsh : 0 < csh)
    (hs : RegimeSpec op ownNum ownDen bond pdiv psh csh r) :
    ratQ r.holding_share = (op : ℚ) * (ownNum : ℚ) / (ownDen : ℚ) ∧
    ratQ r.balance_for_preferred = ratQ r.holding_share - (bond : ℚ) ∧
    ratQ r.balance_for_common = ratQ r.balance_for_preferred - (pdiv : ℚ) ∧
    ratQ r.preferred_eps = ratQ r.balance_for_preferred / (psh : ℚ) ∧
    ratQ r.common_eps = ratQ r.balance_for_common / (csh : ℚ) := by
  have hd_z : (0 : ℤ) < (ownDen : ℤ) := by exact_mod_cast hden
  have hpd_z : (0 : ℤ) < (ownDen : ℤ) * (psh : ℤ) := by positivity
  have hcd_z : (0 : ℤ) < (ownDen : ℤ) * (csh : ℤ) := by positivity
  have h1 : ratQ r.holding_share =
      ((op * (ownNum : ℤ) : ℤ) : ℚ) / ((ownDen : ℤ) : ℚ) :=
    ratQ_of_cross hs.share_den_pos hd_z hs.share_eq
  have h2 : ratQ r.balance_for_preferred =
      ((op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ) : ℤ) : ℚ) / ((ownDen : ℤ) : ℚ) :=
    ratQ_of_cross hs.pref_den_pos hd_z hs.pref_eq
  have h3 : ratQ r.balance_for_common =
      ((op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ) - (pdiv : ℤ) * (ownDen : ℤ) : ℤ) : ℚ) /
        ((ownDen : ℤ) : ℚ) :=
    ratQ_of_cross hs.com_den_pos hd_z hs.com_eq
  have h4 : ratQ r.preferred_eps =
      ((op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ) : ℤ) : ℚ) /
        (((ownDen : ℤ) * (psh : ℤ) : ℤ) : ℚ) :=
    ratQ_of_cross hs.peps_den_pos hpd_z hs.peps_eq
  have h5 : ratQ r.common_eps =
      ((op * (ownNum : ℤ) - (bond : ℤ) * (ownDen : ℤ) - (pdiv : ℤ) * (ownDen : ℤ) : ℤ) : ℚ) /
        (((ownDen : ℤ) * (csh : ℤ) : ℤ) : ℚ) :=
    ratQ_of_cross hs.ceps_den_pos hcd_z hs.ceps_eq
  have hd_q : (ownDen : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden)
  have hp_q : (psh : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpsh)
  have hc_q : (csh : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcsh)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; push_cast; ring
  · rw [h2, h1]; push_cast; field_simp [hd_q]
  · rw [h3, h2]; push_cast; field_simp [hd_q]
  · rw [h4, h2]; push_cast; field_simp [hd_q, hp_q]
  · rw [h5, h3]; push_cast; field_simp [hd_q, hc_q]

/-- Operating, haircut, holding-company waterfall, and per-share conservation
    identities across actual, ceiling-maximum, and capped-recurring regimes. -/
theorem contractual_ceiling_conservation_and_bridges
    (input : KernelContractualCeilingInput) (out : KernelContractualCeilingAudit)
    (hspec : ContractualCeilingAuditSpec input out) :
    out.capped_operating_earnings.val + (out.ceiling_haircut_amount.val : ℤ) =
      input.operating_earnings.val ∧
    out.recurring_operating_earnings.val + (input.temporary_preferential_accruals.val : ℤ) =
      input.operating_earnings.val ∧
    ratQ out.actual_balance_for_preferred + (input.holding_bond_interest.val : ℚ) =
      ratQ out.actual_holding_share ∧
    ratQ out.actual_balance_for_common + (input.holding_preferred_dividends.val : ℚ) =
      ratQ out.actual_balance_for_preferred ∧
    ratQ out.ceiling_max_balance_for_preferred + (input.holding_bond_interest.val : ℚ) =
      ratQ out.ceiling_max_holding_share ∧
    ratQ out.ceiling_max_balance_for_common + (input.holding_preferred_dividends.val : ℚ) =
      ratQ out.ceiling_max_balance_for_preferred ∧
    ratQ out.capped_recurring_balance_for_preferred + (input.holding_bond_interest.val : ℚ) =
      ratQ out.capped_recurring_holding_share ∧
    ratQ out.capped_recurring_balance_for_common + (input.holding_preferred_dividends.val : ℚ) =
      ratQ out.capped_recurring_balance_for_preferred ∧
    ratQ out.ceiling_max_common_eps * (input.holding_common_shares.val : ℚ) =
      ratQ out.ceiling_max_balance_for_common ∧
    ratQ out.capped_recurring_common_eps * (input.holding_common_shares.val : ℚ) =
      ratQ out.capped_recurring_balance_for_common := by
  have hact := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.actual_regime
  have hceil := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.ceiling_regime
  have hrec := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos
    hspec.capped_rec_regime
  have hc_q : (input.holding_common_shares.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hspec.com_sh_pos)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hspec.capped_eq, hspec.haircut_eq]; split_ifs <;> omega
  · linarith [hspec.recurring_eq]
  · linarith [hact.2.1]
  · linarith [hact.2.2.1]
  · linarith [hceil.2.1]
  · linarith [hceil.2.2.1]
  · linarith [hrec.2.1]
  · linarith [hrec.2.2.1]
  · rw [hceil.2.2.2.2]; field_simp [hc_q]
  · rw [hrec.2.2.2.2]; field_simp [hc_q]

/-- Interborough 1917 holding-company leverage cliff hierarchy and exact
    haircut transmission through the bond/preferred waterfall. -/
theorem contractual_ceiling_interborough_leverage_cliff
    (input : KernelContractualCeilingInput) (out : KernelContractualCeilingAudit)
    (hspec : ContractualCeilingAuditSpec input out) :
    (out.ceiling_defaults_holding_bonds = true →
      out.ceiling_impairs_preferred_dividend = true) ∧
    (out.ceiling_impairs_preferred_dividend = true →
      out.ceiling_extinguishes_common_earnings = true) ∧
    ratQ out.actual_balance_for_common - ratQ out.ceiling_max_balance_for_common =
      ((input.operating_earnings.val - input.contractual_operating_ceiling.val : ℤ) : ℚ) *
        (input.ownership_num.val : ℚ) / (input.ownership_den.val : ℚ) ∧
    ratQ out.actual_common_eps - ratQ out.ceiling_max_common_eps =
      (ratQ out.actual_holding_share - ratQ out.ceiling_max_holding_share) /
        (input.holding_common_shares.val : ℚ) := by
  have hact := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.actual_regime
  have hceil := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.ceiling_regime
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hdef
    rw [hspec.impairs_iff]
    rw [hspec.defaults_iff] at hdef
    have hp_lt : ratQ out.ceiling_max_balance_for_preferred < 0 := by
      unfold ratQ
      have hd : (0 : ℚ) < (out.ceiling_max_balance_for_preferred.den.val : ℚ) := by
        exact_mod_cast hspec.ceiling_regime.pref_den_pos
      have hn : (out.ceiling_max_balance_for_preferred.num.val : ℚ) < 0 := by
        exact_mod_cast hdef
      exact (div_lt_iff₀ hd).mpr (by linarith)
    have hc_lt : ratQ out.ceiling_max_balance_for_common < 0 := by
      have hpdiv : (0 : ℚ) ≤ (input.holding_preferred_dividends.val : ℚ) := by positivity
      linarith [hceil.2.2.1]
    unfold ratQ at hc_lt
    have hd : (0 : ℚ) < (out.ceiling_max_balance_for_common.den.val : ℚ) := by
      exact_mod_cast hspec.ceiling_regime.com_den_pos
    have hnum_q : (out.ceiling_max_balance_for_common.num.val : ℚ) < 0 := by
      by_contra hge
      push Not at hge
      have := div_nonneg hge (le_of_lt hd)
      linarith
    exact_mod_cast hnum_q
  · intro himp
    rw [hspec.extinguishes_iff]
    rw [hspec.impairs_iff] at himp
    omega
  · rw [hact.2.2.1, hact.2.1, hact.1, hceil.2.2.1, hceil.2.1, hceil.1]
    push_cast; ring
  · rw [hact.2.2.2.2, hceil.2.2.2.2, hact.2.2.1, hact.2.1, hceil.2.2.1, hceil.2.1]
    ring

/-- Interborough 1928 back-preferential exhaustion and deficit-masking law:
    preferential exhaustion masks an operating deficit iff reported operating
    earnings are non-negative yet strictly below temporary preferentials, in
    which case capped recurring holding share and common balance are strictly
    negative. -/
theorem contractual_ceiling_preferential_exhaustion_law
    (input : KernelContractualCeilingInput) (out : KernelContractualCeilingAudit)
    (hspec : ContractualCeilingAuditSpec input out) :
    out.capped_recurring_operating_earnings.val ≤ out.capped_operating_earnings.val ∧
    out.capped_recurring_operating_earnings.val ≤ input.contractual_operating_ceiling.val ∧
    (out.preferential_exhaustion_masks_operating_deficit = true ↔
      (0 ≤ input.operating_earnings.val ∧
        input.operating_earnings.val < (input.temporary_preferential_accruals.val : ℤ))) ∧
    (out.preferential_exhaustion_masks_operating_deficit = true →
      ratQ out.capped_recurring_holding_share < 0 ∧
      ratQ out.capped_recurring_balance_for_common < 0) := by
  have hrec := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos
    hspec.capped_rec_regime
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspec.capped_rec_eq, hspec.capped_eq]
    have hle : out.recurring_operating_earnings.val ≤ input.operating_earnings.val := by
      have := hspec.recurring_eq; omega
    split_ifs <;> omega
  · rw [hspec.capped_rec_eq]; split_ifs <;> omega
  · rw [hspec.masks_deficit_iff, hspec.recurring_eq]; omega
  · intro hmask
    rw [hspec.masks_deficit_iff] at hmask
    have hcr_neg : out.capped_recurring_operating_earnings.val < 0 := by
      rw [hspec.capped_rec_eq]; split_ifs <;> omega
    have hsh_neg : ratQ out.capped_recurring_holding_share < 0 := by
      rw [hrec.1]
      have hnum_neg : (out.capped_recurring_operating_earnings.val : ℚ) < 0 := by
        exact_mod_cast hcr_neg
      have hon : (0 : ℚ) < (input.ownership_num.val : ℚ) := by
        exact_mod_cast hspec.own_num_pos
      have hod : (0 : ℚ) < (input.ownership_den.val : ℚ) := by
        exact_mod_cast hspec.own_den_pos
      have hmul_neg : (out.capped_recurring_operating_earnings.val : ℚ) *
          (input.ownership_num.val : ℚ) < 0 := mul_neg_of_neg_of_pos hnum_neg hon
      exact (div_lt_iff₀ hod).mpr (by linarith)
    refine ⟨hsh_neg, ?_⟩
    have hb : (0 : ℚ) ≤ (input.holding_bond_interest.val : ℚ) := by positivity
    have hp : (0 : ℚ) ≤ (input.holding_preferred_dividends.val : ℚ) := by positivity
    linarith [hrec.2.1, hrec.2.2.1]

/-- Ceiling dominance law: capped recurring holding share, preferred balance,
    common balance, and common EPS are permanently bounded above by their
    contractual-ceiling maximums. -/
theorem contractual_ceiling_upper_bound_dominance
    (input : KernelContractualCeilingInput) (out : KernelContractualCeilingAudit)
    (hspec : ContractualCeilingAuditSpec input out) :
    ratQ out.capped_recurring_holding_share ≤ ratQ out.ceiling_max_holding_share ∧
    ratQ out.capped_recurring_balance_for_preferred ≤ ratQ out.ceiling_max_balance_for_preferred ∧
    ratQ out.capped_recurring_balance_for_common ≤ ratQ out.ceiling_max_balance_for_common ∧
    ratQ out.capped_recurring_common_eps ≤ ratQ out.ceiling_max_common_eps ∧
    (out.ceiling_extinguishes_common_earnings = true →
      ratQ out.capped_recurring_balance_for_common ≤ 0) := by
  have hceil := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.ceiling_regime
  have hrec := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos
    hspec.capped_rec_regime
  have hcr_le : (out.capped_recurring_operating_earnings.val : ℚ) ≤
      (input.contractual_operating_ceiling.val : ℚ) := by
    have h : out.capped_recurring_operating_earnings.val ≤
        input.contractual_operating_ceiling.val := by
      rw [hspec.capped_rec_eq]; split_ifs <;> omega
    exact_mod_cast h
  have hsh_le : ratQ out.capped_recurring_holding_share ≤ ratQ out.ceiling_max_holding_share := by
    rw [hrec.1, hceil.1]
    have hon : (0 : ℚ) ≤ (input.ownership_num.val : ℚ) := by positivity
    have hod : (0 : ℚ) < (input.ownership_den.val : ℚ) := by exact_mod_cast hspec.own_den_pos
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcr_le hon) (le_of_lt hod)
  have hpr_le : ratQ out.capped_recurring_balance_for_preferred ≤
      ratQ out.ceiling_max_balance_for_preferred := by
    linarith [hrec.2.1, hceil.2.1]
  have hco_le : ratQ out.capped_recurring_balance_for_common ≤
      ratQ out.ceiling_max_balance_for_common := by
    linarith [hrec.2.2.1, hceil.2.2.1]
  have hce_le : ratQ out.capped_recurring_common_eps ≤ ratQ out.ceiling_max_common_eps := by
    rw [hrec.2.2.2.2, hceil.2.2.2.2]
    have hc : (0 : ℚ) ≤ (input.holding_common_shares.val : ℚ) := by positivity
    exact div_le_div_of_nonneg_right hco_le hc
  refine ⟨hsh_le, hpr_le, hco_le, hce_le, ?_⟩
  intro hext
  rw [hspec.extinguishes_iff] at hext
  have hceil_nonpos : ratQ out.ceiling_max_balance_for_common ≤ 0 := by
    unfold ratQ
    have hd : (0 : ℚ) ≤ (out.ceiling_max_balance_for_common.den.val : ℚ) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hext) hd
  linarith

/-- Non-binding ceiling, zero-preferential, and unlevered 100%-owned collapse
    identities. -/
theorem contractual_ceiling_non_binding_and_unlevered_collapse
    (input : KernelContractualCeilingInput) (out : KernelContractualCeilingAudit)
    (hspec : ContractualCeilingAuditSpec input out) :
    (input.operating_earnings.val ≤ input.contractual_operating_ceiling.val →
      out.ceiling_binding_on_actual = false ∧
      out.ceiling_haircut_amount.val = 0 ∧
      out.capped_operating_earnings.val = input.operating_earnings.val ∧
      (input.temporary_preferential_accruals.val = 0 →
        ratQ out.capped_recurring_holding_share = ratQ out.actual_holding_share ∧
        ratQ out.capped_recurring_balance_for_common = ratQ out.actual_balance_for_common ∧
        ratQ out.capped_recurring_common_eps = ratQ out.actual_common_eps)) ∧
    (input.ownership_num.val = input.ownership_den.val →
      input.holding_bond_interest.val = 0 →
      input.holding_preferred_dividends.val = 0 →
      ratQ out.actual_balance_for_common = (input.operating_earnings.val : ℚ) ∧
      ratQ out.ceiling_max_balance_for_common = (input.contractual_operating_ceiling.val : ℚ)) := by
  have hact := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.actual_regime
  have hceil := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.ceiling_regime
  have hrec := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos
    hspec.capped_rec_regime
  refine ⟨?_, ?_⟩
  · intro hle
    have hnb : ¬(input.operating_earnings.val > input.contractual_operating_ceiling.val) := by
      omega
    have hbf : out.ceiling_binding_on_actual = false := by
      cases hb : out.ceiling_binding_on_actual
      · rfl
      · exfalso; exact hnb (hspec.binding_iff.mp hb)
    have hhair : out.ceiling_haircut_amount.val = 0 := by
      have := hspec.haircut_eq; simp [hnb] at this; omega
    have hcap : out.capped_operating_earnings.val = input.operating_earnings.val := by
      have := hspec.capped_eq; simp [hnb] at this; exact this
    refine ⟨hbf, hhair, hcap, ?_⟩
    intro htp
    have hcr_eq : out.capped_recurring_operating_earnings.val = input.operating_earnings.val := by
      have hr : out.recurring_operating_earnings.val = input.operating_earnings.val := by
        have := hspec.recurring_eq; omega
      have := hspec.capped_rec_eq; rw [hr] at this; simp [hnb] at this; exact this
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec.1, hact.1, hcr_eq]
    · rw [hrec.2.2.1, hrec.2.1, hrec.1, hact.2.2.1, hact.2.1, hact.1, hcr_eq]
    · rw [hrec.2.2.2.2, hact.2.2.2.2, hrec.2.2.1, hrec.2.1, hrec.1,
          hact.2.2.1, hact.2.1, hact.1, hcr_eq]
  · intro hown hbond hpdiv
    have hd_q : (input.ownership_den.val : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hspec.own_den_pos)
    refine ⟨?_, ?_⟩
    · rw [hact.2.2.1, hact.2.1, hact.1, hown, hbond, hpdiv]
      push_cast; field_simp [hd_q]; ring
    · rw [hceil.2.2.1, hceil.2.1, hceil.1, hown, hbond, hpdiv]
      push_cast; field_simp [hd_q]; ring

/-- Characterization of Interborough 1917 `illusion_of_positive_actual_common`:
    coexistence of positive actual holding common earnings with an extinguished
    ceiling maximum strictly implies that the ceiling binds on actual earnings,
    the haircut is strictly positive, and capped recurring common balance is
    non-positive. -/
theorem contractual_ceiling_illusion_of_positive_common_law
    (input : KernelContractualCeilingInput) (out : KernelContractualCeilingAudit)
    (hspec : ContractualCeilingAuditSpec input out)
    (hill : out.illusion_of_positive_actual_common = true) :
    0 < ratQ out.actual_balance_for_common ∧
    ratQ out.ceiling_max_balance_for_common ≤ 0 ∧
    out.ceiling_binding_on_actual = true ∧
    0 < out.ceiling_haircut_amount.val ∧
    ratQ out.capped_recurring_balance_for_common ≤ 0 := by
  rw [hspec.illusion_iff] at hill
  rcases hill with ⟨hact_pos, hceil_nonpos⟩
  have ha_q : 0 < ratQ out.actual_balance_for_common := by
    unfold ratQ
    exact div_pos (by exact_mod_cast hact_pos) (by exact_mod_cast hspec.actual_regime.com_den_pos)
  have hc_q : ratQ out.ceiling_max_balance_for_common ≤ 0 := by
    unfold ratQ
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hceil_nonpos)
      (by positivity)
  have hact := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.actual_regime
  have hceil := regime_ratQ hspec.own_den_pos hspec.pref_sh_pos hspec.com_sh_pos hspec.ceiling_regime
  have hdiff_pos : 0 < ratQ out.actual_balance_for_common -
      ratQ out.ceiling_max_balance_for_common := by linarith
  have hdiff_eq : ratQ out.actual_balance_for_common - ratQ out.ceiling_max_balance_for_common =
      ((input.operating_earnings.val - input.contractual_operating_ceiling.val : ℤ) : ℚ) *
        (input.ownership_num.val : ℚ) / (input.ownership_den.val : ℚ) := by
    rw [hact.2.2.1, hact.2.1, hact.1, hceil.2.2.1, hceil.2.1, hceil.1]; push_cast; ring
  have hop_gt : input.operating_earnings.val > input.contractual_operating_ceiling.val := by
    by_contra hle
    push Not at hle
    have hle_q : ((input.operating_earnings.val - input.contractual_operating_ceiling.val : ℤ) : ℚ) ≤
        0 := by exact_mod_cast (by omega : input.operating_earnings.val -
        input.contractual_operating_ceiling.val ≤ 0)
    have hon : (0 : ℚ) ≤ (input.ownership_num.val : ℚ) := by positivity
    have hod : (0 : ℚ) ≤ (input.ownership_den.val : ℚ) := by positivity
    have hnp : ((input.operating_earnings.val - input.contractual_operating_ceiling.val : ℤ) : ℚ) *
        (input.ownership_num.val : ℚ) / (input.ownership_den.val : ℚ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle_q hon) hod
    linarith
  have hbind : out.ceiling_binding_on_actual = true := hspec.binding_iff.mpr hop_gt
  have hhair : 0 < out.ceiling_haircut_amount.val := by
    have := hspec.haircut_eq; simp [hop_gt] at this; omega
  have hext : out.ceiling_extinguishes_common_earnings = true :=
    hspec.extinguishes_iff.mpr hceil_nonpos
  have hdom := contractual_ceiling_upper_bound_dominance input out hspec
  exact ⟨ha_q, hc_q, hbind, hhair, hdom.2.2.2.2 hext⟩

/-- Comparative statics monotonicity: raising the contractual ceiling or
    lowering holding-company fixed charges weakly raises the ceiling-maximum
    common balance and common EPS. -/
theorem contractual_ceiling_comparative_statics_monotonicity
    (i1 i2 : KernelContractualCeilingInput)
    (o1 o2 : KernelContractualCeilingAudit)
    (h1 : ContractualCeilingAuditSpec i1 o1)
    (h2 : ContractualCeilingAuditSpec i2 o2)
    (hown_n : i1.ownership_num = i2.ownership_num)
    (hown_d : i1.ownership_den = i2.ownership_den)
    (hcsh : i1.holding_common_shares = i2.holding_common_shares)
    (hceil_le : i1.contractual_operating_ceiling.val ≤ i2.contractual_operating_ceiling.val)
    (hbond_ge : i2.holding_bond_interest.val ≤ i1.holding_bond_interest.val)
    (hpdiv_ge : i2.holding_preferred_dividends.val ≤ i1.holding_preferred_dividends.val) :
    ratQ o1.ceiling_max_holding_share ≤ ratQ o2.ceiling_max_holding_share ∧
    ratQ o1.ceiling_max_balance_for_preferred ≤ ratQ o2.ceiling_max_balance_for_preferred ∧
    ratQ o1.ceiling_max_balance_for_common ≤ ratQ o2.ceiling_max_balance_for_common ∧
    ratQ o1.ceiling_max_common_eps ≤ ratQ o2.ceiling_max_common_eps := by
  have hr1 := regime_ratQ h1.own_den_pos h1.pref_sh_pos h1.com_sh_pos h1.ceiling_regime
  have hr2 := regime_ratQ h2.own_den_pos h2.pref_sh_pos h2.com_sh_pos h2.ceiling_regime
  have hsh : ratQ o1.ceiling_max_holding_share ≤ ratQ o2.ceiling_max_holding_share := by
    rw [hr1.1, hr2.1, hown_n, hown_d]
    have hc : (i1.contractual_operating_ceiling.val : ℚ) ≤
        (i2.contractual_operating_ceiling.val : ℚ) := by exact_mod_cast hceil_le
    have hon : (0 : ℚ) ≤ (i2.ownership_num.val : ℚ) := by positivity
    have hod : (0 : ℚ) ≤ (i2.ownership_den.val : ℚ) := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hon) hod
  have hpr : ratQ o1.ceiling_max_balance_for_preferred ≤
      ratQ o2.ceiling_max_balance_for_preferred := by
    have hb : (i2.holding_bond_interest.val : ℚ) ≤ (i1.holding_bond_interest.val : ℚ) := by
      exact_mod_cast hbond_ge
    linarith [hr1.2.1, hr2.2.1]
  have hco : ratQ o1.ceiling_max_balance_for_common ≤
      ratQ o2.ceiling_max_balance_for_common := by
    have hp : (i2.holding_preferred_dividends.val : ℚ) ≤
        (i1.holding_preferred_dividends.val : ℚ) := by exact_mod_cast hpdiv_ge
    linarith [hr1.2.2.1, hr2.2.2.1]
  have hce : ratQ o1.ceiling_max_common_eps ≤ ratQ o2.ceiling_max_common_eps := by
    rw [hr1.2.2.2.2, hr2.2.2.2.2, hcsh]
    exact div_le_div_of_nonneg_right hco (by positivity)
  exact ⟨hsh, hpr, hco, hce⟩

end SecurityAnalysis
