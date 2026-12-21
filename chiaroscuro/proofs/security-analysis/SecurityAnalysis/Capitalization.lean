/-
  Machine-checked proofs of Ch. 40 capitalization structure leverage, DuPont
  ROE/ROIC decomposition, crossover law, unlevered identity, earnings
  amplification, sensitivity law, and senior-charge monotonicity
  (Graham and Dodd, Security Analysis, Ch. 40, pp. 507-519).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.Waterfall
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.waterfall
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.capitalization

namespace SecurityAnalysis

private theorem cap_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem cap_u128_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | some c => c.val = a.val + b.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

private theorem cap_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

private theorem cap_ratVal_of_reduce (r : RationalI128) (n : Int) (d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d)
    (hcross : r.num.val * (d : Int) = n * (r.den.val : Int)) :
    ratVal r = (n : ℚ) / (d : ℚ) := by
  unfold ratVal
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

private def DeltaRatioPost (shifted : Std.I128) (base_u den : Std.U128)
    (res : core.result.Result RationalI128 CapitalizationKernelError) : Prop :=
  match res with
  | .Ok r =>
    0 < den.val ∧
    0 < r.den.val ∧
    Nat.Coprime r.num.val.natAbs r.den.val ∧
    ratVal r = ((shifted.val - (base_u.val : Int) : Int) : ℚ) / (den.val : ℚ)
  | .Err _ => True

private theorem reduced_delta_over_u128_spec
    (shifted : Std.I128) (base_u den : Std.U128) :
    reduced_delta_over_u128 shifted base_u den ⦃ res =>
      DeltaRatioPost shifted base_u den res ⦄ := by
  unfold reduced_delta_over_u128
  by_cases hd0 : den = 0#u128
  · rw [if_pos hd0]; simp only [WP.spec_ok, DeltaRatioPost]
  · rw [if_neg hd0]
    have hd_pos : 0 < den.val := by by_contra h; apply hd0; scalar_tac
    apply cap_bind_wp (acc_add_i128_spec SignedAcc256.ZERO shifted)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok, DeltaRatioPost]
    | some acc0 =>
      dsimp only
      have hacc0 : accVal acc0 = shifted.val := by
        have hz : accVal SignedAcc256.ZERO = 0 := accVal_zero
        omega
      apply cap_bind_wp (add_u256_u128_spec acc0.neg base_u)
      intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok, DeltaRatioPost]
      | some neg_with_base =>
        dsimp only
        have hdiff_int :
            (u256Val acc0.pos : Int) - (u256Val neg_with_base : Int) =
              shifted.val - (base_u.val : Int) := by
          simp only [accVal] at hacc0
          omega
        apply cap_bind_wp (cmp_u256_spec acc0.pos neg_with_base)
        intro ro hro
        cases ro with
        | Less =>
          dsimp only
          have hlt : u256Val acc0.pos < u256Val neg_with_base := hro.1.mp rfl
          apply cap_bind_wp (sub_u256_to_u128_spec neg_with_base acc0.pos)
          intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok, DeltaRatioPost]
          | some diff =>
            dsimp only
            have hdiff_val : (diff.val : Int) = (base_u.val : Int) - shifted.val := by
              omega
            apply cap_bind_wp (gcd_u128_spec diff den)
            intro g hg
            have hg_pos : 0 < g.val := by
              rw [hg]
              exact Nat.gcd_pos_of_pos_right diff.val hd_pos
            have hg_ne : g.val ≠ 0 := Nat.ne_of_gt hg_pos
            apply cap_bind_wp (Std.U128.div_spec (x := diff) (y := g) hg_ne)
            intro num_mag hnm
            apply cap_bind_wp (Std.U128.div_spec (x := den) (y := g) hg_ne)
            intro den_out hdo
            apply cap_bind_wp (negate_u128_to_i128_spec num_mag)
            intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok, DeltaRatioPost]
            | some num =>
              simp only [WP.spec_ok, DeltaRatioPost]
              have hdvd_d : g.val ∣ diff.val := by rw [hg]; exact Nat.gcd_dvd_left _ _
              have hdvd_den : g.val ∣ den.val := by rw [hg]; exact Nat.gcd_dvd_right _ _
              have hdo_pos : 0 < den_out.val := by
                rw [hdo]
                exact Nat.div_pos (Nat.le_of_dvd hd_pos hdvd_den) hg_pos
              have hcop : Nat.Coprime num.val.natAbs den_out.val := by
                have hna : num.val.natAbs = num_mag.val := by omega
                rw [hna, hnm, hdo, hg]
                exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right diff.val hd_pos)
              have hcross : num.val * (den.val : Int) =
                  (shifted.val - (base_u.val : Int)) * (den_out.val : Int) := by
                have h1 : num_mag.val * g.val = diff.val := by
                  rw [hnm]; exact Nat.div_mul_cancel hdvd_d
                have h2 : den_out.val * g.val = den.val := by
                  rw [hdo]; exact Nat.div_mul_cancel hdvd_den
                have hmul : (num_mag.val : Int) * (den.val : Int) =
                    (diff.val : Int) * (den_out.val : Int) := by
                  have hnat : num_mag.val * den.val = diff.val * den_out.val := by
                    calc num_mag.val * den.val
                        = num_mag.val * (den_out.val * g.val) := by rw [h2]
                      _ = (num_mag.val * g.val) * den_out.val := by ring
                      _ = diff.val * den_out.val := by rw [h1]
                  exact_mod_cast hnat
                have hnum_eq : num.val = -(num_mag.val : Int) := ho3
                have hneg_diff : shifted.val - (base_u.val : Int) = -(diff.val : Int) := by omega
                rw [hnum_eq, hneg_diff]
                linarith
              exact ⟨hd_pos, hdo_pos, hcop,
                cap_ratVal_of_reduce ⟨num, den_out⟩ _ den.val hdo_pos hd_pos hcross⟩
        | Equal =>
          dsimp only
          have heq : u256Val acc0.pos = u256Val neg_with_base := hro.2.1.mp rfl
          have hzero : shifted.val - (base_u.val : Int) = 0 := by omega
          simp only [WP.spec_ok, DeltaRatioPost]
          refine ⟨hd_pos, by scalar_tac, by decide, ?_⟩
          simp [ratVal, hzero]
        | Greater =>
          dsimp only
          have hgt : u256Val acc0.pos > u256Val neg_with_base := hro.2.2.mp rfl
          apply cap_bind_wp (sub_u256_to_u128_spec acc0.pos neg_with_base)
          intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok, DeltaRatioPost]
          | some diff =>
            dsimp only
            have hdiff_val : (diff.val : Int) = shifted.val - (base_u.val : Int) := by
              omega
            apply cap_bind_wp (gcd_u128_spec diff den)
            intro g hg
            have hg_pos : 0 < g.val := by
              rw [hg]
              exact Nat.gcd_pos_of_pos_right diff.val hd_pos
            have hg_ne : g.val ≠ 0 := Nat.ne_of_gt hg_pos
            apply cap_bind_wp (Std.U128.div_spec (x := diff) (y := g) hg_ne)
            intro num_mag hnm
            apply cap_bind_wp (Std.U128.div_spec (x := den) (y := g) hg_ne)
            intro den_out hdo
            apply cap_bind_wp (u128_to_non_negative_i128_spec num_mag)
            intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok, DeltaRatioPost]
            | some num =>
              simp only [WP.spec_ok, DeltaRatioPost]
              have hdvd_d : g.val ∣ diff.val := by rw [hg]; exact Nat.gcd_dvd_left _ _
              have hdvd_den : g.val ∣ den.val := by rw [hg]; exact Nat.gcd_dvd_right _ _
              have hdo_pos : 0 < den_out.val := by
                rw [hdo]
                exact Nat.div_pos (Nat.le_of_dvd hd_pos hdvd_den) hg_pos
              have hcop : Nat.Coprime num.val.natAbs den_out.val := by
                have hna : num.val.natAbs = num_mag.val := by omega
                rw [hna, hnm, hdo, hg]
                exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right diff.val hd_pos)
              have hcross : num.val * (den.val : Int) =
                  (shifted.val - (base_u.val : Int)) * (den_out.val : Int) := by
                have h1 : num_mag.val * g.val = diff.val := by
                  rw [hnm]; exact Nat.div_mul_cancel hdvd_d
                have h2 : den_out.val * g.val = den.val := by
                  rw [hdo]; exact Nat.div_mul_cancel hdvd_den
                have hnat : num_mag.val * den.val = diff.val * den_out.val := by
                  calc num_mag.val * den.val
                      = num_mag.val * (den_out.val * g.val) := by rw [h2]
                    _ = (num_mag.val * g.val) * den_out.val := by ring
                    _ = diff.val * den_out.val := by rw [h1]
                have hmul : (num_mag.val : Int) * (den.val : Int) =
                    (diff.val : Int) * (den_out.val : Int) := by exact_mod_cast hnat
                rw [ho3.1, ← hdiff_val]
                exact hmul
              exact ⟨hd_pos, hdo_pos, hcop,
                cap_ratVal_of_reduce ⟨num, den_out⟩ _ den.val hdo_pos hd_pos hcross⟩

/-- Complete postcondition for `evaluate_capitalization_leverage` on `.Ok` outcomes. -/
def CapitalizationPost (input : KernelCapitalizationInput)
    (res : core.result.Result KernelCapitalizationAnalysis CapitalizationKernelError) : Prop :=
  match res with
  | .Ok out =>
    0 < input.common_capital.val ∧
    (input.senior_capital.val = 0 → input.senior_charges.val = 0) ∧
    out.total_capital.val = input.senior_capital.val + input.common_capital.val ∧
    out.common_earnings.val = input.operating_earnings.val - (input.senior_charges.val : Int) ∧
    (0 < out.roic.den.val ∧
      Nat.Coprime out.roic.num.val.natAbs out.roic.den.val ∧
      ratVal out.roic = (input.operating_earnings.val : ℚ) / (out.total_capital.val : ℚ)) ∧
    (0 < out.roe_common.den.val ∧
      Nat.Coprime out.roe_common.num.val.natAbs out.roe_common.den.val ∧
      ratVal out.roe_common = (out.common_earnings.val : ℚ) / (input.common_capital.val : ℚ)) ∧
    (match out.senior_cost_rate with
     | none => input.senior_capital.val = 0
     | some sr =>
       0 < input.senior_capital.val ∧
       0 < sr.den.val ∧
       Nat.Coprime sr.num.val sr.den.val ∧
       ratU128Q sr = (input.senior_charges.val : ℚ) / (input.senior_capital.val : ℚ)) ∧
    (0 < out.leverage_ratio.den.val ∧
      Nat.Coprime out.leverage_ratio.num.val out.leverage_ratio.den.val ∧
      ratU128Q out.leverage_ratio =
        (input.senior_capital.val : ℚ) / (input.common_capital.val : ℚ)) ∧
    CoverageMatches input.operating_earnings input.senior_charges out.senior_coverage ∧
    (match out.earnings_amplification_factor with
     | none => out.common_earnings.val ≤ 0
     | some amp =>
       0 < out.common_earnings.val ∧
       0 < amp.den.val ∧
       Nat.Coprime amp.num.val amp.den.val ∧
       ratU128Q amp = (input.operating_earnings.val : ℚ) / (out.common_earnings.val : ℚ))
  | .Err _ => True

private def evalCapBody (input : KernelCapitalizationInput) :
    Result (core.result.Result KernelCapitalizationAnalysis CapitalizationKernelError) := do
  let o ← lift (U128.checked_add input.senior_capital input.common_capital)
  match o with
  | none => ok (core.result.Result.Err CapitalizationKernelError.Overflow)
  | some total_capital =>
    let o1 ← wide.checked_sub_i128_u128 input.operating_earnings input.senior_charges
    match o1 with
    | none => ok (core.result.Result.Err CapitalizationKernelError.Overflow)
    | some common_earnings =>
      let r ← subsidiary_earnings.reduce_rational_i128 input.operating_earnings total_capital
      match r with
      | core.result.Result.Ok roic =>
        let r1 ←
          subsidiary_earnings.reduce_rational_i128 common_earnings input.common_capital
        match r1 with
        | core.result.Result.Ok roe_common =>
          if input.senior_capital > 0#u128
          then
            let r2 ←
              antidilution.reduce_rational_u128 input.senior_charges input.senior_capital
            match r2 with
            | core.result.Result.Ok rate =>
              let r3 ←
                antidilution.reduce_rational_u128 input.senior_capital input.common_capital
              match r3 with
              | core.result.Result.Ok leverage_ratio =>
                let r4 ←
                  waterfall.classify_coverage input.operating_earnings input.senior_charges
                match r4 with
                | core.result.Result.Ok senior_coverage =>
                  if common_earnings > 0#i128
                  then
                    let o2 ← wide.non_negative_i128_to_u128 input.operating_earnings
                    match o2 with
                    | none => ok (core.result.Result.Err CapitalizationKernelError.Overflow)
                    | some op_u =>
                      let o3 ← wide.non_negative_i128_to_u128 common_earnings
                      match o3 with
                      | none => ok (core.result.Result.Err CapitalizationKernelError.Overflow)
                      | some comm_u =>
                        let r5 ← antidilution.reduce_rational_u128 op_u comm_u
                        match r5 with
                        | core.result.Result.Ok amp =>
                          ok (core.result.Result.Ok
                            { total_capital, common_earnings, roic, roe_common,
                              senior_cost_rate := (some rate), leverage_ratio,
                              senior_coverage, earnings_amplification_factor := (some amp) })
                        | core.result.Result.Err _ =>
                          ok (core.result.Result.Err CapitalizationKernelError.Overflow)
                  else
                    ok (core.result.Result.Ok
                      { total_capital, common_earnings, roic, roe_common,
                        senior_cost_rate := (some rate), leverage_ratio,
                        senior_coverage, earnings_amplification_factor := none })
                | core.result.Result.Err _ =>
                  ok (core.result.Result.Err CapitalizationKernelError.Overflow)
              | core.result.Result.Err _ =>
                ok (core.result.Result.Err CapitalizationKernelError.Overflow)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err CapitalizationKernelError.Overflow)
          else
            let r2 ←
              antidilution.reduce_rational_u128 input.senior_capital input.common_capital
            match r2 with
            | core.result.Result.Ok leverage_ratio =>
              let r3 ←
                waterfall.classify_coverage input.operating_earnings input.senior_charges
              match r3 with
              | core.result.Result.Ok senior_coverage =>
                if common_earnings > 0#i128
                then
                  let o2 ← wide.non_negative_i128_to_u128 input.operating_earnings
                  match o2 with
                  | none => ok (core.result.Result.Err CapitalizationKernelError.Overflow)
                  | some op_u =>
                    let o3 ← wide.non_negative_i128_to_u128 common_earnings
                    match o3 with
                    | none => ok (core.result.Result.Err CapitalizationKernelError.Overflow)
                    | some comm_u =>
                      let r4 ← antidilution.reduce_rational_u128 op_u comm_u
                      match r4 with
                      | core.result.Result.Ok amp =>
                        ok (core.result.Result.Ok
                          { total_capital, common_earnings, roic, roe_common,
                            senior_cost_rate := none, leverage_ratio,
                            senior_coverage, earnings_amplification_factor := (some amp) })
                      | core.result.Result.Err _ =>
                        ok (core.result.Result.Err CapitalizationKernelError.Overflow)
                else
                  ok (core.result.Result.Ok
                    { total_capital, common_earnings, roic, roe_common,
                      senior_cost_rate := none, leverage_ratio,
                      senior_coverage, earnings_amplification_factor := none })
              | core.result.Result.Err _ =>
                ok (core.result.Result.Err CapitalizationKernelError.Overflow)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err CapitalizationKernelError.Overflow)
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err CapitalizationKernelError.Overflow)
      | core.result.Result.Err _ =>
        ok (core.result.Result.Err CapitalizationKernelError.Overflow)

private theorem eval_cap_body_spec (input : KernelCapitalizationInput)
    (hcc_pos : 0 < input.common_capital.val)
    (hzero_sc : input.senior_capital.val = 0 → input.senior_charges.val = 0) :
    evalCapBody input ⦃ res => CapitalizationPost input res ⦄ := by
  unfold evalCapBody
  apply cap_bind_wp (cap_u128_checked_add_wp input.senior_capital input.common_capital)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok, CapitalizationPost]
  | some total_capital =>
    dsimp only
    apply cap_bind_wp (checked_sub_i128_u128_spec input.operating_earnings input.senior_charges)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok, CapitalizationPost]
    | some common_earnings =>
      dsimp only
      apply cap_bind_wp (reduce_rational_i128_spec input.operating_earnings total_capital)
      intro r hr
      cases r with
      | Err _ => simp only [WP.spec_ok, CapitalizationPost]
      | Ok roic =>
        dsimp only
        have hroic_post : 0 < roic.den.val ∧ Nat.Coprime roic.num.val.natAbs roic.den.val ∧
            ratVal roic = (input.operating_earnings.val : ℚ) / (total_capital.val : ℚ) :=
          ⟨hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
        apply cap_bind_wp (reduce_rational_i128_spec common_earnings input.common_capital)
        intro r1 hr1
        cases r1 with
        | Err _ => simp only [WP.spec_ok, CapitalizationPost]
        | Ok roe_common =>
          dsimp only
          have hroe_post : 0 < roe_common.den.val ∧
              Nat.Coprime roe_common.num.val.natAbs roe_common.den.val ∧
              ratVal roe_common = (common_earnings.val : ℚ) / (input.common_capital.val : ℚ) :=
            ⟨hr1.2.1, hr1.2.2.2.1, hr1.2.2.2.2⟩
          by_cases hsc_pos : input.senior_capital > 0#u128
          · rw [if_pos hsc_pos]
            have hsc_gt : 0 < input.senior_capital.val := by scalar_tac
            apply cap_bind_wp (reduce_rational_u128_spec input.senior_charges input.senior_capital)
            intro r2 hr2
            cases r2 with
            | Err _ => simp only [WP.spec_ok, CapitalizationPost]
            | Ok rate =>
              dsimp only
              have hrate_q := cap_ratU128Q_of_reduce rate input.senior_charges.val
                input.senior_capital.val hr2.2.1 hsc_gt hr2.2.2.1
              apply cap_bind_wp (reduce_rational_u128_spec input.senior_capital input.common_capital)
              intro r3 hr3
              cases r3 with
              | Err _ => simp only [WP.spec_ok, CapitalizationPost]
              | Ok leverage_ratio =>
                dsimp only
                have hlev_q := cap_ratU128Q_of_reduce leverage_ratio input.senior_capital.val
                  input.common_capital.val hr3.2.1 hcc_pos hr3.2.2.1
                apply cap_bind_wp (classify_coverage_spec input.operating_earnings input.senior_charges)
                intro r4 hr4
                cases r4 with
                | Err _ => simp only [WP.spec_ok, CapitalizationPost]
                | Ok senior_coverage =>
                  dsimp only
                  by_cases hce_pos : common_earnings > 0#i128
                  · rw [if_pos hce_pos]
                    have hce_gt : 0 < common_earnings.val := by scalar_tac
                    apply cap_bind_wp (non_negative_i128_to_u128_spec input.operating_earnings)
                    intro o2 ho2
                    cases o2 with
                    | none => simp only [WP.spec_ok, CapitalizationPost]
                    | some op_u =>
                      dsimp only
                      apply cap_bind_wp (non_negative_i128_to_u128_spec common_earnings)
                      intro o3 ho3
                      cases o3 with
                      | none => simp only [WP.spec_ok, CapitalizationPost]
                      | some comm_u =>
                        dsimp only
                        apply cap_bind_wp (reduce_rational_u128_spec op_u comm_u)
                        intro r5 hr5
                        cases r5 with
                        | Err _ => simp only [WP.spec_ok, CapitalizationPost]
                        | Ok amp =>
                          simp only [WP.spec_ok, CapitalizationPost]
                          have hcomm_pos : 0 < comm_u.val := by omega
                          have hamp_q : ratU128Q amp =
                              (input.operating_earnings.val : ℚ) / (common_earnings.val : ℚ) := by
                            have h1 := cap_ratU128Q_of_reduce amp op_u.val comm_u.val
                              hr5.2.1 hcomm_pos hr5.2.2.1
                            rw [h1]
                            have hop_q : (op_u.val : ℚ) = (input.operating_earnings.val : ℚ) := by
                              exact_mod_cast ho2.1
                            have hcu_q : (comm_u.val : ℚ) = (common_earnings.val : ℚ) := by
                              exact_mod_cast ho3.1
                            rw [hop_q, hcu_q]
                          exact ⟨hcc_pos, hzero_sc, ho, ho1, hroic_post, hroe_post,
                            ⟨hsc_gt, hr2.2.1, hr2.2.2.2, hrate_q⟩,
                            ⟨hr3.2.1, hr3.2.2.2, hlev_q⟩,
                            hr4,
                            ⟨hce_gt, hr5.2.1, hr5.2.2.2, hamp_q⟩⟩
                  · rw [if_neg hce_pos]
                    have hce_le : common_earnings.val ≤ 0 := by scalar_tac
                    simp only [WP.spec_ok, CapitalizationPost]
                    exact ⟨hcc_pos, hzero_sc, ho, ho1, hroic_post, hroe_post,
                      ⟨hsc_gt, hr2.2.1, hr2.2.2.2, hrate_q⟩,
                      ⟨hr3.2.1, hr3.2.2.2, hlev_q⟩,
                      hr4, hce_le⟩
          · rw [if_neg hsc_pos]
            have hsc_zero : input.senior_capital.val = 0 := by scalar_tac
            apply cap_bind_wp (reduce_rational_u128_spec input.senior_capital input.common_capital)
            intro r2 hr2
            cases r2 with
            | Err _ => simp only [WP.spec_ok, CapitalizationPost]
            | Ok leverage_ratio =>
              dsimp only
              have hlev_q := cap_ratU128Q_of_reduce leverage_ratio input.senior_capital.val
                input.common_capital.val hr2.2.1 hcc_pos hr2.2.2.1
              apply cap_bind_wp (classify_coverage_spec input.operating_earnings input.senior_charges)
              intro r3 hr3
              cases r3 with
              | Err _ => simp only [WP.spec_ok, CapitalizationPost]
              | Ok senior_coverage =>
                dsimp only
                by_cases hce_pos : common_earnings > 0#i128
                · rw [if_pos hce_pos]
                  have hce_gt : 0 < common_earnings.val := by scalar_tac
                  apply cap_bind_wp (non_negative_i128_to_u128_spec input.operating_earnings)
                  intro o2 ho2
                  cases o2 with
                  | none => simp only [WP.spec_ok, CapitalizationPost]
                  | some op_u =>
                    dsimp only
                    apply cap_bind_wp (non_negative_i128_to_u128_spec common_earnings)
                    intro o3 ho3
                    cases o3 with
                    | none => simp only [WP.spec_ok, CapitalizationPost]
                    | some comm_u =>
                      dsimp only
                      apply cap_bind_wp (reduce_rational_u128_spec op_u comm_u)
                      intro r4 hr4
                      cases r4 with
                      | Err _ => simp only [WP.spec_ok, CapitalizationPost]
                      | Ok amp =>
                        simp only [WP.spec_ok, CapitalizationPost]
                        have hcomm_pos : 0 < comm_u.val := by omega
                        have hamp_q : ratU128Q amp =
                            (input.operating_earnings.val : ℚ) / (common_earnings.val : ℚ) := by
                          have h1 := cap_ratU128Q_of_reduce amp op_u.val comm_u.val
                            hr4.2.1 hcomm_pos hr4.2.2.1
                          rw [h1]
                          have hop_q : (op_u.val : ℚ) = (input.operating_earnings.val : ℚ) := by
                            exact_mod_cast ho2.1
                          have hcu_q : (comm_u.val : ℚ) = (common_earnings.val : ℚ) := by
                            exact_mod_cast ho3.1
                          rw [hop_q, hcu_q]
                        exact ⟨hcc_pos, hzero_sc, ho, ho1, hroic_post, hroe_post,
                          hsc_zero,
                          ⟨hr2.2.1, hr2.2.2.2, hlev_q⟩,
                          hr3,
                          ⟨hce_gt, hr4.2.1, hr4.2.2.2, hamp_q⟩⟩
                · rw [if_neg hce_pos]
                  have hce_le : common_earnings.val ≤ 0 := by scalar_tac
                  simp only [WP.spec_ok, CapitalizationPost]
                  exact ⟨hcc_pos, hzero_sc, ho, ho1, hroic_post, hroe_post,
                    hsc_zero,
                    ⟨hr2.2.1, hr2.2.2.2, hlev_q⟩,
                    hr3, hce_le⟩

/-- `evaluate_capitalization_leverage` computes exact capital totals, common
    earnings, reduced ROIC, ROE, senior cost rate, leverage ratio, coverage, and
    earnings amplification factor on every `.Ok` outcome (Graham and Dodd,
    Ch. 40, pp. 507-519). -/
@[step]
theorem evaluate_capitalization_leverage_spec (input : KernelCapitalizationInput) :
    evaluate_capitalization_leverage input ⦃ res => CapitalizationPost input res ⦄ := by
  unfold evaluate_capitalization_leverage
  by_cases hcc0 : input.common_capital = 0#u128
  · rw [if_pos hcc0]; simp only [WP.spec_ok, CapitalizationPost]
  · rw [if_neg hcc0]
    have hcc_pos : 0 < input.common_capital.val := by by_contra h; apply hcc0; scalar_tac
    by_cases hsc0 : input.senior_capital = 0#u128
    · rw [if_pos hsc0]
      by_cases hch0 : input.senior_charges != 0#u128
      · rw [if_pos hch0]; simp only [WP.spec_ok, CapitalizationPost]
      · rw [if_neg hch0]
        have hch_eq : input.senior_charges.val = 0 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hch0
          rw [hch0]; scalar_tac
        exact eval_cap_body_spec input hcc_pos (fun _ => hch_eq)
    · rw [if_neg hsc0]
      have hsc_ne : input.senior_capital.val ≠ 0 := by intro h; apply hsc0; scalar_tac
      exact eval_cap_body_spec input hcc_pos (fun h => absurd h hsc_ne)

/-- Complete postcondition for `evaluate_leverage_sensitivity` on `.Ok` outcomes. -/
def SensitivityPost (base_op shifted_op : Std.I128) (charges : Std.U128)
    (res : core.result.Result KernelLeverageSensitivity CapitalizationKernelError) : Prop :=
  match res with
  | .Ok out =>
    0 < base_op.val ∧
    0 < out.base_common_earnings.val ∧
    out.base_operating_earnings = base_op ∧
    out.shifted_operating_earnings = shifted_op ∧
    out.senior_charges = charges ∧
    out.base_common_earnings.val = base_op.val - (charges.val : Int) ∧
    out.shifted_common_earnings.val = shifted_op.val - (charges.val : Int) ∧
    (0 < out.amplification_factor.den.val ∧
      Nat.Coprime out.amplification_factor.num.val out.amplification_factor.den.val ∧
      ratU128Q out.amplification_factor =
        (base_op.val : ℚ) / (out.base_common_earnings.val : ℚ)) ∧
    (0 < out.operating_change_pct.den.val ∧
      Nat.Coprime out.operating_change_pct.num.val.natAbs out.operating_change_pct.den.val ∧
      ratVal out.operating_change_pct =
        ((shifted_op.val - base_op.val : Int) : ℚ) / (base_op.val : ℚ)) ∧
    (0 < out.common_change_pct.den.val ∧
      Nat.Coprime out.common_change_pct.num.val.natAbs out.common_change_pct.den.val ∧
      ratVal out.common_change_pct =
        ((shifted_op.val - base_op.val : Int) : ℚ) / (out.base_common_earnings.val : ℚ))
  | .Err _ => True

/-- `evaluate_leverage_sensitivity` computes exact base/shifted common earnings,
    amplification factor, and operating vs common percentage shifts on every
    `.Ok` outcome (Graham and Dodd, Ch. 40, p. 508). -/
@[step]
theorem evaluate_leverage_sensitivity_spec
    (base_op shifted_op : Std.I128) (charges : Std.U128) :
    evaluate_leverage_sensitivity base_op shifted_op charges ⦃ res =>
      SensitivityPost base_op shifted_op charges res ⦄ := by
  unfold evaluate_leverage_sensitivity
  by_cases hbp : base_op <= 0#i128
  · rw [if_pos hbp]; simp only [WP.spec_ok, SensitivityPost]
  · rw [if_neg hbp]
    have hbp_gt : 0 < base_op.val := by scalar_tac
    apply cap_bind_wp (checked_sub_i128_u128_spec base_op charges)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok, SensitivityPost]
    | some base_common =>
      dsimp only
      by_cases hbc : base_common <= 0#i128
      · rw [if_pos hbc]; simp only [WP.spec_ok, SensitivityPost]
      · rw [if_neg hbc]
        have hbc_gt : 0 < base_common.val := by scalar_tac
        apply cap_bind_wp (checked_sub_i128_u128_spec shifted_op charges)
        intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok, SensitivityPost]
        | some shifted_common =>
          dsimp only
          apply cap_bind_wp (non_negative_i128_to_u128_spec base_op)
          intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok, SensitivityPost]
          | some base_op_u =>
            dsimp only
            apply cap_bind_wp (non_negative_i128_to_u128_spec base_common)
            intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok, SensitivityPost]
            | some base_comm_u =>
              dsimp only
              have hbcu_pos : 0 < base_comm_u.val := by omega
              apply cap_bind_wp (reduce_rational_u128_spec base_op_u base_comm_u)
              intro r hr
              cases r with
              | Err _ => simp only [WP.spec_ok, SensitivityPost]
              | Ok amp =>
                dsimp only
                have hamp_q : ratU128Q amp = (base_op.val : ℚ) / (base_common.val : ℚ) := by
                  have h1 := cap_ratU128Q_of_reduce amp base_op_u.val base_comm_u.val
                    hr.2.1 hbcu_pos hr.2.2.1
                  rw [h1]
                  have hbo_q : (base_op_u.val : ℚ) = (base_op.val : ℚ) := by
                    exact_mod_cast ho2.1
                  have hbc_q : (base_comm_u.val : ℚ) = (base_common.val : ℚ) := by
                    exact_mod_cast ho3.1
                  rw [hbo_q, hbc_q]
                apply cap_bind_wp (reduced_delta_over_u128_spec shifted_op base_op_u base_op_u)
                intro r1 hr1
                cases r1 with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    bind_tc_ok, WP.spec_ok, SensitivityPost]
                | Ok op_chg =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                  apply cap_bind_wp (reduced_delta_over_u128_spec shifted_op base_op_u base_comm_u)
                  intro r2 hr2
                  cases r2 with
                  | Err _ =>
                    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                      bind_tc_ok, WP.spec_ok, SensitivityPost]
                  | Ok comm_chg =>
                    simp only [bind_tc_ok, WP.spec_ok, SensitivityPost]
                    have hop_q : ratVal op_chg =
                        ((shifted_op.val - base_op.val : Int) : ℚ) / (base_op.val : ℚ) := by
                      rw [hr1.2.2.2]
                      have hbo_int : (base_op_u.val : Int) = base_op.val := ho2.1
                      have hbo_q : (base_op_u.val : ℚ) = (base_op.val : ℚ) := by
                        exact_mod_cast ho2.1
                      rw [hbo_int, hbo_q]
                    have hcomm_q : ratVal comm_chg =
                        ((shifted_op.val - base_op.val : Int) : ℚ) / (base_common.val : ℚ) := by
                      rw [hr2.2.2.2]
                      have hbo_int : (base_op_u.val : Int) = base_op.val := ho2.1
                      have hbc_q : (base_comm_u.val : ℚ) = (base_common.val : ℚ) := by
                        exact_mod_cast ho3.1
                      rw [hbo_int, hbc_q]
                    exact ⟨hbp_gt, hbc_gt, trivial, trivial, trivial, ho, ho1,
                      ⟨hr.2.1, hr.2.2.2, hamp_q⟩,
                      ⟨hr1.2.1, hr1.2.2.1, hop_q⟩,
                      ⟨hr2.2.1, hr2.2.2.1, hcomm_q⟩⟩

/-- **DuPont capitalization leverage identity (Ch. 40, pp. 507-509)**: for any
    `.Ok` outcome with positive senior capital, common ROE decomposes exactly
    as `ROIC + (senior_capital / common_capital) * (ROIC - senior_cost_rate)`. -/
theorem capitalization_dupont_leverage_identity
    (input : KernelCapitalizationInput) (out : KernelCapitalizationAnalysis)
    (sr : RationalU128)
    (hres : evaluate_capitalization_leverage input = ok (.Ok out))
    (hsr : out.senior_cost_rate = some sr) :
    ratVal out.roe_common =
      ratVal out.roic + ratU128Q out.leverage_ratio * (ratVal out.roic - ratU128Q sr) := by
  have hspec := evaluate_capitalization_leverage_spec input
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨hcc_pos, _, htc, hce, ⟨_, _, hroic⟩, ⟨_, _, hroe⟩,
    hsr_post, ⟨_, _, hlev⟩, _, _⟩
  rw [hsr] at hsr_post
  rcases hsr_post with ⟨hsc_pos, _, _, hsr_q⟩
  rw [hroe, hroic, hlev, hsr_q]
  have hcc_q : (input.common_capital.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcc_pos)
  have hsc_q : (input.senior_capital.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hsc_pos)
  have htc_q : (out.total_capital.val : ℚ) =
      (input.senior_capital.val : ℚ) + (input.common_capital.val : ℚ) := by
    exact_mod_cast htc
  have htc_ne : (out.total_capital.val : ℚ) ≠ 0 := by
    have hpos : 0 < out.total_capital.val := by omega
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hce_q : (out.common_earnings.val : ℚ) =
      (input.operating_earnings.val : ℚ) - (input.senior_charges.val : ℚ) := by
    exact_mod_cast hce
  rw [hce_q]
  field_simp [hcc_q, hsc_q, htc_ne]
  rw [htc_q]
  ring

/-- **Capitalization leverage crossover law (Ch. 40, pp. 507-509)**: for any
    `.Ok` outcome with positive senior capital, leverage is accretive
    (`ROE > ROIC`) iff `ROIC > senior_cost_rate`, neutral (`ROE = ROIC`) iff
    `ROIC = senior_cost_rate`, and dilutive (`ROE < ROIC`) iff
    `ROIC < senior_cost_rate`. -/
theorem capitalization_leverage_crossover_law
    (input : KernelCapitalizationInput) (out : KernelCapitalizationAnalysis)
    (sr : RationalU128)
    (hres : evaluate_capitalization_leverage input = ok (.Ok out))
    (hsr : out.senior_cost_rate = some sr) :
    (ratVal out.roic > ratU128Q sr ↔ ratVal out.roe_common > ratVal out.roic) ∧
    (ratVal out.roic = ratU128Q sr ↔ ratVal out.roe_common = ratVal out.roic) ∧
    (ratVal out.roic < ratU128Q sr ↔ ratVal out.roe_common < ratVal out.roic) := by
  have hdupont := capitalization_dupont_leverage_identity input out sr hres hsr
  have hspec := evaluate_capitalization_leverage_spec input
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨hcc_pos, _, _, _, _, _, hsr_post, ⟨_, _, hlev⟩, _, _⟩
  rw [hsr] at hsr_post
  have hsc_pos : 0 < input.senior_capital.val := hsr_post.1
  have hlev_pos : 0 < ratU128Q out.leverage_ratio := by
    rw [hlev]
    have h1 : (0 : ℚ) < (input.senior_capital.val : ℚ) := by exact_mod_cast hsc_pos
    have h2 : (0 : ℚ) < (input.common_capital.val : ℚ) := by exact_mod_cast hcc_pos
    exact div_pos h1 h2
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hmul : 0 < ratU128Q out.leverage_ratio * (ratVal out.roic - ratU128Q sr) :=
        mul_pos hlev_pos (by linarith)
      linarith
    · intro h
      have hmul : 0 < ratU128Q out.leverage_ratio * (ratVal out.roic - ratU128Q sr) := by
        linarith
      have hdiff : 0 < ratVal out.roic - ratU128Q sr :=
        pos_of_mul_pos_right hmul (le_of_lt hlev_pos)
      linarith
  · constructor
    · intro h; rw [hdupont, h]; ring
    · intro h
      have hmul : ratU128Q out.leverage_ratio * (ratVal out.roic - ratU128Q sr) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with hlev0 | hdiff0
      · linarith
      · linarith
  · constructor
    · intro h
      have hmul : ratU128Q out.leverage_ratio * (ratVal out.roic - ratU128Q sr) < 0 :=
        mul_neg_of_pos_of_neg hlev_pos (by linarith)
      linarith
    · intro h
      have hmul : ratU128Q out.leverage_ratio * (ratVal out.roic - ratU128Q sr) < 0 := by
        linarith
      have hdiff : ratVal out.roic - ratU128Q sr < 0 :=
        neg_of_mul_neg_right hmul (le_of_lt hlev_pos)
      linarith

/-- **Unlevered company identity (Company A, Ch. 40, p. 507)**: for any `.Ok`
    outcome with zero senior capital, common ROE equals ROIC, senior cost rate
    is `none`, leverage ratio is `0`, and when operating earnings are positive
    the earnings amplification factor equals `1`. -/
theorem capitalization_unlevered_roe_equals_roic
    (input : KernelCapitalizationInput) (out : KernelCapitalizationAnalysis)
    (hres : evaluate_capitalization_leverage input = ok (.Ok out))
    (hsc0 : input.senior_capital.val = 0) :
    ratVal out.roe_common = ratVal out.roic ∧
    out.senior_cost_rate = none ∧
    ratU128Q out.leverage_ratio = 0 ∧
    (0 < input.operating_earnings.val →
      ∃ amp, out.earnings_amplification_factor = some amp ∧ ratU128Q amp = 1) := by
  have hspec := evaluate_capitalization_leverage_spec input
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨_, hzero_sc, htc, hce, ⟨_, _, hroic⟩, ⟨_, _, hroe⟩,
    hsr_post, ⟨_, _, hlev⟩, _, hamp_post⟩
  have hch0 : input.senior_charges.val = 0 := hzero_sc hsc0
  have htc_eq : out.total_capital.val = input.common_capital.val := by omega
  have hce_eq : out.common_earnings.val = input.operating_earnings.val := by omega
  have hroe_eq : ratVal out.roe_common = ratVal out.roic := by
    rw [hroe, hroic, htc_eq, hce_eq]
  have hsr_none : out.senior_cost_rate = none := by
    cases h : out.senior_cost_rate with
    | none => rfl
    | some sr =>
      rw [h] at hsr_post
      omega
  have hlev0 : ratU128Q out.leverage_ratio = 0 := by
    rw [hlev, hsc0]; simp
  refine ⟨hroe_eq, hsr_none, hlev0, ?_⟩
  intro hop_pos
  cases h : out.earnings_amplification_factor with
  | none =>
    rw [h] at hamp_post
    omega
  | some amp =>
    rw [h] at hamp_post
    refine ⟨amp, rfl, ?_⟩
    rw [hamp_post.2.2.2, hce_eq]
    have hop_q : (input.operating_earnings.val : ℚ) ≠ 0 := by
      exact_mod_cast (Int.ne_of_gt hop_pos)
    exact div_self hop_q

/-- **Earnings amplification identity (Ch. 40, p. 508)**: for any `.Ok` outcome
    with positive common earnings (`E > C`), the amplification factor `E / (E - C)`
    satisfies `amp ≥ 1`, strictly `amp > 1` iff `senior_charges > 0`, and
    `amp * ((E - C) / E) = 1`. -/
theorem capitalization_amplification_identity
    (input : KernelCapitalizationInput) (out : KernelCapitalizationAnalysis)
    (amp : RationalU128)
    (hres : evaluate_capitalization_leverage input = ok (.Ok out))
    (hamp : out.earnings_amplification_factor = some amp) :
    1 ≤ ratU128Q amp ∧
    (1 < ratU128Q amp ↔ 0 < input.senior_charges.val) ∧
    ratU128Q amp *
      ((out.common_earnings.val : ℚ) / (input.operating_earnings.val : ℚ)) = 1 := by
  have hspec := evaluate_capitalization_leverage_spec input
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, hce, _, _, _, _, _, hamp_post⟩
  rw [hamp] at hamp_post
  rcases hamp_post with ⟨hce_pos, _, _, hamp_q⟩
  have hop_pos : 0 < input.operating_earnings.val := by omega
  have hce_q_pos : (0 : ℚ) < (out.common_earnings.val : ℚ) := by exact_mod_cast hce_pos
  have hop_q_pos : (0 : ℚ) < (input.operating_earnings.val : ℚ) := by exact_mod_cast hop_pos
  have hce_q_ne : (out.common_earnings.val : ℚ) ≠ 0 := ne_of_gt hce_q_pos
  have hop_q_ne : (input.operating_earnings.val : ℚ) ≠ 0 := ne_of_gt hop_q_pos
  have hce_q : (out.common_earnings.val : ℚ) =
      (input.operating_earnings.val : ℚ) - (input.senior_charges.val : ℚ) := by
    exact_mod_cast hce
  have hch_nn : (0 : ℚ) ≤ (input.senior_charges.val : ℚ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hamp_q, le_div_iff₀ hce_q_pos]
    linarith
  · rw [hamp_q, lt_div_iff₀ hce_q_pos]
    constructor
    · intro h
      have hch_q : (0 : ℚ) < (input.senior_charges.val : ℚ) := by linarith
      exact_mod_cast hch_q
    · intro h
      have hch_q : (0 : ℚ) < (input.senior_charges.val : ℚ) := by exact_mod_cast h
      linarith
  · rw [hamp_q]
    field_simp [hce_q_ne, hop_q_ne]

/-- **Leverage sensitivity amplification law (Ch. 40, p. 508)**: for any `.Ok`
    outcome of `evaluate_leverage_sensitivity`, the percentage change in common
    earnings equals exactly `amplification_factor * operating_change_pct`; when
    `senior_charges > 0`, upside shifts magnify common gains strictly above the
    operating percentage gain and downside shifts magnify common losses strictly
    below the operating percentage loss. -/
theorem capitalization_sensitivity_amplification_law
    (base_op shifted_op : Std.I128) (charges : Std.U128)
    (out : KernelLeverageSensitivity)
    (hres : evaluate_leverage_sensitivity base_op shifted_op charges = ok (.Ok out)) :
    ratVal out.common_change_pct =
      ratU128Q out.amplification_factor * ratVal out.operating_change_pct ∧
    (0 < charges.val → base_op.val < shifted_op.val →
      0 < ratVal out.operating_change_pct ∧
      ratVal out.operating_change_pct < ratVal out.common_change_pct) ∧
    (0 < charges.val → shifted_op.val < base_op.val →
      ratVal out.common_change_pct < ratVal out.operating_change_pct ∧
      ratVal out.operating_change_pct < 0) := by
  have hspec := evaluate_leverage_sensitivity_spec base_op shifted_op charges
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨hbp_pos, hbc_pos, _, _, _, hbc_eq, _,
    ⟨_, _, hamp_q⟩, ⟨_, _, hop_q⟩, ⟨_, _, hcomm_q⟩⟩
  have hbp_q_pos : (0 : ℚ) < (base_op.val : ℚ) := by exact_mod_cast hbp_pos
  have hbc_q_pos : (0 : ℚ) < (out.base_common_earnings.val : ℚ) := by exact_mod_cast hbc_pos
  have hbp_q_ne : (base_op.val : ℚ) ≠ 0 := ne_of_gt hbp_q_pos
  have hbc_q_ne : (out.base_common_earnings.val : ℚ) ≠ 0 := ne_of_gt hbc_q_pos
  have hprod : ratVal out.common_change_pct =
      ratU128Q out.amplification_factor * ratVal out.operating_change_pct := by
    rw [hcomm_q, hamp_q, hop_q]
    field_simp [hbp_q_ne, hbc_q_ne]
  have hamp_gt1 : 0 < charges.val → 1 < ratU128Q out.amplification_factor := by
    intro hch
    rw [hamp_q, lt_div_iff₀ hbc_q_pos]
    have hbc_q : (out.base_common_earnings.val : ℚ) =
        (base_op.val : ℚ) - (charges.val : ℚ) := by exact_mod_cast hbc_eq
    have hch_q : (0 : ℚ) < (charges.val : ℚ) := by exact_mod_cast hch
    linarith
  refine ⟨hprod, ?_, ?_⟩
  · intro hch hup
    have hdelta_pos : (0 : ℚ) < ((shifted_op.val - base_op.val : Int) : ℚ) := by
      have : (0 : Int) < shifted_op.val - base_op.val := by omega
      exact_mod_cast this
    have hop_pos : 0 < ratVal out.operating_change_pct := by
      rw [hop_q]; exact div_pos hdelta_pos hbp_q_pos
    refine ⟨hop_pos, ?_⟩
    rw [hprod]
    have h1 := hamp_gt1 hch
    nlinarith
  · intro hch hdn
    have hdelta_neg : ((shifted_op.val - base_op.val : Int) : ℚ) < 0 := by
      have : shifted_op.val - base_op.val < 0 := by omega
      exact_mod_cast this
    have hop_neg : ratVal out.operating_change_pct < 0 := by
      rw [hop_q, div_lt_iff₀ hbp_q_pos]; linarith
    refine ⟨?_, hop_neg⟩
    rw [hprod]
    have h1 := hamp_gt1 hch
    nlinarith

/-- **Senior charge monotonicity (Ch. 40, pp. 507-509)**: holding capitalization
    and operating earnings fixed across two `.Ok` evaluations, higher senior
    charges weakly reduce common ROE; and when common earnings remain positive
    under the heavier charge burden, higher senior charges weakly increase the
    earnings amplification factor. -/
theorem capitalization_senior_charge_monotonicity
    (in1 in2 : KernelCapitalizationInput)
    (out1 out2 : KernelCapitalizationAnalysis)
    (hres1 : evaluate_capitalization_leverage in1 = ok (.Ok out1))
    (hres2 : evaluate_capitalization_leverage in2 = ok (.Ok out2))
    (hcc : in1.common_capital = in2.common_capital)
    (hop : in1.operating_earnings = in2.operating_earnings)
    (hch : in1.senior_charges.val ≤ in2.senior_charges.val) :
    ratVal out2.roe_common ≤ ratVal out1.roe_common ∧
    (∀ amp1 amp2,
      out1.earnings_amplification_factor = some amp1 →
      out2.earnings_amplification_factor = some amp2 →
      ratU128Q amp1 ≤ ratU128Q amp2) := by
  have h1 := evaluate_capitalization_leverage_spec in1
  rw [hres1, WP.spec_ok] at h1
  rcases h1 with ⟨hcc1_pos, _, _, hce1, _, ⟨_, _, hroe1⟩, _, _, _, hamp1_post⟩
  have h2 := evaluate_capitalization_leverage_spec in2
  rw [hres2, WP.spec_ok] at h2
  rcases h2 with ⟨_, _, _, hce2, _, ⟨_, _, hroe2⟩, _, _, _, hamp2_post⟩
  have hcc_q_pos : (0 : ℚ) < (in1.common_capital.val : ℚ) := by exact_mod_cast hcc1_pos
  have hce_le : (out2.common_earnings.val : ℚ) ≤ (out1.common_earnings.val : ℚ) := by
    have hint : out2.common_earnings.val ≤ out1.common_earnings.val := by
      rw [← hop] at hce2; omega
    exact_mod_cast hint
  refine ⟨?_, ?_⟩
  · rw [hroe2, hroe1, ← hcc]
    exact div_le_div_of_nonneg_right hce_le (le_of_lt hcc_q_pos)
  · intro amp1 amp2 ha1 ha2
    rw [ha1] at hamp1_post
    rw [ha2] at hamp2_post
    rcases hamp1_post with ⟨hce1_pos, _, _, ha1_q⟩
    rcases hamp2_post with ⟨hce2_pos, _, _, ha2_q⟩
    rw [ha1_q, ha2_q, ← hop]
    have hce1_q_pos : (0 : ℚ) < (out1.common_earnings.val : ℚ) := by exact_mod_cast hce1_pos
    have hce2_q_pos : (0 : ℚ) < (out2.common_earnings.val : ℚ) := by exact_mod_cast hce2_pos
    have hop_nn : (0 : ℚ) ≤ (in1.operating_earnings.val : ℚ) := by
      have : (0 : Int) ≤ in1.operating_earnings.val := by omega
      exact_mod_cast this
    exact div_le_div_of_nonneg_left hop_nn hce2_q_pos hce_le

end SecurityAnalysis
