/-
  Machine-checked proofs of Ch. 23 participating senior security allocation
  waterfall, pool conservation, Westinghouse Electric per-share dominance,
  cap monotonicity, and pool monotonicity
  (Graham and Dodd, Security Analysis, Ch. 23, pp. 303-306).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.participating
open SecurityAnalysis.Generated.wide

namespace SecurityAnalysis

/-- Exact rational value of a `RationalU128` in `ℚ`. -/
def ratU128Q (r : RationalU128) : ℚ := (r.num.val : ℚ) / (r.den.val : ℚ)

/-- Pure mathematical preferred extra payout in `ℚ` for surplus `s`,
    preferred weight `wp`, total weight `w`, and optional aggregate cap. -/
def participatingPrefExtraQ (terms : KernelParticipatingTerms) (surplus : ℕ) : ℚ :=
  let wp : ℚ := (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)
  let wc : ℚ := (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)
  let uncapped : ℚ := (surplus : ℚ) * wp / (wp + wc)
  match terms.extra_cap_per_preferred with
  | none => uncapped
  | some cap => min uncapped ((terms.preferred_shares.val : ℚ) * (cap.val : ℚ))

/-- Pure mathematical predicate holding iff the per-preferred participation cap
    strictly binds preferred's uncapped surplus share. -/
def participatingCapBindsQ (terms : KernelParticipatingTerms) (surplus : ℕ) : Prop :=
  match terms.extra_cap_per_preferred with
  | none => False
  | some cap =>
    let wp : ℚ := (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)
    let wc : ℚ := (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)
    (terms.preferred_shares.val : ℚ) * (cap.val : ℚ) < (surplus : ℚ) * wp / (wp + wc)

private theorem bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem ratU128Q_eq_of_cross (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

private theorem u128_checked_mul_wp (x y : Std.U128) :
    lift (U128.checked_mul x y) ⦃ o =>
      match o with
      | some z => z.val = x.val * y.val
      | none => True ⦄ := by
  have h := U128.checked_mul_bv_spec x y
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_mul x y with
  | none => trivial
  | some z => rw [hm] at h; exact h.2.1

private theorem u128_checked_add_wp (x y : Std.U128) :
    lift (U128.checked_add x y) ⦃ o =>
      match o with
      | some z => z.val = x.val + y.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec x y
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add x y with
  | none => trivial
  | some z => rw [hm] at h; exact h.2.1

private theorem u128_checked_sub_wp (x y : Std.U128) :
    lift (U128.checked_sub x y) ⦃ o =>
      match o with
      | some z => y.val ≤ x.val ∧ z.val = x.val - y.val
      | none => True ⦄ := by
  have h := U128.checked_sub_bv_spec x y
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_sub x y with
  | none => trivial
  | some z => rw [hm] at h; exact ⟨by omega, by omega⟩

/-- Exact rational specification of `scale_u128_by_ratio`. -/
@[step]
theorem scale_u128_by_ratio_spec (amount weight_num weight_den : Std.U128) :
    scale_u128_by_ratio amount weight_num weight_den ⦃ res =>
      match res with
      | .Ok r =>
        0 < weight_den.val ∧ 0 < r.den.val ∧
        ratU128Q r = (amount.val : ℚ) * (weight_num.val : ℚ) / (weight_den.val : ℚ)
      | .Err _ => True ⦄ := by
  unfold scale_u128_by_ratio
  by_cases hwd0 : weight_den = 0#u128
  · simp only [hwd0, ↓reduceIte, WP.spec_ok]
  · simp only [hwd0, ↓reduceIte]
    have hwd_pos : 0 < weight_den.val := by
      by_contra h0; exact hwd0 (UScalar.eq_of_val_eq (by simp; omega))
    by_cases ha0 : amount = 0#u128
    · simp only [ha0, ↓reduceIte, WP.spec_ok]
      exact ⟨hwd_pos, by norm_num, by simp [ratU128Q]⟩
    · simp only [ha0, ↓reduceIte]
      by_cases hwn0 : weight_num = 0#u128
      · simp only [hwn0, ↓reduceIte, WP.spec_ok]
        exact ⟨hwd_pos, by norm_num, by simp [ratU128Q]⟩
      · simp only [hwn0, ↓reduceIte]
        apply bind_wp (gcd_u128_spec weight_num weight_den)
        intro g1 hg1
        have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hwd_pos
        apply bind_wp (U128.div_spec (x := weight_num) (y := g1) (by omega))
        intro wn hwn
        apply bind_wp (U128.div_spec (x := weight_den) (y := g1) (by omega))
        intro wd hwd
        have hwn_mul : wn.val * g1.val = weight_num.val := by
          rw [hwn, hg1]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        have hwd_mul : wd.val * g1.val = weight_den.val := by
          rw [hwd, hg1]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hwd'_pos : 0 < wd.val := by
          by_contra h0; have hz : wd.val = 0 := by omega
          rw [hz, zero_mul] at hwd_mul; omega
        apply bind_wp (gcd_u128_spec amount wd)
        intro g2 hg2
        have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hwd'_pos
        apply bind_wp (U128.div_spec (x := amount) (y := g2) (by omega))
        intro a_red ha_red
        apply bind_wp (U128.div_spec (x := wd) (y := g2) (by omega))
        intro d_red hd_red
        have ha_mul : a_red.val * g2.val = amount.val := by
          rw [ha_red, hg2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        have hd_mul : d_red.val * g2.val = wd.val := by
          rw [hd_red, hg2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hd_pos : 0 < d_red.val := by
          by_contra h0; have hz : d_red.val = 0 := by omega
          rw [hz, zero_mul] at hd_mul; omega
        apply bind_wp (u128_checked_mul_wp a_red wn)
        intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some num =>
          have hnum_val : num.val = a_red.val * wn.val := ho
          apply bind_wp (reduce_rational_u128_spec num d_red)
          intro r hr
          cases r with
          | Err _ => simp only [WP.spec_ok]
          | Ok r1 =>
            simp only [WP.spec_ok]
            rcases hr with ⟨_, hr1_pos, hcross, _⟩
            refine ⟨hwd_pos, hr1_pos, ?_⟩
            rw [ratU128Q_eq_of_cross r1 num.val d_red.val hr1_pos hd_pos hcross]
            have hd_q : (d_red.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd_pos)
            have hwd_q : (weight_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hwd_pos)
            rw [div_eq_div_iff hd_q hwd_q]
            have hnat : num.val * weight_den.val = amount.val * weight_num.val * d_red.val := by
              calc
                num.val * weight_den.val
                    = (a_red.val * wn.val) * (wd.val * g1.val) := by rw [hnum_val, hwd_mul]
                _ = (a_red.val * wn.val) * ((d_red.val * g2.val) * g1.val) := by rw [hd_mul]
                _ = (a_red.val * g2.val) * (wn.val * g1.val) * d_red.val := by ring
                _ = amount.val * weight_num.val * d_red.val := by rw [ha_mul, hwn_mul]
            exact_mod_cast hnat

/-- Exact rational specification of `add_u128_and_rational`. -/
@[step]
theorem add_u128_and_rational_spec (base : Std.U128) (r : RationalU128) :
    add_u128_and_rational base r ⦃ res =>
      match res with
      | .Ok out =>
        0 < r.den.val ∧ 0 < out.den.val ∧
        ratU128Q out = (base.val : ℚ) + ratU128Q r
      | .Err _ => True ⦄ := by
  unfold add_u128_and_rational
  apply bind_wp (reduce_rational_u128_spec r.num r.den)
  intro r1 hr1
  cases r1 with
  | Err _ => simp only [WP.spec_ok]
  | Ok r_red =>
    rcases hr1 with ⟨hrd_pos, hred_pos, hcross1, _⟩
    have hr_eq : ratU128Q r_red = ratU128Q r := by
      unfold ratU128Q
      have h1 : (r_red.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hred_pos)
      have h2 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
      rw [div_eq_div_iff h1 h2]; exact_mod_cast hcross1
    by_cases hb0 : base = 0#u128
    · simp only [hb0, ↓reduceIte, WP.spec_ok]
      exact ⟨hrd_pos, hred_pos, by simp [hr_eq]⟩
    · simp only [hb0, ↓reduceIte]
      apply bind_wp (u128_checked_mul_wp base r_red.den)
      intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some scaled =>
        have hsc : scaled.val = base.val * r_red.den.val := ho
        apply bind_wp (u128_checked_add_wp scaled r_red.num)
        intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some num =>
          have hnv : num.val = scaled.val + r_red.num.val := ho1
          apply bind_wp (reduce_rational_u128_spec num r_red.den)
          intro r2 hr2
          cases r2 with
          | Err _ => simp only [WP.spec_ok]
          | Ok v =>
            simp only [WP.spec_ok]
            rcases hr2 with ⟨_, hv_pos, hcross2, _⟩
            refine ⟨hrd_pos, hv_pos, ?_⟩
            rw [ratU128Q_eq_of_cross v num.val r_red.den.val hv_pos hred_pos hcross2, ← hr_eq]
            unfold ratU128Q
            have hden_q : (r_red.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hred_pos)
            rw [show (num.val : ℚ) = (base.val : ℚ) * (r_red.den.val : ℚ) + (r_red.num.val : ℚ) by
              exact_mod_cast (by rw [hnv, hsc] : num.val = base.val * r_red.den.val + r_red.num.val)]
            rw [add_div, mul_div_cancel_right₀ _ hden_q]

/-- Exact rational specification of `div_rational_by_u128`. -/
@[step]
theorem div_rational_by_u128_spec (r : RationalU128) (divisor : Std.U128) :
    div_rational_by_u128 r divisor ⦃ res =>
      match res with
      | .Ok out =>
        0 < r.den.val ∧ 0 < divisor.val ∧ 0 < out.den.val ∧
        ratU128Q out = ratU128Q r / (divisor.val : ℚ)
      | .Err _ => True ⦄ := by
  unfold div_rational_by_u128
  by_cases hd0 : divisor = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
  · simp only [hd0, ↓reduceIte]
    have hdiv_pos : 0 < divisor.val := by
      by_contra h0; exact hd0 (UScalar.eq_of_val_eq (by simp; omega))
    apply bind_wp (reduce_rational_u128_spec r.num r.den)
    intro r1 hr1
    cases r1 with
    | Err _ => simp only [WP.spec_ok]
    | Ok r_red =>
      rcases hr1 with ⟨hrd_pos, hred_pos, hcross1, _⟩
      have hr_eq : ratU128Q r_red = ratU128Q r := by
        unfold ratU128Q
        have h1 : (r_red.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hred_pos)
        have h2 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
        rw [div_eq_div_iff h1 h2]; exact_mod_cast hcross1
      by_cases hnum0 : r_red.num = 0#u128
      · simp only [hnum0, ↓reduceIte, WP.spec_ok]
        have hnv : r_red.num.val = 0 := by simp [hnum0]
        refine ⟨hrd_pos, hdiv_pos, by norm_num, ?_⟩
        rw [← hr_eq]; simp [ratU128Q, hnv]
      · simp only [hnum0, ↓reduceIte]
        apply bind_wp (gcd_u128_spec r_red.num divisor)
        intro g hg
        have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hdiv_pos
        apply bind_wp (U128.div_spec (x := r_red.num) (y := g) (by omega))
        intro num hnum
        apply bind_wp (U128.div_spec (x := divisor) (y := g) (by omega))
        intro div_red hdiv_red
        have hnum_mul : num.val * g.val = r_red.num.val := by
          rw [hnum, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        have hdiv_mul : div_red.val * g.val = divisor.val := by
          rw [hdiv_red, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hdiv_red_pos : 0 < div_red.val := by
          by_contra h0; have hz : div_red.val = 0 := by omega
          rw [hz, zero_mul] at hdiv_mul; omega
        apply bind_wp (u128_checked_mul_wp r_red.den div_red)
        intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some den =>
          have hden_val : den.val = r_red.den.val * div_red.val := ho
          have hden_pos : 0 < den.val := by rw [hden_val]; exact Nat.mul_pos hred_pos hdiv_red_pos
          apply bind_wp (reduce_rational_u128_spec num den)
          intro r2 hr2
          cases r2 with
          | Err _ => simp only [WP.spec_ok]
          | Ok v =>
            simp only [WP.spec_ok]
            rcases hr2 with ⟨_, hv_pos, hcross2, _⟩
            refine ⟨hrd_pos, hdiv_pos, hv_pos, ?_⟩
            rw [ratU128Q_eq_of_cross v num.val den.val hv_pos hden_pos hcross2, ← hr_eq]
            unfold ratU128Q
            have hden_q : (den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden_pos)
            have hred_q : (r_red.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hred_pos)
            have hdiv_q : (divisor.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdiv_pos)
            rw [div_div, div_eq_div_iff hden_q (mul_ne_zero hred_q hdiv_q)]
            have hnat : num.val * (r_red.den.val * divisor.val) = r_red.num.val * den.val := by
              calc
                num.val * (r_red.den.val * divisor.val)
                    = num.val * (r_red.den.val * (div_red.val * g.val)) := by rw [hdiv_mul]
                _ = (num.val * g.val) * (r_red.den.val * div_red.val) := by ring
                _ = r_red.num.val * den.val := by rw [hnum_mul, hden_val]
            exact_mod_cast hnat

/-- Complete postcondition for a successful `evaluate_participating_allocation`. -/
structure ParticipatingPost (terms : KernelParticipatingTerms)
    (pool : Std.U128) (a : KernelParticipatingAllocation) : Prop where
  pref_pos : 0 < terms.preferred_shares.val
  comm_pos : 0 < terms.common_shares.val
  ratio_num_pos : 0 < terms.participation_ratio_num.val
  ratio_den_pos : 0 < terms.participation_ratio_den.val
  pool_eq : a.distributable_pool = pool
  prior_eq : a.preferred_prior_payout.val =
    min pool.val (terms.preferred_shares.val * terms.prior_dividend_per_preferred.val)
  catchup_eq : a.common_catchup_payout.val =
    min (pool.val - a.preferred_prior_payout.val)
        (terms.common_shares.val * terms.common_catchup_per_share.val)
  surplus_eq : a.surplus_pool.val =
    pool.val - a.preferred_prior_payout.val - a.common_catchup_payout.val
  pref_extra_den_pos : 0 < a.preferred_extra_payout.den.val
  comm_extra_den_pos : 0 < a.common_extra_payout.den.val
  pref_extra_q : ratU128Q a.preferred_extra_payout =
    participatingPrefExtraQ terms a.surplus_pool.val
  comm_extra_q : ratU128Q a.common_extra_payout =
    (a.surplus_pool.val : ℚ) - participatingPrefExtraQ terms a.surplus_pool.val
  total_pref_den_pos : 0 < a.total_preferred_payout.den.val
  total_comm_den_pos : 0 < a.total_common_payout.den.val
  total_pref_q : ratU128Q a.total_preferred_payout =
    (a.preferred_prior_payout.val : ℚ) + ratU128Q a.preferred_extra_payout
  total_comm_q : ratU128Q a.total_common_payout =
    (a.common_catchup_payout.val : ℚ) + ratU128Q a.common_extra_payout
  pref_ps_den_pos : 0 < a.preferred_per_share.den.val
  comm_ps_den_pos : 0 < a.common_per_share.den.val
  pref_ps_q : ratU128Q a.preferred_per_share =
    ratU128Q a.total_preferred_payout / (terms.preferred_shares.val : ℚ)
  comm_ps_q : ratU128Q a.common_per_share =
    ratU128Q a.total_common_payout / (terms.common_shares.val : ℚ)
  cap_binding_iff : a.cap_binding = true ↔
    participatingCapBindsQ terms a.surplus_pool.val

private theorem finalize_tail_spec
    (terms : KernelParticipatingTerms) (pool prior catchup surplus : Std.U128)
    (pref_extra comm_extra : RationalU128) (cap_flag : Bool)
    (hpref_pos : 0 < terms.preferred_shares.val)
    (hcomm_pos : 0 < terms.common_shares.val)
    (hrn_pos : 0 < terms.participation_ratio_num.val)
    (hrd_pos : 0 < terms.participation_ratio_den.val)
    (hprior : prior.val = min pool.val (terms.preferred_shares.val * terms.prior_dividend_per_preferred.val))
    (hcatch : catchup.val = min (pool.val - prior.val) (terms.common_shares.val * terms.common_catchup_per_share.val))
    (hsurp : surplus.val = pool.val - prior.val - catchup.val)
    (hpe_pos : 0 < pref_extra.den.val)
    (hce_pos : 0 < comm_extra.den.val)
    (hpe_q : ratU128Q pref_extra = participatingPrefExtraQ terms surplus.val)
    (hce_q : ratU128Q comm_extra = (surplus.val : ℚ) - participatingPrefExtraQ terms surplus.val)
    (hcap_iff : cap_flag = true ↔ participatingCapBindsQ terms surplus.val) :
    (do
      let r ← add_u128_and_rational prior pref_extra
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let r1 ← add_u128_and_rational catchup comm_extra
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue val1 =>
          let r2 ← div_rational_by_u128 val terms.preferred_shares
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val2 =>
            let r3 ← div_rational_by_u128 val1 terms.common_shares
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | .Continue val3 =>
              ok (core.result.Result.Ok
                { distributable_pool := pool, preferred_prior_payout := prior,
                  common_catchup_payout := catchup, surplus_pool := surplus,
                  preferred_extra_payout := pref_extra, common_extra_payout := comm_extra,
                  total_preferred_payout := val, total_common_payout := val1,
                  preferred_per_share := val2, common_per_share := val3,
                  cap_binding := cap_flag : KernelParticipatingAllocation })
            | .Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                KernelParticipatingAllocation (core.convert.FromSame ParticipatingKernelError) residual
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              KernelParticipatingAllocation (core.convert.FromSame ParticipatingKernelError) residual
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            KernelParticipatingAllocation (core.convert.FromSame ParticipatingKernelError) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          KernelParticipatingAllocation (core.convert.FromSame ParticipatingKernelError) residual) ⦃ res =>
      match res with
      | .Ok a => ParticipatingPost terms pool a
      | .Err _ => True ⦄ := by
  apply bind_wp (add_u128_and_rational_spec prior pref_extra)
  intro r hr
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, WP.spec_ok]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rcases hr with ⟨_, hval_pos, hval_q⟩
    apply bind_wp (add_u128_and_rational_spec catchup comm_extra)
    intro r1 hr1
    cases r1 with
    | Err _ =>
      simp only [
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok, WP.spec_ok]
    | Ok val1 =>
      simp only [bind_tc_ok]
      rcases hr1 with ⟨_, hval1_pos, hval1_q⟩
      apply bind_wp (div_rational_by_u128_spec val terms.preferred_shares)
      intro r2 hr2
      cases r2 with
      | Err _ =>
        simp only [
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok val2 =>
        simp only [bind_tc_ok]
        rcases hr2 with ⟨_, _, hval2_pos, hval2_q⟩
        apply bind_wp (div_rational_by_u128_spec val1 terms.common_shares)
        intro r3 hr3
        cases r3 with
        | Err _ =>
          simp only [
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok]
        | Ok val3 =>
          simp only [bind_tc_ok, WP.spec_ok]
          rcases hr3 with ⟨_, _, hval3_pos, hval3_q⟩
          exact
            { pref_pos := hpref_pos
              comm_pos := hcomm_pos
              ratio_num_pos := hrn_pos
              ratio_den_pos := hrd_pos
              pool_eq := rfl
              prior_eq := hprior
              catchup_eq := hcatch
              surplus_eq := hsurp
              pref_extra_den_pos := hpe_pos
              comm_extra_den_pos := hce_pos
              pref_extra_q := hpe_q
              comm_extra_q := hce_q
              total_pref_den_pos := hval_pos
              total_comm_den_pos := hval1_pos
              total_pref_q := hval_q
              total_comm_q := hval1_q
              pref_ps_den_pos := hval2_pos
              comm_ps_den_pos := hval3_pos
              pref_ps_q := hval2_q
              comm_ps_q := hval3_q
              cap_binding_iff := hcap_iff }

private theorem reduced_weights_ratio_eq
    (ps cs rn rd pw cw tw : ℕ)
    (hpw_pos : 0 < pw) (hcw_pos : 0 < cw) (htw : tw = pw + cw)
    (hcross : pw * (cs * rd) = cw * (ps * rn))
    (hps : 0 < ps) (hcs : 0 < cs) (hrn : 0 < rn) (hrd : 0 < rd) :
    (pw : ℚ) / (tw : ℚ) = ((ps : ℚ) * (rn : ℚ)) / ((ps : ℚ) * (rn : ℚ) + (cs : ℚ) * (rd : ℚ)) ∧
    (cw : ℚ) / (tw : ℚ) = ((cs : ℚ) * (rd : ℚ)) / ((ps : ℚ) * (rn : ℚ) + (cs : ℚ) * (rd : ℚ)) := by
  have htw_pos : 0 < tw := by omega
  have hwp_q : (0 : ℚ) < (ps : ℚ) * (rn : ℚ) := by positivity
  have hwc_q : (0 : ℚ) < (cs : ℚ) * (rd : ℚ) := by positivity
  have hdenom1 : (tw : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt htw_pos)
  have hdenom2 : (ps : ℚ) * (rn : ℚ) + (cs : ℚ) * (rd : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have hcr_q : (pw : ℚ) * ((cs : ℚ) * (rd : ℚ)) = (cw : ℚ) * ((ps : ℚ) * (rn : ℚ)) := by
    exact_mod_cast hcross
  have htw_q : (tw : ℚ) = (pw : ℚ) + (cw : ℚ) := by exact_mod_cast htw
  constructor
  · rw [div_eq_div_iff hdenom1 hdenom2, htw_q]; linarith
  · rw [div_eq_div_iff hdenom1 hdenom2, htw_q]; linarith

/-- **Participating Senior Security Waterfall Specification**:
    Whenever `evaluate_participating_allocation terms distributable_pool`
    returns `.Ok a`, all three waterfall tiers, exact rational extras, totals,
    and per-share claims satisfy `ParticipatingPost`. (`.Err _` outcomes are
    unconstrained.) -/
@[step]
theorem evaluate_participating_allocation_spec
    (terms : KernelParticipatingTerms) (distributable_pool : Std.U128) :
    evaluate_participating_allocation terms distributable_pool ⦃ res =>
      match res with
      | .Ok a => ParticipatingPost terms distributable_pool a
      | .Err _ => True ⦄ := by
  unfold evaluate_participating_allocation
  by_cases hps0 : terms.preferred_shares = 0#u128
  · simp only [hps0, ↓reduceIte, WP.spec_ok]
  · simp only [hps0, ↓reduceIte]
    have hps_pos : 0 < terms.preferred_shares.val := by
      by_contra h0; exact hps0 (UScalar.eq_of_val_eq (by simp; omega))
    by_cases hcs0 : terms.common_shares = 0#u128
    · simp only [hcs0, ↓reduceIte, WP.spec_ok]
    · simp only [hcs0, ↓reduceIte]
      have hcs_pos : 0 < terms.common_shares.val := by
        by_contra h0; exact hcs0 (UScalar.eq_of_val_eq (by simp; omega))
      by_cases hrn0 : terms.participation_ratio_num = 0#u128
      · simp only [hrn0, ↓reduceIte, WP.spec_ok]
      · simp only [hrn0, ↓reduceIte]
        have hrn_pos : 0 < terms.participation_ratio_num.val := by
          by_contra h0; exact hrn0 (UScalar.eq_of_val_eq (by simp; omega))
        by_cases hrd0 : terms.participation_ratio_den = 0#u128
        · simp only [hrd0, ↓reduceIte, WP.spec_ok]
        · simp only [hrd0, ↓reduceIte]
          have hrd_pos : 0 < terms.participation_ratio_den.val := by
            by_contra h0; exact hrd0 (UScalar.eq_of_val_eq (by simp; omega))
          apply bind_wp (u128_checked_mul_wp
            terms.preferred_shares terms.prior_dividend_per_preferred)
          intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some full_pref_prior =>
            have hfp : full_pref_prior.val =
                terms.preferred_shares.val * terms.prior_dividend_per_preferred.val := ho
            apply bind_wp (u128_checked_mul_wp
              terms.common_shares terms.common_catchup_per_share)
            intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some full_comm_catchup =>
              have hfc : full_comm_catchup.val =
                  terms.common_shares.val * terms.common_catchup_per_share.val := ho1
              have htier1 :
                  (if distributable_pool < full_pref_prior then ok distributable_pool
                   else ok full_pref_prior) ⦃ p =>
                    p.val = min distributable_pool.val full_pref_prior.val ⦄ := by
                by_cases hlt : distributable_pool < full_pref_prior
                · simp only [hlt, ↓reduceIte, WP.spec_ok]
                  have : distributable_pool.val < full_pref_prior.val := by
                    simpa [UScalar.lt_equiv] using hlt
                  exact (Nat.min_eq_left (Nat.le_of_lt this)).symm
                · simp only [hlt, ↓reduceIte, WP.spec_ok]
                  have : full_pref_prior.val ≤ distributable_pool.val := by
                    by_contra hgt
                    exact hlt (by simpa [UScalar.lt_equiv] using
                      (show distributable_pool.val < full_pref_prior.val by omega))
                  exact (Nat.min_eq_right this).symm
              apply bind_wp htier1
              intro prior hprior
              have hprior_le : prior.val ≤ distributable_pool.val := by
                rw [hprior]; exact Nat.min_le_left _ _
              apply bind_wp (U128.sub_spec (x := distributable_pool) (y := prior) hprior_le)
              intro rem hrem
              have hrem_v : rem.val = distributable_pool.val - prior.val := hrem.1
              have htier2 :
                  (if rem < full_comm_catchup then ok rem else ok full_comm_catchup) ⦃ c =>
                    c.val = min rem.val full_comm_catchup.val ⦄ := by
                by_cases hlt : rem < full_comm_catchup
                · simp only [hlt, ↓reduceIte, WP.spec_ok]
                  have : rem.val < full_comm_catchup.val := by
                    simpa [UScalar.lt_equiv] using hlt
                  exact (Nat.min_eq_left (Nat.le_of_lt this)).symm
                · simp only [hlt, ↓reduceIte, WP.spec_ok]
                  have : full_comm_catchup.val ≤ rem.val := by
                    by_contra hgt
                    exact hlt (by simpa [UScalar.lt_equiv] using
                      (show rem.val < full_comm_catchup.val by omega))
                  exact (Nat.min_eq_right this).symm
              apply bind_wp htier2
              intro catchup hcatchup
              have hcatch_le : catchup.val ≤ rem.val := by
                rw [hcatchup]; exact Nat.min_le_left _ _
              apply bind_wp (U128.sub_spec (x := rem) (y := catchup) hcatch_le)
              intro surplus hsurplus
              have hsurp_v : surplus.val = distributable_pool.val - prior.val - catchup.val := by
                rw [hsurplus.1, hrem_v]
              have hprior_eq : prior.val =
                  min distributable_pool.val (terms.preferred_shares.val * terms.prior_dividend_per_preferred.val) := by
                rw [hprior, hfp]
              have hcatch_eq : catchup.val =
                  min (distributable_pool.val - prior.val) (terms.common_shares.val * terms.common_catchup_per_share.val) := by
                rw [hcatchup, hrem_v, hfc]
              by_cases hsurp0 : surplus = 0#u128
              · rw [if_pos hsurp0]
                have hsv : surplus.val = 0 := by simp [hsurp0]
                have hpe0 : participatingPrefExtraQ terms surplus.val = 0 := by
                  unfold participatingPrefExtraQ
                  rw [hsv]; simp only [Nat.cast_zero, zero_mul, zero_div]
                  cases terms.extra_cap_per_preferred with
                  | none => rfl
                  | some cap => exact min_eq_left (by positivity)
                have hcap0 : false = true ↔ participatingCapBindsQ terms surplus.val := by
                  simp only [Bool.false_eq_true, false_iff, participatingCapBindsQ, hsv,
                    Nat.cast_zero, zero_mul, zero_div]
                  cases terms.extra_cap_per_preferred with
                  | none => exact id
                  | some cap =>
                    dsimp only
                    exact not_lt.mpr (by positivity)
                exact finalize_tail_spec terms distributable_pool prior catchup surplus
                  { num := 0#u128, den := 1#u128 } { num := 0#u128, den := 1#u128 } false
                  hps_pos hcs_pos hrn_pos hrd_pos hprior_eq hcatch_eq hsurp_v
                  (by norm_num) (by norm_num)
                  (by rw [hpe0]; simp [ratU128Q]) (by rw [hpe0, hsv]; simp [ratU128Q]) hcap0
              · rw [if_neg hsurp0]
                -- Cross-canceled participation weights preserve the exact ratio.
                apply bind_wp (gcd_u128_spec terms.participation_ratio_num terms.participation_ratio_den)
                intro g_ratio hg_ratio
                have hg_r_pos : 0 < g_ratio.val := by
                  rw [hg_ratio]; exact Nat.gcd_pos_of_pos_right _ hrd_pos
                apply bind_wp (U128.div_spec (x := terms.participation_ratio_num) (y := g_ratio) (by omega))
                intro rn0 hrn0_d
                apply bind_wp (U128.div_spec (x := terms.participation_ratio_den) (y := g_ratio) (by omega))
                intro rd0 hrd0_d
                have hrn0_mul : rn0.val * g_ratio.val = terms.participation_ratio_num.val := by
                  rw [hrn0_d, hg_ratio]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                have hrd0_mul : rd0.val * g_ratio.val = terms.participation_ratio_den.val := by
                  rw [hrd0_d, hg_ratio]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                have hrn0_pos : 0 < rn0.val := by
                  by_contra h0; have hz : rn0.val = 0 := by omega
                  rw [hz, zero_mul] at hrn0_mul; omega
                have hrd0_pos : 0 < rd0.val := by
                  by_contra h0; have hz : rd0.val = 0 := by omega
                  rw [hz, zero_mul] at hrd0_mul; omega
                apply bind_wp (gcd_u128_spec terms.preferred_shares terms.common_shares)
                intro g_shares hg_shares
                have hg_s_pos : 0 < g_shares.val := by
                  rw [hg_shares]; exact Nat.gcd_pos_of_pos_right _ hcs_pos
                apply bind_wp (U128.div_spec (x := terms.preferred_shares) (y := g_shares) (by omega))
                intro ps0 hps0_d
                apply bind_wp (U128.div_spec (x := terms.common_shares) (y := g_shares) (by omega))
                intro cs0 hcs0_d
                have hps0_mul : ps0.val * g_shares.val = terms.preferred_shares.val := by
                  rw [hps0_d, hg_shares]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                have hcs0_mul : cs0.val * g_shares.val = terms.common_shares.val := by
                  rw [hcs0_d, hg_shares]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                have hps0_pos : 0 < ps0.val := by
                  by_contra h0; have hz : ps0.val = 0 := by omega
                  rw [hz, zero_mul] at hps0_mul; omega
                have hcs0_pos : 0 < cs0.val := by
                  by_contra h0; have hz : cs0.val = 0 := by omega
                  rw [hz, zero_mul] at hcs0_mul; omega
                apply bind_wp (gcd_u128_spec ps0 rd0)
                intro g_ca hg_ca
                have hg_ca_pos : 0 < g_ca.val := by
                  rw [hg_ca]; exact Nat.gcd_pos_of_pos_right _ hrd0_pos
                apply bind_wp (U128.div_spec (x := ps0) (y := g_ca) (by omega))
                intro ps1 hps1_d
                apply bind_wp (U128.div_spec (x := rd0) (y := g_ca) (by omega))
                intro rd1 hrd1_d
                have hps1_mul : ps1.val * g_ca.val = ps0.val := by
                  rw [hps1_d, hg_ca]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                have hrd1_mul : rd1.val * g_ca.val = rd0.val := by
                  rw [hrd1_d, hg_ca]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                have hps1_pos : 0 < ps1.val := by
                  by_contra h0; have hz : ps1.val = 0 := by omega
                  rw [hz, zero_mul] at hps1_mul; omega
                have hrd1_pos : 0 < rd1.val := by
                  by_contra h0; have hz : rd1.val = 0 := by omega
                  rw [hz, zero_mul] at hrd1_mul; omega
                apply bind_wp (gcd_u128_spec rn0 cs0)
                intro g_cb hg_cb
                have hg_cb_pos : 0 < g_cb.val := by
                  rw [hg_cb]; exact Nat.gcd_pos_of_pos_right _ hcs0_pos
                apply bind_wp (U128.div_spec (x := rn0) (y := g_cb) (by omega))
                intro rn1 hrn1_d
                apply bind_wp (U128.div_spec (x := cs0) (y := g_cb) (by omega))
                intro cs1 hcs1_d
                have hrn1_mul : rn1.val * g_cb.val = rn0.val := by
                  rw [hrn1_d, hg_cb]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                have hcs1_mul : cs1.val * g_cb.val = cs0.val := by
                  rw [hcs1_d, hg_cb]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                have hrn1_pos : 0 < rn1.val := by
                  by_contra h0; have hz : rn1.val = 0 := by omega
                  rw [hz, zero_mul] at hrn1_mul; omega
                have hcs1_pos : 0 < cs1.val := by
                  by_contra h0; have hz : cs1.val = 0 := by omega
                  rw [hz, zero_mul] at hcs1_mul; omega
                apply bind_wp (u128_checked_mul_wp ps1 rn1)
                intro o2 ho2
                cases o2 with
                | none => simp only [WP.spec_ok]
                | some pref_weight =>
                  have hpw : pref_weight.val = ps1.val * rn1.val := ho2
                  have hpw_pos : 0 < pref_weight.val := by rw [hpw]; exact Nat.mul_pos hps1_pos hrn1_pos
                  apply bind_wp (u128_checked_mul_wp cs1 rd1)
                  intro o3 ho3
                  cases o3 with
                  | none => simp only [WP.spec_ok]
                  | some comm_weight =>
                    have hcw : comm_weight.val = cs1.val * rd1.val := ho3
                    have hcw_pos : 0 < comm_weight.val := by rw [hcw]; exact Nat.mul_pos hcs1_pos hrd1_pos
                    apply bind_wp (u128_checked_add_wp pref_weight comm_weight)
                    intro o4 ho4
                    cases o4 with
                    | none => simp only [WP.spec_ok]
                    | some total_weight =>
                      have htw : total_weight.val = pref_weight.val + comm_weight.val := ho4
                      have hcross_w : pref_weight.val * (terms.common_shares.val * terms.participation_ratio_den.val) =
                          comm_weight.val * (terms.preferred_shares.val * terms.participation_ratio_num.val) := by
                        calc
                          pref_weight.val * (terms.common_shares.val * terms.participation_ratio_den.val)
                              = (ps1.val * rn1.val) * ((cs0.val * g_shares.val) * (rd0.val * g_ratio.val)) := by
                                rw [hpw, hcs0_mul, hrd0_mul]
                          _ = (ps1.val * rn1.val) * (((cs1.val * g_cb.val) * g_shares.val) * ((rd1.val * g_ca.val) * g_ratio.val)) := by
                                rw [hcs1_mul, hrd1_mul]
                          _ = (cs1.val * rd1.val) * (((ps1.val * g_ca.val) * g_shares.val) * ((rn1.val * g_cb.val) * g_ratio.val)) := by
                                ring
                          _ = comm_weight.val * (terms.preferred_shares.val * terms.participation_ratio_num.val) := by
                                rw [hcw, hps1_mul, hrn1_mul, hps0_mul, hrn0_mul]
                      obtain ⟨hrat_p, hrat_c⟩ := reduced_weights_ratio_eq
                        terms.preferred_shares.val terms.common_shares.val
                        terms.participation_ratio_num.val terms.participation_ratio_den.val
                        pref_weight.val comm_weight.val total_weight.val
                        hpw_pos hcw_pos htw hcross_w hps_pos hcs_pos hrn_pos hrd_pos
                      have hsum_ratios :
                          ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)) /
                            ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                             (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) +
                          ((terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) /
                            ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                             (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) = 1 := by
                        have hne : (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                            (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) ≠ 0 := by
                          have h1 : (0 : ℚ) < (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) := by
                            positivity
                          have h2 : (0 : ℚ) < (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) := by
                            positivity
                          linarith
                        rw [← add_div, div_self hne]
                      cases hcap : terms.extra_cap_per_preferred with
                      | none =>
                        apply bind_wp (scale_u128_by_ratio_spec surplus pref_weight total_weight)
                        intro r hr
                        cases r with
                        | Err _ =>
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                            bind_tc_ok, WP.spec_ok]
                        | Ok val =>
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                          rcases hr with ⟨_, hval_pos, hval_q⟩
                          apply bind_wp (scale_u128_by_ratio_spec surplus comm_weight total_weight)
                          intro r1 hr1
                          cases r1 with
                          | Err _ =>
                            simp only [
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                              bind_tc_ok, WP.spec_ok]
                          | Ok val1 =>
                            simp only [bind_tc_ok]
                            rcases hr1 with ⟨_, hval1_pos, hval1_q⟩
                            have hpe_eq : ratU128Q val = participatingPrefExtraQ terms surplus.val := by
                              rw [hval_q, mul_div_assoc, hrat_p, ← mul_div_assoc]
                              simp [participatingPrefExtraQ, hcap]
                            have hce_eq : ratU128Q val1 = (surplus.val : ℚ) - participatingPrefExtraQ terms surplus.val := by
                              rw [← hpe_eq, hval_q, hval1_q, mul_div_assoc, mul_div_assoc, hrat_p, hrat_c]
                              have : (surplus.val : ℚ) *
                                  ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) /
                                    ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                                     (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) +
                                (surplus.val : ℚ) *
                                  ((terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) /
                                    ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                                     (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) =
                                (surplus.val : ℚ) := by
                                rw [← mul_add, hsum_ratios, mul_one]
                              linarith
                            have hcap_none : false = true ↔ participatingCapBindsQ terms surplus.val := by
                              simp [participatingCapBindsQ, hcap]
                            exact finalize_tail_spec terms distributable_pool prior catchup surplus
                              val val1 false hps_pos hcs_pos hrn_pos hrd_pos hprior_eq hcatch_eq hsurp_v
                              hval_pos hval1_pos hpe_eq hce_eq hcap_none
                      | some cap_per_share =>
                        apply bind_wp (u128_checked_mul_wp
                          terms.preferred_shares cap_per_share)
                        intro o5 ho5
                        cases o5 with
                        | none => simp only [WP.spec_ok]
                        | some max_extra =>
                          have hme : max_extra.val = terms.preferred_shares.val * cap_per_share.val := ho5
                          apply bind_wp (mul_u128_wide_spec surplus pref_weight)
                          intro lhs hlhs
                          apply bind_wp (mul_u128_wide_spec max_extra total_weight)
                          intro rhs hrhs
                          apply bind_wp (cmp_u256_spec lhs rhs)
                          intro ro ⟨hless, heq, hgt_ro⟩
                          have htw_q : (0 : ℚ) < (total_weight.val : ℚ) := by
                            have : 0 < total_weight.val := by omega
                            exact_mod_cast this
                          have hunc_eq : (surplus.val : ℚ) * ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)) /
                              ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                               (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) =
                              (surplus.val : ℚ) * (pref_weight.val : ℚ) / (total_weight.val : ℚ) := by
                            rw [mul_div_assoc, ← hrat_p, ← mul_div_assoc]
                          cases ro with
                          | Greater =>
                            simp only [bind_tc_ok, ↓reduceIte]
                            have hgt_nat : max_extra.val * total_weight.val < surplus.val * pref_weight.val := by
                              have h1 := hgt_ro.mp rfl; omega
                            apply bind_wp (u128_checked_sub_wp surplus max_extra)
                            intro o6 ho6
                            cases o6 with
                            | none => simp only [WP.spec_ok]
                            | some comm_extra_int =>
                              have hcei : comm_extra_int.val = surplus.val - max_extra.val ∧ max_extra.val ≤ surplus.val :=
                                ⟨ho6.2, ho6.1⟩
                              have hcap_le_unc : (max_extra.val : ℚ) ≤
                                  (surplus.val : ℚ) * (pref_weight.val : ℚ) / (total_weight.val : ℚ) := by
                                rw [le_div_iff₀ htw_q]
                                exact_mod_cast (Nat.le_of_lt hgt_nat)
                              have hpe_eq : ratU128Q { num := max_extra, den := 1#u128 } =
                                  participatingPrefExtraQ terms surplus.val := by
                                simp only [participatingPrefExtraQ, hcap, ratU128Q, hunc_eq]
                                rw [show ((terms.preferred_shares.val : ℚ) * (cap_per_share.val : ℚ)) = (max_extra.val : ℚ) by
                                  exact_mod_cast hme.symm]
                                rw [min_eq_right hcap_le_unc]
                                simp
                              have hce_eq : ratU128Q { num := comm_extra_int, den := 1#u128 } =
                                  (surplus.val : ℚ) - participatingPrefExtraQ terms surplus.val := by
                                rw [← hpe_eq]
                                simp only [ratU128Q]
                                have : (comm_extra_int.val : ℚ) = (surplus.val : ℚ) - (max_extra.val : ℚ) := by
                                  rw [hcei.1, Nat.cast_sub hcei.2]
                                simp [this]
                              have hcap_lt_unc : (max_extra.val : ℚ) <
                                  (surplus.val : ℚ) * (pref_weight.val : ℚ) / (total_weight.val : ℚ) := by
                                rw [lt_div_iff₀ htw_q]
                                exact_mod_cast hgt_nat
                              have hcap_true : true = true ↔ participatingCapBindsQ terms surplus.val := by
                                simp only [true_iff, participatingCapBindsQ, hcap, hunc_eq]
                                rw [show ((terms.preferred_shares.val : ℚ) * (cap_per_share.val : ℚ)) = (max_extra.val : ℚ) by
                                  exact_mod_cast hme.symm]
                                exact hcap_lt_unc
                              exact finalize_tail_spec terms distributable_pool prior catchup surplus
                                { num := max_extra, den := 1#u128 }
                                { num := comm_extra_int, den := 1#u128 } true
                                hps_pos hcs_pos hrn_pos hrd_pos hprior_eq hcatch_eq hsurp_v
                                (by norm_num) (by norm_num) hpe_eq hce_eq hcap_true
                          | Less =>
                            simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
                            have hle_nat : surplus.val * pref_weight.val ≤ max_extra.val * total_weight.val := by
                              have h1 := hless.mp rfl; omega
                            have hunc_le_cap : (surplus.val : ℚ) * (pref_weight.val : ℚ) / (total_weight.val : ℚ) ≤
                                (max_extra.val : ℚ) := by
                              rw [div_le_iff₀ htw_q]; exact_mod_cast hle_nat
                            apply bind_wp (scale_u128_by_ratio_spec surplus pref_weight total_weight)
                            intro r hr
                            cases r with
                            | Err _ =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                bind_tc_ok, WP.spec_ok]
                            | Ok val =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                              rcases hr with ⟨_, hval_pos, hval_q⟩
                              apply bind_wp (scale_u128_by_ratio_spec surplus comm_weight total_weight)
                              intro r1 hr1
                              cases r1 with
                              | Err _ =>
                                simp only [
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                  bind_tc_ok, WP.spec_ok]
                              | Ok val1 =>
                                simp only [bind_tc_ok]
                                rcases hr1 with ⟨_, hval1_pos, hval1_q⟩
                                have hpe_eq : ratU128Q val = participatingPrefExtraQ terms surplus.val := by
                                  simp only [participatingPrefExtraQ, hcap, hunc_eq]
                                  rw [show ((terms.preferred_shares.val : ℚ) * (cap_per_share.val : ℚ)) = (max_extra.val : ℚ) by
                                    exact_mod_cast hme.symm]
                                  rw [min_eq_left hunc_le_cap, hval_q]
                                have hce_eq : ratU128Q val1 = (surplus.val : ℚ) - participatingPrefExtraQ terms surplus.val := by
                                  rw [← hpe_eq, hval_q, hval1_q, mul_div_assoc, mul_div_assoc, hrat_p, hrat_c]
                                  have : (surplus.val : ℚ) *
                                      ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) /
                                        ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                                         (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) +
                                    (surplus.val : ℚ) *
                                      ((terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) /
                                        ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                                         (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) =
                                    (surplus.val : ℚ) := by
                                    rw [← mul_add, hsum_ratios, mul_one]
                                  linarith
                                have hcap_false : false = true ↔ participatingCapBindsQ terms surplus.val := by
                                  simp only [Bool.false_eq_true, false_iff, participatingCapBindsQ, hcap, hunc_eq]
                                  rw [show ((terms.preferred_shares.val : ℚ) * (cap_per_share.val : ℚ)) = (max_extra.val : ℚ) by
                                    exact_mod_cast hme.symm]
                                  exact not_lt.mpr hunc_le_cap
                                exact finalize_tail_spec terms distributable_pool prior catchup surplus
                                  val val1 false hps_pos hcs_pos hrn_pos hrd_pos hprior_eq hcatch_eq hsurp_v
                                  hval_pos hval1_pos hpe_eq hce_eq hcap_false
                          | Equal =>
                            simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
                            have hle_nat : surplus.val * pref_weight.val ≤ max_extra.val * total_weight.val := by
                              have h1 := heq.mp rfl; omega
                            have hunc_le_cap : (surplus.val : ℚ) * (pref_weight.val : ℚ) / (total_weight.val : ℚ) ≤
                                (max_extra.val : ℚ) := by
                              rw [div_le_iff₀ htw_q]; exact_mod_cast hle_nat
                            apply bind_wp (scale_u128_by_ratio_spec surplus pref_weight total_weight)
                            intro r hr
                            cases r with
                            | Err _ =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                bind_tc_ok, WP.spec_ok]
                            | Ok val =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                              rcases hr with ⟨_, hval_pos, hval_q⟩
                              apply bind_wp (scale_u128_by_ratio_spec surplus comm_weight total_weight)
                              intro r1 hr1
                              cases r1 with
                              | Err _ =>
                                simp only [
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                  bind_tc_ok, WP.spec_ok]
                              | Ok val1 =>
                                simp only [bind_tc_ok]
                                rcases hr1 with ⟨_, hval1_pos, hval1_q⟩
                                have hpe_eq : ratU128Q val = participatingPrefExtraQ terms surplus.val := by
                                  simp only [participatingPrefExtraQ, hcap, hunc_eq]
                                  rw [show ((terms.preferred_shares.val : ℚ) * (cap_per_share.val : ℚ)) = (max_extra.val : ℚ) by
                                    exact_mod_cast hme.symm]
                                  rw [min_eq_left hunc_le_cap, hval_q]
                                have hce_eq : ratU128Q val1 = (surplus.val : ℚ) - participatingPrefExtraQ terms surplus.val := by
                                  rw [← hpe_eq, hval_q, hval1_q, mul_div_assoc, mul_div_assoc, hrat_p, hrat_c]
                                  have : (surplus.val : ℚ) *
                                      ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) /
                                        ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                                         (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) +
                                    (surplus.val : ℚ) *
                                      ((terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) /
                                        ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                                         (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) =
                                    (surplus.val : ℚ) := by
                                    rw [← mul_add, hsum_ratios, mul_one]
                                  linarith
                                have hcap_false : false = true ↔ participatingCapBindsQ terms surplus.val := by
                                  simp only [Bool.false_eq_true, false_iff, participatingCapBindsQ, hcap, hunc_eq]
                                  rw [show ((terms.preferred_shares.val : ℚ) * (cap_per_share.val : ℚ)) = (max_extra.val : ℚ) by
                                    exact_mod_cast hme.symm]
                                  exact not_lt.mpr hunc_le_cap
                                exact finalize_tail_spec terms distributable_pool prior catchup surplus
                                  val val1 false hps_pos hcs_pos hrn_pos hrd_pos hprior_eq hcatch_eq hsurp_v
                                  hval_pos hval1_pos hpe_eq hce_eq hcap_false

/-- **Exact Pool Conservation**:
    Total preferred payout plus total common payout equals `distributable_pool`
    exactly as rationals with zero rounding leak. -/
theorem participating_pool_conservation
    (terms : KernelParticipatingTerms) (pool : Std.U128) :
    evaluate_participating_allocation terms pool ⦃ res =>
      match res with
      | .Ok a => ratU128Q a.total_preferred_payout + ratU128Q a.total_common_payout = (pool.val : ℚ)
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok a =>
    dsimp only at hres ⊢
    rw [hres.total_pref_q, hres.total_comm_q, hres.pref_extra_q, hres.comm_extra_q]
    have hprior_le : a.preferred_prior_payout.val ≤ pool.val := by
      rw [hres.prior_eq]; exact Nat.min_le_left _ _
    have hcatch_le : a.common_catchup_payout.val ≤ pool.val - a.preferred_prior_payout.val := by
      rw [hres.catchup_eq]; exact Nat.min_le_left _ _
    have hsum_nat : a.preferred_prior_payout.val + a.common_catchup_payout.val + a.surplus_pool.val = pool.val := by
      have := hres.surplus_eq; omega
    have hsum_q : (a.preferred_prior_payout.val : ℚ) + (a.common_catchup_payout.val : ℚ) +
        (a.surplus_pool.val : ℚ) = (pool.val : ℚ) := by exact_mod_cast hsum_nat
    linarith

/-- **Graham & Dodd's Westinghouse Electric Dominance Theorem (Ch. 23, p. 305)**:
    For any unlimited participating preferred whose prior dividend is at least
    common's catch-up equalization and whose per-share participation weight is
    at least 1:1 (`ratio_num ≥ ratio_den`), preferred's per-share payout is
    never less than common's per-share payout for ANY distributable pool. -/
theorem participating_westinghouse_dominance
    (terms : KernelParticipatingTerms) (pool : Std.U128)
    (hunlim : terms.extra_cap_per_preferred = none)
    (hprior_ge : terms.common_catchup_per_share.val ≤ terms.prior_dividend_per_preferred.val)
    (hratio_ge : terms.participation_ratio_den.val ≤ terms.participation_ratio_num.val) :
    evaluate_participating_allocation terms pool ⦃ res =>
      match res with
      | .Ok a => ratU128Q a.common_per_share ≤ ratU128Q a.preferred_per_share
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok a =>
    dsimp only at hres ⊢
    have hps_q : (0 : ℚ) < (terms.preferred_shares.val : ℚ) := by exact_mod_cast hres.pref_pos
    have hcs_q : (0 : ℚ) < (terms.common_shares.val : ℚ) := by exact_mod_cast hres.comm_pos
    rw [hres.pref_ps_q, hres.comm_ps_q, hres.total_pref_q, hres.total_comm_q,
        hres.pref_extra_q, hres.comm_extra_q]
    by_cases hsurp0 : a.surplus_pool.val = 0
    · -- No surplus: either Tier 1 (common gets 0) or Tier 2 (preferred gets full prior, common ≤ catchup ≤ prior).
      have hpe0 : participatingPrefExtraQ terms a.surplus_pool.val = 0 := by
        simp [participatingPrefExtraQ, hunlim, hsurp0]
      rw [hpe0, hsurp0]; simp only [Nat.cast_zero, add_zero, sub_self]
      by_cases htier1 : pool.val ≤ terms.preferred_shares.val * terms.prior_dividend_per_preferred.val
      · have hp_eq : a.preferred_prior_payout.val = pool.val := by
          rw [hres.prior_eq, Nat.min_eq_left htier1]
        have hc_eq : a.common_catchup_payout.val = 0 := by
          rw [hres.catchup_eq, hp_eq, Nat.sub_self]; simp
        rw [hc_eq]; simp only [Nat.cast_zero, zero_div]
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hps_q)
      · have hp_eq : a.preferred_prior_payout.val =
            terms.preferred_shares.val * terms.prior_dividend_per_preferred.val := by
          rw [hres.prior_eq, Nat.min_eq_right (by omega)]
        have hc_le : a.common_catchup_payout.val ≤
            terms.common_shares.val * terms.common_catchup_per_share.val := by
          rw [hres.catchup_eq]; exact Nat.min_le_right _ _
        have hc_div : (a.common_catchup_payout.val : ℚ) / (terms.common_shares.val : ℚ) ≤
            (terms.common_catchup_per_share.val : ℚ) := by
          rw [div_le_iff₀ hcs_q]
          have : (a.common_catchup_payout.val : ℚ) ≤
              (terms.common_shares.val : ℚ) * (terms.common_catchup_per_share.val : ℚ) := by
            exact_mod_cast hc_le
          linarith
        have hp_div : (a.preferred_prior_payout.val : ℚ) / (terms.preferred_shares.val : ℚ) =
            (terms.prior_dividend_per_preferred.val : ℚ) := by
          rw [div_eq_iff (ne_of_gt hps_q)]
          have : (a.preferred_prior_payout.val : ℚ) =
              (terms.preferred_shares.val : ℚ) * (terms.prior_dividend_per_preferred.val : ℚ) := by
            exact_mod_cast hp_eq
          linarith
        have hpg_q : (terms.common_catchup_per_share.val : ℚ) ≤
            (terms.prior_dividend_per_preferred.val : ℚ) := by exact_mod_cast hprior_ge
        linarith
    · -- Positive surplus: Tier 1 and Tier 2 are both full, and preferred gets ratio_num/ratio_den ≥ 1 per share.
      have hsurp_pos : 0 < a.surplus_pool.val := Nat.pos_of_ne_zero hsurp0
      have hprior_full : a.preferred_prior_payout.val =
          terms.preferred_shares.val * terms.prior_dividend_per_preferred.val := by
        have hse := hres.surplus_eq
        have hpe := hres.prior_eq
        rcases Nat.le_total pool.val (terms.preferred_shares.val * terms.prior_dividend_per_preferred.val) with hle | hle
        · rw [Nat.min_eq_left hle] at hpe; omega
        · rw [Nat.min_eq_right hle] at hpe; exact hpe
      have hcatch_full : a.common_catchup_payout.val =
          terms.common_shares.val * terms.common_catchup_per_share.val := by
        have hse := hres.surplus_eq
        have hce := hres.catchup_eq
        rcases Nat.le_total (pool.val - a.preferred_prior_payout.val)
            (terms.common_shares.val * terms.common_catchup_per_share.val) with hle | hle
        · rw [Nat.min_eq_left hle] at hce; omega
        · rw [Nat.min_eq_right hle] at hce; exact hce
      have hwp_pos : (0 : ℚ) < (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) := by
        have : (0 : ℚ) < (terms.participation_ratio_num.val : ℚ) := by exact_mod_cast hres.ratio_num_pos
        positivity
      have hwc_pos : (0 : ℚ) < (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) := by
        have : (0 : ℚ) < (terms.participation_ratio_den.val : ℚ) := by exact_mod_cast hres.ratio_den_pos
        positivity
      have hwt_pos : (0 : ℚ) <
          (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
          (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) := by linarith
      have hwt_ne : (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
          (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) ≠ 0 := ne_of_gt hwt_pos
      simp only [participatingPrefExtraQ, hunlim]
      have hpref_base : (a.preferred_prior_payout.val : ℚ) / (terms.preferred_shares.val : ℚ) =
          (terms.prior_dividend_per_preferred.val : ℚ) := by
        rw [div_eq_iff (ne_of_gt hps_q)]
        have : (a.preferred_prior_payout.val : ℚ) =
            (terms.preferred_shares.val : ℚ) * (terms.prior_dividend_per_preferred.val : ℚ) := by
          exact_mod_cast hprior_full
        linarith
      have hcomm_base : (a.common_catchup_payout.val : ℚ) / (terms.common_shares.val : ℚ) =
          (terms.common_catchup_per_share.val : ℚ) := by
        rw [div_eq_iff (ne_of_gt hcs_q)]
        have : (a.common_catchup_payout.val : ℚ) =
            (terms.common_shares.val : ℚ) * (terms.common_catchup_per_share.val : ℚ) := by
          exact_mod_cast hcatch_full
        linarith
      have hpref_extra_ps :
          ((a.surplus_pool.val : ℚ) * ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)) /
            ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
             (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) /
            (terms.preferred_shares.val : ℚ) =
          (a.surplus_pool.val : ℚ) * (terms.participation_ratio_num.val : ℚ) /
            ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
             (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) := by
        rw [div_div, div_eq_div_iff (mul_ne_zero hwt_ne (ne_of_gt hps_q)) hwt_ne]; ring
      have hcomm_extra_ps :
          ((a.surplus_pool.val : ℚ) -
            (a.surplus_pool.val : ℚ) * ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)) /
              ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
               (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ))) /
            (terms.common_shares.val : ℚ) =
          (a.surplus_pool.val : ℚ) * (terms.participation_ratio_den.val : ℚ) /
            ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
             (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) := by
        have hnum_sub :
            (a.surplus_pool.val : ℚ) -
              (a.surplus_pool.val : ℚ) * ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)) /
                ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
                 (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) =
            (a.surplus_pool.val : ℚ) * ((terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) /
              ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
               (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) := by
          rw [eq_div_iff hwt_ne, sub_mul, div_mul_cancel₀ _ hwt_ne]; ring
        rw [hnum_sub, div_div, div_eq_div_iff (mul_ne_zero hwt_ne (ne_of_gt hcs_q)) hwt_ne]; ring
      rw [add_div, add_div, hpref_base, hcomm_base, hpref_extra_ps, hcomm_extra_ps]
      have hpg_q : (terms.common_catchup_per_share.val : ℚ) ≤
          (terms.prior_dividend_per_preferred.val : ℚ) := by exact_mod_cast hprior_ge
      have hrg_q : (terms.participation_ratio_den.val : ℚ) ≤
          (terms.participation_ratio_num.val : ℚ) := by exact_mod_cast hratio_ge
      have hsurp_nn : (0 : ℚ) ≤ (a.surplus_pool.val : ℚ) := by positivity
      have hextra_le :
          (a.surplus_pool.val : ℚ) * (terms.participation_ratio_den.val : ℚ) /
            ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
             (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) ≤
          (a.surplus_pool.val : ℚ) * (terms.participation_ratio_num.val : ℚ) /
            ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
             (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrg_q hsurp_nn) (le_of_lt hwt_pos)
      linarith

/-- **Cap Monotonicity (Unlimited ≥ Capped ≥ Straight Preferred)**:
    Raising or removing `extra_cap_per_preferred` on identical base terms and
    pool never decreases preferred's total payout and never increases common's. -/
theorem participating_cap_monotonicity
    (t1 t2 : KernelParticipatingTerms) (pool : Std.U128)
    (hsame_ps : t1.preferred_shares = t2.preferred_shares)
    (hsame_cs : t1.common_shares = t2.common_shares)
    (hsame_prior : t1.prior_dividend_per_preferred = t2.prior_dividend_per_preferred)
    (hsame_catch : t1.common_catchup_per_share = t2.common_catchup_per_share)
    (hsame_rn : t1.participation_ratio_num = t2.participation_ratio_num)
    (hsame_rd : t1.participation_ratio_den = t2.participation_ratio_den)
    (hcap_le : match t1.extra_cap_per_preferred, t2.extra_cap_per_preferred with
      | _, none => True
      | some c1, some c2 => c1.val ≤ c2.val
      | none, some _ => False) :
    (do
      let r1 ← evaluate_participating_allocation t1 pool
      let r2 ← evaluate_participating_allocation t2 pool
      ok (r1, r2)) ⦃ p =>
      match p.1, p.2 with
      | .Ok a1, .Ok a2 =>
        ratU128Q a1.total_preferred_payout ≤ ratU128Q a2.total_preferred_payout ∧
        ratU128Q a2.total_common_payout ≤ ratU128Q a1.total_common_payout
      | _, _ => True ⦄ := by
  apply bind_wp (evaluate_participating_allocation_spec t1 pool)
  intro r1 hr1
  apply bind_wp (evaluate_participating_allocation_spec t2 pool)
  intro r2 hr2
  simp only [WP.spec_ok]
  cases r1 with
  | Err _ => trivial
  | Ok a1 =>
    cases r2 with
    | Err _ => trivial
    | Ok a2 =>
      dsimp only at hr1 hr2 ⊢
      have hpr : a1.preferred_prior_payout.val = a2.preferred_prior_payout.val := by
        rw [hr1.prior_eq, hr2.prior_eq, hsame_ps, hsame_prior]
      have hca : a1.common_catchup_payout.val = a2.common_catchup_payout.val := by
        rw [hr1.catchup_eq, hr2.catchup_eq, hpr, hsame_cs, hsame_catch]
      have hsu : a1.surplus_pool.val = a2.surplus_pool.val := by
        rw [hr1.surplus_eq, hr2.surplus_eq, hpr, hca]
      have hextra_le : participatingPrefExtraQ t1 a1.surplus_pool.val ≤
          participatingPrefExtraQ t2 a2.surplus_pool.val := by
        rw [← hsu]
        unfold participatingPrefExtraQ
        rw [hsame_ps, hsame_cs, hsame_rn, hsame_rd]
        cases hc1 : t1.extra_cap_per_preferred <;> cases hc2 : t2.extra_cap_per_preferred
        · exact le_refl _
        · rw [hc1, hc2] at hcap_le; exact False.elim hcap_le
        · exact min_le_left _ _
        · rw [hc1, hc2] at hcap_le
          apply min_le_min_left
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcap_le) (by positivity)
      rw [hr1.total_pref_q, hr2.total_pref_q, hr1.total_comm_q, hr2.total_comm_q,
          hr1.pref_extra_q, hr2.pref_extra_q, hr1.comm_extra_q, hr2.comm_extra_q]
      rw [hsu] at hextra_le
      rw [hpr, hca, hsu]
      constructor <;> linarith

/-- **Pool Monotonicity**:
    Increasing the distributable pool (`pool1 ≤ pool2`) under identical
    contractual terms never decreases preferred's total payout and never
    decreases common's total payout. -/
theorem participating_pool_monotonicity
    (terms : KernelParticipatingTerms) (pool1 pool2 : Std.U128)
    (hle : pool1.val ≤ pool2.val) :
    (do
      let r1 ← evaluate_participating_allocation terms pool1
      let r2 ← evaluate_participating_allocation terms pool2
      ok (r1, r2)) ⦃ p =>
      match p.1, p.2 with
      | .Ok a1, .Ok a2 =>
        ratU128Q a1.total_preferred_payout ≤ ratU128Q a2.total_preferred_payout ∧
        ratU128Q a1.total_common_payout ≤ ratU128Q a2.total_common_payout
      | _, _ => True ⦄ := by
  apply bind_wp (evaluate_participating_allocation_spec terms pool1)
  intro r1 hr1
  apply bind_wp (evaluate_participating_allocation_spec terms pool2)
  intro r2 hr2
  simp only [WP.spec_ok]
  cases r1 with
  | Err _ => trivial
  | Ok a1 =>
    cases r2 with
    | Err _ => trivial
    | Ok a2 =>
      dsimp only at hr1 hr2 ⊢
      have hpr_le : a1.preferred_prior_payout.val ≤ a2.preferred_prior_payout.val := by
        rw [hr1.prior_eq, hr2.prior_eq]; exact min_le_min_right _ hle
      have hrem_le : pool1.val - a1.preferred_prior_payout.val ≤
          pool2.val - a2.preferred_prior_payout.val := by
        have h1 := hr1.prior_eq; have h2 := hr2.prior_eq
        rcases Nat.le_total pool1.val (terms.preferred_shares.val * terms.prior_dividend_per_preferred.val) with h1l | h1g
        · rw [Nat.min_eq_left h1l] at h1; omega
        · rw [Nat.min_eq_right h1g] at h1
          rw [Nat.min_eq_right (le_trans h1g hle)] at h2
          omega
      have hca_le : a1.common_catchup_payout.val ≤ a2.common_catchup_payout.val := by
        rw [hr1.catchup_eq, hr2.catchup_eq]; exact min_le_min_right _ hrem_le
      have hsu_le : a1.surplus_pool.val ≤ a2.surplus_pool.val := by
        have h1 := hr1.catchup_eq; have h2 := hr2.catchup_eq
        have hs1 := hr1.surplus_eq; have hs2 := hr2.surplus_eq
        rcases Nat.le_total (pool1.val - a1.preferred_prior_payout.val)
            (terms.common_shares.val * terms.common_catchup_per_share.val) with h1l | h1g
        · rw [Nat.min_eq_left h1l] at h1; omega
        · rw [Nat.min_eq_right h1g] at h1
          rw [Nat.min_eq_right (le_trans h1g hrem_le)] at h2
          omega
      have hwp_pos : (0 : ℚ) < (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) := by
        have : (0 : ℚ) < (terms.preferred_shares.val : ℚ) := by exact_mod_cast hr1.pref_pos
        have : (0 : ℚ) < (terms.participation_ratio_num.val : ℚ) := by exact_mod_cast hr1.ratio_num_pos
        positivity
      have hwc_pos : (0 : ℚ) < (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) := by
        have : (0 : ℚ) < (terms.common_shares.val : ℚ) := by exact_mod_cast hr1.comm_pos
        have : (0 : ℚ) < (terms.participation_ratio_den.val : ℚ) := by exact_mod_cast hr1.ratio_den_pos
        positivity
      have hwt_pos : (0 : ℚ) <
          (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
          (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ) := by linarith
      have hsu_q : (a1.surplus_pool.val : ℚ) ≤ (a2.surplus_pool.val : ℚ) := by exact_mod_cast hsu_le
      have hpe_le : participatingPrefExtraQ terms a1.surplus_pool.val ≤
          participatingPrefExtraQ terms a2.surplus_pool.val := by
        unfold participatingPrefExtraQ
        have hunc_le :
            (a1.surplus_pool.val : ℚ) * ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)) /
              ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
               (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) ≤
            (a2.surplus_pool.val : ℚ) * ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)) /
              ((terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ) +
               (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsu_q (le_of_lt hwp_pos)) (le_of_lt hwt_pos)
        cases terms.extra_cap_per_preferred with
        | none => exact hunc_le
        | some cap => exact min_le_min_right _ hunc_le
      have hce_le :
          (a1.surplus_pool.val : ℚ) - participatingPrefExtraQ terms a1.surplus_pool.val ≤
          (a2.surplus_pool.val : ℚ) - participatingPrefExtraQ terms a2.surplus_pool.val := by
        -- Preferred's marginal share of surplus is in [0, 1], so common's share is non-decreasing.
        have hdiff_le : participatingPrefExtraQ terms a2.surplus_pool.val -
            participatingPrefExtraQ terms a1.surplus_pool.val ≤
            (a2.surplus_pool.val : ℚ) - (a1.surplus_pool.val : ℚ) := by
          unfold participatingPrefExtraQ
          set wp : ℚ := (terms.preferred_shares.val : ℚ) * (terms.participation_ratio_num.val : ℚ)
          set wc : ℚ := (terms.common_shares.val : ℚ) * (terms.participation_ratio_den.val : ℚ)
          have hwt_ne : wp + wc ≠ 0 := ne_of_gt hwt_pos
          have hunc_diff :
              (a2.surplus_pool.val : ℚ) * wp / (wp + wc) - (a1.surplus_pool.val : ℚ) * wp / (wp + wc) ≤
              (a2.surplus_pool.val : ℚ) - (a1.surplus_pool.val : ℚ) := by
            have h1 : (a2.surplus_pool.val : ℚ) * wp / (wp + wc) - (a1.surplus_pool.val : ℚ) * wp / (wp + wc) =
                ((a2.surplus_pool.val : ℚ) - (a1.surplus_pool.val : ℚ)) * (wp / (wp + wc)) := by
              rw [← sub_div, ← sub_mul, mul_div_assoc]
            have hfrac_le : wp / (wp + wc) ≤ 1 := by rw [div_le_iff₀ hwt_pos]; linarith
            rw [h1]
            nlinarith
          dsimp only
          cases terms.extra_cap_per_preferred with
          | none => exact hunc_diff
          | some cap =>
            dsimp only
            set M : ℚ := (terms.preferred_shares.val : ℚ) * (cap.val : ℚ)
            rcases le_total ((a1.surplus_pool.val : ℚ) * wp / (wp + wc)) M with h1 | h1 <;>
            rcases le_total ((a2.surplus_pool.val : ℚ) * wp / (wp + wc)) M with h2 | h2
            · rw [min_eq_left h1, min_eq_left h2]; exact hunc_diff
            · rw [min_eq_left h1, min_eq_right h2]; linarith
            · rw [min_eq_right h1, min_eq_left h2]; linarith
            · rw [min_eq_right h1, min_eq_right h2]; linarith
        linarith
      rw [hr1.total_pref_q, hr2.total_pref_q, hr1.total_comm_q, hr2.total_comm_q,
          hr1.pref_extra_q, hr2.pref_extra_q, hr1.comm_extra_q, hr2.comm_extra_q]
      have hpr_q : (a1.preferred_prior_payout.val : ℚ) ≤ (a2.preferred_prior_payout.val : ℚ) := by
        exact_mod_cast hpr_le
      have hca_q : (a1.common_catchup_payout.val : ℚ) ≤ (a2.common_catchup_payout.val : ℚ) := by
        exact_mod_cast hca_le
      constructor <;> linarith

end SecurityAnalysis
