/-
  Machine-checked proofs of Ch. 19 investment-trust and collateralized-portfolio
  asset-margin maintenance covenants, forced-liquidation cure multipliers and
  the `m = 2` amplification/damping crossover, underwater insolvency cliffs,
  dividend-gating and new-debt issuance headroom soundness and sharpness,
  dividend/issuance duality, compliant and unlevered identities, and
  asset/debt/ratio monotonicity
  (Graham and Dodd, Security Analysis, Ch. 19, pp. 247-248, fn. 6).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.collateral_margin_covenant

namespace SecurityAnalysis

private theorem cmc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem cmc_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem cmc_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem cmc_ratio_ord_eq_spec (a b : RatioOrdering) :
    wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases a <;> cases b <;> simp [wide.RatioOrdering.read_discriminant]

private theorem cmc_cmp_u256_wp (lhs rhs : U256) :
    wide.cmp_u256 lhs rhs ⦃ ord =>
      (ord = RatioOrdering.Less ↔ u256Val lhs < u256Val rhs) ∧
      (ord = RatioOrdering.Equal ↔ u256Val lhs = u256Val rhs) ∧
      (ord = RatioOrdering.Greater ↔ u256Val lhs > u256Val rhs) ⦄ := by
  obtain ⟨ord, hord_eq, hord_spec⟩ := WP.spec_imp_exists (cmp_u256_spec lhs rhs)
  rw [hord_eq, WP.spec_ok]; unfold u256Val; exact hord_spec

private theorem cmc_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ d => d.val = a.val - b.val ⦄ := by
  step as ⟨d, hd⟩
  scalar_tac

private theorem cmc_ratio_lt_spec (a_num a_den b_num b_den : Std.U128) :
    collateral_margin_covenant.ratio_lt a_num a_den b_num b_den ⦃ b =>
      b = decide (a_num.val * b_den.val < b_num.val * a_den.val) ⦄ := by
  unfold collateral_margin_covenant.ratio_lt
  apply cmc_bind_wp (cmc_mul_u128_wide_wp a_num b_den); intro lhs hlhs
  apply cmc_bind_wp (cmc_mul_u128_wide_wp b_num a_den); intro rhs hrhs
  apply cmc_bind_wp (cmc_cmp_u256_wp lhs rhs); intro ro hro
  apply cmc_bind_wp (cmc_ratio_ord_eq_spec ro RatioOrdering.Less); intro b hb
  rw [WP.spec_ok]
  rcases hro with ⟨hlt, _, _⟩
  rw [hlhs, hrhs] at hlt
  cases b
  · symm; rw [decide_eq_false_iff_not]; intro h; have := hb.mpr (hlt.mpr h); simp at this
  · symm; rw [decide_eq_true_eq]; exact hlt.mp (hb.mp rfl)

/-- Exact postcondition predicate for `compute_cure_outputs`. -/
def CureSpec (input : KernelCollateralMarginInput) (cure : CureOutputs) : Prop :=
  (cure.maintenance_breached =
    decide (input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
      input.funded_debt.val * input.maintenance_ratio_num.val)) ∧
  0 < cure.shortfall.den.val ∧
  Nat.Coprime cure.shortfall.num.val cure.shortfall.den.val ∧
  (if input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
      input.funded_debt.val * input.maintenance_ratio_num.val
   then
     cure.shortfall.num.val * input.maintenance_ratio_den.val =
       (input.funded_debt.val * input.maintenance_ratio_num.val -
         input.portfolio_asset_value.val * input.maintenance_ratio_den.val) *
         cure.shortfall.den.val ∧
     (if input.portfolio_asset_value.val ≤ input.funded_debt.val
      then
        cure.required_liquidation = none ∧
        cure.post_assets = none ∧
        cure.post_debt = none
      else
        ∃ s pa pd : RationalU128,
          cure.required_liquidation = some s ∧
          cure.post_assets = some pa ∧
          cure.post_debt = some pd ∧
          0 < s.den.val ∧ Nat.Coprime s.num.val s.den.val ∧
          0 < pa.den.val ∧ Nat.Coprime pa.num.val pa.den.val ∧
          0 < pd.den.val ∧ Nat.Coprime pd.num.val pd.den.val ∧
          s.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) =
            (input.funded_debt.val * input.maintenance_ratio_num.val -
              input.portfolio_asset_value.val * input.maintenance_ratio_den.val) * s.den.val ∧
          pa.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) =
            (input.portfolio_asset_value.val - input.funded_debt.val) *
              input.maintenance_ratio_num.val * pa.den.val ∧
          pd.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) =
            (input.portfolio_asset_value.val - input.funded_debt.val) *
              input.maintenance_ratio_den.val * pd.den.val)
   else
     cure.shortfall = { num := 0#u128, den := 1#u128 } ∧
     cure.required_liquidation = some { num := 0#u128, den := 1#u128 } ∧
     cure.post_assets = some { num := input.portfolio_asset_value, den := 1#u128 } ∧
     cure.post_debt = some { num := input.funded_debt, den := 1#u128 })

private theorem cmc_compute_cure_outputs_spec (input : KernelCollateralMarginInput)
    (_hm_den : 0 < input.maintenance_ratio_den.val)
    (hm_gt : input.maintenance_ratio_den.val < input.maintenance_ratio_num.val) :
    collateral_margin_covenant.compute_cure_outputs input ⦃ o =>
      match o with
      | none => True
      | some cure => CureSpec input cure ⦄ := by
  unfold collateral_margin_covenant.compute_cure_outputs
  apply cmc_bind_wp (cmc_mul_u128_wide_wp input.portfolio_asset_value input.maintenance_ratio_den)
  intro asset_scaled has
  apply cmc_bind_wp (cmc_mul_u128_wide_wp input.funded_debt input.maintenance_ratio_num)
  intro req_scaled hrs
  apply cmc_bind_wp (cmc_cmp_u256_wp asset_scaled req_scaled); intro ro hro
  apply cmc_bind_wp (cmc_ratio_ord_eq_spec ro RatioOrdering.Less); intro breached hbr
  rcases hro with ⟨hlt, _, _⟩
  rw [has, hrs] at hlt
  have hbr_eq : breached = decide (input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
      input.funded_debt.val * input.maintenance_ratio_num.val) := by
    cases breached
    · symm; rw [decide_eq_false_iff_not]; intro h; have := hbr.mpr (hlt.mpr h); simp at this
    · symm; rw [decide_eq_true_eq]; exact hlt.mp (hbr.mp rfl)
  split
  next hbr_true =>
    have hlt_val : input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
        input.funded_debt.val * input.maintenance_ratio_num.val := by
      have : decide (input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
          input.funded_debt.val * input.maintenance_ratio_num.val) = true := by
        rw [← hbr_eq]; exact hbr_true
      exact of_decide_eq_true this
    apply cmc_bind_wp (sub_u256_spec req_scaled asset_scaled); intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some shortfall_w =>
      dsimp only at ho; rw [has, hrs] at ho
      have hsf_val : u256Val shortfall_w =
          input.funded_debt.val * input.maintenance_ratio_num.val -
          input.portfolio_asset_value.val * input.maintenance_ratio_den.val := by omega
      apply cmc_bind_wp (reduce_u256_over_u128_spec shortfall_w input.maintenance_ratio_den)
      intro o1 ho1
      cases o1 with
      | none => rw [WP.spec_ok]; trivial
      | some p =>
        rcases p with ⟨sf_num, sf_den⟩
        dsimp only at ho1 ⊢
        rcases ho1 with ⟨_, hsf_den_pos, hsf_cop, hsf_cross⟩
        rw [hsf_val] at hsf_cross
        split
        next hle =>
          change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
          have hle_val : input.portfolio_asset_value.val ≤ input.funded_debt.val := by scalar_tac
          exact ⟨by simp [hlt_val], hsf_den_pos, hsf_cop, by
            simp only [hlt_val, ↓reduceIte, hle_val]
            exact ⟨hsf_cross, trivial, trivial, trivial⟩⟩
        next hnotle =>
          have hgt_val : input.funded_debt.val < input.portfolio_asset_value.val := by scalar_tac
          have hnotle_val : ¬(input.portfolio_asset_value.val ≤ input.funded_debt.val) := by omega
          apply cmc_bind_wp (cmc_u128_sub_wp input.maintenance_ratio_num input.maintenance_ratio_den
            (Nat.le_of_lt hm_gt)); intro m_ex hm_ex
          apply cmc_bind_wp (reduce_u256_over_u128_spec shortfall_w m_ex); intro o2 ho2
          cases o2 with
          | none => rw [WP.spec_ok]; trivial
          | some p1 =>
            rcases p1 with ⟨liq_num, liq_den⟩
            dsimp only at ho2 ⊢
            rcases ho2 with ⟨_, hliq_den_pos, hliq_cop, hliq_cross⟩
            rw [hsf_val, hm_ex] at hliq_cross
            apply cmc_bind_wp (cmc_u128_sub_wp input.portfolio_asset_value input.funded_debt
              (Nat.le_of_lt hgt_val)); intro eq_u heq_u
            apply cmc_bind_wp (cmc_mul_u128_wide_wp eq_u input.maintenance_ratio_num)
            intro pa_w hpa_w
            apply cmc_bind_wp (reduce_u256_over_u128_spec pa_w m_ex); intro o3 ho3
            cases o3 with
            | none => rw [WP.spec_ok]; trivial
            | some p2 =>
              rcases p2 with ⟨a_num, a_den⟩
              dsimp only at ho3 ⊢
              rcases ho3 with ⟨_, ha_den_pos, ha_cop, ha_cross⟩
              rw [hpa_w, heq_u, hm_ex] at ha_cross
              apply cmc_bind_wp (cmc_mul_u128_wide_wp eq_u input.maintenance_ratio_den)
              intro pd_w hpd_w
              apply cmc_bind_wp (reduce_u256_over_u128_spec pd_w m_ex); intro o4 ho4
              cases o4 with
              | none => rw [WP.spec_ok]; trivial
              | some p3 =>
                rcases p3 with ⟨d_num, d_den⟩
                dsimp only at ho4 ⊢
                rcases ho4 with ⟨_, hd_den_pos, hd_cop, hd_cross⟩
                rw [hpd_w, heq_u, hm_ex] at hd_cross
                change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
                refine ⟨by simp [hlt_val], hsf_den_pos, hsf_cop, ?_⟩
                simp only [hlt_val, ↓reduceIte, hnotle_val]
                refine ⟨hsf_cross, { num := liq_num, den := liq_den },
                  { num := a_num, den := a_den }, { num := d_num, den := d_den },
                  rfl, rfl, rfl, hliq_den_pos, hliq_cop, ha_den_pos, ha_cop,
                  hd_den_pos, hd_cop, hliq_cross, ha_cross, hd_cross⟩
  next hbr_false =>
    have hge_val : ¬(input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
        input.funded_debt.val * input.maintenance_ratio_num.val) := by
      have : decide (input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
          input.funded_debt.val * input.maintenance_ratio_num.val) = false := by
        rw [← hbr_eq]; simp [hbr_false]
      exact of_decide_eq_false this
    rw [WP.spec_ok]
    refine ⟨by simp [hge_val], by scalar_tac, by simp, ?_⟩
    simp [hge_val]

/-- Exact postcondition predicate for `compute_headroom_outputs`. -/
def HeadroomSpec (input : KernelCollateralMarginInput) (h : HeadroomOutputs) : Prop :=
  0 < h.max_safe_dividend.den.val ∧
  Nat.Coprime h.max_safe_dividend.num.val h.max_safe_dividend.den.val ∧
  (if input.funded_debt.val * input.dividend_ratio_num.val <
      input.portfolio_asset_value.val * input.dividend_ratio_den.val
   then
     h.max_safe_dividend.num.val * input.dividend_ratio_den.val =
       (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
         input.funded_debt.val * input.dividend_ratio_num.val) * h.max_safe_dividend.den.val
   else h.max_safe_dividend = { num := 0#u128, den := 1#u128 }) ∧
  0 < h.max_new_debt_issuance.den.val ∧
  Nat.Coprime h.max_new_debt_issuance.num.val h.max_new_debt_issuance.den.val ∧
  (if input.funded_debt.val * input.issuance_ratio_num.val <
      input.portfolio_asset_value.val * input.issuance_ratio_den.val
   then
     h.max_new_debt_issuance.num.val *
       (input.issuance_ratio_num.val - input.issuance_ratio_den.val) =
       (input.portfolio_asset_value.val * input.issuance_ratio_den.val -
         input.funded_debt.val * input.issuance_ratio_num.val) * h.max_new_debt_issuance.den.val
   else h.max_new_debt_issuance = { num := 0#u128, den := 1#u128 })

private theorem cmc_compute_headroom_outputs_spec (input : KernelCollateralMarginInput)
    (hi_gt : input.issuance_ratio_den.val < input.issuance_ratio_num.val) :
    collateral_margin_covenant.compute_headroom_outputs input ⦃ o =>
      match o with
      | none => True
      | some h => HeadroomSpec input h ⦄ := by
  unfold collateral_margin_covenant.compute_headroom_outputs
  apply cmc_bind_wp (cmc_mul_u128_wide_wp input.portfolio_asset_value input.dividend_ratio_den)
  intro da hda
  apply cmc_bind_wp (cmc_mul_u128_wide_wp input.funded_debt input.dividend_ratio_num)
  intro dr hdr
  apply cmc_bind_wp (cmc_cmp_u256_wp dr da); intro ro hro
  apply cmc_bind_wp (cmc_ratio_ord_eq_spec ro RatioOrdering.Less); intro b hb
  rcases hro with ⟨hlt_d, _, _⟩
  rw [hda, hdr] at hlt_d
  have hb_eq : b = decide (input.funded_debt.val * input.dividend_ratio_num.val <
      input.portfolio_asset_value.val * input.dividend_ratio_den.val) := by
    cases b
    · symm; rw [decide_eq_false_iff_not]; intro h; have := hb.mpr (hlt_d.mpr h); simp at this
    · symm; rw [decide_eq_true_eq]; exact hlt_d.mp (hb.mp rfl)
  split
  next hb_t =>
    have hdiv_lt : input.funded_debt.val * input.dividend_ratio_num.val <
        input.portfolio_asset_value.val * input.dividend_ratio_den.val := by
      have : decide (input.funded_debt.val * input.dividend_ratio_num.val <
          input.portfolio_asset_value.val * input.dividend_ratio_den.val) = true := by
        rw [← hb_eq]; exact hb_t
      exact of_decide_eq_true this
    apply cmc_bind_wp (sub_u256_spec da dr); intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some ex_w =>
      dsimp only at ho; rw [hda, hdr] at ho
      have hex_val : u256Val ex_w =
          input.portfolio_asset_value.val * input.dividend_ratio_den.val -
          input.funded_debt.val * input.dividend_ratio_num.val := by omega
      apply cmc_bind_wp (reduce_u256_over_u128_spec ex_w input.dividend_ratio_den); intro o1 ho1
      cases o1 with
      | none => rw [WP.spec_ok]; trivial
      | some p =>
        rcases p with ⟨dn, dd⟩; dsimp only at ho1 ⊢
        rcases ho1 with ⟨_, hdd_pos, hd_cop, hd_cross⟩; rw [hex_val] at hd_cross
        apply cmc_bind_wp (cmc_mul_u128_wide_wp input.portfolio_asset_value input.issuance_ratio_den)
        intro ia hia
        apply cmc_bind_wp (cmc_mul_u128_wide_wp input.funded_debt input.issuance_ratio_num)
        intro ir hir
        apply cmc_bind_wp (cmc_cmp_u256_wp ir ia); intro ro1 hro1
        apply cmc_bind_wp (cmc_ratio_ord_eq_spec ro1 RatioOrdering.Less); intro b1 hb1
        rcases hro1 with ⟨hlt_i, _, _⟩; rw [hia, hir] at hlt_i
        have hb1_eq : b1 = decide (input.funded_debt.val * input.issuance_ratio_num.val <
            input.portfolio_asset_value.val * input.issuance_ratio_den.val) := by
          cases b1
          · symm; rw [decide_eq_false_iff_not]; intro h; have := hb1.mpr (hlt_i.mpr h); simp at this
          · symm; rw [decide_eq_true_eq]; exact hlt_i.mp (hb1.mp rfl)
        split
        next hb1_t =>
          have hiss_lt : input.funded_debt.val * input.issuance_ratio_num.val <
              input.portfolio_asset_value.val * input.issuance_ratio_den.val := by
            have : decide (input.funded_debt.val * input.issuance_ratio_num.val <
                input.portfolio_asset_value.val * input.issuance_ratio_den.val) = true := by
              rw [← hb1_eq]; exact hb1_t
            exact of_decide_eq_true this
          apply cmc_bind_wp (sub_u256_spec ia ir); intro o2 ho2
          cases o2 with
          | none => rw [WP.spec_ok]; trivial
          | some ex_w1 =>
            dsimp only at ho2; rw [hia, hir] at ho2
            have hex1_val : u256Val ex_w1 =
                input.portfolio_asset_value.val * input.issuance_ratio_den.val -
                input.funded_debt.val * input.issuance_ratio_num.val := by omega
            apply cmc_bind_wp (cmc_u128_sub_wp input.issuance_ratio_num input.issuance_ratio_den
              (Nat.le_of_lt hi_gt)); intro i_ex hi_ex
            apply cmc_bind_wp (reduce_u256_over_u128_spec ex_w1 i_ex); intro o3 ho3
            cases o3 with
            | none => rw [WP.spec_ok]; trivial
            | some p1 =>
              rcases p1 with ⟨in_, id_⟩; dsimp only at ho3 ⊢
              rcases ho3 with ⟨_, hid_pos, hi_cop, hi_cross⟩; rw [hex1_val, hi_ex] at hi_cross
              change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
              exact ⟨hdd_pos, hd_cop, by simp only [hdiv_lt, ↓reduceIte]; exact hd_cross,
                hid_pos, hi_cop, by simp only [hiss_lt, ↓reduceIte]; exact hi_cross⟩
        next hb1_f =>
          have hiss_nlt : ¬(input.funded_debt.val * input.issuance_ratio_num.val <
              input.portfolio_asset_value.val * input.issuance_ratio_den.val) := by
            have : decide (input.funded_debt.val * input.issuance_ratio_num.val <
                input.portfolio_asset_value.val * input.issuance_ratio_den.val) = false := by
              rw [← hb1_eq]; simp [hb1_f]
            exact of_decide_eq_false this
          rw [WP.spec_ok]
          exact ⟨hdd_pos, hd_cop, by simp only [hdiv_lt, ↓reduceIte]; exact hd_cross,
            by scalar_tac, by simp, by simp [hiss_nlt]⟩
  next hb_f =>
    have hdiv_nlt : ¬(input.funded_debt.val * input.dividend_ratio_num.val <
        input.portfolio_asset_value.val * input.dividend_ratio_den.val) := by
      have : decide (input.funded_debt.val * input.dividend_ratio_num.val <
          input.portfolio_asset_value.val * input.dividend_ratio_den.val) = false := by
        rw [← hb_eq]; simp [hb_f]
      exact of_decide_eq_false this
    apply cmc_bind_wp (cmc_mul_u128_wide_wp input.portfolio_asset_value input.issuance_ratio_den)
    intro ia hia
    apply cmc_bind_wp (cmc_mul_u128_wide_wp input.funded_debt input.issuance_ratio_num)
    intro ir hir
    apply cmc_bind_wp (cmc_cmp_u256_wp ir ia); intro ro1 hro1
    apply cmc_bind_wp (cmc_ratio_ord_eq_spec ro1 RatioOrdering.Less); intro b1 hb1
    rcases hro1 with ⟨hlt_i, _, _⟩; rw [hia, hir] at hlt_i
    have hb1_eq : b1 = decide (input.funded_debt.val * input.issuance_ratio_num.val <
        input.portfolio_asset_value.val * input.issuance_ratio_den.val) := by
      cases b1
      · symm; rw [decide_eq_false_iff_not]; intro h; have := hb1.mpr (hlt_i.mpr h); simp at this
      · symm; rw [decide_eq_true_eq]; exact hlt_i.mp (hb1.mp rfl)
    split
    next hb1_t =>
      have hiss_lt : input.funded_debt.val * input.issuance_ratio_num.val <
          input.portfolio_asset_value.val * input.issuance_ratio_den.val := by
        have : decide (input.funded_debt.val * input.issuance_ratio_num.val <
            input.portfolio_asset_value.val * input.issuance_ratio_den.val) = true := by
          rw [← hb1_eq]; exact hb1_t
        exact of_decide_eq_true this
      apply cmc_bind_wp (sub_u256_spec ia ir); intro o ho
      cases o with
      | none => rw [WP.spec_ok]; trivial
      | some ex_w =>
        dsimp only at ho; rw [hia, hir] at ho
        have hex_val : u256Val ex_w =
            input.portfolio_asset_value.val * input.issuance_ratio_den.val -
            input.funded_debt.val * input.issuance_ratio_num.val := by omega
        apply cmc_bind_wp (cmc_u128_sub_wp input.issuance_ratio_num input.issuance_ratio_den
          (Nat.le_of_lt hi_gt)); intro i_ex hi_ex
        apply cmc_bind_wp (reduce_u256_over_u128_spec ex_w i_ex); intro o1 ho1
        cases o1 with
        | none => rw [WP.spec_ok]; trivial
        | some p =>
          rcases p with ⟨in_, id_⟩; dsimp only at ho1 ⊢
          rcases ho1 with ⟨_, hid_pos, hi_cop, hi_cross⟩; rw [hex_val, hi_ex] at hi_cross
          change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
          exact ⟨by scalar_tac, by simp, by simp [hdiv_nlt],
            hid_pos, hi_cop, by simp only [hiss_lt, ↓reduceIte]; exact hi_cross⟩
    next hb1_f =>
      have hiss_nlt : ¬(input.funded_debt.val * input.issuance_ratio_num.val <
          input.portfolio_asset_value.val * input.issuance_ratio_den.val) := by
        have : decide (input.funded_debt.val * input.issuance_ratio_num.val <
            input.portfolio_asset_value.val * input.issuance_ratio_den.val) = false := by
          rw [← hb1_eq]; simp [hb1_f]
        exact of_decide_eq_false this
      rw [WP.spec_ok]
      exact ⟨by scalar_tac, by simp, by simp [hdiv_nlt],
        by scalar_tac, by simp, by simp [hiss_nlt]⟩

/-- Full exact specification predicate for a successful collateral-margin covenant audit. -/
def CollateralMarginAuditSpec
    (input : KernelCollateralMarginInput) (out : KernelCollateralMarginAudit) : Prop :=
  0 < input.maintenance_ratio_den.val ∧
  input.maintenance_ratio_den.val < input.maintenance_ratio_num.val ∧
  0 < input.dividend_ratio_den.val ∧
  input.maintenance_ratio_num.val * input.dividend_ratio_den.val ≤
    input.dividend_ratio_num.val * input.maintenance_ratio_den.val ∧
  0 < input.issuance_ratio_den.val ∧
  input.maintenance_ratio_num.val * input.issuance_ratio_den.val ≤
    input.issuance_ratio_num.val * input.maintenance_ratio_den.val ∧
  out.net_asset_equity.val =
    (input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ) ∧
  (if input.funded_debt.val = 0
   then out.current_asset_coverage = none
   else ∃ cov : RationalU128,
     out.current_asset_coverage = some cov ∧
     0 < cov.den.val ∧
     Nat.Coprime cov.num.val cov.den.val ∧
     cov.num.val * input.funded_debt.val = input.portfolio_asset_value.val * cov.den.val) ∧
  CureSpec input
    { shortfall := out.maintenance_shortfall_equity_cure,
      required_liquidation := out.required_liquidation_debt_retirement,
      post_assets := out.post_liquidation_assets,
      post_debt := out.post_liquidation_debt,
      maintenance_breached := out.maintenance_breached } ∧
  HeadroomSpec input
    { max_safe_dividend := out.max_safe_dividend,
      max_new_debt_issuance := out.max_new_debt_issuance } ∧
  out.underwater_insolvent =
    decide (input.portfolio_asset_value.val < input.funded_debt.val) ∧
  out.liquidation_cure_feasible = out.required_liquidation_debt_retirement.isSome ∧
  out.dividend_distribution_blocked = decide (out.max_safe_dividend.num.val = 0) ∧
  out.new_debt_issuance_blocked = decide (out.max_new_debt_issuance.num.val = 0)

/-- Theorem 1: Full exact rational specification and validation precedence for
    `evaluate_collateral_margin_covenant`. -/
theorem evaluate_collateral_margin_covenant_spec (input : KernelCollateralMarginInput) :
    collateral_margin_covenant.evaluate_collateral_margin_covenant input ⦃ res =>
      match res with
      | core.result.Result.Err CollateralMarginKernelError.InvalidMaintenanceRatio =>
        input.maintenance_ratio_den.val = 0 ∨
          input.maintenance_ratio_num.val ≤ input.maintenance_ratio_den.val
      | core.result.Result.Err CollateralMarginKernelError.InvalidDividendRatio =>
        0 < input.maintenance_ratio_den.val ∧
        input.maintenance_ratio_den.val < input.maintenance_ratio_num.val ∧
        (input.dividend_ratio_den.val = 0 ∨
          input.dividend_ratio_num.val * input.maintenance_ratio_den.val <
            input.maintenance_ratio_num.val * input.dividend_ratio_den.val)
      | core.result.Result.Err CollateralMarginKernelError.InvalidIssuanceRatio =>
        0 < input.maintenance_ratio_den.val ∧
        input.maintenance_ratio_den.val < input.maintenance_ratio_num.val ∧
        0 < input.dividend_ratio_den.val ∧
        input.maintenance_ratio_num.val * input.dividend_ratio_den.val ≤
          input.dividend_ratio_num.val * input.maintenance_ratio_den.val ∧
        (input.issuance_ratio_den.val = 0 ∨
          input.issuance_ratio_num.val * input.maintenance_ratio_den.val <
            input.maintenance_ratio_num.val * input.issuance_ratio_den.val)
      | core.result.Result.Err CollateralMarginKernelError.Overflow =>
        0 < input.maintenance_ratio_den.val ∧
        input.maintenance_ratio_den.val < input.maintenance_ratio_num.val ∧
        0 < input.dividend_ratio_den.val ∧
        input.maintenance_ratio_num.val * input.dividend_ratio_den.val ≤
          input.dividend_ratio_num.val * input.maintenance_ratio_den.val ∧
        0 < input.issuance_ratio_den.val ∧
        input.maintenance_ratio_num.val * input.issuance_ratio_den.val ≤
          input.issuance_ratio_num.val * input.maintenance_ratio_den.val
      | core.result.Result.Ok out => CollateralMarginAuditSpec input out ⦄ := by
  unfold collateral_margin_covenant.evaluate_collateral_margin_covenant
  split
  next hmd0 =>
    rw [WP.spec_ok]; left; scalar_tac
  next hmd_ne =>
    have hm_den : 0 < input.maintenance_ratio_den.val := cmc_u128_pos hmd_ne
    split
    next hm_le =>
      rw [WP.spec_ok]; right; scalar_tac
    next hm_nle =>
      have hm_gt : input.maintenance_ratio_den.val < input.maintenance_ratio_num.val := by scalar_tac
      split
      next hdd0 =>
        rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, Or.inl (by scalar_tac)⟩
      next hdd_ne =>
        have hd_den : 0 < input.dividend_ratio_den.val := cmc_u128_pos hdd_ne
        apply cmc_bind_wp (cmc_ratio_lt_spec input.dividend_ratio_num input.dividend_ratio_den
          input.maintenance_ratio_num input.maintenance_ratio_den); intro b hb
        split
        next hb_t =>
          rw [WP.spec_ok]
          have hlt : input.dividend_ratio_num.val * input.maintenance_ratio_den.val <
              input.maintenance_ratio_num.val * input.dividend_ratio_den.val := by
            rw [hb] at hb_t; exact of_decide_eq_true hb_t
          exact ⟨hm_den, hm_gt, Or.inr hlt⟩
        next hb_f =>
          have hdiv_ge : input.maintenance_ratio_num.val * input.dividend_ratio_den.val ≤
              input.dividend_ratio_num.val * input.maintenance_ratio_den.val := by
            have : decide (input.dividend_ratio_num.val * input.maintenance_ratio_den.val <
                input.maintenance_ratio_num.val * input.dividend_ratio_den.val) = false := by
              rw [← hb]; simp [hb_f]
            exact Nat.le_of_not_lt (of_decide_eq_false this)
          split
          next hid0 =>
            rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, Or.inl (by scalar_tac)⟩
          next hid_ne =>
            have hi_den : 0 < input.issuance_ratio_den.val := cmc_u128_pos hid_ne
            apply cmc_bind_wp (cmc_ratio_lt_spec input.issuance_ratio_num input.issuance_ratio_den
              input.maintenance_ratio_num input.maintenance_ratio_den); intro b1 hb1
            split
            next hb1_t =>
              rw [WP.spec_ok]
              have hlt : input.issuance_ratio_num.val * input.maintenance_ratio_den.val <
                  input.maintenance_ratio_num.val * input.issuance_ratio_den.val := by
                rw [hb1] at hb1_t; exact of_decide_eq_true hb1_t
              exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, Or.inr hlt⟩
            next hb1_f =>
              have hiss_ge : input.maintenance_ratio_num.val * input.issuance_ratio_den.val ≤
                  input.issuance_ratio_num.val * input.maintenance_ratio_den.val := by
                have : decide (input.issuance_ratio_num.val * input.maintenance_ratio_den.val <
                    input.maintenance_ratio_num.val * input.issuance_ratio_den.val) = false := by
                  rw [← hb1]; simp [hb1_f]
                exact Nat.le_of_not_lt (of_decide_eq_false this)
              have hi_gt : input.issuance_ratio_den.val < input.issuance_ratio_num.val := by
                nlinarith
              apply cmc_bind_wp (checked_sub_u128_to_i128_spec
                input.portfolio_asset_value input.funded_debt); intro o ho
              cases o with
              | none => rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge⟩
              | some net_eq =>
                dsimp only at ho ⊢
                split
                next hd0 =>
                  have hd0_val : input.funded_debt.val = 0 := by scalar_tac
                  apply cmc_bind_wp (cmc_compute_cure_outputs_spec input hm_den hm_gt)
                  intro o1 ho1
                  cases o1 with
                  | none => rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge⟩
                  | some cure =>
                    dsimp only at ho1
                    apply cmc_bind_wp (cmc_compute_headroom_outputs_spec input hi_gt)
                    intro o2 ho2
                    cases o2 with
                    | none => rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge⟩
                    | some headroom =>
                      dsimp only at ho2
                      rw [WP.spec_ok]
                      refine ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge, ho,
                        by simp [hd0_val], ho1, ho2, ?_, ?_, ?_, ?_⟩
                      · by_cases h : input.portfolio_asset_value < input.funded_debt
                        · have hv : input.portfolio_asset_value.val < input.funded_debt.val := by scalar_tac
                          simp [h, hv]
                        · have hv : ¬(input.portfolio_asset_value.val < input.funded_debt.val) := by scalar_tac
                          simp [h, hv]
                      · cases cure.required_liquidation <;> rfl
                      · by_cases h : headroom.max_safe_dividend.num = 0#u128
                        · have hv : headroom.max_safe_dividend.num.val = 0 := by scalar_tac
                          simp [h]
                        · have hv : headroom.max_safe_dividend.num.val ≠ 0 := by
                            intro hz; apply h; scalar_tac
                          simp [h, hv]
                      · by_cases h : headroom.max_new_debt_issuance.num = 0#u128
                        · have hv : headroom.max_new_debt_issuance.num.val = 0 := by scalar_tac
                          simp [h]
                        · have hv : headroom.max_new_debt_issuance.num.val ≠ 0 := by
                            intro hz; apply h; scalar_tac
                          simp [h, hv]
                next hd_ne =>
                  have hd_pos : 0 < input.funded_debt.val := cmc_u128_pos hd_ne
                  have hd_ne0 : input.funded_debt.val ≠ 0 := Nat.ne_of_gt hd_pos
                  apply cmc_bind_wp (reduce_rational_u128_spec
                    input.portfolio_asset_value input.funded_debt); intro r hr
                  cases r with
                  | Err _ => rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge⟩
                  | Ok cov =>
                    rcases hr with ⟨_, hcov_den, hcov_cross, hcov_cop⟩
                    apply cmc_bind_wp (cmc_compute_cure_outputs_spec input hm_den hm_gt)
                    intro o1 ho1
                    cases o1 with
                    | none => rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge⟩
                    | some cure =>
                      dsimp only at ho1
                      apply cmc_bind_wp (cmc_compute_headroom_outputs_spec input hi_gt)
                      intro o2 ho2
                      cases o2 with
                      | none => rw [WP.spec_ok]; exact ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge⟩
                      | some headroom =>
                        dsimp only at ho2
                        rw [WP.spec_ok]
                        refine ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge, ho, ?_,
                          ho1, ho2, ?_, ?_, ?_, ?_⟩
                        · simp only [hd_ne0, ↓reduceIte]
                          exact ⟨cov, rfl, hcov_den, hcov_cop, hcov_cross⟩
                        · by_cases h : input.portfolio_asset_value < input.funded_debt
                          · have hv : input.portfolio_asset_value.val < input.funded_debt.val := by scalar_tac
                            simp [h, hv]
                          · have hv : ¬(input.portfolio_asset_value.val < input.funded_debt.val) := by scalar_tac
                            simp [h, hv]
                        · cases cure.required_liquidation <;> rfl
                        · by_cases h : headroom.max_safe_dividend.num = 0#u128
                          · have hv : headroom.max_safe_dividend.num.val = 0 := by scalar_tac
                            simp [h]
                          · have hv : headroom.max_safe_dividend.num.val ≠ 0 := by
                              intro hz; apply h; scalar_tac
                            simp [h, hv]
                        · by_cases h : headroom.max_new_debt_issuance.num = 0#u128
                          · have hv : headroom.max_new_debt_issuance.num.val = 0 := by scalar_tac
                            simp [h]
                          · have hv : headroom.max_new_debt_issuance.num.val ≠ 0 := by
                              intro hz; apply h; scalar_tac
                            simp [h, hv]

/-- Theorem 2: Par deleveraging conservation and exact covenant restoration.
    Whenever a solvent (`A > D`) portfolio breaches its maintenance covenant,
    liquidating `s` of assets to retire `s` of debt at par preserves net asset
    equity (`pa - pd = A - D = net_asset_equity`) identically and restores the
    post-liquidation coverage ratio to `m_maint` identically (`pa = m_maint * pd`)
    with strictly positive remaining debt (`pd > 0`). -/
theorem collateral_margin_par_deleveraging_conservation_and_restoration
    (input : KernelCollateralMarginInput) (out : KernelCollateralMarginAudit)
    (hspec : CollateralMarginAuditSpec input out)
    (hbreach : out.maintenance_breached = true)
    (hsolvent : input.funded_debt.val < input.portfolio_asset_value.val) :
    ∃ s pa pd : RationalU128,
      out.required_liquidation_debt_retirement = some s ∧
      out.post_liquidation_assets = some pa ∧
      out.post_liquidation_debt = some pd ∧
      out.liquidation_cure_feasible = true ∧
      0 < pd.num.val ∧
      (pa.num.val : ℤ) * (s.den.val : ℤ) =
        ((input.portfolio_asset_value.val : ℤ) * (s.den.val : ℤ) - (s.num.val : ℤ)) *
          (pa.den.val : ℤ) ∧
      (pd.num.val : ℤ) * (s.den.val : ℤ) =
        ((input.funded_debt.val : ℤ) * (s.den.val : ℤ) - (s.num.val : ℤ)) *
          (pd.den.val : ℤ) ∧
      (pa.num.val : ℤ) * (pd.den.val : ℤ) - (pd.num.val : ℤ) * (pa.den.val : ℤ) =
        out.net_asset_equity.val * ((pa.den.val : ℤ) * (pd.den.val : ℤ)) ∧
      pa.num.val * input.maintenance_ratio_den.val * pd.den.val =
        pd.num.val * input.maintenance_ratio_num.val * pa.den.val := by
  rcases hspec with ⟨hm_den, hm_gt, _, _, _, _, hne, _, hcure, _, _, hfeas, _, _⟩
  dsimp only [CureSpec] at hcure
  rcases hcure with ⟨hbr_eq, _, _, hbr_body⟩
  have hlt : input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
      input.funded_debt.val * input.maintenance_ratio_num.val := by
    rw [hbreach] at hbr_eq; exact of_decide_eq_true hbr_eq.symm
  have hnotle : ¬(input.portfolio_asset_value.val ≤ input.funded_debt.val) := by omega
  simp only [hlt, ↓reduceIte, hnotle] at hbr_body
  rcases hbr_body with ⟨_, s, pa, pd, hs_eq, hpa_eq, hpd_eq, hs_den, _, hpa_den, _,
    hpd_den, _, hs_cross, hpa_cross, hpd_cross⟩
  have hm_ex_pos : 0 < input.maintenance_ratio_num.val - input.maintenance_ratio_den.val := by omega
  have hm_ex_z : ((input.maintenance_ratio_num.val - input.maintenance_ratio_den.val : ℕ) : ℤ) =
      (input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ) := by omega
  have heq_z : ((input.portfolio_asset_value.val - input.funded_debt.val : ℕ) : ℤ) =
      (input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ) := by omega
  have hsf_z : ((input.funded_debt.val * input.maintenance_ratio_num.val -
      input.portfolio_asset_value.val * input.maintenance_ratio_den.val : ℕ) : ℤ) =
      (input.funded_debt.val : ℤ) * (input.maintenance_ratio_num.val : ℤ) -
      (input.portfolio_asset_value.val : ℤ) * (input.maintenance_ratio_den.val : ℤ) := by omega
  have hs_z : (s.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) =
      ((input.funded_debt.val : ℤ) * (input.maintenance_ratio_num.val : ℤ) -
        (input.portfolio_asset_value.val : ℤ) * (input.maintenance_ratio_den.val : ℤ)) * (s.den.val : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hs_cross
    push_cast [hm_ex_z, hsf_z] at this; exact this
  have hpa_z : (pa.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) =
      ((input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ)) *
        (input.maintenance_ratio_num.val : ℤ) * (pa.den.val : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hpa_cross
    push_cast [hm_ex_z, heq_z] at this; exact this
  have hpd_z : (pd.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) =
      ((input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ)) *
        (input.maintenance_ratio_den.val : ℤ) * (pd.den.val : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hpd_cross
    push_cast [hm_ex_z, heq_z] at this; exact this
  have hm_ex_z_ne : (input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ) ≠ 0 := by omega
  refine ⟨s, pa, pd, hs_eq, hpa_eq, hpd_eq, by rw [hfeas, hs_eq]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hprod_pos : 0 < (input.portfolio_asset_value.val - input.funded_debt.val) *
        input.maintenance_ratio_den.val * pd.den.val := by
      have : 0 < input.portfolio_asset_value.val - input.funded_debt.val := by omega
      positivity
    nlinarith only [hprod_pos, hpd_cross, hm_ex_pos]
  · apply mul_right_cancel₀ hm_ex_z_ne
    calc
      (pa.num.val : ℤ) * (s.den.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))
          = ((pa.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))) * (s.den.val : ℤ) := by ring
      _ = (((input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ)) *
            (input.maintenance_ratio_num.val : ℤ) * (pa.den.val : ℤ)) * (s.den.val : ℤ) := by rw [hpa_z]
      _ = ((input.portfolio_asset_value.val : ℤ) * (s.den.val : ℤ) - (s.num.val : ℤ)) * (pa.den.val : ℤ) *
            ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) := by
          have h1 : (input.portfolio_asset_value.val : ℤ) * (s.den.val : ℤ) * (pa.den.val : ℤ) *
              ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) -
              ((s.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))) *
              (pa.den.val : ℤ) =
              ((input.portfolio_asset_value.val : ℤ) * (s.den.val : ℤ) - (s.num.val : ℤ)) * (pa.den.val : ℤ) *
              ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) := by ring
          rw [← h1, hs_z]; ring
  · apply mul_right_cancel₀ hm_ex_z_ne
    calc
      (pd.num.val : ℤ) * (s.den.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))
          = ((pd.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))) * (s.den.val : ℤ) := by ring
      _ = (((input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ)) *
            (input.maintenance_ratio_den.val : ℤ) * (pd.den.val : ℤ)) * (s.den.val : ℤ) := by rw [hpd_z]
      _ = ((input.funded_debt.val : ℤ) * (s.den.val : ℤ) - (s.num.val : ℤ)) * (pd.den.val : ℤ) *
            ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) := by
          have h1 : (input.funded_debt.val : ℤ) * (s.den.val : ℤ) * (pd.den.val : ℤ) *
              ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) -
              ((s.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))) *
              (pd.den.val : ℤ) =
              ((input.funded_debt.val : ℤ) * (s.den.val : ℤ) - (s.num.val : ℤ)) * (pd.den.val : ℤ) *
              ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) := by ring
          rw [← h1, hs_z]; ring
  · apply mul_right_cancel₀ hm_ex_z_ne
    rw [hne]
    calc
      ((pa.num.val : ℤ) * (pd.den.val : ℤ) - (pd.num.val : ℤ) * (pa.den.val : ℤ)) *
          ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))
          = ((pa.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))) * (pd.den.val : ℤ) -
            ((pd.num.val : ℤ) * ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ))) * (pa.den.val : ℤ) := by ring
      _ = (((input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ)) *
            (input.maintenance_ratio_num.val : ℤ) * (pa.den.val : ℤ)) * (pd.den.val : ℤ) -
          (((input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ)) *
            (input.maintenance_ratio_den.val : ℤ) * (pd.den.val : ℤ)) * (pa.den.val : ℤ) := by rw [hpa_z, hpd_z]
      _ = ((input.portfolio_asset_value.val : ℤ) - (input.funded_debt.val : ℤ)) *
            ((pa.den.val : ℤ) * (pd.den.val : ℤ)) *
            ((input.maintenance_ratio_num.val : ℤ) - (input.maintenance_ratio_den.val : ℤ)) := by ring
  · apply Nat.eq_of_mul_eq_mul_right hm_ex_pos
    calc
      pa.num.val * input.maintenance_ratio_den.val * pd.den.val *
          (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val)
          = (pa.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val)) *
              input.maintenance_ratio_den.val * pd.den.val := by ring
      _ = ((input.portfolio_asset_value.val - input.funded_debt.val) *
            input.maintenance_ratio_num.val * pa.den.val) *
              input.maintenance_ratio_den.val * pd.den.val := by rw [hpa_cross]
      _ = ((input.portfolio_asset_value.val - input.funded_debt.val) *
            input.maintenance_ratio_den.val * pd.den.val) *
              input.maintenance_ratio_num.val * pa.den.val := by ring
      _ = (pd.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val)) *
              input.maintenance_ratio_num.val * pa.den.val := by rw [hpd_cross]
      _ = pd.num.val * input.maintenance_ratio_num.val * pa.den.val *
          (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) := by ring

/-- Theorem 3: Liquidation multiplier and `m = 2` amplification/damping crossover law.
    For any breached solvent portfolio, forced liquidation satisfies the exact
    multiplier identity `s * (m_maint - 1) = shortfall`. Consequently, liquidation
    strictly amplifies the dollar shortfall (`s > shortfall`) if and only if
    `m_maint < 2` (e.g., Affiliated Fund's 125% covenant yields a 4x multiplier
    and General American Investors' 120% covenant yields 5x), equals the shortfall
    at `m_maint = 2`, and is damped below the shortfall (`s < shortfall`) if and
    only if `m_maint > 2` (e.g., Niagara Shares' 250% covenant yields 2/3x). -/
theorem collateral_margin_liquidation_multiplier_and_crossover_law
    (input : KernelCollateralMarginInput) (out : KernelCollateralMarginAudit)
    (hspec : CollateralMarginAuditSpec input out)
    (hbreach : out.maintenance_breached = true)
    (hsolvent : input.funded_debt.val < input.portfolio_asset_value.val) :
    ∃ s : RationalU128,
      out.required_liquidation_debt_retirement = some s ∧
      s.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) *
          out.maintenance_shortfall_equity_cure.den.val =
        out.maintenance_shortfall_equity_cure.num.val * input.maintenance_ratio_den.val * s.den.val ∧
      (out.maintenance_shortfall_equity_cure.num.val * s.den.val <
          s.num.val * out.maintenance_shortfall_equity_cure.den.val ↔
        input.maintenance_ratio_num.val < 2 * input.maintenance_ratio_den.val) ∧
      (out.maintenance_shortfall_equity_cure.num.val * s.den.val =
          s.num.val * out.maintenance_shortfall_equity_cure.den.val ↔
        input.maintenance_ratio_num.val = 2 * input.maintenance_ratio_den.val) ∧
      (s.num.val * out.maintenance_shortfall_equity_cure.den.val <
          out.maintenance_shortfall_equity_cure.num.val * s.den.val ↔
        2 * input.maintenance_ratio_den.val < input.maintenance_ratio_num.val) := by
  rcases hspec with ⟨hm_den, hm_gt, _, _, _, _, _, _, hcure, _, _, _, _, _⟩
  dsimp only [CureSpec] at hcure
  rcases hcure with ⟨hbr_eq, hsf_den, _, hbr_body⟩
  have hlt : input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
      input.funded_debt.val * input.maintenance_ratio_num.val := by
    rw [hbreach] at hbr_eq; exact of_decide_eq_true hbr_eq.symm
  have hnotle : ¬(input.portfolio_asset_value.val ≤ input.funded_debt.val) := by omega
  simp only [hlt, ↓reduceIte, hnotle] at hbr_body
  rcases hbr_body with ⟨hsf_cross, s, _, _, hs_eq, _, _, hs_den, _, _, _, _, _, hs_cross, _, _⟩
  set sf := out.maintenance_shortfall_equity_cure
  have hgap_pos : 0 < input.funded_debt.val * input.maintenance_ratio_num.val -
      input.portfolio_asset_value.val * input.maintenance_ratio_den.val := by omega
  have hsf_num_pos : 0 < sf.num.val := by nlinarith only [hsf_cross, hgap_pos, hsf_den, hm_den]
  have hm_ex_pos : 0 < input.maintenance_ratio_num.val - input.maintenance_ratio_den.val := by omega
  have hmult : s.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) *
      sf.den.val = sf.num.val * input.maintenance_ratio_den.val * s.den.val := by
    calc
      s.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) * sf.den.val
          = ((input.funded_debt.val * input.maintenance_ratio_num.val -
              input.portfolio_asset_value.val * input.maintenance_ratio_den.val) * s.den.val) *
              sf.den.val := by rw [hs_cross]
      _ = ((input.funded_debt.val * input.maintenance_ratio_num.val -
              input.portfolio_asset_value.val * input.maintenance_ratio_den.val) * sf.den.val) *
              s.den.val := by ring
      _ = (sf.num.val * input.maintenance_ratio_den.val) * s.den.val := by rw [← hsf_cross]
      _ = sf.num.val * input.maintenance_ratio_den.val * s.den.val := by ring
  have hmult2 : (s.num.val * sf.den.val) * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) =
      (sf.num.val * s.den.val) * input.maintenance_ratio_den.val := by
    calc
      (s.num.val * sf.den.val) * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val)
          = s.num.val * (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) * sf.den.val := by ring
      _ = sf.num.val * input.maintenance_ratio_den.val * s.den.val := hmult
      _ = (sf.num.val * s.den.val) * input.maintenance_ratio_den.val := by ring
  have hB_pos : 0 < sf.num.val * s.den.val := Nat.mul_pos hsf_num_pos hs_den
  have hA_pos : 0 < s.num.val * sf.den.val := by
    have hrhs : 0 < (sf.num.val * s.den.val) * input.maintenance_ratio_den.val := Nat.mul_pos hB_pos hm_den
    nlinarith only [hmult2, hrhs, hm_ex_pos]
  have hm_add : (input.maintenance_ratio_num.val - input.maintenance_ratio_den.val) +
      input.maintenance_ratio_den.val = input.maintenance_ratio_num.val := by omega
  refine ⟨s, hs_eq, hmult, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> nlinarith only [h, hmult2, hm_add, hA_pos, hB_pos, hm_den, hm_ex_pos]
  · constructor <;> intro h <;> nlinarith only [h, hmult2, hm_add, hA_pos, hB_pos, hm_den, hm_ex_pos]
  · constructor <;> intro h <;> nlinarith only [h, hmult2, hm_add, hA_pos, hB_pos, hm_den, hm_ex_pos]

/-- Theorem 4: Underwater and zero-equity insolvency liquidation impossibility law
    (Reynolds Investing / Guardian Investors cliff, Ch. 19, p. 248, fn. 6).
    Whenever `D > 0` and `A ≤ D`, the portfolio automatically breaches maintenance,
    every liquidation output is `none`, `liquidation_cure_feasible = false`, and
    no partial par debt retirement `0 ≤ s_num / s_den < D` can ever satisfy
    `A - s ≥ m_maint * (D - s)`. When strictly underwater (`A < D`), even full
    liquidation `s ≤ A` leaves positive unpaid debt with strictly negative net
    collateral. -/
theorem collateral_margin_insolvency_liquidation_impossibility_law
    (input : KernelCollateralMarginInput) (out : KernelCollateralMarginAudit)
    (hspec : CollateralMarginAuditSpec input out)
    (hd_pos : 0 < input.funded_debt.val)
    (hle : input.portfolio_asset_value.val ≤ input.funded_debt.val) :
    out.maintenance_breached = true ∧
    out.required_liquidation_debt_retirement = none ∧
    out.post_liquidation_assets = none ∧
    out.post_liquidation_debt = none ∧
    out.liquidation_cure_feasible = false ∧
    (out.underwater_insolvent = true ↔ input.portfolio_asset_value.val < input.funded_debt.val) ∧
    (∀ (s_num s_den : ℕ), 0 < s_den →
      s_num ≤ input.portfolio_asset_value.val * s_den →
      s_num < input.funded_debt.val * s_den →
      (input.portfolio_asset_value.val * s_den - s_num) * input.maintenance_ratio_den.val <
        (input.funded_debt.val * s_den - s_num) * input.maintenance_ratio_num.val) := by
  rcases hspec with ⟨hm_den, hm_gt, _, _, _, _, _, _, hcure, _, hund, hfeas, _, _⟩
  dsimp only [CureSpec] at hcure
  rcases hcure with ⟨hbr_eq, _, _, hbr_body⟩
  have hlt : input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
      input.funded_debt.val * input.maintenance_ratio_num.val := by nlinarith
  simp only [hlt, ↓reduceIte, hle] at hbr_body
  rcases hbr_body with ⟨_, hreq, hpa, hpd⟩
  refine ⟨by rw [hbr_eq]; simp [hlt], hreq, hpa, hpd, by rw [hfeas, hreq]; rfl, ?_, ?_⟩
  · rw [hund]; exact decide_eq_true_iff
  · intro s_num s_den hs_den hsa hsd
    have h1 : input.portfolio_asset_value.val * s_den - s_num ≤
        input.funded_debt.val * s_den - s_num := Nat.sub_le_sub_right (Nat.mul_le_mul_right s_den hle) s_num
    have h2 : 0 < input.funded_debt.val * s_den - s_num := by omega
    nlinarith

/-- Theorem 5: Soundness and sharpness of the dividend-gating ceiling and
    additional-debt issuance ceiling, plus maintenance-breach blocking.
    1. A cash dividend `c = c_num / c_den` preserves `A - c ≥ m_div * D` if and
       only if `c ≤ max_safe_dividend` (when `A ≥ m_div * D`; if `A < m_div * D`,
       `max_safe_dividend = 0` and every `c ≥ 0` violates `A - c ≥ m_div * D`).
    2. Additional par debt `x = x_num / x_den` funded into portfolio assets
       preserves `A + x ≥ m_iss * (D + x)` if and only if
       `x ≤ max_new_debt_issuance` (when `A ≥ m_iss * D`).
    3. `dividend_distribution_blocked = true ↔ A * d_den ≤ D * d_num`,
       `new_debt_issuance_blocked = true ↔ A * i_den ≤ D * i_num`, and any
       maintenance breach automatically blocks both dividends and new debt. -/
theorem collateral_margin_dividend_and_issuance_soundness_and_sharpness
    (input : KernelCollateralMarginInput) (out : KernelCollateralMarginAudit)
    (hspec : CollateralMarginAuditSpec input out) :
    (out.dividend_distribution_blocked = true ↔
      input.portfolio_asset_value.val * input.dividend_ratio_den.val ≤
        input.funded_debt.val * input.dividend_ratio_num.val) ∧
    (out.new_debt_issuance_blocked = true ↔
      input.portfolio_asset_value.val * input.issuance_ratio_den.val ≤
        input.funded_debt.val * input.issuance_ratio_num.val) ∧
    (out.maintenance_breached = true →
      out.dividend_distribution_blocked = true ∧ out.new_debt_issuance_blocked = true) ∧
    (input.funded_debt.val * input.dividend_ratio_num.val ≤
      input.portfolio_asset_value.val * input.dividend_ratio_den.val →
      ∀ (c_num c_den : ℕ), 0 < c_den →
        (c_num * out.max_safe_dividend.den.val ≤ out.max_safe_dividend.num.val * c_den ↔
          c_num * input.dividend_ratio_den.val +
            input.funded_debt.val * input.dividend_ratio_num.val * c_den ≤
            input.portfolio_asset_value.val * input.dividend_ratio_den.val * c_den)) ∧
    (input.funded_debt.val * input.issuance_ratio_num.val ≤
      input.portfolio_asset_value.val * input.issuance_ratio_den.val →
      ∀ (x_num x_den : ℕ), 0 < x_den →
        (x_num * out.max_new_debt_issuance.den.val ≤ out.max_new_debt_issuance.num.val * x_den ↔
          (input.funded_debt.val * x_den + x_num) * input.issuance_ratio_num.val ≤
            (input.portfolio_asset_value.val * x_den + x_num) * input.issuance_ratio_den.val)) := by
  rcases hspec with ⟨hm_den, hm_gt, hd_den, hdiv_ge, hi_den, hiss_ge, _, _, hcure, hhead, _, _, hdb, hib⟩
  dsimp only [CureSpec] at hcure
  dsimp only [HeadroomSpec] at hhead
  rcases hcure with ⟨hbr_eq, _, _, _⟩
  rcases hhead with ⟨hmd_den, _, hdiv_spec, hmi_den, _, hiss_spec⟩
  have hdiv_blk : out.dividend_distribution_blocked = true ↔
      input.portfolio_asset_value.val * input.dividend_ratio_den.val ≤
        input.funded_debt.val * input.dividend_ratio_num.val := by
    rw [hdb, decide_eq_true_iff]
    by_cases h : input.funded_debt.val * input.dividend_ratio_num.val <
        input.portfolio_asset_value.val * input.dividend_ratio_den.val
    · simp only [h, ↓reduceIte] at hdiv_spec
      have hpos : 0 < out.max_safe_dividend.num.val := by
        have : 0 < input.portfolio_asset_value.val * input.dividend_ratio_den.val -
            input.funded_debt.val * input.dividend_ratio_num.val := by omega
        nlinarith
      constructor <;> intro hc <;> omega
    · simp only [h, ↓reduceIte] at hdiv_spec
      rw [hdiv_spec]; constructor <;> intro _ <;> [omega; scalar_tac]
  have hiss_blk : out.new_debt_issuance_blocked = true ↔
      input.portfolio_asset_value.val * input.issuance_ratio_den.val ≤
        input.funded_debt.val * input.issuance_ratio_num.val := by
    rw [hib, decide_eq_true_iff]
    by_cases h : input.funded_debt.val * input.issuance_ratio_num.val <
        input.portfolio_asset_value.val * input.issuance_ratio_den.val
    · simp only [h, ↓reduceIte] at hiss_spec
      have hi_gt : input.issuance_ratio_den.val < input.issuance_ratio_num.val := by
        nlinarith only [hm_den, hm_gt, hi_den, hiss_ge]
      have hi_ex_pos : 0 < input.issuance_ratio_num.val - input.issuance_ratio_den.val := by omega
      have hpos : 0 < out.max_new_debt_issuance.num.val := by
        have hgap : 0 < input.portfolio_asset_value.val * input.issuance_ratio_den.val -
            input.funded_debt.val * input.issuance_ratio_num.val := by omega
        nlinarith only [hiss_spec, hgap, hmi_den, hi_ex_pos]
      constructor <;> intro hc <;> omega
    · simp only [h, ↓reduceIte] at hiss_spec
      rw [hiss_spec]; constructor <;> intro _ <;> [omega; scalar_tac]
  refine ⟨hdiv_blk, hiss_blk, ?_, ?_, ?_⟩
  · intro hbr
    have hlt : input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
        input.funded_debt.val * input.maintenance_ratio_num.val := by
      rw [hbr] at hbr_eq; exact of_decide_eq_true hbr_eq.symm
    constructor
    · rw [hdiv_blk]
      have h1 : input.portfolio_asset_value.val * input.dividend_ratio_den.val *
          input.maintenance_ratio_den.val <
          input.funded_debt.val * input.maintenance_ratio_num.val * input.dividend_ratio_den.val := by
        nlinarith only [hlt, hd_den]
      have h2 : input.funded_debt.val * input.maintenance_ratio_num.val * input.dividend_ratio_den.val ≤
          input.funded_debt.val * input.dividend_ratio_num.val * input.maintenance_ratio_den.val := by
        nlinarith only [hdiv_ge]
      nlinarith only [h1, h2, hm_den]
    · rw [hiss_blk]
      have h1 : input.portfolio_asset_value.val * input.issuance_ratio_den.val *
          input.maintenance_ratio_den.val <
          input.funded_debt.val * input.maintenance_ratio_num.val * input.issuance_ratio_den.val := by
        nlinarith only [hlt, hi_den]
      have h2 : input.funded_debt.val * input.maintenance_ratio_num.val * input.issuance_ratio_den.val ≤
          input.funded_debt.val * input.issuance_ratio_num.val * input.maintenance_ratio_den.val := by
        nlinarith only [hiss_ge]
      nlinarith only [h1, h2, hm_den]
  · intro hge c_num c_den hc_den
    by_cases hlt : input.funded_debt.val * input.dividend_ratio_num.val <
        input.portfolio_asset_value.val * input.dividend_ratio_den.val
    · simp only [hlt, ↓reduceIte] at hdiv_spec
      have hdiff_add : (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
          input.funded_debt.val * input.dividend_ratio_num.val) +
          input.funded_debt.val * input.dividend_ratio_num.val =
          input.portfolio_asset_value.val * input.dividend_ratio_den.val := by omega
      constructor
      · intro h
        have h1 : c_num * input.dividend_ratio_den.val * out.max_safe_dividend.den.val ≤
            out.max_safe_dividend.num.val * input.dividend_ratio_den.val * c_den := by
          have := Nat.mul_le_mul_right input.dividend_ratio_den.val h
          linarith
        rw [hdiv_spec] at h1
        have h2 : c_num * input.dividend_ratio_den.val ≤
            (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
              input.funded_debt.val * input.dividend_ratio_num.val) * c_den := by
          apply Nat.le_of_mul_le_mul_right _ hmd_den
          linarith
        have h3 : (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
            input.funded_debt.val * input.dividend_ratio_num.val) * c_den +
            input.funded_debt.val * input.dividend_ratio_num.val * c_den =
            input.portfolio_asset_value.val * input.dividend_ratio_den.val * c_den := by
          nlinarith only [hdiff_add]
        omega
      · intro h
        have h2 : c_num * input.dividend_ratio_den.val ≤
            (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
              input.funded_debt.val * input.dividend_ratio_num.val) * c_den := by
          have h3 : (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
              input.funded_debt.val * input.dividend_ratio_num.val) * c_den +
              input.funded_debt.val * input.dividend_ratio_num.val * c_den =
              input.portfolio_asset_value.val * input.dividend_ratio_den.val * c_den := by
            nlinarith only [hdiff_add]
          omega
        apply Nat.le_of_mul_le_mul_right _ hd_den
        have h4 : c_num * out.max_safe_dividend.den.val * input.dividend_ratio_den.val =
            (c_num * input.dividend_ratio_den.val) * out.max_safe_dividend.den.val := by ring
        have h5 : out.max_safe_dividend.num.val * c_den * input.dividend_ratio_den.val =
            ((input.portfolio_asset_value.val * input.dividend_ratio_den.val -
              input.funded_debt.val * input.dividend_ratio_num.val) * c_den) * out.max_safe_dividend.den.val := by
          calc
            out.max_safe_dividend.num.val * c_den * input.dividend_ratio_den.val
                = (out.max_safe_dividend.num.val * input.dividend_ratio_den.val) * c_den := by ring
            _ = ((input.portfolio_asset_value.val * input.dividend_ratio_den.val -
                  input.funded_debt.val * input.dividend_ratio_num.val) * out.max_safe_dividend.den.val) * c_den := by rw [hdiv_spec]
            _ = _ := by ring
        rw [h4, h5]
        exact Nat.mul_le_mul_right _ h2
    · have heq : input.portfolio_asset_value.val * input.dividend_ratio_den.val =
          input.funded_debt.val * input.dividend_ratio_num.val := by omega
      simp only [hlt, ↓reduceIte] at hdiv_spec
      rw [hdiv_spec]
      have h0 : (0#u128).val = 0 := by scalar_tac
      have h1 : (1#u128).val = 1 := by scalar_tac
      simp only [h0, h1, mul_one, zero_mul]
      rw [heq]
      constructor <;> intro h <;> nlinarith only [h, hd_den, hc_den]
  · intro hge x_num x_den hx_den
    have hi_gt : input.issuance_ratio_den.val < input.issuance_ratio_num.val := by
      nlinarith only [hm_den, hm_gt, hi_den, hiss_ge]
    have hi_ex_pos : 0 < input.issuance_ratio_num.val - input.issuance_ratio_den.val := by omega
    have hi_ex_add : (input.issuance_ratio_num.val - input.issuance_ratio_den.val) +
        input.issuance_ratio_den.val = input.issuance_ratio_num.val := by omega
    by_cases hlt : input.funded_debt.val * input.issuance_ratio_num.val <
        input.portfolio_asset_value.val * input.issuance_ratio_den.val
    · simp only [hlt, ↓reduceIte] at hiss_spec
      have hdiff_add : (input.portfolio_asset_value.val * input.issuance_ratio_den.val -
          input.funded_debt.val * input.issuance_ratio_num.val) +
          input.funded_debt.val * input.issuance_ratio_num.val =
          input.portfolio_asset_value.val * input.issuance_ratio_den.val := by omega
      have hgap_c : (input.portfolio_asset_value.val * input.issuance_ratio_den.val -
          input.funded_debt.val * input.issuance_ratio_num.val) * x_den +
          input.funded_debt.val * input.issuance_ratio_num.val * x_den =
          input.portfolio_asset_value.val * input.issuance_ratio_den.val * x_den := by
        nlinarith only [hdiff_add]
      have hx_add : x_num * (input.issuance_ratio_num.val - input.issuance_ratio_den.val) +
          x_num * input.issuance_ratio_den.val = x_num * input.issuance_ratio_num.val := by
        nlinarith only [hi_ex_add]
      constructor
      · intro h
        have h1 : x_num * (input.issuance_ratio_num.val - input.issuance_ratio_den.val) *
            out.max_new_debt_issuance.den.val ≤
            out.max_new_debt_issuance.num.val *
            (input.issuance_ratio_num.val - input.issuance_ratio_den.val) * x_den := by
          have := Nat.mul_le_mul_right (input.issuance_ratio_num.val - input.issuance_ratio_den.val) h
          linarith
        rw [hiss_spec] at h1
        have h2 : x_num * (input.issuance_ratio_num.val - input.issuance_ratio_den.val) ≤
            (input.portfolio_asset_value.val * input.issuance_ratio_den.val -
              input.funded_debt.val * input.issuance_ratio_num.val) * x_den := by
          apply Nat.le_of_mul_le_mul_right _ hmi_den
          linarith
        nlinarith only [h2, hgap_c, hx_add]
      · intro h
        have h2 : x_num * (input.issuance_ratio_num.val - input.issuance_ratio_den.val) ≤
            (input.portfolio_asset_value.val * input.issuance_ratio_den.val -
              input.funded_debt.val * input.issuance_ratio_num.val) * x_den := by
          nlinarith only [h, hgap_c, hx_add]
        apply Nat.le_of_mul_le_mul_right _ hi_ex_pos
        have h4 : x_num * out.max_new_debt_issuance.den.val *
            (input.issuance_ratio_num.val - input.issuance_ratio_den.val) =
            (x_num * (input.issuance_ratio_num.val - input.issuance_ratio_den.val)) *
            out.max_new_debt_issuance.den.val := by ring
        have h5 : out.max_new_debt_issuance.num.val * x_den *
            (input.issuance_ratio_num.val - input.issuance_ratio_den.val) =
            ((input.portfolio_asset_value.val * input.issuance_ratio_den.val -
              input.funded_debt.val * input.issuance_ratio_num.val) * x_den) *
            out.max_new_debt_issuance.den.val := by
          calc
            out.max_new_debt_issuance.num.val * x_den *
                (input.issuance_ratio_num.val - input.issuance_ratio_den.val)
                = (out.max_new_debt_issuance.num.val *
                    (input.issuance_ratio_num.val - input.issuance_ratio_den.val)) * x_den := by ring
            _ = ((input.portfolio_asset_value.val * input.issuance_ratio_den.val -
                  input.funded_debt.val * input.issuance_ratio_num.val) *
                  out.max_new_debt_issuance.den.val) * x_den := by rw [hiss_spec]
            _ = _ := by ring
        rw [h4, h5]
        exact Nat.mul_le_mul_right _ h2
    · have heq : input.portfolio_asset_value.val * input.issuance_ratio_den.val =
          input.funded_debt.val * input.issuance_ratio_num.val := by omega
      simp only [hlt, ↓reduceIte] at hiss_spec
      rw [hiss_spec]
      have h0 : (0#u128).val = 0 := by scalar_tac
      have h1 : (1#u128).val = 1 := by scalar_tac
      simp only [h0, h1, mul_one, zero_mul]
      constructor <;> intro h <;> nlinarith only [h, heq, hi_ex_add, hi_ex_pos, hx_den]

/-- Theorem 6: Dividend-headroom and new-debt-issuance duality law.
    Whenever the dividend-gating and new-debt-issuance ratios coincide
    (`m_div = m_iss`), exact duality links the two headroom ceilings:
    `max_new_debt_issuance * (m_iss - 1) = max_safe_dividend`. Whenever
    positive headroom exists (`A > m_iss * D`), new-debt capacity strictly
    exceeds dividend capacity if and only if `m_iss < 2`. -/
theorem collateral_margin_duality_law
    (input : KernelCollateralMarginInput) (out : KernelCollateralMarginAudit)
    (hspec : CollateralMarginAuditSpec input out)
    (heq_ratio : input.dividend_ratio_num.val * input.issuance_ratio_den.val =
      input.issuance_ratio_num.val * input.dividend_ratio_den.val) :
    out.max_new_debt_issuance.num.val *
        (input.issuance_ratio_num.val - input.issuance_ratio_den.val) *
        out.max_safe_dividend.den.val =
      out.max_safe_dividend.num.val * input.issuance_ratio_den.val *
        out.max_new_debt_issuance.den.val ∧
    (input.funded_debt.val * input.issuance_ratio_num.val <
      input.portfolio_asset_value.val * input.issuance_ratio_den.val →
      (out.max_safe_dividend.num.val * out.max_new_debt_issuance.den.val <
          out.max_new_debt_issuance.num.val * out.max_safe_dividend.den.val ↔
        input.issuance_ratio_num.val < 2 * input.issuance_ratio_den.val)) := by
  rcases hspec with ⟨hm_den, hm_gt, hd_den, _, hi_den, hiss_ge, _, _, _, hhead, _, _, _, _⟩
  dsimp only [HeadroomSpec] at hhead
  rcases hhead with ⟨hmd_den, _, hdiv_spec, hmi_den, _, hiss_spec⟩
  have hi_gt : input.issuance_ratio_den.val < input.issuance_ratio_num.val := by
    nlinarith only [hm_den, hm_gt, hi_den, hiss_ge]
  have hi_ex_pos : 0 < input.issuance_ratio_num.val - input.issuance_ratio_den.val := by omega
  have hi_ex_add : (input.issuance_ratio_num.val - input.issuance_ratio_den.val) +
      input.issuance_ratio_den.val = input.issuance_ratio_num.val := by omega
  have hiff : input.funded_debt.val * input.dividend_ratio_num.val <
      input.portfolio_asset_value.val * input.dividend_ratio_den.val ↔
      input.funded_debt.val * input.issuance_ratio_num.val <
      input.portfolio_asset_value.val * input.issuance_ratio_den.val := by
    constructor <;> intro h <;> nlinarith only [h, heq_ratio, hd_den, hi_den]
  by_cases hiss : input.funded_debt.val * input.issuance_ratio_num.val <
      input.portfolio_asset_value.val * input.issuance_ratio_den.val
  · have hdiv : input.funded_debt.val * input.dividend_ratio_num.val <
        input.portfolio_asset_value.val * input.dividend_ratio_den.val := hiff.mpr hiss
    simp only [hdiv, ↓reduceIte] at hdiv_spec
    simp only [hiss, ↓reduceIte] at hiss_spec
    have hgap_eq : (input.portfolio_asset_value.val * input.issuance_ratio_den.val -
        input.funded_debt.val * input.issuance_ratio_num.val) * input.dividend_ratio_den.val =
        (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
        input.funded_debt.val * input.dividend_ratio_num.val) * input.issuance_ratio_den.val := by
      have h1 : (input.portfolio_asset_value.val * input.issuance_ratio_den.val -
          input.funded_debt.val * input.issuance_ratio_num.val) +
          input.funded_debt.val * input.issuance_ratio_num.val =
          input.portfolio_asset_value.val * input.issuance_ratio_den.val := by omega
      have h2 : (input.portfolio_asset_value.val * input.dividend_ratio_den.val -
          input.funded_debt.val * input.dividend_ratio_num.val) +
          input.funded_debt.val * input.dividend_ratio_num.val =
          input.portfolio_asset_value.val * input.dividend_ratio_den.val := by omega
      nlinarith only [h1, h2, heq_ratio]
    have hdual : out.max_new_debt_issuance.num.val *
        (input.issuance_ratio_num.val - input.issuance_ratio_den.val) *
        out.max_safe_dividend.den.val =
        out.max_safe_dividend.num.val * input.issuance_ratio_den.val *
        out.max_new_debt_issuance.den.val := by
      apply Nat.eq_of_mul_eq_mul_right hd_den
      calc
        out.max_new_debt_issuance.num.val *
            (input.issuance_ratio_num.val - input.issuance_ratio_den.val) *
            out.max_safe_dividend.den.val * input.dividend_ratio_den.val
            = ((input.portfolio_asset_value.val * input.issuance_ratio_den.val -
                input.funded_debt.val * input.issuance_ratio_num.val) *
                out.max_new_debt_issuance.den.val) *
                out.max_safe_dividend.den.val * input.dividend_ratio_den.val := by rw [hiss_spec]
        _ = ((input.portfolio_asset_value.val * input.issuance_ratio_den.val -
                input.funded_debt.val * input.issuance_ratio_num.val) *
                input.dividend_ratio_den.val) *
                out.max_safe_dividend.den.val * out.max_new_debt_issuance.den.val := by ring
        _ = ((input.portfolio_asset_value.val * input.dividend_ratio_den.val -
                input.funded_debt.val * input.dividend_ratio_num.val) *
                input.issuance_ratio_den.val) *
                out.max_safe_dividend.den.val * out.max_new_debt_issuance.den.val := by rw [hgap_eq]
        _ = ((input.portfolio_asset_value.val * input.dividend_ratio_den.val -
                input.funded_debt.val * input.dividend_ratio_num.val) *
                out.max_safe_dividend.den.val) *
                input.issuance_ratio_den.val * out.max_new_debt_issuance.den.val := by ring
        _ = (out.max_safe_dividend.num.val * input.dividend_ratio_den.val) *
                input.issuance_ratio_den.val * out.max_new_debt_issuance.den.val := by rw [← hdiv_spec]
        _ = out.max_safe_dividend.num.val * input.issuance_ratio_den.val *
                out.max_new_debt_issuance.den.val * input.dividend_ratio_den.val := by ring
    have hdual2 : (out.max_new_debt_issuance.num.val * out.max_safe_dividend.den.val) *
        (input.issuance_ratio_num.val - input.issuance_ratio_den.val) =
        (out.max_safe_dividend.num.val * out.max_new_debt_issuance.den.val) *
        input.issuance_ratio_den.val := by
      calc
        (out.max_new_debt_issuance.num.val * out.max_safe_dividend.den.val) *
            (input.issuance_ratio_num.val - input.issuance_ratio_den.val)
            = out.max_new_debt_issuance.num.val *
              (input.issuance_ratio_num.val - input.issuance_ratio_den.val) *
              out.max_safe_dividend.den.val := by ring
        _ = out.max_safe_dividend.num.val * input.issuance_ratio_den.val *
              out.max_new_debt_issuance.den.val := hdual
        _ = (out.max_safe_dividend.num.val * out.max_new_debt_issuance.den.val) *
              input.issuance_ratio_den.val := by ring
    have hdiv_pos : 0 < out.max_safe_dividend.num.val := by
      have hgp : 0 < input.portfolio_asset_value.val * input.dividend_ratio_den.val -
          input.funded_debt.val * input.dividend_ratio_num.val := by omega
      nlinarith only [hdiv_spec, hgp, hmd_den, hd_den]
    have hB_pos : 0 < out.max_safe_dividend.num.val * out.max_new_debt_issuance.den.val :=
      Nat.mul_pos hdiv_pos hmi_den
    have hA_pos : 0 < out.max_new_debt_issuance.num.val * out.max_safe_dividend.den.val := by
      have hrhs : 0 < (out.max_safe_dividend.num.val * out.max_new_debt_issuance.den.val) *
          input.issuance_ratio_den.val := Nat.mul_pos hB_pos hi_den
      nlinarith only [hdual2, hrhs, hi_ex_pos]
    refine ⟨hdual, fun _ => ?_⟩
    constructor <;> intro h <;> nlinarith only [h, hdual2, hi_ex_add, hA_pos, hB_pos, hi_den, hi_ex_pos]
  · have hdiv : ¬(input.funded_debt.val * input.dividend_ratio_num.val <
        input.portfolio_asset_value.val * input.dividend_ratio_den.val) := fun h => hiss (hiff.mp h)
    simp only [hdiv, ↓reduceIte] at hdiv_spec
    simp only [hiss, ↓reduceIte] at hiss_spec
    rw [hdiv_spec, hiss_spec]
    have h0 : (0#u128).val = 0 := by scalar_tac
    refine ⟨by simp [h0], fun h => absurd h hiss⟩

/-- Theorem 7: Compliant and unlevered identities.
    1. Whenever a portfolio satisfies the maintenance covenant (`A ≥ m_maint * D`),
       `maintenance_breached = false`, `underwater_insolvent = false`,
       `liquidation_cure_feasible = true`, shortfall and required liquidation are
       identically zero, and post-liquidation assets and debt match `A` and `D`.
    2. When unlevered (`D = 0`), `current_asset_coverage = none`,
       `net_asset_equity = A`, `max_safe_dividend = A`, and
       `max_new_debt_issuance = A / (m_iss - 1)`. -/
theorem collateral_margin_unlevered_and_compliant_identities
    (input : KernelCollateralMarginInput) (out : KernelCollateralMarginAudit)
    (hspec : CollateralMarginAuditSpec input out) :
    (input.funded_debt.val * input.maintenance_ratio_num.val ≤
      input.portfolio_asset_value.val * input.maintenance_ratio_den.val →
      out.maintenance_breached = false ∧
      out.underwater_insolvent = false ∧
      out.liquidation_cure_feasible = true ∧
      out.maintenance_shortfall_equity_cure = { num := 0#u128, den := 1#u128 } ∧
      out.required_liquidation_debt_retirement = some { num := 0#u128, den := 1#u128 } ∧
      out.post_liquidation_assets = some { num := input.portfolio_asset_value, den := 1#u128 } ∧
      out.post_liquidation_debt = some { num := input.funded_debt, den := 1#u128 }) ∧
    (input.funded_debt.val = 0 →
      out.current_asset_coverage = none ∧
      out.net_asset_equity.val = (input.portfolio_asset_value.val : ℤ) ∧
      out.max_safe_dividend.num.val =
        input.portfolio_asset_value.val * out.max_safe_dividend.den.val ∧
      out.max_new_debt_issuance.num.val *
          (input.issuance_ratio_num.val - input.issuance_ratio_den.val) =
        input.portfolio_asset_value.val * input.issuance_ratio_den.val *
          out.max_new_debt_issuance.den.val) := by
  rcases hspec with ⟨hm_den, hm_gt, hd_den, _, hi_den, hiss_ge, hne, hcov, hcure, hhead, hund, hfeas, _, _⟩
  dsimp only [CureSpec] at hcure
  dsimp only [HeadroomSpec] at hhead
  rcases hcure with ⟨hbr_eq, _, _, hbr_body⟩
  rcases hhead with ⟨_, _, hdiv_spec, _, _, hiss_spec⟩
  constructor
  · intro hge
    have hnlt : ¬(input.portfolio_asset_value.val * input.maintenance_ratio_den.val <
        input.funded_debt.val * input.maintenance_ratio_num.val) := by omega
    have hge_ad : ¬(input.portfolio_asset_value.val < input.funded_debt.val) := by nlinarith
    simp only [hnlt, ↓reduceIte] at hbr_body
    rcases hbr_body with ⟨hsf, hreq, hpa, hpd⟩
    exact ⟨by rw [hbr_eq]; simp [hnlt], by rw [hund]; simp [hge_ad],
      by rw [hfeas, hreq]; rfl, hsf, hreq, hpa, hpd⟩
  · intro hd0
    simp only [hd0, ↓reduceIte] at hcov
    refine ⟨hcov, by rw [hne, hd0]; simp, ?_, ?_⟩
    · by_cases ha0 : input.portfolio_asset_value.val = 0
      · have hnlt : ¬(input.funded_debt.val * input.dividend_ratio_num.val <
            input.portfolio_asset_value.val * input.dividend_ratio_den.val) := by rw [hd0, ha0]; simp
        simp only [hnlt, ↓reduceIte] at hdiv_spec
        rw [hdiv_spec, ha0]; scalar_tac
      · have hlt : input.funded_debt.val * input.dividend_ratio_num.val <
            input.portfolio_asset_value.val * input.dividend_ratio_den.val := by
          rw [hd0]; simp; exact ⟨Nat.pos_of_ne_zero ha0, hd_den⟩
        simp only [hlt, ↓reduceIte] at hdiv_spec
        rw [hd0] at hdiv_spec; simp at hdiv_spec
        exact Nat.eq_of_mul_eq_mul_right hd_den (by linarith)
    · by_cases ha0 : input.portfolio_asset_value.val = 0
      · have hnlt : ¬(input.funded_debt.val * input.issuance_ratio_num.val <
            input.portfolio_asset_value.val * input.issuance_ratio_den.val) := by rw [hd0, ha0]; simp
        simp only [hnlt, ↓reduceIte] at hiss_spec
        rw [hiss_spec, ha0]; simp
      · have hlt : input.funded_debt.val * input.issuance_ratio_num.val <
            input.portfolio_asset_value.val * input.issuance_ratio_den.val := by
          rw [hd0]; simp; exact ⟨Nat.pos_of_ne_zero ha0, hi_den⟩
        simp only [hlt, ↓reduceIte] at hiss_spec
        rw [hd0] at hiss_spec; simp at hiss_spec
        exact hiss_spec

private theorem cmc_rat_le_of_cross {a1 b1 a2 b2 k1 k2 g1 g2 : ℕ}
    (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h1 : a1 * k1 = g1 * b1) (h2 : a2 * k2 = g2 * b2)
    (hg : g1 * k2 ≤ g2 * k1) : a1 * b2 ≤ a2 * b1 := by
  have hk : 0 < k1 * k2 := Nat.mul_pos hk1 hk2
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    a1 * b2 * (k1 * k2) = (a1 * k1) * b2 * k2 := by ring
    _ = (g1 * b1) * b2 * k2 := by rw [h1]
    _ = (g1 * k2) * (b1 * b2) := by ring
    _ ≤ (g2 * k1) * (b1 * b2) := Nat.mul_le_mul_right _ hg
    _ = (g2 * b2) * b1 * k1 := by ring
    _ = (a2 * k2) * b1 * k1 := by rw [← h2]
    _ = a2 * b1 * (k1 * k2) := by ring

/-- Theorem 8: Asset, debt, and ratio monotonicity.
    1. Raising portfolio assets (`A1 ≤ A2`) at fixed debt and covenant ratios
       weakly reduces shortfall, weakly expands both dividend and issuance
       headroom, and cannot create a maintenance breach.
    2. Raising funded debt (`D1 ≤ D2`) at fixed assets and covenant ratios
       weakly increases shortfall, weakly shrinks both dividend and issuance
       headroom, and preserves maintenance breach.
    3. Tightening any covenant ratio (`m1 ≤ m2`, `d1 ≤ d2`, or `i1 ≤ i2`) at
       fixed assets and debt weakly increases shortfall or weakly shrinks the
       corresponding headroom ceiling while preserving breach/blocking status. -/
theorem collateral_margin_asset_debt_and_ratio_monotonicity
    (i1 i2 : KernelCollateralMarginInput)
    (o1 o2 : KernelCollateralMarginAudit)
    (h1 : CollateralMarginAuditSpec i1 o1)
    (h2 : CollateralMarginAuditSpec i2 o2) :
    (i1.funded_debt = i2.funded_debt →
     i1.maintenance_ratio_num = i2.maintenance_ratio_num →
     i1.maintenance_ratio_den = i2.maintenance_ratio_den →
     i1.dividend_ratio_num = i2.dividend_ratio_num →
     i1.dividend_ratio_den = i2.dividend_ratio_den →
     i1.issuance_ratio_num = i2.issuance_ratio_num →
     i1.issuance_ratio_den = i2.issuance_ratio_den →
     i1.portfolio_asset_value.val ≤ i2.portfolio_asset_value.val →
     o2.maintenance_shortfall_equity_cure.num.val * o1.maintenance_shortfall_equity_cure.den.val ≤
       o1.maintenance_shortfall_equity_cure.num.val * o2.maintenance_shortfall_equity_cure.den.val ∧
     o1.max_safe_dividend.num.val * o2.max_safe_dividend.den.val ≤
       o2.max_safe_dividend.num.val * o1.max_safe_dividend.den.val ∧
     o1.max_new_debt_issuance.num.val * o2.max_new_debt_issuance.den.val ≤
       o2.max_new_debt_issuance.num.val * o1.max_new_debt_issuance.den.val ∧
     (o2.maintenance_breached = true → o1.maintenance_breached = true)) ∧
    (i1.portfolio_asset_value = i2.portfolio_asset_value →
     i1.maintenance_ratio_num = i2.maintenance_ratio_num →
     i1.maintenance_ratio_den = i2.maintenance_ratio_den →
     i1.dividend_ratio_num = i2.dividend_ratio_num →
     i1.dividend_ratio_den = i2.dividend_ratio_den →
     i1.issuance_ratio_num = i2.issuance_ratio_num →
     i1.issuance_ratio_den = i2.issuance_ratio_den →
     i1.funded_debt.val ≤ i2.funded_debt.val →
     o1.maintenance_shortfall_equity_cure.num.val * o2.maintenance_shortfall_equity_cure.den.val ≤
       o2.maintenance_shortfall_equity_cure.num.val * o1.maintenance_shortfall_equity_cure.den.val ∧
     o2.max_safe_dividend.num.val * o1.max_safe_dividend.den.val ≤
       o1.max_safe_dividend.num.val * o2.max_safe_dividend.den.val ∧
     o2.max_new_debt_issuance.num.val * o1.max_new_debt_issuance.den.val ≤
       o1.max_new_debt_issuance.num.val * o2.max_new_debt_issuance.den.val ∧
     (o1.maintenance_breached = true → o2.maintenance_breached = true)) ∧
    (i1.portfolio_asset_value = i2.portfolio_asset_value →
     i1.funded_debt = i2.funded_debt →
     i1.maintenance_ratio_num.val * i2.maintenance_ratio_den.val ≤
       i2.maintenance_ratio_num.val * i1.maintenance_ratio_den.val →
     o1.maintenance_shortfall_equity_cure.num.val * o2.maintenance_shortfall_equity_cure.den.val ≤
       o2.maintenance_shortfall_equity_cure.num.val * o1.maintenance_shortfall_equity_cure.den.val ∧
     (o1.maintenance_breached = true → o2.maintenance_breached = true)) ∧
    (i1.portfolio_asset_value = i2.portfolio_asset_value →
     i1.funded_debt = i2.funded_debt →
     i1.dividend_ratio_num.val * i2.dividend_ratio_den.val ≤
       i2.dividend_ratio_num.val * i1.dividend_ratio_den.val →
     o2.max_safe_dividend.num.val * o1.max_safe_dividend.den.val ≤
       o1.max_safe_dividend.num.val * o2.max_safe_dividend.den.val ∧
     (o1.dividend_distribution_blocked = true → o2.dividend_distribution_blocked = true)) ∧
    (i1.portfolio_asset_value = i2.portfolio_asset_value →
     i1.funded_debt = i2.funded_debt →
     i1.issuance_ratio_num.val * i2.issuance_ratio_den.val ≤
       i2.issuance_ratio_num.val * i1.issuance_ratio_den.val →
     o2.max_new_debt_issuance.num.val * o1.max_new_debt_issuance.den.val ≤
       o1.max_new_debt_issuance.num.val * o2.max_new_debt_issuance.den.val ∧
     (o1.new_debt_issuance_blocked = true → o2.new_debt_issuance_blocked = true)) := by
  have h1_copy := h1
  have h2_copy := h2
  rcases h1 with ⟨hm1_den, hm1_gt, hd1_den, _, hi1_den, hiss1_ge, _, _, hc1, hh1, _, _, _, _⟩
  rcases h2 with ⟨hm2_den, hm2_gt, hd2_den, _, hi2_den, hiss2_ge, _, _, hc2, hh2, _, _, _, _⟩
  dsimp only [CureSpec] at hc1 hc2
  dsimp only [HeadroomSpec] at hh1 hh2
  rcases hc1 with ⟨hbr1_eq, hsf1_den, _, hsf1_body⟩
  rcases hc2 with ⟨hbr2_eq, hsf2_den, _, hsf2_body⟩
  rcases hh1 with ⟨hmd1_den, _, hdiv1_spec, hmi1_den, _, hiss1_spec⟩
  rcases hh2 with ⟨hmd2_den, _, hdiv2_spec, hmi2_den, _, hiss2_spec⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hd hmn hmd hdn hdd hin hid ha_le
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hlt2 : i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val <
          i2.funded_debt.val * i2.maintenance_ratio_num.val
      · have hlt1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val <
            i1.funded_debt.val * i1.maintenance_ratio_num.val := by
          rw [hd, hmn, hmd]; nlinarith only [hlt2, ha_le, hm2_den]
        simp only [hlt1, ↓reduceIte] at hsf1_body
        simp only [hlt2, ↓reduceIte] at hsf2_body
        rcases hsf1_body with ⟨hsf1_c, _⟩
        rcases hsf2_body with ⟨hsf2_c, _⟩
        rw [hd, hmn, hmd] at hsf1_c
        have hgap : i2.funded_debt.val * i2.maintenance_ratio_num.val -
            i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val ≤
            i2.funded_debt.val * i2.maintenance_ratio_num.val -
            i1.portfolio_asset_value.val * i2.maintenance_ratio_den.val :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha_le) _
        exact cmc_rat_le_of_cross hm2_den hm2_den hsf2_c hsf1_c (Nat.mul_le_mul_right _ hgap)
      · simp only [hlt2, ↓reduceIte] at hsf2_body
        rw [hsf2_body.1]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · by_cases hlt1 : i1.funded_debt.val * i1.dividend_ratio_num.val <
          i1.portfolio_asset_value.val * i1.dividend_ratio_den.val
      · have hlt2 : i2.funded_debt.val * i2.dividend_ratio_num.val <
            i2.portfolio_asset_value.val * i2.dividend_ratio_den.val := by
          rw [← hd, ← hdn, ← hdd]; nlinarith only [hlt1, ha_le, hd1_den]
        simp only [hlt1, ↓reduceIte] at hdiv1_spec
        simp only [hlt2, ↓reduceIte] at hdiv2_spec
        rw [hd, hdn, hdd] at hdiv1_spec
        have hgap : i1.portfolio_asset_value.val * i2.dividend_ratio_den.val -
            i2.funded_debt.val * i2.dividend_ratio_num.val ≤
            i2.portfolio_asset_value.val * i2.dividend_ratio_den.val -
            i2.funded_debt.val * i2.dividend_ratio_num.val :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right _ ha_le) _
        exact cmc_rat_le_of_cross hd2_den hd2_den hdiv1_spec hdiv2_spec (Nat.mul_le_mul_right _ hgap)
      · simp only [hlt1, ↓reduceIte] at hdiv1_spec
        rw [hdiv1_spec]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · by_cases hlt1 : i1.funded_debt.val * i1.issuance_ratio_num.val <
          i1.portfolio_asset_value.val * i1.issuance_ratio_den.val
      · have hlt2 : i2.funded_debt.val * i2.issuance_ratio_num.val <
            i2.portfolio_asset_value.val * i2.issuance_ratio_den.val := by
          rw [← hd, ← hin, ← hid]; nlinarith only [hlt1, ha_le, hi1_den]
        simp only [hlt1, ↓reduceIte] at hiss1_spec
        simp only [hlt2, ↓reduceIte] at hiss2_spec
        rw [hd, hin, hid] at hiss1_spec
        have hi2_gt : i2.issuance_ratio_den.val < i2.issuance_ratio_num.val := by
          nlinarith only [hm2_den, hm2_gt, hi2_den, hiss2_ge]
        have hi2_ex_pos : 0 < i2.issuance_ratio_num.val - i2.issuance_ratio_den.val := by omega
        have hgap : i1.portfolio_asset_value.val * i2.issuance_ratio_den.val -
            i2.funded_debt.val * i2.issuance_ratio_num.val ≤
            i2.portfolio_asset_value.val * i2.issuance_ratio_den.val -
            i2.funded_debt.val * i2.issuance_ratio_num.val :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right _ ha_le) _
        exact cmc_rat_le_of_cross hi2_ex_pos hi2_ex_pos hiss1_spec hiss2_spec (Nat.mul_le_mul_right _ hgap)
      · simp only [hlt1, ↓reduceIte] at hiss1_spec
        rw [hiss1_spec]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · intro hbr2
      have hlt2 : i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val <
          i2.funded_debt.val * i2.maintenance_ratio_num.val := by
        rw [hbr2] at hbr2_eq; exact of_decide_eq_true hbr2_eq.symm
      have hlt1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val <
          i1.funded_debt.val * i1.maintenance_ratio_num.val := by
        rw [hd, hmn, hmd]; nlinarith only [hlt2, ha_le, hm2_den]
      rw [hbr1_eq]; simp [hlt1]
  · intro ha hmn hmd hdn hdd hin hid hd_le
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hlt1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val <
          i1.funded_debt.val * i1.maintenance_ratio_num.val
      · have hlt2 : i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val <
            i2.funded_debt.val * i2.maintenance_ratio_num.val := by
          rw [← ha, ← hmn, ← hmd]; nlinarith only [hlt1, hd_le, hm1_gt, hm1_den]
        simp only [hlt1, ↓reduceIte] at hsf1_body
        simp only [hlt2, ↓reduceIte] at hsf2_body
        rcases hsf1_body with ⟨hsf1_c, _⟩
        rcases hsf2_body with ⟨hsf2_c, _⟩
        rw [ha, hmn, hmd] at hsf1_c
        have hgap : i1.funded_debt.val * i2.maintenance_ratio_num.val -
            i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val ≤
            i2.funded_debt.val * i2.maintenance_ratio_num.val -
            i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hd_le) _
        exact cmc_rat_le_of_cross hm2_den hm2_den hsf1_c hsf2_c (Nat.mul_le_mul_right _ hgap)
      · simp only [hlt1, ↓reduceIte] at hsf1_body
        rw [hsf1_body.1]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · by_cases hlt2 : i2.funded_debt.val * i2.dividend_ratio_num.val <
          i2.portfolio_asset_value.val * i2.dividend_ratio_den.val
      · have hlt1 : i1.funded_debt.val * i1.dividend_ratio_num.val <
            i1.portfolio_asset_value.val * i1.dividend_ratio_den.val := by
          rw [ha, hdn, hdd]; nlinarith only [hlt2, hd_le]
        simp only [hlt1, ↓reduceIte] at hdiv1_spec
        simp only [hlt2, ↓reduceIte] at hdiv2_spec
        rw [ha, hdn, hdd] at hdiv1_spec
        have hgap : i2.portfolio_asset_value.val * i2.dividend_ratio_den.val -
            i2.funded_debt.val * i2.dividend_ratio_num.val ≤
            i2.portfolio_asset_value.val * i2.dividend_ratio_den.val -
            i1.funded_debt.val * i2.dividend_ratio_num.val :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hd_le) _
        exact cmc_rat_le_of_cross hd2_den hd2_den hdiv2_spec hdiv1_spec (Nat.mul_le_mul_right _ hgap)
      · simp only [hlt2, ↓reduceIte] at hdiv2_spec
        rw [hdiv2_spec]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · by_cases hlt2 : i2.funded_debt.val * i2.issuance_ratio_num.val <
          i2.portfolio_asset_value.val * i2.issuance_ratio_den.val
      · have hlt1 : i1.funded_debt.val * i1.issuance_ratio_num.val <
            i1.portfolio_asset_value.val * i1.issuance_ratio_den.val := by
          rw [ha, hin, hid]; nlinarith only [hlt2, hd_le]
        simp only [hlt1, ↓reduceIte] at hiss1_spec
        simp only [hlt2, ↓reduceIte] at hiss2_spec
        rw [ha, hin, hid] at hiss1_spec
        have hi2_gt : i2.issuance_ratio_den.val < i2.issuance_ratio_num.val := by
          nlinarith only [hm2_den, hm2_gt, hi2_den, hiss2_ge]
        have hi2_ex_pos : 0 < i2.issuance_ratio_num.val - i2.issuance_ratio_den.val := by omega
        have hgap : i2.portfolio_asset_value.val * i2.issuance_ratio_den.val -
            i2.funded_debt.val * i2.issuance_ratio_num.val ≤
            i2.portfolio_asset_value.val * i2.issuance_ratio_den.val -
            i1.funded_debt.val * i2.issuance_ratio_num.val :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hd_le) _
        exact cmc_rat_le_of_cross hi2_ex_pos hi2_ex_pos hiss2_spec hiss1_spec (Nat.mul_le_mul_right _ hgap)
      · simp only [hlt2, ↓reduceIte] at hiss2_spec
        rw [hiss2_spec]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · intro hbr1
      have hlt1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val <
          i1.funded_debt.val * i1.maintenance_ratio_num.val := by
        rw [hbr1] at hbr1_eq; exact of_decide_eq_true hbr1_eq.symm
      have hlt2 : i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val <
          i2.funded_debt.val * i2.maintenance_ratio_num.val := by
        rw [← ha, ← hmn, ← hmd]; nlinarith only [hlt1, hd_le, hm1_gt, hm1_den]
      rw [hbr2_eq]; simp [hlt2]
  · intro ha hd hm_le
    constructor
    · by_cases hlt1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val <
          i1.funded_debt.val * i1.maintenance_ratio_num.val
      · have hlt2 : i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val <
            i2.funded_debt.val * i2.maintenance_ratio_num.val := by
          rw [← ha, ← hd]
          have h1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val * i2.maintenance_ratio_den.val <
              i1.funded_debt.val * i1.maintenance_ratio_num.val * i2.maintenance_ratio_den.val := by
            nlinarith only [hlt1, hm2_den]
          have h2 : i1.funded_debt.val * i1.maintenance_ratio_num.val * i2.maintenance_ratio_den.val ≤
              i1.funded_debt.val * i2.maintenance_ratio_num.val * i1.maintenance_ratio_den.val := by
            nlinarith only [hm_le]
          nlinarith only [h1, h2, hm1_den]
        simp only [hlt1, ↓reduceIte] at hsf1_body
        simp only [hlt2, ↓reduceIte] at hsf2_body
        rcases hsf1_body with ⟨hsf1_c, _⟩
        rcases hsf2_body with ⟨hsf2_c, _⟩
        rw [ha, hd] at hsf1_c
        have h1_add : (i2.funded_debt.val * i1.maintenance_ratio_num.val -
            i2.portfolio_asset_value.val * i1.maintenance_ratio_den.val) +
            i2.portfolio_asset_value.val * i1.maintenance_ratio_den.val =
            i2.funded_debt.val * i1.maintenance_ratio_num.val := by
          rw [ha, hd] at hlt1; omega
        have h2_add : (i2.funded_debt.val * i2.maintenance_ratio_num.val -
            i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val) +
            i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val =
            i2.funded_debt.val * i2.maintenance_ratio_num.val := by omega
        have hgap : (i2.funded_debt.val * i1.maintenance_ratio_num.val -
            i2.portfolio_asset_value.val * i1.maintenance_ratio_den.val) * i2.maintenance_ratio_den.val ≤
            (i2.funded_debt.val * i2.maintenance_ratio_num.val -
            i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val) * i1.maintenance_ratio_den.val := by
          nlinarith only [h1_add, h2_add, hm_le]
        exact cmc_rat_le_of_cross hm1_den hm2_den hsf1_c hsf2_c hgap
      · simp only [hlt1, ↓reduceIte] at hsf1_body
        rw [hsf1_body.1]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · intro hbr1
      have hlt1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val <
          i1.funded_debt.val * i1.maintenance_ratio_num.val := by
        rw [hbr1] at hbr1_eq; exact of_decide_eq_true hbr1_eq.symm
      have hlt2 : i2.portfolio_asset_value.val * i2.maintenance_ratio_den.val <
          i2.funded_debt.val * i2.maintenance_ratio_num.val := by
        rw [← ha, ← hd]
        have h1 : i1.portfolio_asset_value.val * i1.maintenance_ratio_den.val * i2.maintenance_ratio_den.val <
            i1.funded_debt.val * i1.maintenance_ratio_num.val * i2.maintenance_ratio_den.val := by
          nlinarith only [hlt1, hm2_den]
        have h2 : i1.funded_debt.val * i1.maintenance_ratio_num.val * i2.maintenance_ratio_den.val ≤
            i1.funded_debt.val * i2.maintenance_ratio_num.val * i1.maintenance_ratio_den.val := by
          nlinarith only [hm_le]
        nlinarith only [h1, h2, hm1_den]
      rw [hbr2_eq]; simp [hlt2]
  · intro ha hd hd_le
    constructor
    · by_cases hlt2 : i2.funded_debt.val * i2.dividend_ratio_num.val <
          i2.portfolio_asset_value.val * i2.dividend_ratio_den.val
      · have hlt1 : i1.funded_debt.val * i1.dividend_ratio_num.val <
            i1.portfolio_asset_value.val * i1.dividend_ratio_den.val := by
          rw [ha, hd]
          have h1 : i2.funded_debt.val * i1.dividend_ratio_num.val * i2.dividend_ratio_den.val ≤
              i2.funded_debt.val * i2.dividend_ratio_num.val * i1.dividend_ratio_den.val := by
            nlinarith only [hd_le]
          have h2 : i2.funded_debt.val * i2.dividend_ratio_num.val * i1.dividend_ratio_den.val <
              i2.portfolio_asset_value.val * i2.dividend_ratio_den.val * i1.dividend_ratio_den.val := by
            nlinarith only [hlt2, hd1_den]
          nlinarith only [h1, h2, hd2_den]
        simp only [hlt1, ↓reduceIte] at hdiv1_spec
        simp only [hlt2, ↓reduceIte] at hdiv2_spec
        rw [ha, hd] at hdiv1_spec
        have h1_add : (i2.portfolio_asset_value.val * i1.dividend_ratio_den.val -
            i2.funded_debt.val * i1.dividend_ratio_num.val) +
            i2.funded_debt.val * i1.dividend_ratio_num.val =
            i2.portfolio_asset_value.val * i1.dividend_ratio_den.val := by
          rw [ha, hd] at hlt1; omega
        have h2_add : (i2.portfolio_asset_value.val * i2.dividend_ratio_den.val -
            i2.funded_debt.val * i2.dividend_ratio_num.val) +
            i2.funded_debt.val * i2.dividend_ratio_num.val =
            i2.portfolio_asset_value.val * i2.dividend_ratio_den.val := by omega
        have hgap : (i2.portfolio_asset_value.val * i2.dividend_ratio_den.val -
            i2.funded_debt.val * i2.dividend_ratio_num.val) * i1.dividend_ratio_den.val ≤
            (i2.portfolio_asset_value.val * i1.dividend_ratio_den.val -
            i2.funded_debt.val * i1.dividend_ratio_num.val) * i2.dividend_ratio_den.val := by
          nlinarith only [h1_add, h2_add, hd_le]
        exact cmc_rat_le_of_cross hd2_den hd1_den hdiv2_spec hdiv1_spec hgap
      · simp only [hlt2, ↓reduceIte] at hdiv2_spec
        rw [hdiv2_spec]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · intro hblk1
      have hiff1 := (collateral_margin_dividend_and_issuance_soundness_and_sharpness i1 o1 h1_copy).1
      have hiff2 := (collateral_margin_dividend_and_issuance_soundness_and_sharpness i2 o2 h2_copy).1
      rw [hiff2]
      have hle1 := hiff1.mp hblk1
      rw [ha, hd] at hle1
      have h1 : i2.portfolio_asset_value.val * i1.dividend_ratio_den.val * i2.dividend_ratio_den.val ≤
          i2.funded_debt.val * i1.dividend_ratio_num.val * i2.dividend_ratio_den.val := by
        nlinarith only [hle1, hd2_den]
      have h2 : i2.funded_debt.val * i1.dividend_ratio_num.val * i2.dividend_ratio_den.val ≤
          i2.funded_debt.val * i2.dividend_ratio_num.val * i1.dividend_ratio_den.val := by
        nlinarith only [hd_le]
      nlinarith only [h1, h2, hd1_den]
  · intro ha hd hi_le
    constructor
    · by_cases hlt2 : i2.funded_debt.val * i2.issuance_ratio_num.val <
          i2.portfolio_asset_value.val * i2.issuance_ratio_den.val
      · have hlt1 : i1.funded_debt.val * i1.issuance_ratio_num.val <
            i1.portfolio_asset_value.val * i1.issuance_ratio_den.val := by
          rw [ha, hd]
          have h1 : i2.funded_debt.val * i1.issuance_ratio_num.val * i2.issuance_ratio_den.val ≤
              i2.funded_debt.val * i2.issuance_ratio_num.val * i1.issuance_ratio_den.val := by
            nlinarith only [hi_le]
          have h2 : i2.funded_debt.val * i2.issuance_ratio_num.val * i1.issuance_ratio_den.val <
              i2.portfolio_asset_value.val * i2.issuance_ratio_den.val * i1.issuance_ratio_den.val := by
            nlinarith only [hlt2, hi1_den]
          nlinarith only [h1, h2, hi2_den]
        simp only [hlt1, ↓reduceIte] at hiss1_spec
        simp only [hlt2, ↓reduceIte] at hiss2_spec
        rw [ha, hd] at hiss1_spec
        have hi1_gt : i1.issuance_ratio_den.val < i1.issuance_ratio_num.val := by
          nlinarith only [hm1_den, hm1_gt, hi1_den, hiss1_ge]
        have hi2_gt : i2.issuance_ratio_den.val < i2.issuance_ratio_num.val := by
          nlinarith only [hm2_den, hm2_gt, hi2_den, hiss2_ge]
        have hi1_ex_pos : 0 < i1.issuance_ratio_num.val - i1.issuance_ratio_den.val := by omega
        have hi2_ex_pos : 0 < i2.issuance_ratio_num.val - i2.issuance_ratio_den.val := by omega
        have ha_gt_d : i2.funded_debt.val < i2.portfolio_asset_value.val := by
          nlinarith only [hlt2, hi2_gt]
        have hgap : (i2.portfolio_asset_value.val * i2.issuance_ratio_den.val -
            i2.funded_debt.val * i2.issuance_ratio_num.val) *
              (i1.issuance_ratio_num.val - i1.issuance_ratio_den.val) ≤
            (i2.portfolio_asset_value.val * i1.issuance_ratio_den.val -
            i2.funded_debt.val * i1.issuance_ratio_num.val) *
              (i2.issuance_ratio_num.val - i2.issuance_ratio_den.val) := by
          rw [ha, hd] at hlt1
          have h1_z : (((i2.portfolio_asset_value.val * i1.issuance_ratio_den.val -
              i2.funded_debt.val * i1.issuance_ratio_num.val : ℕ) : ℤ)) =
              (i2.portfolio_asset_value.val : ℤ) * (i1.issuance_ratio_den.val : ℤ) -
              (i2.funded_debt.val : ℤ) * (i1.issuance_ratio_num.val : ℤ) := by omega
          have h2_z : (((i2.portfolio_asset_value.val * i2.issuance_ratio_den.val -
              i2.funded_debt.val * i2.issuance_ratio_num.val : ℕ) : ℤ)) =
              (i2.portfolio_asset_value.val : ℤ) * (i2.issuance_ratio_den.val : ℤ) -
              (i2.funded_debt.val : ℤ) * (i2.issuance_ratio_num.val : ℤ) := by omega
          have he1_z : (((i1.issuance_ratio_num.val - i1.issuance_ratio_den.val : ℕ) : ℤ)) =
              (i1.issuance_ratio_num.val : ℤ) - (i1.issuance_ratio_den.val : ℤ) := by omega
          have he2_z : (((i2.issuance_ratio_num.val - i2.issuance_ratio_den.val : ℕ) : ℤ)) =
              (i2.issuance_ratio_num.val : ℤ) - (i2.issuance_ratio_den.val : ℤ) := by omega
          have hdiff_nn : (0 : ℤ) ≤
              ((i2.portfolio_asset_value.val : ℤ) - (i2.funded_debt.val : ℤ)) *
              ((i2.issuance_ratio_num.val : ℤ) * (i1.issuance_ratio_den.val : ℤ) -
               (i1.issuance_ratio_num.val : ℤ) * (i2.issuance_ratio_den.val : ℤ)) := by
            have hA : (0 : ℤ) ≤ (i2.portfolio_asset_value.val : ℤ) - (i2.funded_debt.val : ℤ) := by omega
            have hR : (0 : ℤ) ≤ (i2.issuance_ratio_num.val : ℤ) * (i1.issuance_ratio_den.val : ℤ) -
                (i1.issuance_ratio_num.val : ℤ) * (i2.issuance_ratio_den.val : ℤ) := by
              have : (i1.issuance_ratio_num.val : ℤ) * (i2.issuance_ratio_den.val : ℤ) ≤
                  (i2.issuance_ratio_num.val : ℤ) * (i1.issuance_ratio_den.val : ℤ) := by exact_mod_cast hi_le
              omega
            exact mul_nonneg hA hR
          have hid_z :
              (((i2.portfolio_asset_value.val * i1.issuance_ratio_den.val -
                i2.funded_debt.val * i1.issuance_ratio_num.val) *
                  (i2.issuance_ratio_num.val - i2.issuance_ratio_den.val) : ℕ) : ℤ) -
              (((i2.portfolio_asset_value.val * i2.issuance_ratio_den.val -
                i2.funded_debt.val * i2.issuance_ratio_num.val) *
                  (i1.issuance_ratio_num.val - i1.issuance_ratio_den.val) : ℕ) : ℤ) =
              ((i2.portfolio_asset_value.val : ℤ) - (i2.funded_debt.val : ℤ)) *
              ((i2.issuance_ratio_num.val : ℤ) * (i1.issuance_ratio_den.val : ℤ) -
               (i1.issuance_ratio_num.val : ℤ) * (i2.issuance_ratio_den.val : ℤ)) := by
            push_cast [h1_z, h2_z, he1_z, he2_z]; ring
          omega
        exact cmc_rat_le_of_cross hi2_ex_pos hi1_ex_pos hiss2_spec hiss1_spec hgap
      · simp only [hlt2, ↓reduceIte] at hiss2_spec
        rw [hiss2_spec]; have h0 : (0#u128).val = 0 := by scalar_tac
        simp [h0]
    · intro hblk1
      have hiff1 := (collateral_margin_dividend_and_issuance_soundness_and_sharpness i1 o1 h1_copy).2.1
      have hiff2 := (collateral_margin_dividend_and_issuance_soundness_and_sharpness i2 o2 h2_copy).2.1
      rw [hiff2]
      have hle1 := hiff1.mp hblk1
      rw [ha, hd] at hle1
      have h1 : i2.portfolio_asset_value.val * i1.issuance_ratio_den.val * i2.issuance_ratio_den.val ≤
          i2.funded_debt.val * i1.issuance_ratio_num.val * i2.issuance_ratio_den.val := by
        nlinarith only [hle1, hi2_den]
      have h2 : i2.funded_debt.val * i1.issuance_ratio_num.val * i2.issuance_ratio_den.val ≤
          i2.funded_debt.val * i2.issuance_ratio_num.val * i1.issuance_ratio_den.val := by
        nlinarith only [hi_le]
      nlinarith only [h1, h2, hi1_den]

end SecurityAnalysis
