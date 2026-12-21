/-
  Machine-checked proofs of Ch. 49 trailing-twelve-month (TTM) interim
  alignment, naive annualization seasonality distortion, Form III DuPont
  return-on-capital factorization, senior-charge overall coverage, and
  fiscal-year recentering invariance (Graham and Dodd, Security Analysis,
  Ch. 49, pp. 654-667: Pennsylvania Railroad 1939, Continental Steel vs.
  Granite City Steel).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.ttm_alignment

namespace SecurityAnalysis

private theorem ttm_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem ttm_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem ttm_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem ttm_u128_gt_zero_iff (x : Std.U128) :
    decide (x > 0#u128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem ttm_i128_ge_zero_iff (x : Std.I128) :
    (x >= 0#i128) ↔ 0 ≤ x.val := by
  constructor
  · intro h; scalar_tac
  · intro h; scalar_tac

private theorem ttm_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem ttm_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem ttm_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem ttm_cmp_u256_spec (a b : U256) :
    wide.cmp_u256 a b ⦃ ord =>
      match ord with
      | RatioOrdering.Less => u256Val a < u256Val b
      | RatioOrdering.Equal => u256Val a = u256Val b
      | RatioOrdering.Greater => u256Val b < u256Val a ⦄ := by
  obtain ⟨ord, hord_eq, h1, h2, h3⟩ := WP.spec_imp_exists (cmp_u256_spec a b)
  rw [hord_eq, WP.spec_ok]
  cases ord with
  | Less => exact h1.mp rfl
  | Equal => exact h2.mp rfl
  | Greater => exact h3.mp rfl

private theorem ttm_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem ttm_signed_acc_zero_val :
    (u256Val SignedAcc256.ZERO.pos : ℤ) - (u256Val SignedAcc256.ZERO.neg : ℤ) = 0 := by
  unfold SignedAcc256.ZERO
  rw [ttm_zero_u256_val]
  ring

private theorem ttm_scale_i128_acc_spec (v : Std.I128) (f : Std.U128) :
    ttm_alignment.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold ttm_alignment.scale_i128_acc
  apply ttm_bind_wp (abs_i128_to_u128_spec v); intro mag hmag
  by_cases hge : v >= 0#i128
  · simp only [hge, ↓reduceIte]
    apply ttm_bind_wp (ttm_mul_u128_wide_spec mag f); intro u hu
    simp only [WP.spec_ok]
    have hv_nonneg : 0 ≤ v.val := (ttm_i128_ge_zero_iff v).mp hge
    have hmag_eq : (mag.val : ℤ) = v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nonneg]
    rw [hu, ttm_zero_u256_val]
    push_cast
    rw [hmag_eq, sub_zero]
  · simp only [hge, ↓reduceIte]
    apply ttm_bind_wp (ttm_mul_u128_wide_spec mag f); intro u hu
    simp only [WP.spec_ok]
    have hv_neg : v.val < 0 := by
      have hnot : ¬ (0 ≤ v.val) := fun h => hge ((ttm_i128_ge_zero_iff v).mpr h)
      omega
    have hmag_eq : (mag.val : ℤ) = -v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
    rw [hu, ttm_zero_u256_val]
    push_cast
    rw [hmag_eq]
    ring

private theorem ttm_sub_i128_exact_spec (a b : Std.I128) :
    ttm_alignment.sub_i128_exact a b ⦃ opt =>
      match opt with
      | none => True
      | some d => d.val = a.val - b.val ⦄ := by
  unfold ttm_alignment.sub_i128_exact
  apply ttm_bind_wp (acc_add_i128_spec SignedAcc256.ZERO a); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some a1 =>
    dsimp only at ho
    have ha1_z : (u256Val a1.pos : ℤ) - (u256Val a1.neg : ℤ) = a.val := by
      unfold accVal at ho
      rw [ttm_signed_acc_zero_val, zero_add] at ho
      exact ho
    apply ttm_bind_wp (abs_i128_to_u128_spec b); intro b_mag hb_mag
    by_cases hge : b >= 0#i128
    · simp only [hge, ↓reduceIte]
      have hb_nonneg : 0 ≤ b.val := (ttm_i128_ge_zero_iff b).mp hge
      have hb_mag_z : (b_mag.val : ℤ) = b.val := by
        rw [hb_mag, Int.natCast_natAbs, abs_of_nonneg hb_nonneg]
      apply ttm_bind_wp (add_u256_u128_spec a1.neg b_mag); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some new_neg =>
        dsimp only at ho1
        dsimp only
        obtain ⟨o2, ho2_eq, ho2⟩ := WP.spec_imp_exists (acc_to_i128_spec { a1 with neg := new_neg })
        rw [ho2_eq, WP.spec_ok]
        cases o2 with
        | none => trivial
        | some d =>
          dsimp only at ho2
          unfold accVal at ho2
          dsimp only at ho2
          have hnn_z : (u256Val new_neg : ℤ) = (u256Val a1.neg : ℤ) + (b_mag.val : ℤ) := by
            have hz := congrArg (fun k : ℕ => (k : ℤ)) ho1
            simpa only [Nat.cast_add] using hz
          dsimp only
          rw [ho2, hnn_z, hb_mag_z, ← sub_sub, ha1_z]
    · simp only [hge, ↓reduceIte]
      have hb_neg : b.val < 0 := by
        have hnot : ¬ (0 ≤ b.val) := fun h => hge ((ttm_i128_ge_zero_iff b).mpr h)
        omega
      have hb_mag_z : (b_mag.val : ℤ) = -b.val := by
        rw [hb_mag, Int.natCast_natAbs, abs_of_neg hb_neg]
      apply ttm_bind_wp (add_u256_u128_spec a1.pos b_mag); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some new_pos =>
        dsimp only at ho1
        dsimp only
        obtain ⟨o2, ho2_eq, ho2⟩ := WP.spec_imp_exists (acc_to_i128_spec { a1 with pos := new_pos })
        rw [ho2_eq, WP.spec_ok]
        cases o2 with
        | none => trivial
        | some d =>
          dsimp only at ho2
          unfold accVal at ho2
          dsimp only at ho2
          have hnp_z : (u256Val new_pos : ℤ) = (u256Val a1.pos : ℤ) + (b_mag.val : ℤ) := by
            have hz := congrArg (fun k : ℕ => (k : ℤ)) ho1
            simpa only [Nat.cast_add] using hz
          dsimp only
          rw [ho2, hnp_z, hb_mag_z]
          calc (u256Val a1.pos : ℤ) + -b.val - (u256Val a1.neg : ℤ)
              = ((u256Val a1.pos : ℤ) - (u256Val a1.neg : ℤ)) - b.val := by ring
            _ = a.val - b.val := by rw [ha1_z]

private theorem ttm_add_signed_acc_diff_spec (lhs rhs : SignedAcc256) :
    ttm_alignment.add_signed_acc_diff lhs rhs ⦃ opt =>
      match opt with
      | none => True
      | some p =>
          (u256Val p.1 : ℤ) - (u256Val p.2 : ℤ) =
            ((u256Val lhs.pos : ℤ) - (u256Val lhs.neg : ℤ)) -
              ((u256Val rhs.pos : ℤ) - (u256Val rhs.neg : ℤ)) ⦄ := by
  unfold ttm_alignment.add_signed_acc_diff
  apply ttm_bind_wp (add_u256_spec lhs.pos rhs.neg); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some pos =>
    dsimp only at ho
    apply ttm_bind_wp (add_u256_spec lhs.neg rhs.pos); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some neg =>
      dsimp only at ho1
      simp only [WP.spec_ok]
      have hp_z : (u256Val pos : ℤ) = (u256Val lhs.pos : ℤ) + (u256Val rhs.neg : ℤ) := by
        have hz := congrArg (fun k : ℕ => (k : ℤ)) ho
        simpa only [Nat.cast_add] using hz
      have hn_z : (u256Val neg : ℤ) = (u256Val lhs.neg : ℤ) + (u256Val rhs.pos : ℤ) := by
        have hz := congrArg (fun k : ℕ => (k : ℤ)) ho1
        simpa only [Nat.cast_add] using hz
      rw [hp_z, hn_z]; ring

private theorem ttm_ratU128_eq_div {r : RationalU128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) (h : (r.num.val : ℚ) * d = n * (r.den.val : ℚ)) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = n / d :=
  (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdq).mpr h

private theorem ttm_ratI128_eq_div {r : RationalI128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) (h : (r.num.val : ℚ) * d = n * (r.den.val : ℚ)) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = n / d :=
  (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdq).mpr h

private theorem ttm_sales_dist_rat
    {yc fd ts fn sd_den : ℕ} {sd_num : ℤ}
    (hfn : 0 < fn) (hden : 0 < sd_den)
    (hcross : sd_num * (fn : ℤ) =
      (((yc * fd : ℕ) : ℤ) - ((ts * fn : ℕ) : ℤ)) * (sd_den : ℤ)) :
    (sd_num : ℚ) / (sd_den : ℚ) =
      ((yc : ℚ) * (fd : ℚ) / (fn : ℚ)) - (ts : ℚ) := by
  have hfn_q : (fn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfn)
  have hden_q : (sd_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (sd_num : ℚ) * (fn : ℚ) =
      ((yc : ℚ) * (fd : ℚ) - (ts : ℚ) * (fn : ℚ)) * (sd_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using hz
  field_simp [hfn_q, hden_q]
  linarith

private theorem ttm_ebit_ann_rat
    {ye ea_num : ℤ} {fd fn ea_den : ℕ}
    (hfn : 0 < fn) (hden : 0 < ea_den)
    (hcross : ea_num * (fn : ℤ) = (ye * (fd : ℤ)) * (ea_den : ℤ)) :
    (ea_num : ℚ) / (ea_den : ℚ) = (ye : ℚ) * (fd : ℚ) / (fn : ℚ) := by
  have hfn_q : (fn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfn)
  have hden_q : (ea_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (ea_num : ℚ) * (fn : ℚ) = ((ye : ℚ) * (fd : ℚ)) * (ea_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_natCast] using hz
  exact (div_eq_div_iff hden_q hfn_q).mpr hq

private theorem ttm_ebit_dist_rat
    {ye te ed_num : ℤ} {fd fn ed_den : ℕ}
    (hfn : 0 < fn) (hden : 0 < ed_den)
    (hcross : ed_num * (fn : ℤ) = (ye * (fd : ℤ) - te * (fn : ℤ)) * (ed_den : ℤ)) :
    (ed_num : ℚ) / (ed_den : ℚ) =
      (ye : ℚ) * (fd : ℚ) / (fn : ℚ) - (te : ℚ) := by
  have hfn_q : (fn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfn)
  have hden_q : (ed_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (ed_num : ℚ) * (fn : ℚ) =
      ((ye : ℚ) * (fd : ℚ) - (te : ℚ) * (fn : ℚ)) * (ed_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hz
  field_simp [hfn_q, hden_q]
  linarith

private theorem ttm_compute_flow_totals_spec
    (input : KernelTtmAlignmentInput)
    (hsales : input.ytd_prev_sales.val ≤ input.fy_prev_sales.val)
    (hdep : input.ytd_prev_depreciation.val ≤ input.fy_prev_depreciation.val)
    (hfc : input.ytd_prev_fixed_charges.val ≤ input.fy_prev_fixed_charges.val)
    (hpf : input.ytd_prev_preferred_dividends.val ≤ input.fy_prev_preferred_dividends.val) :
    ttm_alignment.compute_ttm_flow_totals input ⦃ opt =>
      match opt with
      | none => True
      | some f =>
          f.trailing_stub_sales.val = input.fy_prev_sales.val - input.ytd_prev_sales.val ∧
          f.trailing_stub_depreciation.val =
            input.fy_prev_depreciation.val - input.ytd_prev_depreciation.val ∧
          f.trailing_stub_ebit.val = input.fy_prev_ebit.val - input.ytd_prev_ebit.val ∧
          f.trailing_stub_fixed_charges.val =
            input.fy_prev_fixed_charges.val - input.ytd_prev_fixed_charges.val ∧
          f.trailing_stub_preferred_dividends.val =
            input.fy_prev_preferred_dividends.val - input.ytd_prev_preferred_dividends.val ∧
          f.yoy_interim_sales_delta.val =
            (input.ytd_curr_sales.val : ℤ) - (input.ytd_prev_sales.val : ℤ) ∧
          f.yoy_interim_ebit_delta.val =
            input.ytd_curr_ebit.val - input.ytd_prev_ebit.val ∧
          f.ttm_sales.val = f.trailing_stub_sales.val + input.ytd_curr_sales.val ∧
          f.ttm_depreciation.val =
            f.trailing_stub_depreciation.val + input.ytd_curr_depreciation.val ∧
          f.ttm_ebit.val = f.trailing_stub_ebit.val + input.ytd_curr_ebit.val ∧
          f.ttm_fixed_charges.val =
            f.trailing_stub_fixed_charges.val + input.ytd_curr_fixed_charges.val ∧
          f.ttm_preferred_dividends.val =
            f.trailing_stub_preferred_dividends.val + input.ytd_curr_preferred_dividends.val ∧
          f.total_senior_charges.val =
            f.ttm_fixed_charges.val + f.ttm_preferred_dividends.val ∧
          f.ttm_common_balance.val = f.ttm_ebit.val - (f.total_senior_charges.val : ℤ) ⦄ := by
  unfold ttm_alignment.compute_ttm_flow_totals
  apply ttm_bind_wp (ttm_u128_sub_wp input.fy_prev_sales input.ytd_prev_sales hsales)
  intro stub_sales hstub_sales
  apply ttm_bind_wp (ttm_u128_sub_wp input.fy_prev_depreciation input.ytd_prev_depreciation hdep)
  intro stub_dep hstub_dep
  apply ttm_bind_wp (ttm_u128_sub_wp input.fy_prev_fixed_charges input.ytd_prev_fixed_charges hfc)
  intro stub_fc hstub_fc
  apply ttm_bind_wp
    (ttm_u128_sub_wp input.fy_prev_preferred_dividends input.ytd_prev_preferred_dividends hpf)
  intro stub_pf hstub_pf
  apply ttm_bind_wp (ttm_sub_i128_exact_spec input.fy_prev_ebit input.ytd_prev_ebit)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some stub_ebit =>
    dsimp only at ho
    apply ttm_bind_wp (checked_sub_u128_to_i128_spec input.ytd_curr_sales input.ytd_prev_sales)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some yoy_sales =>
      dsimp only at ho1
      apply ttm_bind_wp (ttm_sub_i128_exact_spec input.ytd_curr_ebit input.ytd_prev_ebit)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some yoy_ebit =>
        dsimp only at ho2
        apply ttm_bind_wp (ttm_checked_add_wp stub_sales input.ytd_curr_sales)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some ttm_sales =>
          dsimp only at ho3
          apply ttm_bind_wp (ttm_checked_add_wp stub_dep input.ytd_curr_depreciation)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some ttm_dep =>
            dsimp only at ho4
            apply ttm_bind_wp (ttm_checked_add_wp stub_fc input.ytd_curr_fixed_charges)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some ttm_fc =>
              dsimp only at ho5
              apply ttm_bind_wp (ttm_checked_add_wp stub_pf input.ytd_curr_preferred_dividends)
              intro o6 ho6
              cases o6 with
              | none => simp only [WP.spec_ok]
              | some ttm_pf =>
                dsimp only at ho6
                apply ttm_bind_wp (ttm_checked_add_wp ttm_fc ttm_pf)
                intro o7 ho7
                cases o7 with
                | none => simp only [WP.spec_ok]
                | some total_senior =>
                  dsimp only at ho7
                  apply ttm_bind_wp (acc_add_i128_spec SignedAcc256.ZERO stub_ebit)
                  intro o8 ho8
                  cases o8 with
                  | none => simp only [WP.spec_ok]
                  | some ebit_acc1 =>
                    dsimp only at ho8
                    have h0 : accVal SignedAcc256.ZERO = 0 := by
                      unfold accVal; exact ttm_signed_acc_zero_val
                    rw [h0, zero_add] at ho8
                    apply ttm_bind_wp (acc_add_i128_spec ebit_acc1 input.ytd_curr_ebit)
                    intro o9 ho9
                    cases o9 with
                    | none => simp only [WP.spec_ok]
                    | some ebit_acc2 =>
                      dsimp only at ho9
                      have hebit_acc2 : accVal ebit_acc2 = stub_ebit.val + input.ytd_curr_ebit.val := by
                        rw [ho9, ho8]
                      apply ttm_bind_wp (acc_to_i128_spec ebit_acc2)
                      intro o10 ho10
                      cases o10 with
                      | none => simp only [WP.spec_ok]
                      | some ttm_ebit =>
                        dsimp only at ho10
                        have httm_ebit : ttm_ebit.val = stub_ebit.val + input.ytd_curr_ebit.val := by
                          rw [ho10, hebit_acc2]
                        apply ttm_bind_wp (add_u256_u128_spec ebit_acc2.neg total_senior)
                        intro o11 ho11
                        cases o11 with
                        | none => simp only [WP.spec_ok]
                        | some cb_neg =>
                          dsimp only at ho11
                          apply ttm_bind_wp (acc_to_i128_spec { ebit_acc2 with neg := cb_neg })
                          intro o12 ho12
                          cases o12 with
                          | none => simp only [WP.spec_ok]
                          | some ttm_cb =>
                            dsimp only at ho12
                            have hcb : ttm_cb.val = ttm_ebit.val - (total_senior.val : ℤ) := by
                              unfold accVal at ho12 ho10
                              dsimp only at ho12
                              have hneg_z : (u256Val cb_neg : ℤ) =
                                  (u256Val ebit_acc2.neg : ℤ) + (total_senior.val : ℤ) := by
                                have hz := congrArg (fun k : ℕ => (k : ℤ)) ho11
                                simpa only [Nat.cast_add] using hz
                              rw [ho12, hneg_z, ho10]; ring
                            simp only [WP.spec_ok]
                            exact ⟨hstub_sales, hstub_dep, ho, hstub_fc, hstub_pf,
                              ho1, ho2, ho3, ho4, httm_ebit, ho5, ho6, ho7, hcb⟩

private theorem ttm_compute_seasonality_outputs_spec
    (input : KernelTtmAlignmentInput) (ttm_sales : Std.U128) (ttm_ebit : Std.I128)
    (hfn : 0 < input.interim_fraction_num.val) :
    ttm_alignment.compute_seasonality_outputs input ttm_sales ttm_ebit ⦃ opt =>
      match opt with
      | none => True
      | some s =>
          0 < s.naive_annualized_sales.den.val ∧
          (s.naive_annualized_sales.num.val : ℚ) / (s.naive_annualized_sales.den.val : ℚ) =
            (input.ytd_curr_sales.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
              (input.interim_fraction_num.val : ℚ) ∧
          0 < s.naive_annualized_ebit.den.val ∧
          (s.naive_annualized_ebit.num.val : ℚ) / (s.naive_annualized_ebit.den.val : ℚ) =
            (input.ytd_curr_ebit.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
              (input.interim_fraction_num.val : ℚ) ∧
          0 < s.seasonality_sales_distortion.den.val ∧
          (s.seasonality_sales_distortion.num.val : ℚ) /
            (s.seasonality_sales_distortion.den.val : ℚ) =
            (input.ytd_curr_sales.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
              (input.interim_fraction_num.val : ℚ) - (ttm_sales.val : ℚ) ∧
          0 < s.seasonality_ebit_distortion.den.val ∧
          (s.seasonality_ebit_distortion.num.val : ℚ) /
            (s.seasonality_ebit_distortion.den.val : ℚ) =
            (input.ytd_curr_ebit.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
              (input.interim_fraction_num.val : ℚ) - (ttm_ebit.val : ℚ) ⦄ := by
  unfold ttm_alignment.compute_seasonality_outputs
  have hfn_q : (input.interim_fraction_num.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfn)
  apply ttm_bind_wp (ttm_mul_u128_wide_spec input.ytd_curr_sales input.interim_fraction_den)
  intro naive_sales_wide hnsw
  apply ttm_bind_wp (reduce_u256_over_u128_spec naive_sales_wide input.interim_fraction_num)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some p =>
    rcases p with ⟨sa_num, sa_den⟩
    dsimp only at ho
    obtain ⟨_, hsa_den, _, hsa_cross⟩ := ho
    have hsa_rat :
        (sa_num.val : ℚ) / (sa_den.val : ℚ) =
          (input.ytd_curr_sales.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
            (input.interim_fraction_num.val : ℚ) := by
      have hcross' : sa_num.val * input.interim_fraction_num.val =
          (input.ytd_curr_sales.val * input.interim_fraction_den.val) * sa_den.val := by
        rw [← hnsw]; exact hsa_cross
      have hq : (sa_num.val : ℚ) * (input.interim_fraction_num.val : ℚ) =
          ((input.ytd_curr_sales.val : ℚ) * (input.interim_fraction_den.val : ℚ)) *
            (sa_den.val : ℚ) := by
        have hz := congrArg (fun k : ℕ => (k : ℚ)) hcross'
        simpa only [Nat.cast_mul] using hz
      exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsa_den)) hfn_q).mpr hq
    apply ttm_bind_wp (ttm_mul_u128_wide_spec ttm_sales input.interim_fraction_num)
    intro ttm_sales_scaled htss
    apply ttm_bind_wp
      (reduce_signed_u256_over_u128_spec naive_sales_wide ttm_sales_scaled input.interim_fraction_num)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some p1 =>
      rcases p1 with ⟨sd_num, sd_den⟩
      dsimp only at ho1
      obtain ⟨_, hsd_den, _, hsd_cross⟩ := ho1
      have hsd_cross' :
          sd_num.val * (input.interim_fraction_num.val : ℤ) =
            (((input.ytd_curr_sales.val * input.interim_fraction_den.val : ℕ) : ℤ) -
              ((ttm_sales.val * input.interim_fraction_num.val : ℕ) : ℤ)) *
              (sd_den.val : ℤ) := by
        rw [← hnsw, ← htss]; exact hsd_cross
      have hsd_rat := ttm_sales_dist_rat hfn hsd_den hsd_cross'
      apply ttm_bind_wp (ttm_scale_i128_acc_spec input.ytd_curr_ebit input.interim_fraction_den)
      intro naive_ebit_acc hnea
      apply ttm_bind_wp
        (reduce_signed_u256_over_u128_spec naive_ebit_acc.pos naive_ebit_acc.neg
          input.interim_fraction_num)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some p2 =>
        rcases p2 with ⟨ea_num, ea_den⟩
        dsimp only at ho2
        obtain ⟨_, hea_den, _, hea_cross⟩ := ho2
        have hea_cross' :
            ea_num.val * (input.interim_fraction_num.val : ℤ) =
              (input.ytd_curr_ebit.val * (input.interim_fraction_den.val : ℤ)) * (ea_den.val : ℤ) := by
          rw [← hnea]; exact hea_cross
        have hea_rat := ttm_ebit_ann_rat hfn hea_den hea_cross'
        apply ttm_bind_wp (ttm_scale_i128_acc_spec ttm_ebit input.interim_fraction_num)
        intro ttm_ebit_acc htea
        apply ttm_bind_wp (ttm_add_signed_acc_diff_spec naive_ebit_acc ttm_ebit_acc)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some p3 =>
          rcases p3 with ⟨ed_pos, ed_neg⟩
          dsimp only at ho3
          have hed_z : (u256Val ed_pos : ℤ) - (u256Val ed_neg : ℤ) =
              input.ytd_curr_ebit.val * (input.interim_fraction_den.val : ℤ) -
                ttm_ebit.val * (input.interim_fraction_num.val : ℤ) := by
            rw [ho3, hnea, htea]
          apply ttm_bind_wp (ttm_cmp_u256_spec ed_pos ed_neg)
          intro ro hro
          cases ro with
          | Less =>
            dsimp only at hro
            apply ttm_bind_wp (sub_u256_spec ed_neg ed_pos); intro o4 ho4
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some d =>
              dsimp only at ho4
              apply ttm_bind_wp
                (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } d
                  input.interim_fraction_num)
              intro o5 ho5
              cases o5 with
              | none => simp only [WP.spec_ok]
              | some p4 =>
                rcases p4 with ⟨ed_num, ed_den⟩
                dsimp only at ho5
                obtain ⟨_, hed_den, _, hed_cross⟩ := ho5
                have hd_z : (u256Val { hi := 0#u128, lo := 0#u128 } : ℤ) - (u256Val d : ℤ) =
                    (u256Val ed_pos : ℤ) - (u256Val ed_neg : ℤ) := by
                  have hz := congrArg (fun k : ℕ => (k : ℤ)) ho4
                  have hz' : (u256Val d : ℤ) + (u256Val ed_pos : ℤ) = (u256Val ed_neg : ℤ) := by
                    simpa only [Nat.cast_add] using hz
                  rw [ttm_zero_u256_val, ← hz']; ring
                have hed_cross' :
                    ed_num.val * (input.interim_fraction_num.val : ℤ) =
                      (input.ytd_curr_ebit.val * (input.interim_fraction_den.val : ℤ) -
                        ttm_ebit.val * (input.interim_fraction_num.val : ℤ)) *
                        (ed_den.val : ℤ) := by
                  rw [← hed_z, ← hd_z]; exact hed_cross
                have hed_rat := ttm_ebit_dist_rat hfn hed_den hed_cross'
                dsimp only
                exact ⟨hsa_den, hsa_rat, hea_den, hea_rat, hsd_den, hsd_rat, hed_den, hed_rat⟩
          | Equal =>
            dsimp only at hro
            apply ttm_bind_wp
              (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 }
                { hi := 0#u128, lo := 0#u128 } input.interim_fraction_num)
            intro o4 ho4
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some p4 =>
              rcases p4 with ⟨ed_num, ed_den⟩
              dsimp only at ho4
              obtain ⟨_, hed_den, _, hed_cross⟩ := ho4
              have hed_zero : input.ytd_curr_ebit.val * (input.interim_fraction_den.val : ℤ) -
                  ttm_ebit.val * (input.interim_fraction_num.val : ℤ) = 0 := by
                rw [← hed_z, hro, sub_self]
              have hed_cross' :
                  ed_num.val * (input.interim_fraction_num.val : ℤ) =
                    (input.ytd_curr_ebit.val * (input.interim_fraction_den.val : ℤ) -
                      ttm_ebit.val * (input.interim_fraction_num.val : ℤ)) *
                      (ed_den.val : ℤ) := by
                rw [hed_zero, zero_mul]
                simpa only [sub_self, zero_mul] using hed_cross
              have hed_rat := ttm_ebit_dist_rat hfn hed_den hed_cross'
              dsimp only
              exact ⟨hsa_den, hsa_rat, hea_den, hea_rat, hsd_den, hsd_rat, hed_den, hed_rat⟩
          | Greater =>
            dsimp only at hro
            apply ttm_bind_wp (sub_u256_spec ed_pos ed_neg); intro o4 ho4
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some d =>
              dsimp only at ho4
              apply ttm_bind_wp
                (reduce_signed_u256_over_u128_spec d { hi := 0#u128, lo := 0#u128 }
                  input.interim_fraction_num)
              intro o5 ho5
              cases o5 with
              | none => simp only [WP.spec_ok]
              | some p4 =>
                rcases p4 with ⟨ed_num, ed_den⟩
                dsimp only at ho5
                obtain ⟨_, hed_den, _, hed_cross⟩ := ho5
                have hd_z : (u256Val d : ℤ) - (u256Val { hi := 0#u128, lo := 0#u128 } : ℤ) =
                    (u256Val ed_pos : ℤ) - (u256Val ed_neg : ℤ) := by
                  have hz := congrArg (fun k : ℕ => (k : ℤ)) ho4
                  have hz' : (u256Val d : ℤ) + (u256Val ed_neg : ℤ) = (u256Val ed_pos : ℤ) := by
                    simpa only [Nat.cast_add] using hz
                  rw [ttm_zero_u256_val, ← hz']; ring
                have hed_cross' :
                    ed_num.val * (input.interim_fraction_num.val : ℤ) =
                      (input.ytd_curr_ebit.val * (input.interim_fraction_den.val : ℤ) -
                        ttm_ebit.val * (input.interim_fraction_num.val : ℤ)) *
                        (ed_den.val : ℤ) := by
                  rw [← hed_z, ← hd_z]; exact hed_cross
                have hed_rat := ttm_ebit_dist_rat hfn hed_den hed_cross'
                dsimp only
                exact ⟨hsa_den, hsa_rat, hea_den, hea_rat, hsd_den, hsd_rat, hed_den, hed_rat⟩

/-- Postcondition specifying exact semantics of `evaluate_ttm_alignment`. -/
def TtmAlignmentAuditSpec (input : KernelTtmAlignmentInput) (a : KernelTtmAlignmentAudit) : Prop :=
  0 < input.total_book_capitalization.val ∧
  0 < input.common_shares.val ∧
  0 < input.interim_fraction_num.val ∧
  input.interim_fraction_num.val < input.interim_fraction_den.val ∧
  input.ytd_prev_sales.val ≤ input.fy_prev_sales.val ∧
  input.ytd_prev_depreciation.val ≤ input.fy_prev_depreciation.val ∧
  input.ytd_prev_fixed_charges.val ≤ input.fy_prev_fixed_charges.val ∧
  input.ytd_prev_preferred_dividends.val ≤ input.fy_prev_preferred_dividends.val ∧
  a.trailing_stub_sales.val = input.fy_prev_sales.val - input.ytd_prev_sales.val ∧
  a.trailing_stub_depreciation.val =
    input.fy_prev_depreciation.val - input.ytd_prev_depreciation.val ∧
  a.trailing_stub_ebit.val = input.fy_prev_ebit.val - input.ytd_prev_ebit.val ∧
  a.trailing_stub_fixed_charges.val =
    input.fy_prev_fixed_charges.val - input.ytd_prev_fixed_charges.val ∧
  a.trailing_stub_preferred_dividends.val =
    input.fy_prev_preferred_dividends.val - input.ytd_prev_preferred_dividends.val ∧
  a.yoy_interim_sales_delta.val =
    (input.ytd_curr_sales.val : ℤ) - (input.ytd_prev_sales.val : ℤ) ∧
  a.yoy_interim_ebit_delta.val = input.ytd_curr_ebit.val - input.ytd_prev_ebit.val ∧
  a.ttm_sales.val = a.trailing_stub_sales.val + input.ytd_curr_sales.val ∧
  a.ttm_depreciation.val = a.trailing_stub_depreciation.val + input.ytd_curr_depreciation.val ∧
  a.ttm_ebit.val = a.trailing_stub_ebit.val + input.ytd_curr_ebit.val ∧
  a.ttm_fixed_charges.val = a.trailing_stub_fixed_charges.val + input.ytd_curr_fixed_charges.val ∧
  a.ttm_preferred_dividends.val =
    a.trailing_stub_preferred_dividends.val + input.ytd_curr_preferred_dividends.val ∧
  a.ttm_common_balance.val =
    a.ttm_ebit.val - ((a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val : ℕ) : ℤ) ∧
  0 < a.naive_annualized_sales.den.val ∧
  (a.naive_annualized_sales.num.val : ℚ) / (a.naive_annualized_sales.den.val : ℚ) =
    (input.ytd_curr_sales.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
      (input.interim_fraction_num.val : ℚ) ∧
  0 < a.naive_annualized_ebit.den.val ∧
  (a.naive_annualized_ebit.num.val : ℚ) / (a.naive_annualized_ebit.den.val : ℚ) =
    (input.ytd_curr_ebit.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
      (input.interim_fraction_num.val : ℚ) ∧
  0 < a.seasonality_sales_distortion.den.val ∧
  (a.seasonality_sales_distortion.num.val : ℚ) / (a.seasonality_sales_distortion.den.val : ℚ) =
    (input.ytd_curr_sales.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
      (input.interim_fraction_num.val : ℚ) - (a.ttm_sales.val : ℚ) ∧
  0 < a.seasonality_ebit_distortion.den.val ∧
  (a.seasonality_ebit_distortion.num.val : ℚ) / (a.seasonality_ebit_distortion.den.val : ℚ) =
    (input.ytd_curr_ebit.val : ℚ) * (input.interim_fraction_den.val : ℚ) /
      (input.interim_fraction_num.val : ℚ) - (a.ttm_ebit.val : ℚ) ∧
  (match a.ttm_operating_margin with
    | none => a.ttm_sales.val = 0
    | some m =>
        0 < a.ttm_sales.val ∧
        0 < m.den.val ∧
        (m.num.val : ℚ) / (m.den.val : ℚ) = (a.ttm_ebit.val : ℚ) / (a.ttm_sales.val : ℚ)) ∧
  0 < a.ttm_capital_turnover.den.val ∧
  (a.ttm_capital_turnover.num.val : ℚ) / (a.ttm_capital_turnover.den.val : ℚ) =
    (a.ttm_sales.val : ℚ) / (input.total_book_capitalization.val : ℚ) ∧
  0 < a.ttm_return_on_capital.den.val ∧
  (a.ttm_return_on_capital.num.val : ℚ) / (a.ttm_return_on_capital.den.val : ℚ) =
    (a.ttm_ebit.val : ℚ) / (input.total_book_capitalization.val : ℚ) ∧
  (match a.ttm_depreciation_to_sales with
    | none => a.ttm_sales.val = 0
    | some d =>
        0 < a.ttm_sales.val ∧
        0 < d.den.val ∧
        (d.num.val : ℚ) / (d.den.val : ℚ) = (a.ttm_depreciation.val : ℚ) / (a.ttm_sales.val : ℚ)) ∧
  (match a.ttm_interest_coverage with
    | none => a.ttm_fixed_charges.val = 0
    | some c =>
        0 < a.ttm_fixed_charges.val ∧
        0 < c.den.val ∧
        (c.num.val : ℚ) / (c.den.val : ℚ) =
          (a.ttm_ebit.val : ℚ) / (a.ttm_fixed_charges.val : ℚ)) ∧
  (match a.ttm_overall_senior_coverage with
    | none => a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val = 0
    | some c =>
        0 < a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val ∧
        0 < c.den.val ∧
        (c.num.val : ℚ) / (c.den.val : ℚ) =
          (a.ttm_ebit.val : ℚ) / ((a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val : ℕ) : ℚ)) ∧
  0 < a.ttm_common_eps.den.val ∧
  (a.ttm_common_eps.num.val : ℚ) / (a.ttm_common_eps.den.val : ℚ) =
    (a.ttm_common_balance.val : ℚ) / (input.common_shares.val : ℚ)

/-- Full functional specification of `evaluate_ttm_alignment`: error precedence
    and exact rational/integer semantics for all 24 audit outputs. -/
theorem evaluate_ttm_alignment_spec (input : KernelTtmAlignmentInput) :
    ttm_alignment.evaluate_ttm_alignment input ⦃ res =>
      match res with
      | core.result.Result.Err TtmAlignmentKernelError.ZeroTotalCapital =>
          input.total_book_capitalization.val = 0
      | core.result.Result.Err TtmAlignmentKernelError.ZeroCommonShares =>
          0 < input.total_book_capitalization.val ∧
          input.common_shares.val = 0
      | core.result.Result.Err TtmAlignmentKernelError.InvalidInterimFraction =>
          0 < input.total_book_capitalization.val ∧
          0 < input.common_shares.val ∧
          (input.interim_fraction_num.val = 0 ∨
            input.interim_fraction_den.val ≤ input.interim_fraction_num.val)
      | core.result.Result.Err TtmAlignmentKernelError.InterimExceedsFullYear =>
          0 < input.total_book_capitalization.val ∧
          0 < input.common_shares.val ∧
          0 < input.interim_fraction_num.val ∧
          input.interim_fraction_num.val < input.interim_fraction_den.val ∧
          (input.fy_prev_sales.val < input.ytd_prev_sales.val ∨
            input.fy_prev_depreciation.val < input.ytd_prev_depreciation.val ∨
            input.fy_prev_fixed_charges.val < input.ytd_prev_fixed_charges.val ∨
            input.fy_prev_preferred_dividends.val < input.ytd_prev_preferred_dividends.val)
      | core.result.Result.Err TtmAlignmentKernelError.Overflow =>
          0 < input.total_book_capitalization.val ∧
          0 < input.common_shares.val ∧
          0 < input.interim_fraction_num.val ∧
          input.interim_fraction_num.val < input.interim_fraction_den.val ∧
          input.ytd_prev_sales.val ≤ input.fy_prev_sales.val ∧
          input.ytd_prev_depreciation.val ≤ input.fy_prev_depreciation.val ∧
          input.ytd_prev_fixed_charges.val ≤ input.fy_prev_fixed_charges.val ∧
          input.ytd_prev_preferred_dividends.val ≤ input.fy_prev_preferred_dividends.val
      | core.result.Result.Ok a => TtmAlignmentAuditSpec input a ⦄ := by
  unfold ttm_alignment.evaluate_ttm_alignment
  by_cases hcap : input.total_book_capitalization = 0#u128
  · simp only [hcap, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hcap, ↓reduceIte]
    have hcap_pos : 0 < input.total_book_capitalization.val := ttm_u128_pos hcap
    have hcap_q : (input.total_book_capitalization.val : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcap_pos)
    by_cases hsh : input.common_shares = 0#u128
    · simp only [hsh, ↓reduceIte, WP.spec_ok]; exact ⟨hcap_pos, by decide⟩
    · simp only [hsh, ↓reduceIte]
      have hsh_pos : 0 < input.common_shares.val := ttm_u128_pos hsh
      have hsh_q : (input.common_shares.val : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsh_pos)
      by_cases hfn : input.interim_fraction_num = 0#u128
      · simp only [hfn, ↓reduceIte, WP.spec_ok]
        exact ⟨hcap_pos, hsh_pos, Or.inl (by decide)⟩
      · simp only [hfn, ↓reduceIte]
        have hfn_pos : 0 < input.interim_fraction_num.val := ttm_u128_pos hfn
        by_cases hfrac : input.interim_fraction_num >= input.interim_fraction_den
        · simp only [hfrac, ↓reduceIte, WP.spec_ok]
          have hge : input.interim_fraction_den.val ≤ input.interim_fraction_num.val := by scalar_tac
          exact ⟨hcap_pos, hsh_pos, Or.inr hge⟩
        · simp only [hfrac, ↓reduceIte]
          have hfrac_lt : input.interim_fraction_num.val < input.interim_fraction_den.val := by
            scalar_tac
          by_cases hs_gt : input.ytd_prev_sales > input.fy_prev_sales
          · simp only [hs_gt, ↓reduceIte, WP.spec_ok]
            exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt, Or.inl (by scalar_tac)⟩
          · simp only [hs_gt, ↓reduceIte]
            have hs_le : input.ytd_prev_sales.val ≤ input.fy_prev_sales.val := by scalar_tac
            by_cases hd_gt : input.ytd_prev_depreciation > input.fy_prev_depreciation
            · simp only [hd_gt, ↓reduceIte, WP.spec_ok]
              exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt, Or.inr (Or.inl (by scalar_tac))⟩
            · simp only [hd_gt, ↓reduceIte]
              have hd_le : input.ytd_prev_depreciation.val ≤ input.fy_prev_depreciation.val := by
                scalar_tac
              by_cases hfc_gt : input.ytd_prev_fixed_charges > input.fy_prev_fixed_charges
              · simp only [hfc_gt, ↓reduceIte, WP.spec_ok]
                exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt, Or.inr (Or.inr (Or.inl (by scalar_tac)))⟩
              · simp only [hfc_gt, ↓reduceIte]
                have hfc_le :
                    input.ytd_prev_fixed_charges.val ≤ input.fy_prev_fixed_charges.val := by
                  scalar_tac
                by_cases hpf_gt :
                    input.ytd_prev_preferred_dividends > input.fy_prev_preferred_dividends
                · simp only [hpf_gt, ↓reduceIte, WP.spec_ok]
                  exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt,
                    Or.inr (Or.inr (Or.inr (by scalar_tac)))⟩
                · simp only [hpf_gt, ↓reduceIte]
                  have hpf_le : input.ytd_prev_preferred_dividends.val ≤
                      input.fy_prev_preferred_dividends.val := by scalar_tac
                  have hov :
                      0 < input.total_book_capitalization.val ∧
                      0 < input.common_shares.val ∧
                      0 < input.interim_fraction_num.val ∧
                      input.interim_fraction_num.val < input.interim_fraction_den.val ∧
                      input.ytd_prev_sales.val ≤ input.fy_prev_sales.val ∧
                      input.ytd_prev_depreciation.val ≤ input.fy_prev_depreciation.val ∧
                      input.ytd_prev_fixed_charges.val ≤ input.fy_prev_fixed_charges.val ∧
                      input.ytd_prev_preferred_dividends.val ≤
                        input.fy_prev_preferred_dividends.val :=
                    ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt, hs_le, hd_le, hfc_le, hpf_le⟩
                  apply ttm_bind_wp (ttm_compute_flow_totals_spec input hs_le hd_le hfc_le hpf_le)
                  intro o ho
                  cases o with
                  | none => simp only [WP.spec_ok]; exact hov
                  | some flows =>
                    dsimp only at ho
                    obtain ⟨hss, hsd, hse, hsfc, hspf, hys, hye, hts, htd, hte, htfc, htpf,
                      htsc, htcb⟩ := ho
                    have htcb' : flows.ttm_common_balance.val = flows.ttm_ebit.val -
                        ((flows.ttm_fixed_charges.val + flows.ttm_preferred_dividends.val : ℕ) : ℤ) := by
                      rw [htcb, htsc]
                    apply ttm_bind_wp
                      (ttm_compute_seasonality_outputs_spec input flows.ttm_sales flows.ttm_ebit
                        hfn_pos)
                    intro o1 ho1
                    cases o1 with
                    | none => simp only [WP.spec_ok]; exact hov
                    | some seasonality =>
                      dsimp only at ho1
                      obtain ⟨hnas_den, hnas_rat, hnae_den, hnae_rat, hssd_den, hssd_rat,
                        hsed_den, hsed_rat⟩ := ho1
                      by_cases hts_pos_b : flows.ttm_sales > 0#u128
                      · simp only [hts_pos_b, ↓reduceIte]
                        have hts_pos : 0 < flows.ttm_sales.val :=
                          (ttm_u128_gt_zero_iff _).mp (decide_eq_true hts_pos_b)
                        have hts_q : (flows.ttm_sales.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hts_pos)
                        apply ttm_bind_wp (reduce_rational_i128_spec flows.ttm_ebit flows.ttm_sales)
                        intro r hr
                        cases r with
                        | Err _ => simp only [WP.spec_ok]; exact hov
                        | Ok margin =>
                          dsimp only at hr
                          obtain ⟨_, hm_den, hm_cross, _, _⟩ := hr
                          have hm_rat :
                              (margin.num.val : ℚ) / (margin.den.val : ℚ) =
                                (flows.ttm_ebit.val : ℚ) / (flows.ttm_sales.val : ℚ) := by
                            apply ttm_ratI128_eq_div hm_den hts_q
                            have hz := congrArg (fun z : ℤ => (z : ℚ)) hm_cross
                            simpa only [Int.cast_mul, Int.cast_natCast] using hz
                          apply ttm_bind_wp
                            (reduce_rational_u128_spec flows.ttm_sales input.total_book_capitalization)
                          intro r1 hr1
                          cases r1 with
                          | Err _ => simp only [WP.spec_ok]; exact hov
                          | Ok turnover =>
                            dsimp only at hr1
                            obtain ⟨_, hto_den, hto_cross, _⟩ := hr1
                            have hto_rat :
                                (turnover.num.val : ℚ) / (turnover.den.val : ℚ) =
                                  (flows.ttm_sales.val : ℚ) / (input.total_book_capitalization.val : ℚ) := by
                              apply ttm_ratU128_eq_div hto_den hcap_q
                              have hz := congrArg (fun k : ℕ => (k : ℚ)) hto_cross
                              simpa only [Nat.cast_mul] using hz
                            apply ttm_bind_wp
                              (reduce_rational_i128_spec flows.ttm_ebit input.total_book_capitalization)
                            intro r2 hr2
                            cases r2 with
                            | Err _ => simp only [WP.spec_ok]; exact hov
                            | Ok roc =>
                              dsimp only at hr2
                              obtain ⟨_, hroc_den, hroc_cross, _, _⟩ := hr2
                              have hroc_rat :
                                  (roc.num.val : ℚ) / (roc.den.val : ℚ) =
                                    (flows.ttm_ebit.val : ℚ) / (input.total_book_capitalization.val : ℚ) := by
                                apply ttm_ratI128_eq_div hroc_den hcap_q
                                have hz := congrArg (fun z : ℤ => (z : ℚ)) hroc_cross
                                simpa only [Int.cast_mul, Int.cast_natCast] using hz
                              apply ttm_bind_wp
                                (reduce_rational_u128_spec flows.ttm_depreciation flows.ttm_sales)
                              intro r3 hr3
                              cases r3 with
                              | Err _ => simp only [WP.spec_ok]; exact hov
                              | Ok dep_sales =>
                                dsimp only at hr3
                                obtain ⟨_, hds_den, hds_cross, _⟩ := hr3
                                have hds_rat :
                                    (dep_sales.num.val : ℚ) / (dep_sales.den.val : ℚ) =
                                      (flows.ttm_depreciation.val : ℚ) / (flows.ttm_sales.val : ℚ) := by
                                  apply ttm_ratU128_eq_div hds_den hts_q
                                  have hz := congrArg (fun k : ℕ => (k : ℚ)) hds_cross
                                  simpa only [Nat.cast_mul] using hz
                                by_cases htfc_pos_b : flows.ttm_fixed_charges > 0#u128
                                · simp only [htfc_pos_b, ↓reduceIte]
                                  have htfc_pos : 0 < flows.ttm_fixed_charges.val :=
                                    (ttm_u128_gt_zero_iff _).mp (decide_eq_true htfc_pos_b)
                                  have htfc_q : (flows.ttm_fixed_charges.val : ℚ) ≠ 0 :=
                                    Nat.cast_ne_zero.mpr (Nat.ne_of_gt htfc_pos)
                                  have htsc_pos : 0 < flows.total_senior_charges.val := by omega
                                  have htsc_pos_b : flows.total_senior_charges > 0#u128 := by scalar_tac
                                  have htsc_q :
                                      ((flows.ttm_fixed_charges.val +
                                        flows.ttm_preferred_dividends.val : ℕ) : ℚ) ≠ 0 := by
                                    rw [← htsc]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt htsc_pos)
                                  apply ttm_bind_wp
                                    (reduce_rational_i128_spec flows.ttm_ebit flows.ttm_fixed_charges)
                                  intro r5 hr5
                                  cases r5 with
                                  | Err _ => simp only [WP.spec_ok]; exact hov
                                  | Ok ic =>
                                    dsimp only at hr5
                                    obtain ⟨_, hic_den, hic_cross, _, _⟩ := hr5
                                    have hic_rat :
                                        (ic.num.val : ℚ) / (ic.den.val : ℚ) =
                                          (flows.ttm_ebit.val : ℚ) / (flows.ttm_fixed_charges.val : ℚ) := by
                                      apply ttm_ratI128_eq_div hic_den htfc_q
                                      have hz := congrArg (fun z : ℤ => (z : ℚ)) hic_cross
                                      simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                    simp only [htsc_pos_b, ↓reduceIte]
                                    apply ttm_bind_wp
                                      (reduce_rational_i128_spec flows.ttm_ebit
                                        flows.total_senior_charges)
                                    intro r6 hr6
                                    cases r6 with
                                    | Err _ => simp only [WP.spec_ok]; exact hov
                                    | Ok oc =>
                                      dsimp only at hr6
                                      obtain ⟨_, hoc_den, hoc_cross, _, _⟩ := hr6
                                      have hoc_rat :
                                          (oc.num.val : ℚ) / (oc.den.val : ℚ) =
                                            (flows.ttm_ebit.val : ℚ) /
                                              ((flows.ttm_fixed_charges.val +
                                                flows.ttm_preferred_dividends.val : ℕ) : ℚ) := by
                                        apply ttm_ratI128_eq_div hoc_den htsc_q
                                        rw [← htsc]
                                        have hz := congrArg (fun z : ℤ => (z : ℚ)) hoc_cross
                                        simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                      apply ttm_bind_wp
                                        (reduce_rational_i128_spec flows.ttm_common_balance
                                          input.common_shares)
                                      intro r7 hr7
                                      cases r7 with
                                      | Err _ => simp only [WP.spec_ok]; exact hov
                                      | Ok eps =>
                                        dsimp only at hr7
                                        obtain ⟨_, heps_den, heps_cross, _, _⟩ := hr7
                                        have heps_rat :
                                            (eps.num.val : ℚ) / (eps.den.val : ℚ) =
                                              (flows.ttm_common_balance.val : ℚ) /
                                                (input.common_shares.val : ℚ) := by
                                          apply ttm_ratI128_eq_div heps_den hsh_q
                                          have hz := congrArg (fun z : ℤ => (z : ℚ)) heps_cross
                                          simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                        simp only [WP.spec_ok]
                                        exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt,
                                          hs_le, hd_le, hfc_le, hpf_le,
                                          hss, hsd, hse, hsfc, hspf, hys, hye,
                                          hts, htd, hte, htfc, htpf, htcb',
                                          hnas_den, hnas_rat, hnae_den, hnae_rat,
                                          hssd_den, hssd_rat, hsed_den, hsed_rat,
                                          ⟨hts_pos, hm_den, hm_rat⟩, hto_den, hto_rat,
                                          hroc_den, hroc_rat, ⟨hts_pos, hds_den, hds_rat⟩,
                                          ⟨htfc_pos, hic_den, hic_rat⟩,
                                          ⟨by dsimp only; omega, hoc_den, hoc_rat⟩, heps_den, heps_rat⟩
                                · simp only [htfc_pos_b, ↓reduceIte]
                                  have htfc_zero : flows.ttm_fixed_charges.val = 0 := by
                                    have hnot : ¬ (0 < flows.ttm_fixed_charges.val) :=
                                      fun h => htfc_pos_b (by scalar_tac)
                                    omega
                                  by_cases htsc_pos_b : flows.total_senior_charges > 0#u128
                                  · simp only [htsc_pos_b, ↓reduceIte]
                                    have htsc_pos : 0 < flows.total_senior_charges.val :=
                                      (ttm_u128_gt_zero_iff _).mp (decide_eq_true htsc_pos_b)
                                    have htsc_q :
                                        ((flows.ttm_fixed_charges.val +
                                          flows.ttm_preferred_dividends.val : ℕ) : ℚ) ≠ 0 := by
                                      rw [← htsc]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt htsc_pos)
                                    apply ttm_bind_wp
                                      (reduce_rational_i128_spec flows.ttm_ebit
                                        flows.total_senior_charges)
                                    intro r5 hr5
                                    cases r5 with
                                    | Err _ => simp only [WP.spec_ok]; exact hov
                                    | Ok oc =>
                                      dsimp only at hr5
                                      obtain ⟨_, hoc_den, hoc_cross, _, _⟩ := hr5
                                      have hoc_rat :
                                          (oc.num.val : ℚ) / (oc.den.val : ℚ) =
                                            (flows.ttm_ebit.val : ℚ) /
                                              ((flows.ttm_fixed_charges.val +
                                                flows.ttm_preferred_dividends.val : ℕ) : ℚ) := by
                                        apply ttm_ratI128_eq_div hoc_den htsc_q
                                        rw [← htsc]
                                        have hz := congrArg (fun z : ℤ => (z : ℚ)) hoc_cross
                                        simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                      apply ttm_bind_wp
                                        (reduce_rational_i128_spec flows.ttm_common_balance
                                          input.common_shares)
                                      intro r6 hr6
                                      cases r6 with
                                      | Err _ => simp only [WP.spec_ok]; exact hov
                                      | Ok eps =>
                                        dsimp only at hr6
                                        obtain ⟨_, heps_den, heps_cross, _, _⟩ := hr6
                                        have heps_rat :
                                            (eps.num.val : ℚ) / (eps.den.val : ℚ) =
                                              (flows.ttm_common_balance.val : ℚ) /
                                                (input.common_shares.val : ℚ) := by
                                          apply ttm_ratI128_eq_div heps_den hsh_q
                                          have hz := congrArg (fun z : ℤ => (z : ℚ)) heps_cross
                                          simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                        simp only [WP.spec_ok]
                                        exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt,
                                          hs_le, hd_le, hfc_le, hpf_le,
                                          hss, hsd, hse, hsfc, hspf, hys, hye,
                                          hts, htd, hte, htfc, htpf, htcb',
                                          hnas_den, hnas_rat, hnae_den, hnae_rat,
                                          hssd_den, hssd_rat, hsed_den, hsed_rat,
                                          ⟨hts_pos, hm_den, hm_rat⟩, hto_den, hto_rat,
                                          hroc_den, hroc_rat, ⟨hts_pos, hds_den, hds_rat⟩,
                                          htfc_zero, ⟨by dsimp only; omega, hoc_den, hoc_rat⟩,
                                          heps_den, heps_rat⟩
                                  · simp only [htsc_pos_b, ↓reduceIte]
                                    have htsc_zero : flows.total_senior_charges.val = 0 := by
                                      have hnot : ¬ (0 < flows.total_senior_charges.val) :=
                                        fun h => htsc_pos_b (by scalar_tac)
                                      omega
                                    apply ttm_bind_wp
                                      (reduce_rational_i128_spec flows.ttm_common_balance
                                        input.common_shares)
                                    intro r5 hr5
                                    cases r5 with
                                    | Err _ => simp only [WP.spec_ok]; exact hov
                                    | Ok eps =>
                                      dsimp only at hr5
                                      obtain ⟨_, heps_den, heps_cross, _, _⟩ := hr5
                                      have heps_rat :
                                          (eps.num.val : ℚ) / (eps.den.val : ℚ) =
                                            (flows.ttm_common_balance.val : ℚ) /
                                              (input.common_shares.val : ℚ) := by
                                        apply ttm_ratI128_eq_div heps_den hsh_q
                                        have hz := congrArg (fun z : ℤ => (z : ℚ)) heps_cross
                                        simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                      simp only [WP.spec_ok]
                                      exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt,
                                        hs_le, hd_le, hfc_le, hpf_le,
                                        hss, hsd, hse, hsfc, hspf, hys, hye,
                                        hts, htd, hte, htfc, htpf, htcb',
                                        hnas_den, hnas_rat, hnae_den, hnae_rat,
                                        hssd_den, hssd_rat, hsed_den, hsed_rat,
                                        ⟨hts_pos, hm_den, hm_rat⟩, hto_den, hto_rat,
                                        hroc_den, hroc_rat, ⟨hts_pos, hds_den, hds_rat⟩,
                                        htfc_zero, by dsimp only; omega, heps_den, heps_rat⟩
                      · simp only [hts_pos_b, ↓reduceIte]
                        have hts_zero : flows.ttm_sales.val = 0 := by
                          have hnot : ¬ (0 < flows.ttm_sales.val) :=
                            fun h => hts_pos_b (by scalar_tac)
                          omega
                        apply ttm_bind_wp
                          (reduce_rational_u128_spec flows.ttm_sales input.total_book_capitalization)
                        intro r hr
                        cases r with
                        | Err _ => simp only [WP.spec_ok]; exact hov
                        | Ok turnover =>
                          dsimp only at hr
                          obtain ⟨_, hto_den, hto_cross, _⟩ := hr
                          have hto_rat :
                              (turnover.num.val : ℚ) / (turnover.den.val : ℚ) =
                                (flows.ttm_sales.val : ℚ) / (input.total_book_capitalization.val : ℚ) := by
                            apply ttm_ratU128_eq_div hto_den hcap_q
                            have hz := congrArg (fun k : ℕ => (k : ℚ)) hto_cross
                            simpa only [Nat.cast_mul] using hz
                          apply ttm_bind_wp
                            (reduce_rational_i128_spec flows.ttm_ebit input.total_book_capitalization)
                          intro r1 hr1
                          cases r1 with
                          | Err _ => simp only [WP.spec_ok]; exact hov
                          | Ok roc =>
                            dsimp only at hr1
                            obtain ⟨_, hroc_den, hroc_cross, _, _⟩ := hr1
                            have hroc_rat :
                                (roc.num.val : ℚ) / (roc.den.val : ℚ) =
                                  (flows.ttm_ebit.val : ℚ) / (input.total_book_capitalization.val : ℚ) := by
                              apply ttm_ratI128_eq_div hroc_den hcap_q
                              have hz := congrArg (fun z : ℤ => (z : ℚ)) hroc_cross
                              simpa only [Int.cast_mul, Int.cast_natCast] using hz
                            by_cases htfc_pos_b : flows.ttm_fixed_charges > 0#u128
                            · simp only [htfc_pos_b, ↓reduceIte]
                              have htfc_pos : 0 < flows.ttm_fixed_charges.val :=
                                (ttm_u128_gt_zero_iff _).mp (decide_eq_true htfc_pos_b)
                              have htfc_q : (flows.ttm_fixed_charges.val : ℚ) ≠ 0 :=
                                Nat.cast_ne_zero.mpr (Nat.ne_of_gt htfc_pos)
                              have htsc_pos : 0 < flows.total_senior_charges.val := by omega
                              have htsc_pos_b : flows.total_senior_charges > 0#u128 := by scalar_tac
                              have htsc_q :
                                  ((flows.ttm_fixed_charges.val +
                                    flows.ttm_preferred_dividends.val : ℕ) : ℚ) ≠ 0 := by
                                rw [← htsc]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt htsc_pos)
                              apply ttm_bind_wp
                                (reduce_rational_i128_spec flows.ttm_ebit flows.ttm_fixed_charges)
                              intro r2 hr2
                              cases r2 with
                              | Err _ => simp only [WP.spec_ok]; exact hov
                              | Ok ic =>
                                dsimp only at hr2
                                obtain ⟨_, hic_den, hic_cross, _, _⟩ := hr2
                                have hic_rat :
                                    (ic.num.val : ℚ) / (ic.den.val : ℚ) =
                                      (flows.ttm_ebit.val : ℚ) / (flows.ttm_fixed_charges.val : ℚ) := by
                                  apply ttm_ratI128_eq_div hic_den htfc_q
                                  have hz := congrArg (fun z : ℤ => (z : ℚ)) hic_cross
                                  simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                simp only [htsc_pos_b, ↓reduceIte]
                                apply ttm_bind_wp
                                  (reduce_rational_i128_spec flows.ttm_ebit
                                    flows.total_senior_charges)
                                intro r3 hr3
                                cases r3 with
                                | Err _ => simp only [WP.spec_ok]; exact hov
                                | Ok oc =>
                                  dsimp only at hr3
                                  obtain ⟨_, hoc_den, hoc_cross, _, _⟩ := hr3
                                  have hoc_rat :
                                      (oc.num.val : ℚ) / (oc.den.val : ℚ) =
                                        (flows.ttm_ebit.val : ℚ) /
                                          ((flows.ttm_fixed_charges.val +
                                            flows.ttm_preferred_dividends.val : ℕ) : ℚ) := by
                                    apply ttm_ratI128_eq_div hoc_den htsc_q
                                    rw [← htsc]
                                    have hz := congrArg (fun z : ℤ => (z : ℚ)) hoc_cross
                                    simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                  apply ttm_bind_wp
                                    (reduce_rational_i128_spec flows.ttm_common_balance
                                      input.common_shares)
                                  intro r4 hr4
                                  cases r4 with
                                  | Err _ => simp only [WP.spec_ok]; exact hov
                                  | Ok eps =>
                                    dsimp only at hr4
                                    obtain ⟨_, heps_den, heps_cross, _, _⟩ := hr4
                                    have heps_rat :
                                        (eps.num.val : ℚ) / (eps.den.val : ℚ) =
                                          (flows.ttm_common_balance.val : ℚ) /
                                            (input.common_shares.val : ℚ) := by
                                      apply ttm_ratI128_eq_div heps_den hsh_q
                                      have hz := congrArg (fun z : ℤ => (z : ℚ)) heps_cross
                                      simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                    simp only [WP.spec_ok]
                                    exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt,
                                      hs_le, hd_le, hfc_le, hpf_le,
                                      hss, hsd, hse, hsfc, hspf, hys, hye,
                                      hts, htd, hte, htfc, htpf, htcb',
                                      hnas_den, hnas_rat, hnae_den, hnae_rat,
                                      hssd_den, hssd_rat, hsed_den, hsed_rat,
                                      hts_zero, hto_den, hto_rat, hroc_den, hroc_rat,
                                      hts_zero, ⟨htfc_pos, hic_den, hic_rat⟩,
                                      ⟨by dsimp only; omega, hoc_den, hoc_rat⟩, heps_den, heps_rat⟩
                            · simp only [htfc_pos_b, ↓reduceIte]
                              have htfc_zero : flows.ttm_fixed_charges.val = 0 := by
                                have hnot : ¬ (0 < flows.ttm_fixed_charges.val) :=
                                  fun h => htfc_pos_b (by scalar_tac)
                                omega
                              by_cases htsc_pos_b : flows.total_senior_charges > 0#u128
                              · simp only [htsc_pos_b, ↓reduceIte]
                                have htsc_pos : 0 < flows.total_senior_charges.val :=
                                  (ttm_u128_gt_zero_iff _).mp (decide_eq_true htsc_pos_b)
                                have htsc_q :
                                    ((flows.ttm_fixed_charges.val +
                                      flows.ttm_preferred_dividends.val : ℕ) : ℚ) ≠ 0 := by
                                  rw [← htsc]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt htsc_pos)
                                apply ttm_bind_wp
                                  (reduce_rational_i128_spec flows.ttm_ebit
                                    flows.total_senior_charges)
                                intro r2 hr2
                                cases r2 with
                                | Err _ => simp only [WP.spec_ok]; exact hov
                                | Ok oc =>
                                  dsimp only at hr2
                                  obtain ⟨_, hoc_den, hoc_cross, _, _⟩ := hr2
                                  have hoc_rat :
                                      (oc.num.val : ℚ) / (oc.den.val : ℚ) =
                                        (flows.ttm_ebit.val : ℚ) /
                                          ((flows.ttm_fixed_charges.val +
                                            flows.ttm_preferred_dividends.val : ℕ) : ℚ) := by
                                    apply ttm_ratI128_eq_div hoc_den htsc_q
                                    rw [← htsc]
                                    have hz := congrArg (fun z : ℤ => (z : ℚ)) hoc_cross
                                    simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                  apply ttm_bind_wp
                                    (reduce_rational_i128_spec flows.ttm_common_balance
                                      input.common_shares)
                                  intro r3 hr3
                                  cases r3 with
                                  | Err _ => simp only [WP.spec_ok]; exact hov
                                  | Ok eps =>
                                    dsimp only at hr3
                                    obtain ⟨_, heps_den, heps_cross, _, _⟩ := hr3
                                    have heps_rat :
                                        (eps.num.val : ℚ) / (eps.den.val : ℚ) =
                                          (flows.ttm_common_balance.val : ℚ) /
                                            (input.common_shares.val : ℚ) := by
                                      apply ttm_ratI128_eq_div heps_den hsh_q
                                      have hz := congrArg (fun z : ℤ => (z : ℚ)) heps_cross
                                      simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                    simp only [WP.spec_ok]
                                    exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt,
                                      hs_le, hd_le, hfc_le, hpf_le,
                                      hss, hsd, hse, hsfc, hspf, hys, hye,
                                      hts, htd, hte, htfc, htpf, htcb',
                                      hnas_den, hnas_rat, hnae_den, hnae_rat,
                                      hssd_den, hssd_rat, hsed_den, hsed_rat,
                                      hts_zero, hto_den, hto_rat, hroc_den, hroc_rat,
                                      hts_zero, htfc_zero, ⟨by dsimp only; omega, hoc_den, hoc_rat⟩,
                                      heps_den, heps_rat⟩
                              · simp only [htsc_pos_b, ↓reduceIte]
                                have htsc_zero : flows.total_senior_charges.val = 0 := by
                                  have hnot : ¬ (0 < flows.total_senior_charges.val) :=
                                    fun h => htsc_pos_b (by scalar_tac)
                                  omega
                                apply ttm_bind_wp
                                  (reduce_rational_i128_spec flows.ttm_common_balance
                                    input.common_shares)
                                intro r2 hr2
                                cases r2 with
                                | Err _ => simp only [WP.spec_ok]; exact hov
                                | Ok eps =>
                                  dsimp only at hr2
                                  obtain ⟨_, heps_den, heps_cross, _, _⟩ := hr2
                                  have heps_rat :
                                      (eps.num.val : ℚ) / (eps.den.val : ℚ) =
                                        (flows.ttm_common_balance.val : ℚ) /
                                          (input.common_shares.val : ℚ) := by
                                    apply ttm_ratI128_eq_div heps_den hsh_q
                                    have hz := congrArg (fun z : ℤ => (z : ℚ)) heps_cross
                                    simpa only [Int.cast_mul, Int.cast_natCast] using hz
                                  simp only [WP.spec_ok]
                                  exact ⟨hcap_pos, hsh_pos, hfn_pos, hfrac_lt,
                                    hs_le, hd_le, hfc_le, hpf_le,
                                    hss, hsd, hse, hsfc, hspf, hys, hye,
                                    hts, htd, hte, htfc, htpf, htcb',
                                    hnas_den, hnas_rat, hnae_den, hnae_rat,
                                    hssd_den, hssd_rat, hsed_den, hsed_rat,
                                    hts_zero, hto_den, hto_rat, hroc_den, hroc_rat,
                                    hts_zero, htfc_zero, by dsimp only; omega, heps_den, heps_rat⟩

/-- Exact TTM flow, common-balance, per-share, and seasonality conservation laws:
    1. `ttm_sales = fy_prev_sales + yoy_interim_sales_delta`,
    2. `ttm_ebit = fy_prev_ebit + yoy_interim_ebit_delta`,
    3. `ttm_common_balance + ttm_fixed_charges + ttm_preferred_dividends = ttm_ebit`,
    4. `ttm_common_eps * common_shares = ttm_common_balance`,
    5. `seasonality_sales_distortion = naive_annualized_sales - ttm_sales`,
    6. `seasonality_ebit_distortion = naive_annualized_ebit - ttm_ebit`. -/
theorem ttm_alignment_conservation
    (input : KernelTtmAlignmentInput) (a : KernelTtmAlignmentAudit)
    (hok : ttm_alignment.evaluate_ttm_alignment input = ok (core.result.Result.Ok a)) :
    (a.ttm_sales.val : ℤ) = (input.fy_prev_sales.val : ℤ) + a.yoy_interim_sales_delta.val ∧
    a.ttm_ebit.val = input.fy_prev_ebit.val + a.yoy_interim_ebit_delta.val ∧
    a.ttm_common_balance.val + (a.ttm_fixed_charges.val : ℤ) +
      (a.ttm_preferred_dividends.val : ℤ) = a.ttm_ebit.val ∧
    ((a.ttm_common_eps.num.val : ℚ) / (a.ttm_common_eps.den.val : ℚ)) *
      (input.common_shares.val : ℚ) = (a.ttm_common_balance.val : ℚ) ∧
    (a.seasonality_sales_distortion.num.val : ℚ) / (a.seasonality_sales_distortion.den.val : ℚ) =
      (a.naive_annualized_sales.num.val : ℚ) / (a.naive_annualized_sales.den.val : ℚ) -
        (a.ttm_sales.val : ℚ) ∧
    (a.seasonality_ebit_distortion.num.val : ℚ) / (a.seasonality_ebit_distortion.den.val : ℚ) =
      (a.naive_annualized_ebit.num.val : ℚ) / (a.naive_annualized_ebit.den.val : ℚ) -
        (a.ttm_ebit.val : ℚ) := by
  have hspec := evaluate_ttm_alignment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, hsh_pos, _, _, hs_le, _, _, _, hss, _, hse, _, _, hys, hye, hts, _, hte, _, _,
    htcb, _, hnas, _, hnae, _, hssd, _, hsed, _, _, _, _, _, _, _, _, _, heps⟩ := hspec
  have hsh_ne : (input.common_shares.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsh_pos)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hts, hss, hys]; omega
  · rw [hte, hse, hye]; omega
  · rw [htcb]; omega
  · rw [heps, div_mul_cancel₀ _ hsh_ne]
  · rw [hssd, hnas]
  · rw [hsed, hnae]

/-- Graham and Dodd Ch. 49 Form III (p. 661) DuPont return-on-capital
    factorization: whenever `ttm_sales > 0`, both `ttm_operating_margin` and
    `ttm_depreciation_to_sales` are present,
    `ttm_operating_margin * ttm_capital_turnover = ttm_return_on_capital`, and
    `ttm_depreciation_to_sales * ttm_sales = ttm_depreciation`. -/
theorem ttm_alignment_dupont_factorization
    (input : KernelTtmAlignmentInput) (a : KernelTtmAlignmentAudit)
    (hok : ttm_alignment.evaluate_ttm_alignment input = ok (core.result.Result.Ok a))
    (hsales : 0 < a.ttm_sales.val) :
    ∃ m d, a.ttm_operating_margin = some m ∧
      a.ttm_depreciation_to_sales = some d ∧
      ((m.num.val : ℚ) / (m.den.val : ℚ)) *
        ((a.ttm_capital_turnover.num.val : ℚ) / (a.ttm_capital_turnover.den.val : ℚ)) =
        (a.ttm_return_on_capital.num.val : ℚ) / (a.ttm_return_on_capital.den.val : ℚ) ∧
      ((d.num.val : ℚ) / (d.den.val : ℚ)) * (a.ttm_sales.val : ℚ) =
        (a.ttm_depreciation.val : ℚ) := by
  have hspec := evaluate_ttm_alignment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hcap_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hm_opt, _, hto, _, hroc, hds_opt, _⟩ := hspec
  cases hm_case : a.ttm_operating_margin with
  | none => rw [hm_case] at hm_opt; omega
  | some m =>
    cases hd_case : a.ttm_depreciation_to_sales with
    | none => rw [hd_case] at hds_opt; omega
    | some d =>
      rw [hm_case] at hm_opt; rw [hd_case] at hds_opt
      obtain ⟨_, _, hm⟩ := hm_opt
      obtain ⟨_, _, hd⟩ := hds_opt
      have hsales_ne : (a.ttm_sales.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsales)
      have hcap_ne : (input.total_book_capitalization.val : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcap_pos)
      refine ⟨m, d, rfl, rfl, ?_, ?_⟩
      · rw [hm, hto, hroc]; field_simp [hsales_ne, hcap_ne]
      · rw [hd, div_mul_cancel₀ _ hsales_ne]

/-- Exact seasonality distortion characterization (naive YTD annualization minus TTM):
    let `f = interim_fraction_num / interim_fraction_den` (with `0 < f < 1`). Then:
    1. `seasonality_sales_distortion = ((1 - f) / f) * ytd_curr_sales - trailing_stub_sales`,
    2. `0 < seasonality_sales_distortion ↔ trailing_stub_sales / (1 - f) < ytd_curr_sales / f`,
    3. `seasonality_ebit_distortion = ((1 - f) / f) * ytd_curr_ebit - trailing_stub_ebit`,
    4. `0 < seasonality_ebit_distortion ↔ trailing_stub_ebit / (1 - f) < ytd_curr_ebit / f`. -/
theorem ttm_alignment_seasonality_distortion_law
    (input : KernelTtmAlignmentInput) (a : KernelTtmAlignmentAudit)
    (hok : ttm_alignment.evaluate_ttm_alignment input = ok (core.result.Result.Ok a)) :
    let f : ℚ := (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)
    (a.seasonality_sales_distortion.num.val : ℚ) / (a.seasonality_sales_distortion.den.val : ℚ) =
      ((1 - f) / f) * (input.ytd_curr_sales.val : ℚ) - (a.trailing_stub_sales.val : ℚ) ∧
    (0 < (a.seasonality_sales_distortion.num.val : ℚ) /
      (a.seasonality_sales_distortion.den.val : ℚ) ↔
      (a.trailing_stub_sales.val : ℚ) / (1 - f) < (input.ytd_curr_sales.val : ℚ) / f) ∧
    (a.seasonality_ebit_distortion.num.val : ℚ) / (a.seasonality_ebit_distortion.den.val : ℚ) =
      ((1 - f) / f) * (input.ytd_curr_ebit.val : ℚ) - (a.trailing_stub_ebit.val : ℚ) ∧
    (0 < (a.seasonality_ebit_distortion.num.val : ℚ) /
      (a.seasonality_ebit_distortion.den.val : ℚ) ↔
      (a.trailing_stub_ebit.val : ℚ) / (1 - f) < (input.ytd_curr_ebit.val : ℚ) / f) := by
  have hspec := evaluate_ttm_alignment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, hfn_pos, hfrac_lt, _, _, _, _, _, _, _, _, _, _, _, hts, _, hte, _, _, _,
    _, _, _, _, _, hssd, _, hsed, _⟩ := hspec
  dsimp only
  have hfn_q : (0 : ℚ) < (input.interim_fraction_num.val : ℚ) := by exact_mod_cast hfn_pos
  have hfd_pos : 0 < input.interim_fraction_den.val := Nat.lt_trans hfn_pos hfrac_lt
  have hfd_q : (0 : ℚ) < (input.interim_fraction_den.val : ℚ) := by exact_mod_cast hfd_pos
  have hfn_lt_fd : (input.interim_fraction_num.val : ℚ) < (input.interim_fraction_den.val : ℚ) := by
    exact_mod_cast hfrac_lt
  have hf_pos : (0 : ℚ) <
      (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ) :=
    div_pos hfn_q hfd_q
  have h1mf_pos : (0 : ℚ) <
      1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ) := by
    rw [sub_pos, div_lt_iff₀ hfd_q, one_mul]; exact hfn_lt_fd
  have hfn_ne : (input.interim_fraction_num.val : ℚ) ≠ 0 := ne_of_gt hfn_q
  have hfd_ne : (input.interim_fraction_den.val : ℚ) ≠ 0 := ne_of_gt hfd_q
  have hf_ne : (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ) ≠ 0 :=
    ne_of_gt hf_pos
  have h1mf_ne :
      1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ) ≠ 0 :=
    ne_of_gt h1mf_pos
  have hsd_eq :
      (a.seasonality_sales_distortion.num.val : ℚ) / (a.seasonality_sales_distortion.den.val : ℚ) =
        ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ))) *
          (input.ytd_curr_sales.val : ℚ) - (a.trailing_stub_sales.val : ℚ) := by
    rw [hssd, hts, Nat.cast_add]
    field_simp [hfn_ne, hfd_ne]
    ring
  have hed_eq :
      (a.seasonality_ebit_distortion.num.val : ℚ) / (a.seasonality_ebit_distortion.den.val : ℚ) =
        ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ))) *
          (input.ytd_curr_ebit.val : ℚ) - (a.trailing_stub_ebit.val : ℚ) := by
    rw [hsed, hte, Int.cast_add]
    field_simp [hfn_ne, hfd_ne]
    ring
  refine ⟨hsd_eq, ?_, hed_eq, ?_⟩
  · rw [hsd_eq, sub_pos, div_lt_div_iff₀ h1mf_pos hf_pos]
    constructor
    · intro h
      have h1 : (a.trailing_stub_sales.val : ℚ) *
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) <
          ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
            ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
            (input.ytd_curr_sales.val : ℚ)) *
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) :=
        mul_lt_mul_of_pos_right h hf_pos
      have hrhs :
          ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
            ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
            (input.ytd_curr_sales.val : ℚ)) *
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) =
          (input.ytd_curr_sales.val : ℚ) *
            (1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) := by
        field_simp [hf_ne]
      linarith
    · intro h
      rw [← mul_lt_mul_iff_left₀ hf_pos]
      have hrhs :
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
            ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
              ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
              (input.ytd_curr_sales.val : ℚ)) =
          (input.ytd_curr_sales.val : ℚ) *
            (1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) := by
        field_simp [hf_ne]
      linarith
  · rw [hed_eq, sub_pos, div_lt_div_iff₀ h1mf_pos hf_pos]
    constructor
    · intro h
      have h1 : (a.trailing_stub_ebit.val : ℚ) *
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) <
          ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
            ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
            (input.ytd_curr_ebit.val : ℚ)) *
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) :=
        mul_lt_mul_of_pos_right h hf_pos
      have hrhs :
          ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
            ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
            (input.ytd_curr_ebit.val : ℚ)) *
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) =
          (input.ytd_curr_ebit.val : ℚ) *
            (1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) := by
        field_simp [hf_ne]
      linarith
    · intro h
      rw [← mul_lt_mul_iff_left₀ hf_pos]
      have hrhs :
          ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
            ((1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) /
              ((input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) *
              (input.ytd_curr_ebit.val : ℚ)) =
          (input.ytd_curr_ebit.val : ℚ) *
            (1 - (input.interim_fraction_num.val : ℚ) / (input.interim_fraction_den.val : ℚ)) := by
        field_simp [hf_ne]
      linarith

/-- Stationary interim identity: when current-year interim results equal prior-year
    interim results across all five flows, every TTM flow equals the prior full year
    and both year-over-year interim deltas vanish. If in addition the interim flows
    are exact pro-rata fractions of the full year, both seasonality distortions vanish. -/
theorem ttm_alignment_stationary_interim_identity
    (input : KernelTtmAlignmentInput) (a : KernelTtmAlignmentAudit)
    (hok : ttm_alignment.evaluate_ttm_alignment input = ok (core.result.Result.Ok a))
    (hs : input.ytd_curr_sales = input.ytd_prev_sales)
    (hd : input.ytd_curr_depreciation = input.ytd_prev_depreciation)
    (he : input.ytd_curr_ebit = input.ytd_prev_ebit)
    (hfc : input.ytd_curr_fixed_charges = input.ytd_prev_fixed_charges)
    (hpf : input.ytd_curr_preferred_dividends = input.ytd_prev_preferred_dividends) :
    a.yoy_interim_sales_delta.val = 0 ∧
    a.yoy_interim_ebit_delta.val = 0 ∧
    a.ttm_sales.val = input.fy_prev_sales.val ∧
    a.ttm_depreciation.val = input.fy_prev_depreciation.val ∧
    a.ttm_ebit.val = input.fy_prev_ebit.val ∧
    a.ttm_fixed_charges.val = input.fy_prev_fixed_charges.val ∧
    a.ttm_preferred_dividends.val = input.fy_prev_preferred_dividends.val ∧
    ((input.ytd_curr_sales.val : ℚ) * (input.interim_fraction_den.val : ℚ) =
        (input.fy_prev_sales.val : ℚ) * (input.interim_fraction_num.val : ℚ) →
      (a.seasonality_sales_distortion.num.val : ℚ) /
        (a.seasonality_sales_distortion.den.val : ℚ) = 0) ∧
    ((input.ytd_curr_ebit.val : ℚ) * (input.interim_fraction_den.val : ℚ) =
        (input.fy_prev_ebit.val : ℚ) * (input.interim_fraction_num.val : ℚ) →
      (a.seasonality_ebit_distortion.num.val : ℚ) /
        (a.seasonality_ebit_distortion.den.val : ℚ) = 0) := by
  have hspec := evaluate_ttm_alignment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, hfn_pos, _, hs_le, hd_le, hfc_le, hpf_le, hss, hsd, hse, hsfc, hspf,
    hys, hye, hts, htd, hte, htfc, htpf, _, _, _, _, _, _, hssd, _, hsed, _⟩ := hspec
  have hfn_ne : (input.interim_fraction_num.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfn_pos)
  have hts_eq : a.ttm_sales.val = input.fy_prev_sales.val := by rw [hts, hss, hs]; omega
  have hte_eq : a.ttm_ebit.val = input.fy_prev_ebit.val := by rw [hte, hse, he]; omega
  refine ⟨by rw [hys, hs]; omega, by rw [hye, he]; omega, hts_eq,
    by rw [htd, hsd, hd]; omega, hte_eq, by rw [htfc, hsfc, hfc]; omega,
    by rw [htpf, hspf, hpf]; omega, ?_, ?_⟩
  · intro hprop
    rw [hssd, hts_eq, hprop, mul_div_cancel_right₀ _ hfn_ne, sub_self]
  · intro hprop
    rw [hsed, hte_eq, hprop, mul_div_cancel_right₀ _ hfn_ne, sub_self]

/-- Graham and Dodd Ch. 49 Form III senior-charge overall coverage law:
    whenever `ttm_fixed_charges > 0`, both `ttm_interest_coverage = some ic`
    and `ttm_overall_senior_coverage = some oc` are present, and:
    1. When `0 ≤ ttm_ebit`, `oc ≤ ic` (adding preferred dividends never improves
       non-negative overall senior coverage),
    2. When `ttm_preferred_dividends = 0`, `oc = ic`,
    3. When `0 < ttm_ebit` and `0 < ttm_preferred_dividends`, `oc < ic` strictly. -/
theorem ttm_alignment_overall_coverage_monotonicity
    (input : KernelTtmAlignmentInput) (a : KernelTtmAlignmentAudit)
    (hok : ttm_alignment.evaluate_ttm_alignment input = ok (core.result.Result.Ok a))
    (hfc : 0 < a.ttm_fixed_charges.val) :
    ∃ ic oc, a.ttm_interest_coverage = some ic ∧
      a.ttm_overall_senior_coverage = some oc ∧
      (0 ≤ a.ttm_ebit.val →
        (oc.num.val : ℚ) / (oc.den.val : ℚ) ≤ (ic.num.val : ℚ) / (ic.den.val : ℚ)) ∧
      (a.ttm_preferred_dividends.val = 0 →
        (oc.num.val : ℚ) / (oc.den.val : ℚ) = (ic.num.val : ℚ) / (ic.den.val : ℚ)) ∧
      (0 < a.ttm_ebit.val → 0 < a.ttm_preferred_dividends.val →
        (oc.num.val : ℚ) / (oc.den.val : ℚ) < (ic.num.val : ℚ) / (ic.den.val : ℚ)) := by
  have hspec := evaluate_ttm_alignment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hic_opt, hoc_opt, _⟩ := hspec
  cases hic_c : a.ttm_interest_coverage with
  | none => rw [hic_c] at hic_opt; omega
  | some ic =>
    cases hoc_c : a.ttm_overall_senior_coverage with
    | none => rw [hoc_c] at hoc_opt; omega
    | some oc =>
      rw [hic_c] at hic_opt; rw [hoc_c] at hoc_opt
      obtain ⟨_, _, hic⟩ := hic_opt
      obtain ⟨_, _, hoc⟩ := hoc_opt
      have hfc_q : (0 : ℚ) < (a.ttm_fixed_charges.val : ℚ) := by exact_mod_cast hfc
      have hsc_q :
          (0 : ℚ) < ((a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val)
      have hfc_le_sc :
          (a.ttm_fixed_charges.val : ℚ) ≤
            ((a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val : ℕ) : ℚ) := by
        exact_mod_cast (Nat.le_add_right a.ttm_fixed_charges.val a.ttm_preferred_dividends.val)
      refine ⟨ic, oc, rfl, rfl, ?_, ?_, ?_⟩
      · intro hebit_nonneg
        rw [hoc, hic]
        exact div_le_div_of_nonneg_left (by exact_mod_cast hebit_nonneg) hfc_q hfc_le_sc
      · intro hpf0
        rw [hoc, hic, hpf0, Nat.add_zero]
      · intro hebit_pos hpf_pos
        rw [hoc, hic]
        have hfc_lt_sc :
            (a.ttm_fixed_charges.val : ℚ) <
              ((a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val : ℕ) : ℚ) := by
          exact_mod_cast (by omega : a.ttm_fixed_charges.val <
            a.ttm_fixed_charges.val + a.ttm_preferred_dividends.val)
        exact div_lt_div_of_pos_left (by exact_mod_cast hebit_pos) hfc_q hfc_lt_sc

/-- Interim improvement monotonicity: holding prior full-year, prior YTD, senior
    charges, capital, common shares, and interim fraction fixed, improving current
    interim sales (`i1.ytd_curr_sales ≤ i2.ytd_curr_sales`) and current interim
    EBIT (`i1.ytd_curr_ebit ≤ i2.ytd_curr_ebit`) monotonically raises TTM sales,
    TTM EBIT, TTM common balance, capital turnover, return on capital, common EPS,
    naive annualized sales and EBIT, and (when present) both senior coverages. -/
theorem ttm_alignment_interim_improvement_monotonicity
    (i1 i2 : KernelTtmAlignmentInput) (a1 a2 : KernelTtmAlignmentAudit)
    (hok1 : ttm_alignment.evaluate_ttm_alignment i1 = ok (core.result.Result.Ok a1))
    (hok2 : ttm_alignment.evaluate_ttm_alignment i2 = ok (core.result.Result.Ok a2))
    (hfys : i1.fy_prev_sales = i2.fy_prev_sales)
    (hytds : i1.ytd_prev_sales = i2.ytd_prev_sales)
    (hfye : i1.fy_prev_ebit = i2.fy_prev_ebit)
    (hytde : i1.ytd_prev_ebit = i2.ytd_prev_ebit)
    (hfyfc : i1.fy_prev_fixed_charges = i2.fy_prev_fixed_charges)
    (hytdfc : i1.ytd_prev_fixed_charges = i2.ytd_prev_fixed_charges)
    (hcurrfc : i1.ytd_curr_fixed_charges = i2.ytd_curr_fixed_charges)
    (hfypf : i1.fy_prev_preferred_dividends = i2.fy_prev_preferred_dividends)
    (hytdpf : i1.ytd_prev_preferred_dividends = i2.ytd_prev_preferred_dividends)
    (hcurrpf : i1.ytd_curr_preferred_dividends = i2.ytd_curr_preferred_dividends)
    (hfn : i1.interim_fraction_num = i2.interim_fraction_num)
    (hfd : i1.interim_fraction_den = i2.interim_fraction_den)
    (hcap : i1.total_book_capitalization = i2.total_book_capitalization)
    (hsh : i1.common_shares = i2.common_shares)
    (hsales_le : i1.ytd_curr_sales.val ≤ i2.ytd_curr_sales.val)
    (hebit_le : i1.ytd_curr_ebit.val ≤ i2.ytd_curr_ebit.val) :
    a1.ttm_sales.val ≤ a2.ttm_sales.val ∧
    a1.ttm_ebit.val ≤ a2.ttm_ebit.val ∧
    a1.ttm_common_balance.val ≤ a2.ttm_common_balance.val ∧
    (a1.ttm_capital_turnover.num.val : ℚ) / (a1.ttm_capital_turnover.den.val : ℚ) ≤
      (a2.ttm_capital_turnover.num.val : ℚ) / (a2.ttm_capital_turnover.den.val : ℚ) ∧
    (a1.ttm_return_on_capital.num.val : ℚ) / (a1.ttm_return_on_capital.den.val : ℚ) ≤
      (a2.ttm_return_on_capital.num.val : ℚ) / (a2.ttm_return_on_capital.den.val : ℚ) ∧
    (a1.ttm_common_eps.num.val : ℚ) / (a1.ttm_common_eps.den.val : ℚ) ≤
      (a2.ttm_common_eps.num.val : ℚ) / (a2.ttm_common_eps.den.val : ℚ) ∧
    (a1.naive_annualized_sales.num.val : ℚ) / (a1.naive_annualized_sales.den.val : ℚ) ≤
      (a2.naive_annualized_sales.num.val : ℚ) / (a2.naive_annualized_sales.den.val : ℚ) ∧
    (a1.naive_annualized_ebit.num.val : ℚ) / (a1.naive_annualized_ebit.den.val : ℚ) ≤
      (a2.naive_annualized_ebit.num.val : ℚ) / (a2.naive_annualized_ebit.den.val : ℚ) ∧
    (∀ ic1 ic2, a1.ttm_interest_coverage = some ic1 → a2.ttm_interest_coverage = some ic2 →
      (ic1.num.val : ℚ) / (ic1.den.val : ℚ) ≤ (ic2.num.val : ℚ) / (ic2.den.val : ℚ)) ∧
    (∀ oc1 oc2, a1.ttm_overall_senior_coverage = some oc1 →
      a2.ttm_overall_senior_coverage = some oc2 →
      (oc1.num.val : ℚ) / (oc1.den.val : ℚ) ≤ (oc2.num.val : ℚ) / (oc2.den.val : ℚ)) := by
  have hs1 := evaluate_ttm_alignment_spec i1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_ttm_alignment_spec i2
  rw [hok2, WP.spec_ok] at hs2
  obtain ⟨hcap_pos, hsh_pos, hfn_pos, _, _, _, _, _, hss1, _, hse1, hsfc1, hspf1, _, _,
    hts1, _, hte1, htfc1, htpf1, htcb1, _, hnas1, _, hnae1, _, _, _, _, _,
    _, hto1, _, hroc1, _, hic1_opt, hoc1_opt, _, heps1⟩ := hs1
  obtain ⟨_, _, _, _, _, _, _, _, hss2, _, hse2, hsfc2, hspf2, _, _,
    hts2, _, hte2, htfc2, htpf2, htcb2, _, hnas2, _, hnae2, _, _, _, _, _,
    _, hto2, _, hroc2, _, hic2_opt, hoc2_opt, _, heps2⟩ := hs2
  have hts_le : a1.ttm_sales.val ≤ a2.ttm_sales.val := by
    rw [hts1, hts2, hss1, hss2, hfys, hytds]; omega
  have hte_le : a1.ttm_ebit.val ≤ a2.ttm_ebit.val := by
    rw [hte1, hte2, hse1, hse2, hfye, hytde]; omega
  have htfc_eq : a1.ttm_fixed_charges.val = a2.ttm_fixed_charges.val := by
    rw [htfc1, htfc2, hsfc1, hsfc2, hfyfc, hytdfc, hcurrfc]
  have htpf_eq : a1.ttm_preferred_dividends.val = a2.ttm_preferred_dividends.val := by
    rw [htpf1, htpf2, hspf1, hspf2, hfypf, hytdpf, hcurrpf]
  have htcb_le : a1.ttm_common_balance.val ≤ a2.ttm_common_balance.val := by
    rw [htcb1, htcb2, htfc_eq, htpf_eq]; omega
  have hcap_q : (0 : ℚ) ≤ (i1.total_book_capitalization.val : ℚ) := Nat.cast_nonneg _
  have hsh_q : (0 : ℚ) ≤ (i1.common_shares.val : ℚ) := Nat.cast_nonneg _
  have hfn_q : (0 : ℚ) ≤ (i1.interim_fraction_num.val : ℚ) := Nat.cast_nonneg _
  have hfd_q : (0 : ℚ) ≤ (i1.interim_fraction_den.val : ℚ) := Nat.cast_nonneg _
  refine ⟨hts_le, hte_le, htcb_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hto1, hto2, ← hcap]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hts_le) hcap_q
  · rw [hroc1, hroc2, ← hcap]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hte_le) hcap_q
  · rw [heps1, heps2, ← hsh]
    exact div_le_div_of_nonneg_right (by exact_mod_cast htcb_le) hsh_q
  · rw [hnas1, hnas2, ← hfn, ← hfd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hsales_le) hfd_q)
      hfn_q
  · rw [hnae1, hnae2, ← hfn, ← hfd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hebit_le) hfd_q)
      hfn_q
  · intro ic1 ic2 h1 h2
    rw [h1] at hic1_opt; rw [h2] at hic2_opt
    obtain ⟨_, _, hic1⟩ := hic1_opt
    obtain ⟨_, _, hic2⟩ := hic2_opt
    rw [hic1, hic2, ← htfc_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hte_le) (Nat.cast_nonneg _)
  · intro oc1 oc2 h1 h2
    rw [h1] at hoc1_opt; rw [h2] at hoc2_opt
    obtain ⟨_, _, hoc1⟩ := hoc1_opt
    obtain ⟨_, _, hoc2⟩ := hoc2_opt
    rw [hoc1, hoc2, ← htfc_eq, ← htpf_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hte_le) (Nat.cast_nonneg _)

/-- Fiscal-year recentering invariance: if two inputs share the same current
    interim flows, interim fraction, total capitalization, and common shares,
    and induce identical trailing stubs (`fy_prev - ytd_prev` across all five
    flows), then every TTM total, seasonality metric, and TTM ratio is invariant
    regardless of how `fy_prev` and `ytd_prev` shift together. -/
theorem ttm_alignment_stub_invariance_under_fiscal_recentering
    (i1 i2 : KernelTtmAlignmentInput) (a1 a2 : KernelTtmAlignmentAudit)
    (hok1 : ttm_alignment.evaluate_ttm_alignment i1 = ok (core.result.Result.Ok a1))
    (hok2 : ttm_alignment.evaluate_ttm_alignment i2 = ok (core.result.Result.Ok a2))
    (hcurrs : i1.ytd_curr_sales = i2.ytd_curr_sales)
    (hcurrd : i1.ytd_curr_depreciation = i2.ytd_curr_depreciation)
    (hcurre : i1.ytd_curr_ebit = i2.ytd_curr_ebit)
    (hcurrfc : i1.ytd_curr_fixed_charges = i2.ytd_curr_fixed_charges)
    (hcurrpf : i1.ytd_curr_preferred_dividends = i2.ytd_curr_preferred_dividends)
    (hfn : i1.interim_fraction_num = i2.interim_fraction_num)
    (hfd : i1.interim_fraction_den = i2.interim_fraction_den)
    (hcap : i1.total_book_capitalization = i2.total_book_capitalization)
    (hsh : i1.common_shares = i2.common_shares)
    (hstubs : i1.fy_prev_sales.val - i1.ytd_prev_sales.val =
      i2.fy_prev_sales.val - i2.ytd_prev_sales.val)
    (hstubd : i1.fy_prev_depreciation.val - i1.ytd_prev_depreciation.val =
      i2.fy_prev_depreciation.val - i2.ytd_prev_depreciation.val)
    (hstube : i1.fy_prev_ebit.val - i1.ytd_prev_ebit.val =
      i2.fy_prev_ebit.val - i2.ytd_prev_ebit.val)
    (hstubfc : i1.fy_prev_fixed_charges.val - i1.ytd_prev_fixed_charges.val =
      i2.fy_prev_fixed_charges.val - i2.ytd_prev_fixed_charges.val)
    (hstubpf : i1.fy_prev_preferred_dividends.val - i1.ytd_prev_preferred_dividends.val =
      i2.fy_prev_preferred_dividends.val - i2.ytd_prev_preferred_dividends.val) :
    a1.ttm_sales.val = a2.ttm_sales.val ∧
    a1.ttm_depreciation.val = a2.ttm_depreciation.val ∧
    a1.ttm_ebit.val = a2.ttm_ebit.val ∧
    a1.ttm_fixed_charges.val = a2.ttm_fixed_charges.val ∧
    a1.ttm_preferred_dividends.val = a2.ttm_preferred_dividends.val ∧
    a1.ttm_common_balance.val = a2.ttm_common_balance.val ∧
    (a1.naive_annualized_sales.num.val : ℚ) / (a1.naive_annualized_sales.den.val : ℚ) =
      (a2.naive_annualized_sales.num.val : ℚ) / (a2.naive_annualized_sales.den.val : ℚ) ∧
    (a1.naive_annualized_ebit.num.val : ℚ) / (a1.naive_annualized_ebit.den.val : ℚ) =
      (a2.naive_annualized_ebit.num.val : ℚ) / (a2.naive_annualized_ebit.den.val : ℚ) ∧
    (a1.seasonality_sales_distortion.num.val : ℚ) / (a1.seasonality_sales_distortion.den.val : ℚ) =
      (a2.seasonality_sales_distortion.num.val : ℚ) / (a2.seasonality_sales_distortion.den.val : ℚ) ∧
    (a1.seasonality_ebit_distortion.num.val : ℚ) / (a1.seasonality_ebit_distortion.den.val : ℚ) =
      (a2.seasonality_ebit_distortion.num.val : ℚ) / (a2.seasonality_ebit_distortion.den.val : ℚ) ∧
    (a1.ttm_capital_turnover.num.val : ℚ) / (a1.ttm_capital_turnover.den.val : ℚ) =
      (a2.ttm_capital_turnover.num.val : ℚ) / (a2.ttm_capital_turnover.den.val : ℚ) ∧
    (a1.ttm_return_on_capital.num.val : ℚ) / (a1.ttm_return_on_capital.den.val : ℚ) =
      (a2.ttm_return_on_capital.num.val : ℚ) / (a2.ttm_return_on_capital.den.val : ℚ) ∧
    (a1.ttm_common_eps.num.val : ℚ) / (a1.ttm_common_eps.den.val : ℚ) =
      (a2.ttm_common_eps.num.val : ℚ) / (a2.ttm_common_eps.den.val : ℚ) ∧
    (a1.ttm_operating_margin.isSome = a2.ttm_operating_margin.isSome ∧
      ∀ m1 m2, a1.ttm_operating_margin = some m1 → a2.ttm_operating_margin = some m2 →
        (m1.num.val : ℚ) / (m1.den.val : ℚ) = (m2.num.val : ℚ) / (m2.den.val : ℚ)) ∧
    (a1.ttm_depreciation_to_sales.isSome = a2.ttm_depreciation_to_sales.isSome ∧
      ∀ d1 d2, a1.ttm_depreciation_to_sales = some d1 → a2.ttm_depreciation_to_sales = some d2 →
        (d1.num.val : ℚ) / (d1.den.val : ℚ) = (d2.num.val : ℚ) / (d2.den.val : ℚ)) ∧
    (a1.ttm_interest_coverage.isSome = a2.ttm_interest_coverage.isSome ∧
      ∀ ic1 ic2, a1.ttm_interest_coverage = some ic1 → a2.ttm_interest_coverage = some ic2 →
        (ic1.num.val : ℚ) / (ic1.den.val : ℚ) = (ic2.num.val : ℚ) / (ic2.den.val : ℚ)) ∧
    (a1.ttm_overall_senior_coverage.isSome = a2.ttm_overall_senior_coverage.isSome ∧
      ∀ oc1 oc2, a1.ttm_overall_senior_coverage = some oc1 →
        a2.ttm_overall_senior_coverage = some oc2 →
        (oc1.num.val : ℚ) / (oc1.den.val : ℚ) = (oc2.num.val : ℚ) / (oc2.den.val : ℚ)) := by
  have hs1 := evaluate_ttm_alignment_spec i1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_ttm_alignment_spec i2
  rw [hok2, WP.spec_ok] at hs2
  obtain ⟨_, _, _, _, _, _, _, _, hss1, hsd1, hse1, hsfc1, hspf1, _, _,
    hts1, htd1, hte1, htfc1, htpf1, htcb1, _, hnas1, _, hnae1, _, hssd1, _, hsed1, hm1_opt,
    _, hto1, _, hroc1, hds1_opt, hic1_opt, hoc1_opt, _, heps1⟩ := hs1
  obtain ⟨_, _, _, _, _, _, _, _, hss2, hsd2, hse2, hsfc2, hspf2, _, _,
    hts2, htd2, hte2, htfc2, htpf2, htcb2, _, hnas2, _, hnae2, _, hssd2, _, hsed2, hm2_opt,
    _, hto2, _, hroc2, hds2_opt, hic2_opt, hoc2_opt, _, heps2⟩ := hs2
  have hts_eq : a1.ttm_sales.val = a2.ttm_sales.val := by
    rw [hts1, hts2, hss1, hss2, hstubs, hcurrs]
  have htd_eq : a1.ttm_depreciation.val = a2.ttm_depreciation.val := by
    rw [htd1, htd2, hsd1, hsd2, hstubd, hcurrd]
  have hte_eq : a1.ttm_ebit.val = a2.ttm_ebit.val := by
    rw [hte1, hte2, hse1, hse2, hstube, hcurre]
  have htfc_eq : a1.ttm_fixed_charges.val = a2.ttm_fixed_charges.val := by
    rw [htfc1, htfc2, hsfc1, hsfc2, hstubfc, hcurrfc]
  have htpf_eq : a1.ttm_preferred_dividends.val = a2.ttm_preferred_dividends.val := by
    rw [htpf1, htpf2, hspf1, hspf2, hstubpf, hcurrpf]
  have htcb_eq : a1.ttm_common_balance.val = a2.ttm_common_balance.val := by
    rw [htcb1, htcb2, hte_eq, htfc_eq, htpf_eq]
  refine ⟨hts_eq, htd_eq, hte_eq, htfc_eq, htpf_eq, htcb_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hnas1, hnas2, hcurrs, hfd, hfn]
  · rw [hnae1, hnae2, hcurre, hfd, hfn]
  · rw [hssd1, hssd2, hcurrs, hfd, hfn, hts_eq]
  · rw [hsed1, hsed2, hcurre, hfd, hfn, hte_eq]
  · rw [hto1, hto2, hts_eq, hcap]
  · rw [hroc1, hroc2, hte_eq, hcap]
  · rw [heps1, heps2, htcb_eq, hsh]
  · cases h1 : a1.ttm_operating_margin <;> cases h2 : a2.ttm_operating_margin
    · rfl
    · rw [h1] at hm1_opt; rw [h2] at hm2_opt; omega
    · rw [h1] at hm1_opt; rw [h2] at hm2_opt; omega
    · rfl
  · intro m1 m2 h1 h2
    rw [h1] at hm1_opt; rw [h2] at hm2_opt
    rw [hm1_opt.2.2, hm2_opt.2.2, hte_eq, hts_eq]
  · cases h1 : a1.ttm_depreciation_to_sales <;> cases h2 : a2.ttm_depreciation_to_sales
    · rfl
    · rw [h1] at hds1_opt; rw [h2] at hds2_opt; omega
    · rw [h1] at hds1_opt; rw [h2] at hds2_opt; omega
    · rfl
  · intro d1 d2 h1 h2
    rw [h1] at hds1_opt; rw [h2] at hds2_opt
    rw [hds1_opt.2.2, hds2_opt.2.2, htd_eq, hts_eq]
  · cases h1 : a1.ttm_interest_coverage <;> cases h2 : a2.ttm_interest_coverage
    · rfl
    · rw [h1] at hic1_opt; rw [h2] at hic2_opt; omega
    · rw [h1] at hic1_opt; rw [h2] at hic2_opt; omega
    · rfl
  · intro ic1 ic2 h1 h2
    rw [h1] at hic1_opt; rw [h2] at hic2_opt
    rw [hic1_opt.2.2, hic2_opt.2.2, hte_eq, htfc_eq]
  · cases h1 : a1.ttm_overall_senior_coverage <;> cases h2 : a2.ttm_overall_senior_coverage
    · rfl
    · rw [h1] at hoc1_opt; rw [h2] at hoc2_opt; omega
    · rw [h1] at hoc1_opt; rw [h2] at hoc2_opt; omega
    · rfl
  · intro oc1 oc2 h1 h2
    rw [h1] at hoc1_opt; rw [h2] at hoc2_opt
    rw [hoc1_opt.2.2, hoc2_opt.2.2, hte_eq, htfc_eq, htpf_eq]

end SecurityAnalysis
