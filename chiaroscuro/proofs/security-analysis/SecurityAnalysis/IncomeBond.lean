import SecurityAnalysis.Waterfall

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated Generated.wide Generated.waterfall Generated.income_bond

/-- Exact mathematical sum of scheduled income-bond coupons across periods. -/
def couponSum : List KernelIncomeBondPeriod → Nat
  | [] => 0
  | p :: ps => p.scheduled_coupon.val + couponSum ps

/-- Exact mathematical sum of period interest paid across evaluated periods. -/
def paidSum : List KernelIncomeBondPeriodEval → Nat
  | [] => 0
  | e :: es => e.interest_paid.val + paidSum es

private theorem paidSum_append_singleton (l : List KernelIncomeBondPeriodEval)
    (e : KernelIncomeBondPeriodEval) :
    paidSum (l ++ [e]) = paidSum l + e.interest_paid.val := by
  induction l with
  | nil => simp [paidSum]
  | cons x xs ih => simp [paidSum, ih]; omega

private theorem couponSum_take_succ (l : List KernelIncomeBondPeriod) (k : Nat) (hk : k < l.length) :
    couponSum (l.take (k + 1)) = couponSum (l.take k) + l[k].scheduled_coupon.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [couponSum]
  | cons x xs ih => simp [couponSum, ih]; omega

/-- Exact per-period relation between an input `KernelIncomeBondPeriod` and its
    evaluated `KernelIncomeBondPeriodEval` given opening arrears `open_arr` and
    accrual mode `cumulative`. -/
def IncomeBondPeriodRel (p : KernelIncomeBondPeriod) (open_arr : Nat) (cumulative : Bool)
    (e : KernelIncomeBondPeriodEval) : Prop :=
  e.available_after_fixed.val = p.earnings_before_charges.val - (p.prior_fixed_charges.val : Int) ∧
  (e.distributable_income.val : Int) =
    max 0 (e.available_after_fixed.val - (p.discretionary_withholding.val : Int)) ∧
  e.total_obligation.val =
    (if cumulative then p.scheduled_coupon.val + open_arr else p.scheduled_coupon.val) ∧
  e.interest_paid.val = min e.distributable_income.val e.total_obligation.val ∧
  e.ending_arrears.val =
    (if cumulative then e.total_obligation.val - e.interest_paid.val else 0) ∧
  (e.dividend_stopper_active = true ↔ 0 < e.ending_arrears.val) ∧
  CoverageMatches p.earnings_before_charges p.prior_fixed_charges e.senior_fixed_coverage ∧
  ∃ (overall_charges : Std.U128),
    overall_charges.val = p.prior_fixed_charges.val + p.scheduled_coupon.val ∧
    CoverageMatches p.earnings_before_charges overall_charges e.overall_coverage

private structure IncomeBondInv (periods : List KernelIncomeBondPeriod)
    (initial_arrears : Std.U128) (cumulative : Bool)
    (arrears total_coupons total_paid : Std.U128)
    (evals : List KernelIncomeBondPeriodEval) (idx : Nat) : Prop where
  len_eq : evals.length = idx
  idx_le : idx ≤ periods.length
  coupons_eq : total_coupons.val = couponSum (periods.take idx)
  paid_eq : total_paid.val = paidSum evals
  noncum_arr : cumulative = false → arrears.val = 0 ∧ initial_arrears.val = 0
  conserve : cumulative = true →
    initial_arrears.val + total_coupons.val = total_paid.val + arrears.val
  arr_prev : (idx = 0 → arrears = initial_arrears) ∧
    (∀ (hpos : 0 < idx), arrears = (evals[idx - 1]'(by omega)).ending_arrears)
  periods_rel : ∀ (k : Nat) (hk : k < evals.length),
    IncomeBondPeriodRel (periods[k]'(by omega))
      (if k = 0 then initial_arrears.val else (evals[k - 1]'(by omega)).ending_arrears.val)
      cumulative evals[k]

private def IncomeBondPost (periods : List KernelIncomeBondPeriod)
    (initial_arrears : Std.U128) (cumulative : Bool)
    (res : core.result.Result KernelIncomeBondSchedule IncomeBondKernelError) : Prop :=
  match res with
  | .Ok sched =>
    ∃ (hlen : sched.periods.val.length = periods.length),
      sched.cumulative = cumulative ∧
      sched.initial_arrears = initial_arrears ∧
      sched.total_scheduled_coupons.val = couponSum periods ∧
      sched.total_interest_paid.val = paidSum sched.periods.val ∧
      ((sched.periods.val.length = 0 → sched.final_arrears = initial_arrears) ∧
        (∀ (hpos : 0 < sched.periods.val.length),
          sched.final_arrears = (sched.periods.val[sched.periods.val.length - 1]'(by omega)).ending_arrears)) ∧
      (cumulative = true →
        sched.initial_arrears.val + sched.total_scheduled_coupons.val =
          sched.total_interest_paid.val + sched.final_arrears.val) ∧
      (cumulative = false → sched.final_arrears.val = 0) ∧
      (∀ (k : Nat) (hk : k < sched.periods.val.length),
        IncomeBondPeriodRel (periods[k]'(by omega))
          (if k = 0 then initial_arrears.val
           else (sched.periods.val[k - 1]'(by omega)).ending_arrears.val)
          cumulative sched.periods.val[k])
  | .Err _ => True

private theorem dist_bind_spec {β : Type} (avail : Std.I128) (withholding : Std.U128)
    (o1 : Option Std.U128) (f : Std.U128 → Result β) (P : β → Prop)
    (ho1 : match o1 with
      | some res => (res.val : Int) = avail.val ∧ 0 ≤ avail.val
      | none => avail.val < 0)
    (hf : ∀ d : Std.U128,
      (d.val : Int) = max 0 (avail.val - (withholding.val : Int)) → f d ⦃ P ⦄) :
    (do
      let d ←
        match o1 with
        | none => ok 0#u128
        | some avail_u =>
          if avail_u >= withholding then avail_u - withholding else ok 0#u128
      f d) ⦃ P ⦄ := by
  have h0 : (0#u128 : Std.U128).val = 0 := by scalar_tac
  cases o1 with
  | none =>
    simp only [bind_tc_ok]
    exact hf 0#u128 (by omega)
  | some avail_u =>
    by_cases hge : avail_u ≥ withholding
    · simp only [hge, ↓reduceIte]
      have hsub : avail_u - withholding ⦃ d => d.val = avail_u.val - withholding.val ⦄ := by
        step as ⟨d, hd⟩; omega
      obtain ⟨d, hd_eq, hd_val⟩ := WP.spec_imp_exists hsub
      rw [hd_eq, bind_tc_ok]
      have hge_v : withholding.val ≤ avail_u.val := by scalar_tac
      exact hf d (by omega)
    · simp only [hge, ↓reduceIte, bind_tc_ok]
      have hlt_v : avail_u.val < withholding.val := by scalar_tac
      exact hf 0#u128 (by omega)

private theorem evaluate_income_bond_loop0_aux :
    ∀ (fuel : Nat) (periods : Slice KernelIncomeBondPeriod)
      (initial_arrears arrears total_coupons total_paid : Std.U128)
      (evals : alloc.vec.Vec KernelIncomeBondPeriodEval) (idx : Std.Usize),
    periods.val.length - idx.val ≤ fuel →
    IncomeBondInv periods.val initial_arrears true arrears total_coupons total_paid evals.val idx.val →
    evaluate_income_bond_schedule_loop0 periods initial_arrears arrears total_coupons total_paid
      evals idx ⦃ res => IncomeBondPost periods.val initial_arrears true res ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro periods initial_arrears arrears total_coupons total_paid evals idx hfuel hinv
    unfold evaluate_income_bond_schedule_loop0
    rw [loop]
    dsimp only
    have hge : ¬(idx < Slice.len periods) := by
      have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
      have := hinv.idx_le
      scalar_tac
    have hidx_eq : idx.val = periods.val.length := by have := hinv.idx_le; omega
    have hbody_spec :
        evaluate_income_bond_schedule_loop0.body periods initial_arrears arrears
          total_coupons total_paid evals idx ⦃ cf =>
            match cf with
            | done res => IncomeBondPost periods.val initial_arrears true res
            | cont _ => False ⦄ := by
      unfold evaluate_income_bond_schedule_loop0.body
      simp only [hge, ↓reduceIte, WP.spec_ok, IncomeBondPost]
      have hcs : total_coupons.val = couponSum periods.val := by
        rw [hinv.coupons_eq, hidx_eq, List.take_length]
      refine ⟨by rw [hinv.len_eq, hidx_eq], trivial, trivial, hcs,
        hinv.paid_eq,
        ⟨fun h0 => hinv.arr_prev.1 (by have := hinv.len_eq; omega), fun hpos => by
          have hpos_i : 0 < idx.val := by have := hinv.len_eq; omega
          simpa [hinv.len_eq] using hinv.arr_prev.2 hpos_i⟩,
        fun _ => hinv.conserve rfl, fun h => by contradiction, hinv.periods_rel⟩
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done res => simpa using hcf_post
  | succ n ih =>
    intro periods initial_arrears arrears total_coupons total_paid evals idx hfuel hinv
    by_cases hlt : idx < Slice.len periods
    · unfold evaluate_income_bond_schedule_loop0
      rw [loop]
      dsimp only
      have hidx_lt : idx.val < periods.val.length := by
        have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          evaluate_income_bond_schedule_loop0.body periods initial_arrears arrears
            total_coupons total_paid evals idx ⦃ cf =>
              match cf with
              | done res => IncomeBondPost periods.val initial_arrears true res
              | cont (arr1, tc1, tp1, evals1, idx1) =>
                  idx1.val = idx.val + 1 ∧
                  IncomeBondInv periods.val initial_arrears true arr1 tc1 tp1 evals1.val idx1.val ⦄ := by
        unfold evaluate_income_bond_schedule_loop0.body
        simp only [hlt, ↓reduceIte]
        step as ⟨p, hp⟩
        have hp_eq : p = periods.val[idx.val]'hidx_lt := by simpa using hp
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok, IncomeBondPost]
        | some available_after_fixed =>
          step as ⟨o1, ho1⟩
          apply dist_bind_spec available_after_fixed p.discretionary_withholding o1 _ _ ho1
          intro distributable_income hdist_val
          step as ⟨o2, ho2⟩
          cases o2 with
          | none => simp only [WP.spec_ok, IncomeBondPost]
          | some ob =>
            dsimp only
            have hob_v : ob.val = p.scheduled_coupon.val + arrears.val := by scalar_tac
            let ip := if distributable_income ≤ ob then distributable_income else ob
            have hip_eq : (if distributable_income ≤ ob then ok distributable_income else ok ob) = ok ip := by
              dsimp only [ip]; split_ifs <;> rfl
            rw [hip_eq, bind_tc_ok]
            have hip_min : ip.val = min distributable_income.val ob.val := by
              dsimp only [ip]; split_ifs with hle <;> scalar_tac
            have hip_le : ip.val ≤ ob.val := by omega
            step as ⟨ending_arrears, hend_arr⟩
            step as ⟨r, hr⟩
            cases r with
            | Err _ => simp only [WP.spec_ok, IncomeBondPost]
            | Ok senior_fixed_coverage =>
              step as ⟨o3, ho3⟩
              cases o3 with
              | none => simp only [WP.spec_ok, IncomeBondPost]
              | some overall_charges =>
                have hov_c : overall_charges.val = p.prior_fixed_charges.val + p.scheduled_coupon.val := by
                  scalar_tac
                step as ⟨r1, hr1⟩
                cases r1 with
                | Err _ => simp only [WP.spec_ok, IncomeBondPost]
                | Ok overall_coverage =>
                  step as ⟨o4, ho4⟩
                  cases o4 with
                  | none => simp only [WP.spec_ok, IncomeBondPost]
                  | some next_total_coupons =>
                    have hntc : next_total_coupons.val = total_coupons.val + p.scheduled_coupon.val := by
                      scalar_tac
                    step as ⟨o5, ho5⟩
                    cases o5 with
                    | none => simp only [WP.spec_ok, IncomeBondPost]
                    | some next_total_paid =>
                      have hntp : next_total_paid.val = total_paid.val + ip.val := by scalar_tac
                      have hpush_len : evals.val.length < Usize.max := by
                        have := hinv.len_eq; scalar_tac
                      step as ⟨evals1, hevals1⟩
                      step as ⟨idx1, hidx1⟩
                      have hlen_old := hinv.len_eq
                      have hlen1 : evals1.val.length = idx.val + 1 := by
                        rw [hevals1, List.length_append, List.length_singleton, hlen_old]
                      have hnew_rel : IncomeBondPeriodRel (periods.val[idx.val]'hidx_lt) arrears.val true
                          { available_after_fixed,
                            distributable_income,
                            total_obligation := ob,
                            interest_paid := ip,
                            ending_arrears,
                            dividend_stopper_active := (ending_arrears > 0#u128),
                            senior_fixed_coverage,
                            overall_coverage } := by
                        rw [← hp_eq]
                        refine ⟨ho, hdist_val, by simp [hob_v], hip_min, by simp [hend_arr], ?_, hr,
                          ⟨overall_charges, hov_c, hr1⟩⟩
                        simp only [decide_eq_true_eq]
                        have h0 : (0#u128 : Std.U128).val = 0 := by scalar_tac
                        constructor <;> intro h <;> scalar_tac
                      refine ⟨hidx1, ?_⟩
                      refine
                        { len_eq := by rw [hlen1, hidx1]
                          idx_le := by omega
                          coupons_eq := by
                            rw [hidx1, couponSum_take_succ _ idx.val hidx_lt, ← hinv.coupons_eq, hntc, hp_eq]
                          paid_eq := by
                            rw [hevals1, paidSum_append_singleton, ← hinv.paid_eq, hntp]
                          noncum_arr := fun h => by contradiction
                          conserve := fun _ => by
                            have hc := hinv.conserve rfl
                            omega
                          arr_prev := ⟨by omega, fun _ => by
                            have hsub : idx1.val - 1 = evals.val.length := by omega
                            simp only [hevals1]
                            rw [List.getElem_append_right (by omega)]
                            simp [hsub]⟩
                          periods_rel := fun k hk => by
                            have hk_lt : k < idx.val + 1 := by omega
                            by_cases hki : k < idx.val
                            · have hget_k : evals1.val[k]'hk = evals.val[k]'(by omega) := by
                                simp only [hevals1]
                                rw [List.getElem_append_left (by omega)]
                              rw [hget_k]
                              by_cases hk0 : k = 0
                              · simpa [hk0] using hinv.periods_rel k (by omega)
                              · have hget_prev : evals1.val[k - 1]'(by omega) =
                                    evals.val[k - 1]'(by omega) := by
                                  simp only [hevals1]
                                  rw [List.getElem_append_left (by omega)]
                                simpa [hk0, hget_prev] using hinv.periods_rel k (by omega)
                            · have hk_eq : k = idx.val := by omega
                              subst hk_eq
                              have hget_last : evals1.val[idx.val]'hk =
                                  { available_after_fixed,
                                    distributable_income,
                                    total_obligation := ob,
                                    interest_paid := ip,
                                    ending_arrears,
                                    dividend_stopper_active := (ending_arrears > 0#u128),
                                    senior_fixed_coverage,
                                    overall_coverage } := by
                                simp only [hevals1]
                                rw [List.getElem_append_right (by omega)]
                                simp [hinv.len_eq]
                              rw [hget_last]
                              by_cases hi0 : idx.val = 0
                              · have harr0 : arrears = initial_arrears := hinv.arr_prev.1 hi0
                                simpa [hi0, harr0] using hnew_rel
                              · have hipos : 0 < idx.val := by omega
                                have harrp : arrears = (evals.val[idx.val - 1]'(by omega)).ending_arrears :=
                                  hinv.arr_prev.2 hipos
                                have hget_prev : evals1.val[idx.val - 1]'(by omega) =
                                    evals.val[idx.val - 1]'(by omega) := by
                                  simp only [hevals1]
                                  rw [List.getElem_append_left (by omega)]
                                simpa [hi0, hget_prev, harrp] using hnew_rel }
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨arr1, tc1, tp1, evals1, idx1⟩
        exact ih periods initial_arrears arr1 tc1 tp1 evals1 idx1 (by omega) hcf_post.2
    · have hidx_eq : idx.val = periods.val.length := by
        have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
        have := hinv.idx_le
        scalar_tac
      exact ih periods initial_arrears arrears total_coupons total_paid evals idx (by omega) hinv

private theorem evaluate_income_bond_loop1_aux :
    ∀ (fuel : Nat) (periods : Slice KernelIncomeBondPeriod)
      (initial_arrears arrears total_coupons total_paid : Std.U128)
      (evals : alloc.vec.Vec KernelIncomeBondPeriodEval) (idx : Std.Usize),
    periods.val.length - idx.val ≤ fuel →
    IncomeBondInv periods.val initial_arrears false arrears total_coupons total_paid evals.val idx.val →
    evaluate_income_bond_schedule_loop1 periods initial_arrears arrears total_coupons total_paid
      evals idx ⦃ res => IncomeBondPost periods.val initial_arrears false res ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro periods initial_arrears arrears total_coupons total_paid evals idx hfuel hinv
    unfold evaluate_income_bond_schedule_loop1
    rw [loop]
    dsimp only
    have hge : ¬(idx < Slice.len periods) := by
      have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
      have := hinv.idx_le
      scalar_tac
    have hidx_eq : idx.val = periods.val.length := by have := hinv.idx_le; omega
    have hbody_spec :
        evaluate_income_bond_schedule_loop1.body periods initial_arrears arrears
          total_coupons total_paid evals idx ⦃ cf =>
            match cf with
            | done res => IncomeBondPost periods.val initial_arrears false res
            | cont _ => False ⦄ := by
      unfold evaluate_income_bond_schedule_loop1.body
      simp only [hge, ↓reduceIte, WP.spec_ok, IncomeBondPost]
      have hcs : total_coupons.val = couponSum periods.val := by
        rw [hinv.coupons_eq, hidx_eq, List.take_length]
      refine ⟨by rw [hinv.len_eq, hidx_eq], trivial, trivial, hcs,
        hinv.paid_eq,
        ⟨fun h0 => hinv.arr_prev.1 (by have := hinv.len_eq; omega), fun hpos => by
          have hpos_i : 0 < idx.val := by have := hinv.len_eq; omega
          simpa [hinv.len_eq] using hinv.arr_prev.2 hpos_i⟩,
        fun h => by contradiction, fun _ => (hinv.noncum_arr rfl).1, hinv.periods_rel⟩
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done res => simpa using hcf_post
  | succ n ih =>
    intro periods initial_arrears arrears total_coupons total_paid evals idx hfuel hinv
    by_cases hlt : idx < Slice.len periods
    · unfold evaluate_income_bond_schedule_loop1
      rw [loop]
      dsimp only
      have hidx_lt : idx.val < periods.val.length := by
        have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          evaluate_income_bond_schedule_loop1.body periods initial_arrears arrears
            total_coupons total_paid evals idx ⦃ cf =>
              match cf with
              | done res => IncomeBondPost periods.val initial_arrears false res
              | cont (arr1, tc1, tp1, evals1, idx1) =>
                  idx1.val = idx.val + 1 ∧
                  IncomeBondInv periods.val initial_arrears false arr1 tc1 tp1 evals1.val idx1.val ⦄ := by
        unfold evaluate_income_bond_schedule_loop1.body
        simp only [hlt, ↓reduceIte]
        step as ⟨p, hp⟩
        have hp_eq : p = periods.val[idx.val]'hidx_lt := by simpa using hp
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok, IncomeBondPost]
        | some available_after_fixed =>
          step as ⟨o1, ho1⟩
          apply dist_bind_spec available_after_fixed p.discretionary_withholding o1 _ _ ho1
          intro distributable_income hdist_val
          let ip := if distributable_income ≤ p.scheduled_coupon then distributable_income else p.scheduled_coupon
          have hip_eq : (if distributable_income ≤ p.scheduled_coupon then ok distributable_income else ok p.scheduled_coupon) = ok ip := by
            dsimp only [ip]; split_ifs <;> rfl
          rw [hip_eq, bind_tc_ok]
          have hip_min : ip.val = min distributable_income.val p.scheduled_coupon.val := by
            dsimp only [ip]; split_ifs with hle <;> scalar_tac
          step as ⟨r, hr⟩
          cases r with
          | Err _ => simp only [WP.spec_ok, IncomeBondPost]
          | Ok senior_fixed_coverage =>
            step as ⟨o2, ho2⟩
            cases o2 with
            | none => simp only [WP.spec_ok, IncomeBondPost]
            | some overall_charges =>
              have hov_c : overall_charges.val = p.prior_fixed_charges.val + p.scheduled_coupon.val := by
                scalar_tac
              step as ⟨r1, hr1⟩
              cases r1 with
              | Err _ => simp only [WP.spec_ok, IncomeBondPost]
              | Ok overall_coverage =>
                step as ⟨o3, ho3⟩
                cases o3 with
                | none => simp only [WP.spec_ok, IncomeBondPost]
                | some next_total_coupons =>
                  have hntc : next_total_coupons.val = total_coupons.val + p.scheduled_coupon.val := by
                    scalar_tac
                  step as ⟨o4, ho4⟩
                  cases o4 with
                  | none => simp only [WP.spec_ok, IncomeBondPost]
                  | some next_total_paid =>
                    have hntp : next_total_paid.val = total_paid.val + ip.val := by scalar_tac
                    have hpush_len : evals.val.length < Usize.max := by
                      have := hinv.len_eq; scalar_tac
                    step as ⟨evals1, hevals1⟩
                    step as ⟨idx1, hidx1⟩
                    have hlen_old := hinv.len_eq
                    have hlen1 : evals1.val.length = idx.val + 1 := by
                      rw [hevals1, List.length_append, List.length_singleton, hlen_old]
                    have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
                    have hnew_rel : ∀ open_arr,
                        IncomeBondPeriodRel (periods.val[idx.val]'hidx_lt) open_arr false
                          { available_after_fixed,
                            distributable_income,
                            total_obligation := p.scheduled_coupon,
                            interest_paid := ip,
                            ending_arrears := 0#u128,
                            dividend_stopper_active := (0#u128 > 0#u128),
                            senior_fixed_coverage,
                            overall_coverage } := fun _ => by
                      rw [← hp_eq]
                      refine ⟨ho, hdist_val, rfl, hip_min, by simp [h0u], ?_, hr,
                        ⟨overall_charges, hov_c, hr1⟩⟩
                      simp only [decide_eq_true_eq, h0u]
                      constructor <;> intro h <;> scalar_tac
                    refine ⟨hidx1, ?_⟩
                    refine
                      { len_eq := by rw [hlen1, hidx1]
                        idx_le := by omega
                        coupons_eq := by
                          rw [hidx1, couponSum_take_succ _ idx.val hidx_lt, ← hinv.coupons_eq, hntc, hp_eq]
                        paid_eq := by
                          rw [hevals1, paidSum_append_singleton, ← hinv.paid_eq, hntp]
                        noncum_arr := fun _ => ⟨h0u, (hinv.noncum_arr rfl).2⟩
                        conserve := fun h => by contradiction
                        arr_prev := ⟨by omega, fun _ => by
                          have hsub : idx1.val - 1 = evals.val.length := by omega
                          simp only [hevals1]
                          rw [List.getElem_append_right (by omega)]
                          simp [hsub]⟩
                        periods_rel := fun k hk => by
                          have hk_lt : k < idx.val + 1 := by omega
                          by_cases hki : k < idx.val
                          · have hget_k : evals1.val[k]'hk = evals.val[k]'(by omega) := by
                              simp only [hevals1]
                              rw [List.getElem_append_left (by omega)]
                            rw [hget_k]
                            by_cases hk0 : k = 0
                            · simpa [hk0] using hinv.periods_rel k (by omega)
                            · have hget_prev : evals1.val[k - 1]'(by omega) =
                                  evals.val[k - 1]'(by omega) := by
                                simp only [hevals1]
                                rw [List.getElem_append_left (by omega)]
                              simpa [hk0, hget_prev] using hinv.periods_rel k (by omega)
                          · have hk_eq : k = idx.val := by omega
                            subst hk_eq
                            have hget_last : evals1.val[idx.val]'hk =
                                { available_after_fixed,
                                  distributable_income,
                                  total_obligation := p.scheduled_coupon,
                                  interest_paid := ip,
                                  ending_arrears := 0#u128,
                                  dividend_stopper_active := (0#u128 > 0#u128),
                                  senior_fixed_coverage,
                                  overall_coverage } := by
                              simp only [hevals1]
                              rw [List.getElem_append_right (by omega)]
                              simp [hinv.len_eq]
                            rw [hget_last]
                            exact hnew_rel _ }
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨arr1, tc1, tp1, evals1, idx1⟩
        exact ih periods initial_arrears arr1 tc1 tp1 evals1 idx1 (by omega) hcf_post.2
    · have hidx_eq : idx.val = periods.val.length := by
        have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
        have := hinv.idx_le
        scalar_tac
      exact ih periods initial_arrears arrears total_coupons total_paid evals idx (by omega) hinv

/-- Soundness specification for `evaluate_income_bond_schedule` on `.Ok` outcomes
    (returning `.Err _` is unconstrained). Binds per-period contractual payments,
    cumulative vs non-cumulative arrearage mechanics, dividend-stopper activation,
    and senior vs overall coverage classification (Graham and Dodd,
    *Security Analysis*, Ch. 16 and Ch. 18). -/
@[step]
theorem evaluate_income_bond_schedule_spec (periods : Slice KernelIncomeBondPeriod)
    (initial_arrears : Std.U128) :
    ∀ (cumulative : Bool),
    evaluate_income_bond_schedule periods initial_arrears cumulative ⦃ res =>
      IncomeBondPost periods.val initial_arrears cumulative res ⦄
  | true => by
    unfold evaluate_income_bond_schedule
    step as ⟨is_empty, hempty⟩
    by_cases he : is_empty = true
    · simp only [he, ↓reduceIte, WP.spec_ok, IncomeBondPost]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases htoo : Slice.len periods > MAX_INCOME_BOND_PERIODS
      · simp only [htoo, ↓reduceIte, WP.spec_ok, IncomeBondPost]
      · simp only [htoo, ↓reduceIte]
        have h0v : (0#usize : Std.Usize).val = 0 := by scalar_tac
        have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
        have hinv0 : IncomeBondInv periods.val initial_arrears true initial_arrears
            0#u128 0#u128 (alloc.vec.Vec.new KernelIncomeBondPeriodEval).val
            (0#usize : Std.Usize).val :=
          { len_eq := by simp [h0v]
            idx_le := by omega
            coupons_eq := by simp [h0v, h0u, couponSum]
            paid_eq := by simp [h0u, paidSum]
            noncum_arr := fun h => by contradiction
            conserve := fun _ => by omega
            arr_prev := ⟨fun _ => rfl, by omega⟩
            periods_rel := fun k hk => by simp at hk }
        exact evaluate_income_bond_loop0_aux periods.val.length periods initial_arrears
          initial_arrears 0#u128 0#u128 (alloc.vec.Vec.new KernelIncomeBondPeriodEval)
          0#usize (by omega) hinv0
  | false => by
    unfold evaluate_income_bond_schedule
    step as ⟨is_empty, hempty⟩
    by_cases he : is_empty = true
    · simp only [he, ↓reduceIte, WP.spec_ok, IncomeBondPost]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases htoo : Slice.len periods > MAX_INCOME_BOND_PERIODS
      · simp only [htoo, ↓reduceIte, WP.spec_ok, IncomeBondPost]
      · simp only [htoo, ↓reduceIte]
        have h0v : (0#usize : Std.Usize).val = 0 := by scalar_tac
        have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
        by_cases hnz : (initial_arrears != 0#u128) = true
        · simp only [hnz, ↓reduceIte, WP.spec_ok, IncomeBondPost]
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          have hinit0 : initial_arrears.val = 0 := by
            have h0 : initial_arrears = 0#u128 := by
              by_contra h
              apply hnz
              simp [bne_iff_ne, h]
            rw [h0]; exact h0u
          have hinv0 : IncomeBondInv periods.val initial_arrears false initial_arrears
              0#u128 0#u128 (alloc.vec.Vec.new KernelIncomeBondPeriodEval).val
              (0#usize : Std.Usize).val :=
            { len_eq := by simp [h0v]
              idx_le := by omega
              coupons_eq := by simp [h0v, h0u, couponSum]
              paid_eq := by simp [h0u, paidSum]
              noncum_arr := fun _ => ⟨hinit0, hinit0⟩
              conserve := fun h => by contradiction
              arr_prev := ⟨fun _ => rfl, by omega⟩
              periods_rel := fun k hk => by simp at hk }
          exact evaluate_income_bond_loop1_aux periods.val.length periods initial_arrears
            initial_arrears 0#u128 0#u128 (alloc.vec.Vec.new KernelIncomeBondPeriodEval)
            0#usize (by omega) hinv0

/-- **Cumulative Income-Bond Arrearage Conservation (Ch. 16 & Ch. 18)**:
    Under a cumulative income-bond indenture, opening arrears plus cumulative
    scheduled coupons always equal cumulative interest paid plus ending
    arrears, and `total_scheduled_coupons` equals the exact sum of period
    coupons. -/
theorem income_bond_arrearage_conservation (periods : Slice KernelIncomeBondPeriod)
    (initial_arrears : Std.U128) :
    evaluate_income_bond_schedule periods initial_arrears true ⦃ res =>
      match res with
      | .Ok sched =>
        sched.initial_arrears.val + sched.total_scheduled_coupons.val =
          sched.total_interest_paid.val + sched.final_arrears.val ∧
        sched.total_scheduled_coupons.val = couponSum periods.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok sched =>
    rcases hres with ⟨_, _, _, hcs, _, _, hcons, _, _⟩
    exact ⟨hcons rfl, hcs⟩

/-- **Non-Cumulative Lapse Law**:
    Under a non-cumulative indenture, unpaid coupons lapse every period:
    `final_arrears = 0`, every period ends with zero arrears and an inactive
    dividend stopper, and period interest paid never exceeds the period's
    scheduled coupon. -/
theorem income_bond_non_cumulative_zero_arrears (periods : Slice KernelIncomeBondPeriod)
    (initial_arrears : Std.U128) :
    evaluate_income_bond_schedule periods initial_arrears false ⦃ res =>
      match res with
      | .Ok sched =>
        sched.final_arrears.val = 0 ∧
        ∀ (k : Nat) (hk : k < sched.periods.val.length),
          sched.periods.val[k].ending_arrears.val = 0 ∧
          sched.periods.val[k].dividend_stopper_active = false ∧
          ∃ (hkp : k < periods.val.length),
            sched.periods.val[k].interest_paid.val ≤ (periods.val[k]'hkp).scheduled_coupon.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok sched =>
    rcases hres with ⟨hlen, _, _, _, _, _, _, hfin0, hrel⟩
    refine ⟨hfin0 rfl, fun k hk => ?_⟩
    rcases hrel k hk with ⟨_, _, hob, hip, harr, hstop, _, _⟩
    have harr0 : sched.periods.val[k].ending_arrears.val = 0 := by simpa using harr
    have hstop_false : sched.periods.val[k].dividend_stopper_active = false := by
      cases hst : sched.periods.val[k].dividend_stopper_active with
      | false => rfl
      | true =>
        have : 0 < sched.periods.val[k].ending_arrears.val := hstop.mp hst
        omega
    have hob_eq : sched.periods.val[k].total_obligation.val =
        (periods.val[k]'(by omega)).scheduled_coupon.val := by simpa using hob
    exact ⟨harr0, hstop_false, ⟨by omega, by omega⟩⟩

/-- **Dividend-Stopper Soundness**:
    In every period, `dividend_stopper_active` holds iff positive arrears remain
    at period end; moreover, under a cumulative indenture, any distributable
    income shortfall strictly below `total_obligation` activates the dividend
    stopper. -/
theorem income_bond_dividend_stopper_sound (periods : Slice KernelIncomeBondPeriod)
    (initial_arrears : Std.U128) (cumulative : Bool) :
    evaluate_income_bond_schedule periods initial_arrears cumulative ⦃ res =>
      match res with
      | .Ok sched =>
        ∀ (k : Nat) (hk : k < sched.periods.val.length),
          (sched.periods.val[k].dividend_stopper_active = true ↔
            0 < sched.periods.val[k].ending_arrears.val) ∧
          (cumulative = true →
            sched.periods.val[k].distributable_income.val <
              sched.periods.val[k].total_obligation.val →
            sched.periods.val[k].dividend_stopper_active = true)
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok sched =>
    rcases hres with ⟨_, _, _, _, _, _, _, _, hrel⟩
    intro k hk
    rcases hrel k hk with ⟨_, _, _, hip, harr, hstop, _, _⟩
    refine ⟨hstop, fun hcum hshort => ?_⟩
    apply hstop.mpr
    simp only [hcum, ↓reduceIte] at harr
    omega

/-- **Graham and Dodd Ch. 16 Overall-Basis Income-Bond Coverage Law (M-K-T 1930)**:
    Whenever a period exhibits positive prior fixed charges and non-negative
    earnings before charges, the overall-basis coverage multiple including the
    contingent income-bond coupon (`earnings / (prior_fixed + scheduled_coupon)`)
    never exceeds the senior fixed-charge coverage multiple
    (`earnings / prior_fixed`), eliminating the prior-deductions fallacy. -/
theorem income_bond_overall_coverage_never_exceeds_senior (periods : Slice KernelIncomeBondPeriod)
    (initial_arrears : Std.U128) (cumulative : Bool) :
    evaluate_income_bond_schedule periods initial_arrears cumulative ⦃ res =>
      match res with
      | .Ok sched =>
        ∀ (k : Nat) (hk : k < sched.periods.val.length) (es cs eo co : Std.U128),
          sched.periods.val[k].senior_fixed_coverage = .NonNegativeEarnings es cs →
          sched.periods.val[k].overall_coverage = .NonNegativeEarnings eo co →
          eo.val * cs.val ≤ es.val * co.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok sched =>
    rcases hres with ⟨_, _, _, _, _, _, _, _, hrel⟩
    intro k hk es cs eo co hsr hov
    rcases hrel k hk with ⟨_, _, _, _, _, _, hsr_m, ⟨ov_c, hov_eq, hov_m⟩⟩
    rw [hsr] at hsr_m
    rw [hov] at hov_m
    rcases hsr_m with ⟨_, _, hes_eq, hcs_eq⟩
    rcases hov_m with ⟨_, _, heo_eq, hco_eq⟩
    have he_eq : eo.val = es.val := by omega
    have hcs_le : cs.val ≤ co.val := by
      rw [hcs_eq, hco_eq, hov_eq]
      omega
    rw [he_eq]
    exact Nat.mul_le_mul_left es.val hcs_le

end SecurityAnalysis
