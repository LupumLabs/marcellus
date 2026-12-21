/-
  Machine-checked proofs of Ch. 32 inventory/contingency reserve smoothing,
  balance conservation, master distortion identity, earnings reconciliation,
  pure income-account self-cancellation, Wilson/Swift surplus-pipeline law,
  L1/L-infinity distortion bound, and peak-distortion attainment
  (Graham and Dodd, Security Analysis, Ch. 32, pp. 424-434).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.reserve_smoothing

namespace SecurityAnalysis

private theorem res_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem res_u128_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | some c => c.val = a.val + b.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

/-- Signed per-period earnings distortion:
    `loss_charged_to_reserve + income_release - income_provision`. -/
def reservePeriodDistortion (p : KernelReservePeriod) : Int :=
  (p.loss_charged_to_reserve.val : Int) + (p.income_release.val : Int) -
    (p.income_provision.val : Int)

/-- Exact integer sum of a signed field across reserve periods. -/
def reserveIntSum (f : KernelReservePeriod → Int) : List KernelReservePeriod → Int
  | [] => 0
  | p :: ps => f p + reserveIntSum f ps

/-- Exact natural-number sum of a `u128` field across reserve periods. -/
def reserveNatSum (f : KernelReservePeriod → ℕ) : List KernelReservePeriod → ℕ
  | [] => 0
  | p :: ps => f p + reserveNatSum f ps

private theorem reserveIntSum_take_succ (f : KernelReservePeriod → Int)
    (l : List KernelReservePeriod) (k : ℕ) (hk : k < l.length) :
    reserveIntSum f (l.take (k + 1)) = reserveIntSum f (l.take k) + f l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [reserveIntSum]
  | cons x xs ih => simp [reserveIntSum, ih]; omega

private theorem reserveNatSum_take_succ (f : KernelReservePeriod → ℕ)
    (l : List KernelReservePeriod) (k : ℕ) (hk : k < l.length) :
    reserveNatSum f (l.take (k + 1)) = reserveNatSum f (l.take k) + f l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [reserveNatSum]
  | cons x xs ih => simp [reserveNatSum, ih]; omega

private theorem natAbs_reserveIntSum_le (f : KernelReservePeriod → Int) (M : ℕ) :
    ∀ (l : List KernelReservePeriod),
      (∀ (k : ℕ) (hk : k < l.length), Int.natAbs (f l[k]) ≤ M) →
      Int.natAbs (reserveIntSum f l) ≤ l.length * M
  | [], _ => by simp [reserveIntSum]
  | x :: xs, hbound => by
    have hx : Int.natAbs (f x) ≤ M := hbound 0 (by simp)
    have hxs : Int.natAbs (reserveIntSum f xs) ≤ xs.length * M :=
      natAbs_reserveIntSum_le f M xs (fun k hk => hbound (k + 1) (by simp; omega))
    simp only [reserveIntSum, List.length_cons]
    have htri : Int.natAbs (f x + reserveIntSum f xs) ≤
        Int.natAbs (f x) + Int.natAbs (reserveIntSum f xs) :=
      Int.natAbs_add_le _ _
    have hmul : (xs.length + 1) * M = M + xs.length * M := by ring
    omega

private theorem eval_reserve_period_spec
    (current_reserve : Std.U128) (period : KernelReservePeriod) (idx : Std.Usize) :
    eval_reserve_period current_reserve period idx ⦃ res =>
      match res with
      | .Ok ev =>
        ev.opening_reserve = current_reserve ∧
        (ev.ending_reserve.val : Int) =
          (current_reserve.val : Int) + (period.income_provision.val : Int) +
            (period.surplus_appropriation.val : Int) -
            (period.loss_charged_to_reserve.val : Int) -
            (period.income_release.val : Int) -
            (period.surplus_release.val : Int) ∧
        ev.earnings_distortion.val = reservePeriodDistortion period ∧
        ev.true_economic_earnings.val =
          period.reported_earnings.val - ev.earnings_distortion.val
      | .Err _ => True ⦄ := by
  unfold eval_reserve_period
  have hz256 : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by simp [u256Val]
  apply res_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := 0#u128 } current_reserve)
  intro o ho; cases o with | none => simp only [WP.spec_ok] | some inflow_0 =>
  dsimp only at ho ⊢
  apply res_bind_wp (add_u256_u128_spec inflow_0 period.income_provision)
  intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some inflow_1 =>
  dsimp only at ho1 ⊢
  apply res_bind_wp (add_u256_u128_spec inflow_1 period.surplus_appropriation)
  intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some inflow =>
  dsimp only at ho2 ⊢
  have hinflow : u256Val inflow =
      current_reserve.val + period.income_provision.val + period.surplus_appropriation.val := by
    rw [ho2, ho1, ho, hz256]; omega
  clear ho ho1 ho2 inflow_0 inflow_1
  apply res_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := 0#u128 } period.loss_charged_to_reserve)
  intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some outflow_0 =>
  dsimp only at ho3 ⊢
  apply res_bind_wp (add_u256_u128_spec outflow_0 period.income_release)
  intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some outflow_1 =>
  dsimp only at ho4 ⊢
  apply res_bind_wp (add_u256_u128_spec outflow_1 period.surplus_release)
  intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok] | some outflow =>
  dsimp only at ho5 ⊢
  have houtflow : u256Val outflow =
      period.loss_charged_to_reserve.val + period.income_release.val +
        period.surplus_release.val := by
    rw [ho5, ho4, ho3, hz256]; omega
  clear ho4 ho5 outflow_1
  apply res_bind_wp (cmp_u256_spec inflow outflow)
  intro ro hro
  have hb : (match ro with
      | RatioOrdering.Less => ok true
      | RatioOrdering.Equal => ok false
      | RatioOrdering.Greater => ok false) ⦃ b =>
        b = false → u256Val outflow ≤ u256Val inflow ⦄ := by
    cases ro with
    | Less => simp only [WP.spec_ok, Bool.true_eq_false, IsEmpty.forall_iff]
    | Equal =>
      simp only [WP.spec_ok]
      intro _; have := hro.2.1.mp rfl; unfold u256Val; omega
    | Greater =>
      simp only [WP.spec_ok]
      intro _; have := hro.2.2.mp rfl; unfold u256Val; omega
  apply res_bind_wp hb
  intro b hbf
  clear hro hb ro
  by_cases hb_true : b = true
  · rw [if_pos hb_true]; simp only [WP.spec_ok]
  · rw [if_neg hb_true]
    have hbf' : b = false := by cases b <;> simp_all
    have hle_io : u256Val outflow ≤ u256Val inflow := hbf hbf'
    clear hb_true hbf hbf' b
    apply res_bind_wp (sub_u256_to_u128_spec inflow outflow)
    intro o6 ho6; cases o6 with | none => simp only [WP.spec_ok] | some ending_reserve =>
    dsimp only at ho6 ⊢
    have hend_eq : (ending_reserve.val : Int) =
        (current_reserve.val : Int) + (period.income_provision.val : Int) +
          (period.surplus_appropriation.val : Int) -
          (period.loss_charged_to_reserve.val : Int) -
          (period.income_release.val : Int) -
          (period.surplus_release.val : Int) := by
      have hsub : ending_reserve.val + u256Val outflow = u256Val inflow := ho6
      omega
    clear ho6 hle_io hinflow houtflow inflow outflow
    apply res_bind_wp (add_u256_u128_spec outflow_0 period.income_release)
    intro o7 ho7; cases o7 with | none => simp only [WP.spec_ok] | some d_pos =>
    dsimp only at ho7 ⊢
    apply res_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := 0#u128 } period.income_provision)
    intro o8 ho8; cases o8 with | none => simp only [WP.spec_ok] | some d_neg =>
    dsimp only at ho8 ⊢
    apply res_bind_wp (acc_to_i128_spec { pos := d_pos, neg := d_neg })
    intro o9 ho9; cases o9 with | none => simp only [WP.spec_ok] | some earnings_distortion =>
    dsimp only at ho9 ⊢
    have hdist_eq : earnings_distortion.val = reservePeriodDistortion period := by
      have hdp : u256Val d_pos = period.loss_charged_to_reserve.val + period.income_release.val := by
        rw [ho7, ho3, hz256]; omega
      have hdn : u256Val d_neg = period.income_provision.val := by rw [ho8, hz256]; omega
      simp only [accVal, reservePeriodDistortion] at ho9 ⊢
      omega
    clear ho3 ho7 ho8 ho9 d_pos d_neg outflow_0
    apply res_bind_wp (acc_add_i128_spec SignedAcc256.ZERO period.reported_earnings)
    intro o10 ho10; cases o10 with | none => simp only [WP.spec_ok] | some t_acc_0 =>
    dsimp only at ho10 ⊢
    have ht0 : accVal t_acc_0 = period.reported_earnings.val := by
      rw [ho10, accVal_zero]; omega
    clear ho10
    apply res_bind_wp (add_u256_u128_spec t_acc_0.pos period.income_provision)
    intro o11 ho11; cases o11 with | none => simp only [WP.spec_ok] | some t_pos =>
    dsimp only at ho11 ⊢
    apply res_bind_wp (add_u256_u128_spec t_acc_0.neg period.loss_charged_to_reserve)
    intro o12 ho12; cases o12 with | none => simp only [WP.spec_ok] | some t_neg_0 =>
    dsimp only at ho12 ⊢
    apply res_bind_wp (add_u256_u128_spec t_neg_0 period.income_release)
    intro o13 ho13; cases o13 with | none => simp only [WP.spec_ok] | some t_neg =>
    dsimp only at ho13 ⊢
    apply res_bind_wp (acc_to_i128_spec { pos := t_pos, neg := t_neg })
    intro o14 ho14; cases o14 with | none => simp only [WP.spec_ok] | some true_economic_earnings =>
    dsimp only at ho14 ⊢
    simp only [WP.spec_ok]
    have htrue_eq : true_economic_earnings.val =
        period.reported_earnings.val - earnings_distortion.val := by
      simp only [accVal] at ht0 ho14
      simp only [reservePeriodDistortion] at hdist_eq
      omega
    exact ⟨trivial, hend_eq, hdist_eq, htrue_eq⟩

private structure ReserveLoopInv (opening_reserve : Std.U128)
    (periods : List KernelReservePeriod)
    (state : ReserveLoopState)
    (evals : List KernelReservePeriodEval)
    (idx : ℕ) : Prop where
  idx_le : idx ≤ periods.length
  evals_len : evals.length = idx
  balance_eq :
    (state.current_reserve.val : Int) =
      (opening_reserve.val : Int) +
        (state.total_income_provisions.val : Int) +
        (state.total_surplus_appropriations.val : Int) -
        (state.total_losses_charged_to_reserve.val : Int) -
        (state.total_income_releases.val : Int) -
        (state.total_surplus_releases.val : Int)
  reported_eq : accVal state.reported_acc =
    reserveIntSum (fun p => p.reported_earnings.val) (periods.take idx)
  true_eq : accVal state.true_acc =
    reserveIntSum (fun p => p.reported_earnings.val - reservePeriodDistortion p) (periods.take idx)
  distortion_eq : accVal state.distortion_acc =
    reserveIntSum reservePeriodDistortion (periods.take idx)
  reconcile_acc : accVal state.reported_acc - accVal state.true_acc = accVal state.distortion_acc
  master_acc :
    accVal state.distortion_acc =
      ((state.total_losses_charged_to_reserve.val : Int) +
        (state.total_income_releases.val : Int)) -
      (state.total_income_provisions.val : Int)
  prov_eq : state.total_income_provisions.val =
    reserveNatSum (fun p => p.income_provision.val) (periods.take idx)
  appr_eq : state.total_surplus_appropriations.val =
    reserveNatSum (fun p => p.surplus_appropriation.val) (periods.take idx)
  loss_eq : state.total_losses_charged_to_reserve.val =
    reserveNatSum (fun p => p.loss_charged_to_reserve.val) (periods.take idx)
  inc_rel_eq : state.total_income_releases.val =
    reserveNatSum (fun p => p.income_release.val) (periods.take idx)
  sur_rel_eq : state.total_surplus_releases.val =
    reserveNatSum (fun p => p.surplus_release.val) (periods.take idx)
  max_ge : ∀ (k : ℕ) (hk : k < idx),
    Int.natAbs (reservePeriodDistortion (periods[k]'(by omega))) ≤
      state.max_abs_period_distortion.val
  max_attained :
    (idx = 0 → state.max_abs_period_distortion.val = 0 ∧
      state.max_abs_period_distortion_index.val = 0) ∧
    (0 < idx → ∃ (hk : state.max_abs_period_distortion_index.val < idx),
      Int.natAbs (reservePeriodDistortion
        (periods[state.max_abs_period_distortion_index.val]'(by omega))) =
        state.max_abs_period_distortion.val)
  evals_match : ∀ (k : ℕ) (hk : k < idx),
    let ev := evals[k]'(by omega)
    let p := periods[k]'(by omega)
    (ev.ending_reserve.val : Int) =
      (ev.opening_reserve.val : Int) + (p.income_provision.val : Int) +
        (p.surplus_appropriation.val : Int) -
        (p.loss_charged_to_reserve.val : Int) -
        (p.income_release.val : Int) -
        (p.surplus_release.val : Int) ∧
    ev.earnings_distortion.val = reservePeriodDistortion p ∧
    ev.true_economic_earnings.val = p.reported_earnings.val - ev.earnings_distortion.val
  evals_first : ∀ (hpos : 0 < idx),
    (evals[0]'(by omega)).opening_reserve = opening_reserve
  evals_chain : ∀ (k : ℕ) (hk : k + 1 < idx),
    (evals[k + 1]'(by omega)).opening_reserve = (evals[k]'(by omega)).ending_reserve
  evals_last : ∀ (hpos : 0 < idx),
    (evals[idx - 1]'(by omega)).ending_reserve = state.current_reserve

private theorem step_reserve_evals_pres
    (opening_reserve : Std.U128)
    (periods : List KernelReservePeriod)
    (state : ReserveLoopState)
    (evals : List KernelReservePeriodEval)
    (idx : ℕ)
    (ev : KernelReservePeriodEval)
    (hinv : ReserveLoopInv opening_reserve periods state evals idx)
    (hlt : idx < periods.length)
    (hev_open : ev.opening_reserve = state.current_reserve)
    (hev_end : (ev.ending_reserve.val : Int) =
      (state.current_reserve.val : Int) +
        ((periods[idx]'hlt).income_provision.val : Int) +
        ((periods[idx]'hlt).surplus_appropriation.val : Int) -
        ((periods[idx]'hlt).loss_charged_to_reserve.val : Int) -
        ((periods[idx]'hlt).income_release.val : Int) -
        ((periods[idx]'hlt).surplus_release.val : Int))
    (hev_dist : ev.earnings_distortion.val = reservePeriodDistortion (periods[idx]'hlt))
    (hev_true : ev.true_economic_earnings.val =
      (periods[idx]'hlt).reported_earnings.val - ev.earnings_distortion.val) :
    (evals ++ [ev]).length = idx + 1 ∧
    (∀ (k : ℕ) (hk : k < idx + 1),
      let e := (evals ++ [ev])[k]'(by have := hinv.evals_len; simp; omega)
      let p := periods[k]'(by omega)
      (e.ending_reserve.val : Int) =
        (e.opening_reserve.val : Int) + (p.income_provision.val : Int) +
          (p.surplus_appropriation.val : Int) -
          (p.loss_charged_to_reserve.val : Int) -
          (p.income_release.val : Int) -
          (p.surplus_release.val : Int) ∧
      e.earnings_distortion.val = reservePeriodDistortion p ∧
      e.true_economic_earnings.val = p.reported_earnings.val - e.earnings_distortion.val) ∧
    (∀ (_ : 0 < idx + 1),
      ((evals ++ [ev])[0]'(by simp)).opening_reserve =
        opening_reserve) ∧
    (∀ (k : ℕ) (hk : k + 1 < idx + 1),
      ((evals ++ [ev])[k + 1]'(by have := hinv.evals_len; simp; omega)).opening_reserve =
        ((evals ++ [ev])[k]'(by have := hinv.evals_len; simp; omega)).ending_reserve) ∧
    (∀ (_ : 0 < idx + 1),
      ((evals ++ [ev])[idx + 1 - 1]'(by have := hinv.evals_len; simp; omega)).ending_reserve =
        ev.ending_reserve) := by
  have hlen : evals.length = idx := hinv.evals_len
  refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hki : k < idx
    · have hget : (evals ++ [ev])[k]'(by simp [hlen]; omega) = evals[k]'(by omega) :=
        List.getElem_append_left (by omega)
      simpa [hget] using hinv.evals_match k hki
    · have hkeq : k = idx := by omega
      subst k
      have hget : (evals ++ [ev])[idx]'(by simp [hlen]) = ev := by
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      simpa [hget, hev_open] using And.intro hev_end (And.intro hev_dist hev_true)
  · intro _
    by_cases hiz : idx = 0
    · have hget : (evals ++ [ev])[0]'(by simp [hlen]) = ev := by
        rw [List.getElem_append_right (by omega)]
        simp [hlen, hiz]
      have hcr : state.current_reserve = opening_reserve := by
        have hb0 := hinv.balance_eq
        have hp0 := hinv.prov_eq
        have ha0 := hinv.appr_eq
        have hl0 := hinv.loss_eq
        have hir0 := hinv.inc_rel_eq
        have hsr0 := hinv.sur_rel_eq
        simp [hiz, reserveNatSum] at hp0 ha0 hl0 hir0 hsr0
        apply UScalar.eq_of_val_eq
        omega
      rw [hget, hev_open, hcr]
    · have hget : (evals ++ [ev])[0]'(by simp [hlen]) = evals[0]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [hget]
      exact hinv.evals_first (by omega)
  · intro k hk
    by_cases hki : k + 1 < idx
    · have h1 : (evals ++ [ev])[k + 1]'(by simp [hlen]; omega) = evals[k + 1]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : (evals ++ [ev])[k]'(by simp [hlen]; omega) = evals[k]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [h1, h2]
      exact hinv.evals_chain k hki
    · have hkeq : k + 1 = idx := by omega
      have h1 : (evals ++ [ev])[k + 1]'(by simp [hlen]; omega) = ev := by
        rw [List.getElem_append_right (by omega)]
        simp [hlen, hkeq]
      have h2 : (evals ++ [ev])[k]'(by simp [hlen]; omega) = evals[k]'(by omega) :=
        List.getElem_append_left (by omega)
      have hlast := hinv.evals_last (by omega)
      have hkm : idx - 1 = k := by omega
      rw [h1, h2, hev_open, ← hlast]
      congr 1
      have : evals[idx - 1]'(by omega) = evals[k]'(by omega) := by
        simp only [hkm]
      exact this
  · intro _
    have hget : (evals ++ [ev])[idx + 1 - 1]'(by simp [hlen]) = ev := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    rw [hget]

private theorem step_reserve_state_spec
    (opening_reserve : Std.U128)
    (periods : List KernelReservePeriod)
    (state : ReserveLoopState)
    (evals : List KernelReservePeriodEval)
    (idx : Std.Usize)
    (hinv : ReserveLoopInv opening_reserve periods state evals idx.val)
    (hlt : idx.val < periods.length) :
    step_reserve_state state (periods[idx.val]'hlt) idx ⦃ res =>
      match res with
      | .Ok (next_state, ev) =>
        ReserveLoopInv opening_reserve periods next_state (evals ++ [ev]) (idx.val + 1)
      | .Err _ => True ⦄ := by
  unfold step_reserve_state
  set period := periods[idx.val]'hlt
  apply res_bind_wp (eval_reserve_period_spec state.current_reserve period idx)
  intro r hr
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, WP.spec_ok]
  | Ok ev =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rcases hr with ⟨hev_open, hev_end, hev_dist, hev_true⟩
    apply res_bind_wp (acc_add_i128_spec state.reported_acc period.reported_earnings)
    intro o ho; cases o with | none => simp only [WP.spec_ok] | some reported_acc =>
    dsimp only at ho ⊢
    apply res_bind_wp (acc_add_i128_spec state.true_acc ev.true_economic_earnings)
    intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok] | some true_acc =>
    dsimp only at ho1 ⊢
    apply res_bind_wp (acc_add_i128_spec state.distortion_acc ev.earnings_distortion)
    intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some distortion_acc =>
    dsimp only at ho2 ⊢
    apply res_bind_wp (res_u128_checked_add_wp state.total_income_provisions period.income_provision)
    intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some total_income_provisions =>
    dsimp only at ho3 ⊢
    apply res_bind_wp (res_u128_checked_add_wp state.total_surplus_appropriations period.surplus_appropriation)
    intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok] | some total_surplus_appropriations =>
    dsimp only at ho4 ⊢
    apply res_bind_wp (res_u128_checked_add_wp state.total_losses_charged_to_reserve period.loss_charged_to_reserve)
    intro o5 ho5; cases o5 with | none => simp only [WP.spec_ok] | some total_losses_charged_to_reserve =>
    dsimp only at ho5 ⊢
    apply res_bind_wp (res_u128_checked_add_wp state.total_income_releases period.income_release)
    intro o6 ho6; cases o6 with | none => simp only [WP.spec_ok] | some total_income_releases =>
    dsimp only at ho6 ⊢
    apply res_bind_wp (res_u128_checked_add_wp state.total_surplus_releases period.surplus_release)
    intro o7 ho7; cases o7 with | none => simp only [WP.spec_ok] | some total_surplus_releases =>
    dsimp only at ho7 ⊢
    apply res_bind_wp (abs_i128_to_u128_spec ev.earnings_distortion)
    intro abs_dist habs
    have habs_eq : abs_dist.val = Int.natAbs (reservePeriodDistortion period) := by
      rw [← hev_dist]; exact habs
    rcases step_reserve_evals_pres opening_reserve periods state evals idx.val ev hinv hlt
        hev_open hev_end hev_dist hev_true with
      ⟨hlen_next, hevals_match_next, hevals_first_next, hevals_chain_next, hevals_last_next⟩
    have hbal_next :
        (ev.ending_reserve.val : Int) =
          (opening_reserve.val : Int) +
            (total_income_provisions.val : Int) +
            (total_surplus_appropriations.val : Int) -
            (total_losses_charged_to_reserve.val : Int) -
            (total_income_releases.val : Int) -
            (total_surplus_releases.val : Int) := by
      have hprev := hinv.balance_eq
      rw [ho3, ho4, ho5, ho6, ho7]
      push_cast
      linarith
    have hrep_next : accVal reported_acc =
        reserveIntSum (fun p => p.reported_earnings.val) (periods.take (idx.val + 1)) := by
      rw [ho, hinv.reported_eq, reserveIntSum_take_succ _ periods idx.val hlt]
    have htrue_next : accVal true_acc =
        reserveIntSum (fun p => p.reported_earnings.val - reservePeriodDistortion p)
          (periods.take (idx.val + 1)) := by
      rw [ho1, hinv.true_eq, reserveIntSum_take_succ _ periods idx.val hlt,
        hev_true, hev_dist]
    have hdist_next : accVal distortion_acc =
        reserveIntSum reservePeriodDistortion (periods.take (idx.val + 1)) := by
      rw [ho2, hinv.distortion_eq, reserveIntSum_take_succ _ periods idx.val hlt, hev_dist]
    have hrec_next : accVal reported_acc - accVal true_acc = accVal distortion_acc := by
      have hprev := hinv.reconcile_acc
      rw [ho, ho1, ho2, hev_true]
      linarith
    have hmast_next :
        accVal distortion_acc =
          ((total_losses_charged_to_reserve.val : Int) +
            (total_income_releases.val : Int)) -
          (total_income_provisions.val : Int) := by
      have hprev := hinv.master_acc
      rw [ho2, hev_dist, ho3, ho5, ho6]
      simp only [reservePeriodDistortion]
      push_cast
      linarith
    have hprov_next : total_income_provisions.val =
        reserveNatSum (fun p => p.income_provision.val) (periods.take (idx.val + 1)) := by
      rw [ho3, hinv.prov_eq, reserveNatSum_take_succ _ periods idx.val hlt]
    have happr_next : total_surplus_appropriations.val =
        reserveNatSum (fun p => p.surplus_appropriation.val) (periods.take (idx.val + 1)) := by
      rw [ho4, hinv.appr_eq, reserveNatSum_take_succ _ periods idx.val hlt]
    have hloss_next : total_losses_charged_to_reserve.val =
        reserveNatSum (fun p => p.loss_charged_to_reserve.val) (periods.take (idx.val + 1)) := by
      rw [ho5, hinv.loss_eq, reserveNatSum_take_succ _ periods idx.val hlt]
    have hincrel_next : total_income_releases.val =
        reserveNatSum (fun p => p.income_release.val) (periods.take (idx.val + 1)) := by
      rw [ho6, hinv.inc_rel_eq, reserveNatSum_take_succ _ periods idx.val hlt]
    have hsurrel_next : total_surplus_releases.val =
        reserveNatSum (fun p => p.surplus_release.val) (periods.take (idx.val + 1)) := by
      rw [ho7, hinv.sur_rel_eq, reserveNatSum_take_succ _ periods idx.val hlt]
    have hidx_le_next : idx.val + 1 ≤ periods.length := hlt
    by_cases hidx0 : idx = 0#usize
    · rw [if_pos hidx0]; simp only [WP.spec_ok]
      have hidx0_val : idx.val = 0 := by rw [hidx0]; rfl
      refine ⟨hidx_le_next, hlen_next, hbal_next, hrep_next, htrue_next, hdist_next,
        hrec_next, hmast_next, hprov_next, happr_next, hloss_next, hincrel_next,
        hsurrel_next, ?_, ?_, hevals_match_next, hevals_first_next,
        hevals_chain_next, hevals_last_next⟩
      · intro k hk
        have hkeq : k = idx.val := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (by rw [hidx0_val]; exact Nat.zero_le k)
        subst k; exact le_of_eq habs_eq.symm
      · exact ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨Nat.lt_succ_self _, habs_eq.symm⟩⟩
    · rw [if_neg hidx0]
      have hidx_pos : 0 < idx.val := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hidx0 (UScalar.eq_of_val_eq hz)
      by_cases hgt : abs_dist > state.max_abs_period_distortion
      · rw [if_pos hgt]; simp only [WP.spec_ok]
        have hgt_val : state.max_abs_period_distortion.val < abs_dist.val := by
          simpa [UScalar.lt_equiv] using hgt
        refine ⟨hidx_le_next, hlen_next, hbal_next, hrep_next, htrue_next, hdist_next,
          hrec_next, hmast_next, hprov_next, happr_next, hloss_next, hincrel_next,
          hsurrel_next, ?_, ?_, hevals_match_next, hevals_first_next,
          hevals_chain_next, hevals_last_next⟩
        · intro k hk
          by_cases hki : k < idx.val
          · exact le_trans (hinv.max_ge k hki) (le_of_lt hgt_val)
          · have hkeq : k = idx.val := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.le_of_not_lt hki)
            subst k; exact le_of_eq habs_eq.symm
        · exact ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨Nat.lt_succ_self _, habs_eq.symm⟩⟩
      · rw [if_neg hgt]; simp only [WP.spec_ok]
        have hle_val : abs_dist.val ≤ state.max_abs_period_distortion.val := by
          apply Nat.le_of_not_lt
          intro hlt'
          exact hgt (by simpa [UScalar.lt_equiv] using hlt')
        refine ⟨hidx_le_next, hlen_next, hbal_next, hrep_next, htrue_next, hdist_next,
          hrec_next, hmast_next, hprov_next, happr_next, hloss_next, hincrel_next,
          hsurrel_next, ?_, ?_, hevals_match_next, hevals_first_next,
          hevals_chain_next, hevals_last_next⟩
        · intro k hk
          by_cases hki : k < idx.val
          · exact hinv.max_ge k hki
          · have hkeq : k = idx.val := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.le_of_not_lt hki)
            subst k; rw [← habs_eq]; exact hle_val
        · refine ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ => ?_⟩
          rcases hinv.max_attained.2 hidx_pos with ⟨hk_prev, heq_prev⟩
          exact ⟨Nat.lt_succ_of_lt hk_prev, heq_prev⟩

private theorem accumulate_reserve_periods_loop_spec :
    ∀ (rem : ℕ) (opening_reserve : Std.U128)
      (periods : Slice KernelReservePeriod)
      (state : ReserveLoopState)
      (evals : alloc.vec.Vec KernelReservePeriodEval)
      (idx : Std.Usize),
      periods.val.length ≤ 256 →
      rem = periods.val.length - idx.val →
      ReserveLoopInv opening_reserve periods.val state evals.val idx.val →
      accumulate_reserve_periods_loop periods state evals idx ⦃ res =>
        match res with
        | .Ok (final_state, final_evals) =>
          ReserveLoopInv opening_reserve periods.val final_state final_evals.val periods.val.length
        | .Err _ => True ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro opening_reserve periods state evals idx _ hrem hinv
    have hidx_eq : idx.val = periods.val.length := by have := hinv.idx_le; omega
    unfold accumulate_reserve_periods_loop
    rw [loop]
    have hbody :
        accumulate_reserve_periods_loop.body periods state evals idx ⦃ cf =>
          cf = done (core.result.Result.Ok (state, evals)) ⦄ := by
      unfold accumulate_reserve_periods_loop.body
      have hnotlt : ¬ (idx < Slice.len periods) := by
        intro hlt
        have : idx.val < periods.val.length := by simpa [UScalar.lt_equiv, Slice.len] using hlt
        omega
      rw [if_neg hnotlt]; simp only [WP.spec_ok]
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq, hcf_prop]
    simp only [WP.spec_ok]
    simpa [hidx_eq] using hinv
  | succ rem' ih =>
    intro opening_reserve periods state evals idx hbound hrem hinv
    have hlt : idx.val < periods.val.length := by have := hinv.idx_le; omega
    unfold accumulate_reserve_periods_loop
    rw [loop]
    have hbody :
        accumulate_reserve_periods_loop.body periods state evals idx ⦃ cf =>
          match cf with
          | cont (next_state, next_evals, next_idx) =>
            next_idx.val = idx.val + 1 ∧
            ReserveLoopInv opening_reserve periods.val next_state next_evals.val next_idx.val
          | done res =>
            match res with
            | .Ok (final_state, final_evals) =>
              ReserveLoopInv opening_reserve periods.val final_state final_evals.val periods.val.length
            | .Err _ => True ⦄ := by
      unfold accumulate_reserve_periods_loop.body
      have hlt_u : idx < Slice.len periods := by
        simpa [UScalar.lt_equiv, Slice.len] using hlt
      rw [if_pos hlt_u]
      apply res_bind_wp (Slice.index_usize_spec periods idx (by scalar_tac))
      intro krp hkrp
      have hkrp' : krp = periods.val[idx.val]'hlt := by simpa using hkrp
      rw [hkrp']
      apply res_bind_wp (step_reserve_state_spec opening_reserve periods.val state evals.val idx hinv hlt)
      intro r hr
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok pair =>
        rcases pair with ⟨next_state, ev⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have hvec_bound : evals.val.length < Usize.max := by
          have := hinv.evals_len
          scalar_tac
        apply res_bind_wp (alloc.vec.Vec.push_spec evals ev hvec_bound)
        intro evals1 hevals1
        have hlen_max : periods.val.length ≤ Usize.max := periods.property
        apply res_bind_wp (Std.Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
        intro idx1 hidx1
        simp only [WP.spec_ok]
        have h1u : (1#usize : Std.Usize).val = 1 := by scalar_tac
        have hidx1' : idx1.val = idx.val + 1 := by omega
        exact ⟨hidx1', by simpa [hevals1, hidx1'] using hr⟩
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq]
    cases cf with
    | done res =>
      simp only [WP.spec_ok]
      exact hcf_prop
    | cont next =>
      rcases next with ⟨next_state, next_evals, next_idx⟩
      rcases hcf_prop with ⟨hidx_step, hinv_next⟩
      dsimp only
      exact ih opening_reserve periods next_state next_evals next_idx hbound (by omega) hinv_next

/-- Complete postcondition for `evaluate_reserve_smoothing` on `.Ok` outcomes. -/
structure ReserveSmoothingOk (opening_reserve : Std.U128)
    (periods : List KernelReservePeriod) (out : KernelReserveSmoothingAudit) : Prop where
  len_pos : 0 < periods.length
  len_le : periods.length ≤ 256
  count_eq : out.period_count.val = periods.length
  opening_eq : out.opening_reserve = opening_reserve
  periods_len : out.periods.val.length = periods.length
  balance_eq :
    (out.ending_reserve.val : Int) =
      (opening_reserve.val : Int) +
        (out.total_income_provisions.val : Int) +
        (out.total_surplus_appropriations.val : Int) -
        (out.total_losses_charged_to_reserve.val : Int) -
        (out.total_income_releases.val : Int) -
        (out.total_surplus_releases.val : Int)
  net_change_eq :
    out.net_reserve_change.val = (out.ending_reserve.val : Int) - (opening_reserve.val : Int)
  reported_eq : out.total_reported_earnings.val =
    reserveIntSum (fun p => p.reported_earnings.val) periods
  true_eq : out.total_true_economic_earnings.val =
    reserveIntSum (fun p => p.reported_earnings.val - reservePeriodDistortion p) periods
  distortion_eq : out.cumulative_earnings_distortion.val =
    reserveIntSum reservePeriodDistortion periods
  reconcile_eq :
    out.total_reported_earnings.val - out.total_true_economic_earnings.val =
      out.cumulative_earnings_distortion.val
  master_eq :
    out.cumulative_earnings_distortion.val =
      ((out.total_losses_charged_to_reserve.val : Int) +
        (out.total_income_releases.val : Int)) -
      (out.total_income_provisions.val : Int)
  prov_eq : out.total_income_provisions.val =
    reserveNatSum (fun p => p.income_provision.val) periods
  appr_eq : out.total_surplus_appropriations.val =
    reserveNatSum (fun p => p.surplus_appropriation.val) periods
  loss_eq : out.total_losses_charged_to_reserve.val =
    reserveNatSum (fun p => p.loss_charged_to_reserve.val) periods
  inc_rel_eq : out.total_income_releases.val =
    reserveNatSum (fun p => p.income_release.val) periods
  sur_rel_eq : out.total_surplus_releases.val =
    reserveNatSum (fun p => p.surplus_release.val) periods
  pipeline_eq : out.net_surplus_pipeline.val =
    (out.total_surplus_appropriations.val : Int) - (out.total_surplus_releases.val : Int)
  max_ge : ∀ (k : ℕ) (hk : k < periods.length),
    Int.natAbs (reservePeriodDistortion (periods[k]'hk)) ≤
      out.max_abs_period_distortion.val
  max_attained :
    ∃ (hk : out.max_abs_period_distortion_index.val < periods.length),
      Int.natAbs (reservePeriodDistortion
        (periods[out.max_abs_period_distortion_index.val]'hk)) =
        out.max_abs_period_distortion.val
  evals_match : ∀ (k : ℕ) (hk : k < periods.length),
    let ev := out.periods.val[k]'(by omega)
    let p := periods[k]'hk
    (ev.ending_reserve.val : Int) =
      (ev.opening_reserve.val : Int) + (p.income_provision.val : Int) +
        (p.surplus_appropriation.val : Int) -
        (p.loss_charged_to_reserve.val : Int) -
        (p.income_release.val : Int) -
        (p.surplus_release.val : Int) ∧
    ev.earnings_distortion.val = reservePeriodDistortion p ∧
    ev.true_economic_earnings.val = p.reported_earnings.val - ev.earnings_distortion.val
  evals_first : ∀ (_ : 0 < periods.length),
    (out.periods.val[0]'(by omega)).opening_reserve = opening_reserve
  evals_chain : ∀ (k : ℕ) (hk : k + 1 < periods.length),
    (out.periods.val[k + 1]'(by omega)).opening_reserve =
      (out.periods.val[k]'(by omega)).ending_reserve
  evals_last : ∀ (_ : 0 < periods.length),
    (out.periods.val[periods.length - 1]'(by omega)).ending_reserve = out.ending_reserve

/-- Postcondition for `evaluate_reserve_smoothing` on `.Ok` outcomes. -/
def ReserveSmoothingPost (opening_reserve : Std.U128)
    (periods : List KernelReservePeriod)
    (res : core.result.Result KernelReserveSmoothingAudit ReserveSmoothingKernelError) : Prop :=
  match res with
  | .Ok out => ReserveSmoothingOk opening_reserve periods out
  | .Err _ => True

/-- `evaluate_reserve_smoothing` rolls forward inventory and contingency
    reserves period-by-period, enforcing non-negative reserve balances and
    computing exact cumulative flows, earnings distortions, surplus pipeline,
    and peak distortion on every `.Ok` outcome (Graham and Dodd, Ch. 32,
    pp. 424-434). -/
@[step]
theorem evaluate_reserve_smoothing_spec
    (opening_reserve : Std.U128)
    (periods : Slice KernelReservePeriod) :
    evaluate_reserve_smoothing opening_reserve periods ⦃ res =>
      ReserveSmoothingPost opening_reserve periods.val res ⦄ := by
  unfold evaluate_reserve_smoothing
  have his_empty : core.slice.Slice.is_empty periods ⦃ b => b = decide (periods.val.length = 0) ⦄ := by
    simp only [core.slice.Slice.is_empty, WP.spec_ok]
  apply res_bind_wp his_empty
  intro b hb
  by_cases hne : b
  · rw [if_pos hne]; simp only [WP.spec_ok, ReserveSmoothingPost]
  · rw [if_neg hne]
    have hlen_pos : 0 < periods.val.length := by
      rw [hb] at hne
      have : periods.val.length ≠ 0 := by simpa using hne
      omega
    by_cases htoo : Slice.len periods > MAX_RESERVE_PERIODS
    · rw [if_pos htoo]; simp only [WP.spec_ok, ReserveSmoothingPost]
    · rw [if_neg htoo]
      have hlen_le : periods.val.length ≤ 256 := by
        have hmax : (MAX_RESERVE_PERIODS : Std.Usize).val = 256 := by
          unfold MAX_RESERVE_PERIODS; scalar_tac
        have hle : (Slice.len periods).val ≤ (MAX_RESERVE_PERIODS : Std.Usize).val := by
          scalar_tac
        simpa [Slice.len, hmax] using hle
      have hinit : ReserveLoopInv opening_reserve periods.val
          { current_reserve := opening_reserve,
            reported_acc := SignedAcc256.ZERO,
            true_acc := SignedAcc256.ZERO,
            distortion_acc := SignedAcc256.ZERO,
            total_income_provisions := 0#u128,
            total_surplus_appropriations := 0#u128,
            total_losses_charged_to_reserve := 0#u128,
            total_income_releases := 0#u128,
            total_surplus_releases := 0#u128,
            max_abs_period_distortion := 0#u128,
            max_abs_period_distortion_index := 0#usize }
          (alloc.vec.Vec.new KernelReservePeriodEval).val 0 := by
        refine ⟨by omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun _ hk => by omega,
          ⟨fun _ => ⟨by scalar_tac, by scalar_tac⟩, fun h => by omega⟩,
          fun _ hk => by omega, fun h => by omega, fun _ hk => by omega, fun h => by omega⟩
        · have h0 : (0#u128 : Std.U128).val = 0 := by scalar_tac
          simp [h0]
        · simpa [reserveIntSum] using accVal_zero
        · simpa [reserveIntSum] using accVal_zero
        · simpa [reserveIntSum] using accVal_zero
        · simp [accVal_zero]
        · have h0 : (0#u128 : Std.U128).val = 0 := by scalar_tac
          simp [accVal_zero, h0]
        · simp [reserveNatSum]
        · simp [reserveNatSum]
        · simp [reserveNatSum]
        · simp [reserveNatSum]
        · simp [reserveNatSum]
      have hacc : accumulate_reserve_periods opening_reserve periods ⦃ res =>
          match res with
          | .Ok (final_state, final_evals) =>
            ReserveLoopInv opening_reserve periods.val final_state final_evals.val periods.val.length
          | .Err _ => True ⦄ := by
        unfold accumulate_reserve_periods
        exact accumulate_reserve_periods_loop_spec periods.val.length opening_reserve periods _ _
          0#usize hlen_le (by scalar_tac) hinit
      apply res_bind_wp hacc
      intro r hr
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok, ReserveSmoothingPost]
      | Ok pair =>
        rcases pair with ⟨st, evals⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        dsimp only at hr ⊢
        apply res_bind_wp (checked_sub_u128_to_i128_spec st.current_reserve opening_reserve)
        intro o ho; cases o with | none => simp only [WP.spec_ok, ReserveSmoothingPost] | some net_reserve_change =>
        dsimp only at ho ⊢
        apply res_bind_wp (acc_to_i128_spec st.reported_acc)
        intro o1 ho1; cases o1 with | none => simp only [WP.spec_ok, ReserveSmoothingPost] | some total_reported_earnings =>
        dsimp only at ho1 ⊢
        apply res_bind_wp (acc_to_i128_spec st.true_acc)
        intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok, ReserveSmoothingPost] | some total_true_economic_earnings =>
        dsimp only at ho2 ⊢
        apply res_bind_wp (acc_to_i128_spec st.distortion_acc)
        intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok, ReserveSmoothingPost] | some cumulative_earnings_distortion =>
        dsimp only at ho3 ⊢
        apply res_bind_wp (checked_sub_u128_to_i128_spec
          st.total_surplus_appropriations st.total_surplus_releases)
        intro o4 ho4; cases o4 with | none => simp only [WP.spec_ok, ReserveSmoothingPost] | some net_surplus_pipeline =>
        dsimp only at ho4 ⊢
        simp only [WP.spec_ok, ReserveSmoothingPost]
        have hrep : total_reported_earnings.val =
            reserveIntSum (fun p => p.reported_earnings.val) periods.val := by
          have := hr.reported_eq; rw [List.take_length] at this; omega
        have htrue : total_true_economic_earnings.val =
            reserveIntSum (fun p => p.reported_earnings.val - reservePeriodDistortion p)
              periods.val := by
          have := hr.true_eq; rw [List.take_length] at this; omega
        have hdist : cumulative_earnings_distortion.val =
            reserveIntSum reservePeriodDistortion periods.val := by
          have := hr.distortion_eq; rw [List.take_length] at this; omega
        have hrec : total_reported_earnings.val - total_true_economic_earnings.val =
            cumulative_earnings_distortion.val := by
          have := hr.reconcile_acc; omega
        have hmast : cumulative_earnings_distortion.val =
            ((st.total_losses_charged_to_reserve.val : Int) +
              (st.total_income_releases.val : Int)) -
            (st.total_income_provisions.val : Int) := by
          have := hr.master_acc; omega
        have hprov : st.total_income_provisions.val =
            reserveNatSum (fun p => p.income_provision.val) periods.val := by
          have := hr.prov_eq; rwa [List.take_length] at this
        have happr : st.total_surplus_appropriations.val =
            reserveNatSum (fun p => p.surplus_appropriation.val) periods.val := by
          have := hr.appr_eq; rwa [List.take_length] at this
        have hloss : st.total_losses_charged_to_reserve.val =
            reserveNatSum (fun p => p.loss_charged_to_reserve.val) periods.val := by
          have := hr.loss_eq; rwa [List.take_length] at this
        have hincrel : st.total_income_releases.val =
            reserveNatSum (fun p => p.income_release.val) periods.val := by
          have := hr.inc_rel_eq; rwa [List.take_length] at this
        have hsurrel : st.total_surplus_releases.val =
            reserveNatSum (fun p => p.surplus_release.val) periods.val := by
          have := hr.sur_rel_eq; rwa [List.take_length] at this
        exact ⟨hlen_pos, hlen_le, rfl, rfl, hr.evals_len, hr.balance_eq, ho,
          hrep, htrue, hdist, hrec, hmast, hprov, happr, hloss, hincrel, hsurrel, ho4,
          hr.max_ge, hr.max_attained.2 hlen_pos, hr.evals_match, hr.evals_first,
          hr.evals_chain, hr.evals_last⟩

/-- **Reserve balance conservation and master distortion identity (Ch. 32, pp. 424-434)**:
    on any `.Ok` outcome, the ending reserve obeys exact flow conservation and
    cumulative earnings distortion equals `net_surplus_pipeline - net_reserve_change`. -/
theorem reserve_balance_conservation
    (opening_reserve : Std.U128) (periods : Slice KernelReservePeriod)
    (out : KernelReserveSmoothingAudit)
    (hres : evaluate_reserve_smoothing opening_reserve periods = ok (.Ok out)) :
    (out.ending_reserve.val : Int) =
      (out.opening_reserve.val : Int) +
        (out.total_income_provisions.val : Int) +
        (out.total_surplus_appropriations.val : Int) -
        (out.total_losses_charged_to_reserve.val : Int) -
        (out.total_income_releases.val : Int) -
        (out.total_surplus_releases.val : Int) ∧
    out.net_reserve_change.val =
      (out.ending_reserve.val : Int) - (out.opening_reserve.val : Int) ∧
    out.cumulative_earnings_distortion.val =
      out.net_surplus_pipeline.val - out.net_reserve_change.val := by
  have hspec := evaluate_reserve_smoothing_spec opening_reserve periods
  rw [hres, WP.spec_ok] at hspec
  have hopen := hspec.opening_eq
  have hbal := hspec.balance_eq
  have hnet := hspec.net_change_eq
  have hmast := hspec.master_eq
  have hpipe := hspec.pipeline_eq
  rw [hopen]
  exact ⟨hbal, hnet, by omega⟩

/-- **Reserve earnings reconciliation (Ch. 32, pp. 424-434)**: on any `.Ok`
    outcome, reported earnings minus true economic earnings equals cumulative
    earnings distortion in aggregate and on every individual period. -/
theorem reserve_earnings_reconciliation
    (opening_reserve : Std.U128) (periods : Slice KernelReservePeriod)
    (out : KernelReserveSmoothingAudit)
    (hres : evaluate_reserve_smoothing opening_reserve periods = ok (.Ok out)) :
    out.total_reported_earnings.val - out.total_true_economic_earnings.val =
      out.cumulative_earnings_distortion.val ∧
    (∀ (k : ℕ) (hk : k < out.periods.val.length),
      (out.periods.val[k]'hk).true_economic_earnings.val =
        (periods.val[k]'(by
          have hspec := evaluate_reserve_smoothing_spec opening_reserve periods
          rw [hres, WP.spec_ok] at hspec
          have := hspec.periods_len; omega)).reported_earnings.val -
        (out.periods.val[k]'hk).earnings_distortion.val) := by
  have hspec := evaluate_reserve_smoothing_spec opening_reserve periods
  rw [hres, WP.spec_ok] at hspec
  refine ⟨hspec.reconcile_eq, ?_⟩
  intro k hk
  have hk' : k < periods.val.length := by have := hspec.periods_len; omega
  exact (hspec.evals_match k hk').2.2

/-- **Pure income-account reserve self-cancellation (Ch. 32, pp. 424-430)**:
    on any `.Ok` outcome with zero surplus appropriations, zero surplus
    releases, and ending reserve equal to opening reserve, cumulative earnings
    distortion is identically zero and cumulative true economic earnings equal
    cumulative reported earnings. -/
theorem reserve_pure_income_self_canceling
    (opening_reserve : Std.U128) (periods : Slice KernelReservePeriod)
    (out : KernelReserveSmoothingAudit)
    (hres : evaluate_reserve_smoothing opening_reserve periods = ok (.Ok out))
    (hsa0 : out.total_surplus_appropriations.val = 0)
    (hsr0 : out.total_surplus_releases.val = 0)
    (hcycle : out.ending_reserve = out.opening_reserve) :
    out.cumulative_earnings_distortion.val = 0 ∧
    out.total_true_economic_earnings.val = out.total_reported_earnings.val := by
  have hspec := evaluate_reserve_smoothing_spec opening_reserve periods
  rw [hres, WP.spec_ok] at hspec
  have hopen := hspec.opening_eq
  have hbal := hspec.balance_eq
  have hnet := hspec.net_change_eq
  have hrec := hspec.reconcile_eq
  have hmast := hspec.master_eq
  have hend : out.ending_reserve.val = opening_reserve.val := by rw [hcycle, hopen]
  omega

/-- **Wilson & Co. / Swift & Co. surplus-pipeline law (Ch. 32, pp. 424-434)**:
    on any `.Ok` completed reserve cycle (`ending_reserve = opening_reserve`),
    cumulative earnings distortion equals exactly
    `total_surplus_appropriations - total_surplus_releases`, so earnings are
    permanently overstated iff surplus appropriations exceed surplus releases
    (Wilson 1934) and permanently understated iff surplus releases exceed
    surplus appropriations (Swift 1933-1938). -/
theorem reserve_wilson_swift_surplus_pipeline_law
    (opening_reserve : Std.U128) (periods : Slice KernelReservePeriod)
    (out : KernelReserveSmoothingAudit)
    (hres : evaluate_reserve_smoothing opening_reserve periods = ok (.Ok out))
    (hcycle : out.ending_reserve = out.opening_reserve) :
    out.cumulative_earnings_distortion.val =
      (out.total_surplus_appropriations.val : Int) -
        (out.total_surplus_releases.val : Int) ∧
    (0 < out.cumulative_earnings_distortion.val ↔
      out.total_surplus_releases.val < out.total_surplus_appropriations.val) ∧
    (out.cumulative_earnings_distortion.val < 0 ↔
      out.total_surplus_appropriations.val < out.total_surplus_releases.val) := by
  have hspec := evaluate_reserve_smoothing_spec opening_reserve periods
  rw [hres, WP.spec_ok] at hspec
  have hopen := hspec.opening_eq
  have hbal := hspec.balance_eq
  have hnet := hspec.net_change_eq
  have hmast := hspec.master_eq
  have hend : out.ending_reserve.val = opening_reserve.val := by rw [hcycle, hopen]
  refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **Cumulative reserve distortion L1 / L-infinity bound (Ch. 32)**: on any
    `.Ok` outcome, the magnitude of cumulative earnings distortion cannot
    exceed `period_count * max_abs_period_distortion`. -/
theorem reserve_distortion_l1_linf_bound
    (opening_reserve : Std.U128) (periods : Slice KernelReservePeriod)
    (out : KernelReserveSmoothingAudit)
    (hres : evaluate_reserve_smoothing opening_reserve periods = ok (.Ok out)) :
    Int.natAbs out.cumulative_earnings_distortion.val ≤
      out.period_count.val * out.max_abs_period_distortion.val := by
  have hspec := evaluate_reserve_smoothing_spec opening_reserve periods
  rw [hres, WP.spec_ok] at hspec
  rw [hspec.distortion_eq, hspec.count_eq]
  exact natAbs_reserveIntSum_le reservePeriodDistortion out.max_abs_period_distortion.val
    periods.val hspec.max_ge

/-- **Peak reserve distortion attainment (Ch. 32)**: on any `.Ok` outcome,
    `max_abs_period_distortion_index` is in bounds and attains
    `max_abs_period_distortion`, which dominates every period's absolute
    earnings distortion. -/
theorem reserve_peak_distortion_attained
    (opening_reserve : Std.U128) (periods : Slice KernelReservePeriod)
    (out : KernelReserveSmoothingAudit)
    (hres : evaluate_reserve_smoothing opening_reserve periods = ok (.Ok out)) :
    ∃ (hk : out.max_abs_period_distortion_index.val < out.periods.val.length),
      Int.natAbs (out.periods.val[out.max_abs_period_distortion_index.val]'hk).earnings_distortion.val =
        out.max_abs_period_distortion.val ∧
      (∀ (j : ℕ) (hj : j < out.periods.val.length),
        Int.natAbs (out.periods.val[j]'hj).earnings_distortion.val ≤
          out.max_abs_period_distortion.val) := by
  have hspec := evaluate_reserve_smoothing_spec opening_reserve periods
  rw [hres, WP.spec_ok] at hspec
  rcases hspec.max_attained with ⟨hk_p, heq_p⟩
  have hk_ev : out.max_abs_period_distortion_index.val < out.periods.val.length := by
    have := hspec.periods_len; omega
  refine ⟨hk_ev, ?_, ?_⟩
  · have hmk := (hspec.evals_match out.max_abs_period_distortion_index.val hk_p).2.1
    rw [hmk]
    exact heq_p
  · intro j hj
    have hj_p : j < periods.val.length := by have := hspec.periods_len; omega
    have hmj := (hspec.evals_match j hj_p).2.1
    rw [hmj]
    exact hspec.max_ge j hj_p

end SecurityAnalysis
