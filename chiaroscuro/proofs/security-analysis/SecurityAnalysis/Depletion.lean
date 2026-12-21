/-
  Machine-checked proofs of Ch. 34 wasting-asset depletion, intangible drilling
  and development capitalization normalization, reserve-life conservation, and
  return-of-capital dividend decomposition (Graham and Dodd, Security Analysis,
  Ch. 34, pp. 464-471: Anaconda Copper, Kennecott, Texas Gulf Sulphur, and
  Marland Oil 1925-1927).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating
import SecurityAnalysis.LeaseCoverage
import SecurityAnalysis.DebtDiscount

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.participating
open SecurityAnalysis.Generated.lease_coverage
open SecurityAnalysis.Generated.debt_discount
open SecurityAnalysis.Generated.depletion

namespace SecurityAnalysis

/-- Exact sum of physical units extracted across a list of depletion periods. -/
def depExtractedSum : List KernelDepletionPeriod → ℕ
  | [] => 0
  | p :: ps => p.units_extracted.val + depExtractedSum ps

/-- Exact sum of reported net income across a list of depletion periods. -/
def depReportedNiSum : List KernelDepletionPeriod → Int
  | [] => 0
  | p :: ps => p.reported_net_income.val + depReportedNiSum ps

/-- Exact sum of reported depletion across a list of depletion periods. -/
def depReportedDepSum : List KernelDepletionPeriod → ℕ
  | [] => 0
  | p :: ps => p.reported_depletion_in_income.val + depReportedDepSum ps

/-- Exact sum of capitalized development costs across a list of depletion periods. -/
def depCapDevSum : List KernelDepletionPeriod → ℕ
  | [] => 0
  | p :: ps => p.capitalized_development_costs.val + depCapDevSum ps

/-- Exact sum of amortized development across a list of depletion periods. -/
def depAmortDevSum : List KernelDepletionPeriod → ℕ
  | [] => 0
  | p :: ps => p.amortized_development_in_income.val + depAmortDevSum ps

/-- Exact sum of cash dividends paid across a list of depletion periods. -/
def depCashDivSum : List KernelDepletionPeriod → ℕ
  | [] => 0
  | p :: ps => p.cash_dividends_paid.val + depCashDivSum ps

private theorem depExtractedSum_take_succ (l : List KernelDepletionPeriod) (k : ℕ) (hk : k < l.length) :
    depExtractedSum (l.take (k + 1)) = depExtractedSum (l.take k) + l[k].units_extracted.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depExtractedSum]
  | cons x xs ih => simp [depExtractedSum, ih]; omega

private theorem depExtractedSum_take_le (l : List KernelDepletionPeriod) :
    ∀ k, depExtractedSum (l.take k) ≤ depExtractedSum l
  | 0 => by simp [depExtractedSum]
  | k + 1 => by
    cases l with
    | nil => simp [depExtractedSum]
    | cons x xs =>
      simp only [List.take_succ_cons, depExtractedSum]
      exact Nat.add_le_add_left (depExtractedSum_take_le xs k) x.units_extracted.val

private theorem depReportedNiSum_take_succ (l : List KernelDepletionPeriod) (k : ℕ) (hk : k < l.length) :
    depReportedNiSum (l.take (k + 1)) = depReportedNiSum (l.take k) + l[k].reported_net_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depReportedNiSum]
  | cons x xs ih => simp [depReportedNiSum, ih]; omega

private theorem depReportedDepSum_take_succ (l : List KernelDepletionPeriod) (k : ℕ) (hk : k < l.length) :
    depReportedDepSum (l.take (k + 1)) = depReportedDepSum (l.take k) + l[k].reported_depletion_in_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depReportedDepSum]
  | cons x xs ih => simp [depReportedDepSum, ih]; omega

private theorem depCapDevSum_take_succ (l : List KernelDepletionPeriod) (k : ℕ) (hk : k < l.length) :
    depCapDevSum (l.take (k + 1)) = depCapDevSum (l.take k) + l[k].capitalized_development_costs.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depCapDevSum]
  | cons x xs ih => simp [depCapDevSum, ih]; omega

private theorem depAmortDevSum_take_succ (l : List KernelDepletionPeriod) (k : ℕ) (hk : k < l.length) :
    depAmortDevSum (l.take (k + 1)) = depAmortDevSum (l.take k) + l[k].amortized_development_in_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depAmortDevSum]
  | cons x xs ih => simp [depAmortDevSum, ih]; omega

private theorem depCashDivSum_take_succ (l : List KernelDepletionPeriod) (k : ℕ) (hk : k < l.length) :
    depCashDivSum (l.take (k + 1)) = depCashDivSum (l.take k) + l[k].cash_dividends_paid.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depCashDivSum]
  | cons x xs ih => simp [depCashDivSum, ih]; omega

private theorem dep_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem dep_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem dep_signedMagQ_of_i128 (x : Std.I128) :
    signedMagQ x.val.natAbs (decide (x < 0#i128)) = (x.val : ℚ) := by
  by_cases hlt : x < 0#i128
  · have hx_neg : x.val < 0 := by scalar_tac
    have hdec : decide (x < 0#i128) = true := decide_eq_true hlt
    rw [hdec]; unfold signedMagQ; simp only [↓reduceIte]
    have hnat : (x.val.natAbs : Int) = -x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = -(x.val : ℚ) := by rw [hnat]; push_cast; rfl
    rw [Int.cast_natCast] at hq; linarith
  · have hx_nn : 0 ≤ x.val := by scalar_tac
    have hdec : decide (x < 0#i128) = false := decide_eq_false hlt
    rw [hdec]; unfold signedMagQ; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnat : (x.val.natAbs : Int) = x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = (x.val : ℚ) := by rw [hnat]
    simpa [Int.cast_natCast] using hq

private theorem dep_signedMagQ_neg_of_i128 (x : Std.I128) :
    signedMagQ x.val.natAbs (decide (x > 0#i128)) = -(x.val : ℚ) := by
  by_cases hgt : x > 0#i128
  · have hx_pos : 0 < x.val := by scalar_tac
    have hdec : decide (x > 0#i128) = true := decide_eq_true hgt
    rw [hdec]; unfold signedMagQ; simp only [↓reduceIte]
    have hnat : (x.val.natAbs : Int) = x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = (x.val : ℚ) := by rw [hnat]
    rw [Int.cast_natCast] at hq; linarith
  · have hx_le : x.val ≤ 0 := by scalar_tac
    have hdec : decide (x > 0#i128) = false := decide_eq_false hgt
    rw [hdec]; unfold signedMagQ; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnat : (x.val.natAbs : Int) = -x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = -(x.val : ℚ) := by rw [hnat]; push_cast; rfl
    simpa [Int.cast_natCast] using hq

private theorem dep_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have h2 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast hcross

private theorem step_depletion_period_spec (acc : DepletionAcc) (p : KernelDepletionPeriod) :
    step_depletion_period acc p ⦃ res =>
      match res with
      | core.result.Result.Err DepletionKernelError.ReservesOverdrawn =>
          acc.remaining_units.val < p.units_extracted.val
      | core.result.Result.Err DepletionKernelError.Overflow =>
          p.units_extracted.val ≤ acc.remaining_units.val
      | core.result.Result.Err _ => False
      | core.result.Result.Ok next =>
          p.units_extracted.val ≤ acc.remaining_units.val ∧
          next.total_extracted.val = acc.total_extracted.val + p.units_extracted.val ∧
          next.remaining_units.val = acc.remaining_units.val - p.units_extracted.val ∧
          accVal next.reported_ni_acc = accVal acc.reported_ni_acc + p.reported_net_income.val ∧
          next.total_reported_dep.val = acc.total_reported_dep.val + p.reported_depletion_in_income.val ∧
          next.total_cap_dev.val = acc.total_cap_dev.val + p.capitalized_development_costs.val ∧
          next.total_amort_dev.val = acc.total_amort_dev.val + p.amortized_development_in_income.val ∧
          next.total_cash_div.val = acc.total_cash_div.val + p.cash_dividends_paid.val ⦄ := by
  unfold step_depletion_period
  by_cases hgt : p.units_extracted > acc.remaining_units
  · simp only [hgt, ↓reduceIte, WP.spec_ok]; scalar_tac
  · have hle : p.units_extracted.val ≤ acc.remaining_units.val := by scalar_tac
    simp only [hgt, ↓reduceIte]
    step as ⟨rem, hrem⟩
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]; exact hle
    | some tot_ext =>
      dsimp only at ho
      step as ⟨o1, ho1⟩
      cases o1 with
      | none => simp only [WP.spec_ok]; exact hle
      | some rep_ni =>
        dsimp only at ho1
        step as ⟨o2, ho2⟩
        cases o2 with
        | none => simp only [WP.spec_ok]; exact hle
        | some rep_dep =>
          dsimp only at ho2
          step as ⟨o3, ho3⟩
          cases o3 with
          | none => simp only [WP.spec_ok]; exact hle
          | some cap_dev =>
            dsimp only at ho3
            step as ⟨o4, ho4⟩
            cases o4 with
            | none => simp only [WP.spec_ok]; exact hle
            | some amort_dev =>
              dsimp only at ho4
              step as ⟨o5, ho5⟩
              cases o5 with
              | none => simp only [WP.spec_ok]; exact hle
              | some cash_div =>
                dsimp only at ho5
                simp only [WP.spec_ok]
                exact ⟨hle, ho.2.1, hrem, ho1, ho2.2.1, ho3.2.1, ho4.2.1, ho5.2.1⟩

private def DepLoopInv (opening_units : Std.U128) (periods : Slice KernelDepletionPeriod)
    (acc : DepletionAcc) (idx : Std.Usize) : Prop :=
  idx.val ≤ periods.val.length ∧
  acc.total_extracted.val = depExtractedSum (periods.val.take idx.val) ∧
  acc.total_extracted.val + acc.remaining_units.val = opening_units.val ∧
  accVal acc.reported_ni_acc = depReportedNiSum (periods.val.take idx.val) ∧
  acc.total_reported_dep.val = depReportedDepSum (periods.val.take idx.val) ∧
  acc.total_cap_dev.val = depCapDevSum (periods.val.take idx.val) ∧
  acc.total_amort_dev.val = depAmortDevSum (periods.val.take idx.val) ∧
  acc.total_cash_div.val = depCashDivSum (periods.val.take idx.val)

private def DepAccDone (opening_units : Std.U128) (periods : Slice KernelDepletionPeriod)
    (res : core.result.Result DepletionAcc DepletionKernelError) : Prop :=
  match res with
  | core.result.Result.Err DepletionKernelError.ReservesOverdrawn =>
      opening_units.val < depExtractedSum periods.val
  | core.result.Result.Err DepletionKernelError.Overflow => True
  | core.result.Result.Err _ => False
  | core.result.Result.Ok final_acc =>
      final_acc.total_extracted.val = depExtractedSum periods.val ∧
      final_acc.total_extracted.val + final_acc.remaining_units.val = opening_units.val ∧
      accVal final_acc.reported_ni_acc = depReportedNiSum periods.val ∧
      final_acc.total_reported_dep.val = depReportedDepSum periods.val ∧
      final_acc.total_cap_dev.val = depCapDevSum periods.val ∧
      final_acc.total_amort_dev.val = depAmortDevSum periods.val ∧
      final_acc.total_cash_div.val = depCashDivSum periods.val

private theorem accumulate_depletion_periods_loop_body_done_spec
    (opening_units : Std.U128) (periods : Slice KernelDepletionPeriod)
    (acc : DepletionAcc) (idx : Std.Usize)
    (hinv : DepLoopInv opening_units periods acc idx)
    (hd : idx.val = periods.val.length) :
    accumulate_depletion_periods_loop.body periods acc idx ⦃ cf =>
      ∃ res, cf = done res ∧ DepAccDone opening_units periods res ⦄ := by
  unfold accumulate_depletion_periods_loop.body
  have hnotlt : ¬ (idx < Slice.len periods) := by scalar_tac
  simp only [hnotlt, ↓reduceIte, WP.spec_ok]
  refine ⟨core.result.Result.Ok acc, rfl, ?_⟩
  rcases hinv with ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
  have htake : periods.val.take idx.val = periods.val := by rw [hd, List.take_length]
  rw [htake] at h1 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem accumulate_depletion_periods_loop_body_step_spec
    (opening_units : Std.U128) (periods : Slice KernelDepletionPeriod)
    (acc : DepletionAcc) (idx : Std.Usize)
    (hinv : DepLoopInv opening_units periods acc idx)
    (hlt : idx.val < periods.val.length) :
    accumulate_depletion_periods_loop.body periods acc idx ⦃ cf =>
      match cf with
      | cont (acc', idx') =>
          idx'.val = idx.val + 1 ∧ DepLoopInv opening_units periods acc' idx'
      | done res => DepAccDone opening_units periods res ⦄ := by
  unfold accumulate_depletion_periods_loop.body
  have hlt_u : idx < Slice.len periods := by scalar_tac
  simp only [hlt_u, ↓reduceIte]
  step as ⟨kdp, hkdp⟩
  apply dep_bind_wp (step_depletion_period_spec acc kdp)
  intro r hr
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, WP.spec_ok]
    cases e with
    | ReservesOverdrawn =>
      simp only [DepAccDone]
      rcases hinv with ⟨_, h1, h2, _, _, _, _, _⟩
      have hstep_lt : opening_units.val < acc.total_extracted.val + kdp.units_extracted.val := by
        rw [← h2]
        exact Nat.add_lt_add_left hr acc.total_extracted.val
      have hpref_eq :
          acc.total_extracted.val + kdp.units_extracted.val =
            depExtractedSum (periods.val.take (idx.val + 1)) := by
        rw [depExtractedSum_take_succ periods.val idx.val hlt, ← h1, hkdp]
      rw [hpref_eq] at hstep_lt
      exact Nat.lt_of_lt_of_le hstep_lt (depExtractedSum_take_le periods.val (idx.val + 1))
    | Overflow => simp only [DepAccDone]; trivial
    | ZeroRecoverableReserves => cases hr
    | EmptyPeriods => cases hr
    | TooManyPeriods => cases hr
  | Ok next =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hidx_max : idx.val + 1 ≤ Usize.max := by
      have hlen : periods.val.length ≤ Usize.max := periods.property
      omega
    step as ⟨idx1, hidx1⟩
    rcases hinv with ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
    rcases hr with ⟨hle, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩
    refine ⟨hidx1, by omega, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hidx1, depExtractedSum_take_succ periods.val idx.val hlt, ← h1]; simpa [hkdp] using hn1
    · rw [hidx1, depReportedNiSum_take_succ periods.val idx.val hlt, ← h3]; simpa [hkdp] using hn3
    · rw [hidx1, depReportedDepSum_take_succ periods.val idx.val hlt, ← h4]; simpa [hkdp] using hn4
    · rw [hidx1, depCapDevSum_take_succ periods.val idx.val hlt, ← h5]; simpa [hkdp] using hn5
    · rw [hidx1, depAmortDevSum_take_succ periods.val idx.val hlt, ← h6]; simpa [hkdp] using hn6
    · rw [hidx1, depCashDivSum_take_succ periods.val idx.val hlt, ← h7]; simpa [hkdp] using hn7

private theorem accumulate_depletion_periods_loop_spec
    (opening_units : Std.U128) (periods : Slice KernelDepletionPeriod) :
    ∀ (rem : ℕ) (acc : DepletionAcc) (idx : Std.Usize),
      periods.val.length - idx.val = rem →
      DepLoopInv opening_units periods acc idx →
      accumulate_depletion_periods_loop periods acc idx ⦃ res =>
        DepAccDone opening_units periods res ⦄
  | 0, acc, idx, hrem, hinv => by
    have hd : idx.val = periods.val.length := by have := hinv.1; omega
    unfold accumulate_depletion_periods_loop
    rw [loop]
    obtain ⟨cf, hcf_eq, res, hcf_done, hdone⟩ :=
      WP.spec_imp_exists (accumulate_depletion_periods_loop_body_done_spec opening_units periods acc idx hinv hd)
    dsimp only
    rw [hcf_eq, hcf_done, WP.spec_ok]
    exact hdone
  | rem + 1, acc, idx, hrem, hinv => by
    have hlt : idx.val < periods.val.length := by omega
    unfold accumulate_depletion_periods_loop
    rw [loop]
    obtain ⟨cf, hcf_eq, hcf_post⟩ :=
      WP.spec_imp_exists (accumulate_depletion_periods_loop_body_step_spec opening_units periods acc idx hinv hlt)
    dsimp only
    rw [hcf_eq]
    cases cf with
    | done res =>
      simp only [WP.spec_ok]
      exact hcf_post
    | cont st =>
      rcases st with ⟨acc', idx'⟩
      rcases hcf_post with ⟨hidx', hinv'⟩
      exact accumulate_depletion_periods_loop_spec opening_units periods rem acc' idx' (by omega) hinv'

private theorem compute_depletion_earnings_restatement_spec
    (total_reported_depletion : Std.U128) (net_capitalized_development : Std.I128)
    (total_reported_net_income : Std.I128) (total_true_depletion : RationalU128) :
    compute_depletion_earnings_restatement total_reported_depletion
      net_capitalized_development total_reported_net_income total_true_depletion ⦃ res =>
      match res with
      | core.result.Result.Err e => e = DepletionKernelError.Overflow
      | core.result.Result.Ok triple =>
          let (du, ov, rni) := triple
          0 < du.den.val ∧ Nat.Coprime du.num.val.natAbs du.den.val ∧
          ratVal du = ratU128Q total_true_depletion - (total_reported_depletion.val : ℚ) ∧
          0 < ov.den.val ∧ Nat.Coprime ov.num.val.natAbs ov.den.val ∧
          ratVal ov = ratVal du + (net_capitalized_development.val : ℚ) ∧
          0 < rni.den.val ∧ Nat.Coprime rni.num.val.natAbs rni.den.val ∧
          ratVal rni = (total_reported_net_income.val : ℚ) - ratVal ov ⦄ := by
  unfold compute_depletion_earnings_restatement
  apply dep_bind_wp (combine_wide_int_and_ratio_spec total_reported_depletion true
    total_true_depletion.num false total_true_depletion.den)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some du =>
    dsimp only at ho
    rcases ho with ⟨_, hdu_den, hdu_cop, hdu_eq⟩
    have hdu_rat : ratVal du = ratU128Q total_true_depletion - (total_reported_depletion.val : ℚ) := by
      rw [hdu_eq]
      simp only [signedMagQ, ↓reduceIte, Bool.false_eq_true]
      unfold ratU128Q; ring
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    apply dep_bind_wp (combine_wide_int_and_ratio_spec i (decide (net_capitalized_development < 0#i128))
      i1 (decide (du.num < 0#i128)) du.den)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some ov =>
      dsimp only at ho1
      rcases ho1 with ⟨_, hov_den, hov_cop, hov_eq⟩
      have hov_rat : ratVal ov = ratVal du + (net_capitalized_development.val : ℚ) := by
        rw [hov_eq, hi, hi1, dep_signedMagQ_of_i128, dep_signedMagQ_of_i128]
        unfold ratVal; ring
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      apply dep_bind_wp (combine_wide_int_and_ratio_spec i2 (decide (total_reported_net_income < 0#i128))
        i3 (decide (ov.num > 0#i128)) ov.den)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some rni =>
        dsimp only at ho2
        rcases ho2 with ⟨_, hrni_den, hrni_cop, hrni_eq⟩
        simp only [WP.spec_ok]
        have hrni_rat : ratVal rni = (total_reported_net_income.val : ℚ) - ratVal ov := by
          rw [hrni_eq, hi2, hi3, dep_signedMagQ_of_i128, dep_signedMagQ_neg_of_i128]
          unfold ratVal; ring
        exact ⟨hdu_den, hdu_cop, hdu_rat, hov_den, hov_cop, hov_rat, hrni_den, hrni_cop, hrni_rat⟩

private theorem decompose_dividend_return_of_capital_spec
    (total_cash_dividends : Std.U128) (restated_net_income : RationalI128)
    (hrni_den : 0 < restated_net_income.den.val) :
    decompose_dividend_return_of_capital total_cash_dividends restated_net_income ⦃ res =>
      match res with
      | core.result.Result.Err e => e = DepletionKernelError.Overflow
      | core.result.Result.Ok pair =>
          let (funded, cap_ret) := pair
          0 < funded.den.val ∧ Nat.Coprime funded.num.val funded.den.val ∧
          0 < cap_ret.den.val ∧ Nat.Coprime cap_ret.num.val cap_ret.den.val ∧
          ratU128Q funded = min (total_cash_dividends.val : ℚ) (max 0 (ratVal restated_net_income)) ∧
          ratU128Q funded + ratU128Q cap_ret = (total_cash_dividends.val : ℚ) ∧
          (0 < cap_ret.num.val ↔
            0 < total_cash_dividends.val ∧ ratVal restated_net_income < (total_cash_dividends.val : ℚ)) ⦄ := by
  unfold decompose_dividend_return_of_capital
  have hden_q_pos : (0 : ℚ) < (restated_net_income.den.val : ℚ) := by exact_mod_cast hrni_den
  by_cases hle : restated_net_income.num <= 0#i128
  · have hnum_le : restated_net_income.num.val ≤ 0 := by scalar_tac
    simp only [hle, ↓reduceIte, WP.spec_ok]
    have hrni_le0 : ratVal restated_net_income ≤ 0 := by
      unfold ratVal
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnum_le) (le_of_lt hden_q_pos)
    have hmax0 : max (0 : ℚ) (ratVal restated_net_income) = 0 := max_eq_left hrni_le0
    refine ⟨by decide, by decide, by decide, by simp, ?_, ?_, ?_⟩
    · rw [hmax0, min_eq_right (Nat.cast_nonneg _)]
      simp [ratU128Q]
    · simp [ratU128Q]
    · constructor
      · intro hpos
        refine ⟨hpos, ?_⟩
        have hd_pos : (0 : ℚ) < (total_cash_dividends.val : ℚ) := by exact_mod_cast hpos
        linarith
      · exact fun h => h.1
  · have hnum_pos : 0 < restated_net_income.num.val := by scalar_tac
    simp only [hle, ↓reduceIte]
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some r_pos =>
      dsimp only at ho
      have hrp_eq : (r_pos.val : Int) = restated_net_income.num.val := ho.1
      have hrp_q : (r_pos.val : ℚ) = (restated_net_income.num.val : ℚ) := by exact_mod_cast hrp_eq
      have hrni_pos : 0 < ratVal restated_net_income := by
        unfold ratVal; exact div_pos (by exact_mod_cast hnum_pos) hden_q_pos
      have hmax_rni : max (0 : ℚ) (ratVal restated_net_income) = ratVal restated_net_income :=
        max_eq_right (le_of_lt hrni_pos)
      step as ⟨ord, hlt_ord, heq_ord, hgt_ord⟩
      have h1v : (1#u128 : Std.U128).val = 1 := by norm_num
      cases ord with
      | Less =>
        have hlt_mul : r_pos.val * 1 < total_cash_dividends.val * restated_net_income.den.val := by
          simpa [h1v] using hlt_ord.mp rfl
        clear hlt_ord heq_ord hgt_ord
        have hrni_lt_div : ratVal restated_net_income < (total_cash_dividends.val : ℚ) := by
          unfold ratVal
          rw [div_lt_iff₀ hden_q_pos, ← hrp_q]
          have hmul_q : (r_pos.val : ℚ) * 1 < (total_cash_dividends.val : ℚ) * (restated_net_income.den.val : ℚ) := by
            exact_mod_cast hlt_mul
          linarith
        have hdiv_pos : 0 < total_cash_dividends.val := by
          by_contra h0
          have hd0 : total_cash_dividends.val = 0 := by omega
          rw [hd0, zero_mul] at hlt_mul; omega
        step as ⟨r, hr⟩
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok funded =>
          dsimp only at hr
          rcases hr with ⟨_, hf_den, hf_cross, hf_cop⟩
          step as ⟨div_scaled, hds⟩
          step as ⟨cmp, hclt, hceq, hcgt⟩
          cases cmp with
          | Less => simp only [WP.spec_ok]
          | Equal => simp only [WP.spec_ok]
          | Greater =>
            have hcmp_gt : u256Val { hi := 0#u128, lo := r_pos } < u256Val div_scaled := hcgt.mp rfl
            clear hclt hceq hcgt
            step as ⟨o1, ho1⟩
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some diff =>
              dsimp only at ho1
              step as ⟨r1, hr1⟩
              cases r1 with
              | Err _ => simp only [WP.spec_ok]
              | Ok cap_ret =>
                dsimp only at hr1
                rcases hr1 with ⟨_, hc_den, hc_cross, hc_cop⟩
                simp only [WP.spec_ok]
                have hf_rat : ratU128Q funded = ratVal restated_net_income := by
                  rw [dep_ratU128Q_of_reduce funded r_pos.val restated_net_income.den.val hf_den hrni_den hf_cross]
                  unfold ratVal; rw [hrp_q]
                have hdiff_q : (diff.val : ℚ) + (r_pos.val : ℚ) =
                    (total_cash_dividends.val : ℚ) * (restated_net_income.den.val : ℚ) := by
                  have h0u : (0#u128 : Std.U128).val = 0 := by norm_num
                  have h1 : diff.val + r_pos.val = total_cash_dividends.val * restated_net_income.den.val := by
                    have ha : u256Val { hi := 0#u128, lo := r_pos } = r_pos.val := by simp [u256Val, h0u]
                    have hb : u256Val div_scaled = total_cash_dividends.val * restated_net_income.den.val := hds
                    rw [← ha, ← hb]; exact ho1
                  exact_mod_cast h1
                have hc_rat : ratU128Q cap_ret = (total_cash_dividends.val : ℚ) - ratVal restated_net_income := by
                  rw [dep_ratU128Q_of_reduce cap_ret diff.val restated_net_income.den.val hc_den hrni_den hc_cross]
                  unfold ratVal
                  have hdq : (diff.val : ℚ) =
                      (total_cash_dividends.val : ℚ) * (restated_net_income.den.val : ℚ) - (r_pos.val : ℚ) := by
                    linarith
                  rw [hdq, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hden_q_pos), hrp_q]
                have hc_num_pos : 0 < cap_ret.num.val := by
                  by_contra h0
                  have hn0 : cap_ret.num.val = 0 := by omega
                  have hcr0 : ratU128Q cap_ret = 0 := by simp [ratU128Q, hn0]
                  linarith
                refine ⟨hf_den, hf_cop, hc_den, hc_cop, ?_, ?_, ?_⟩
                · rw [hf_rat, hmax_rni, min_eq_right (le_of_lt hrni_lt_div)]
                · rw [hf_rat, hc_rat]; ring
                · exact ⟨fun _ => ⟨hdiv_pos, hrni_lt_div⟩, fun _ => hc_num_pos⟩
      | Equal =>
        have heq_mul : r_pos.val * 1 = total_cash_dividends.val * restated_net_income.den.val := by
          simpa [h1v] using heq_ord.mp rfl
        clear hlt_ord heq_ord hgt_ord
        simp only [WP.spec_ok]
        have hdiv_le_rni : (total_cash_dividends.val : ℚ) ≤ ratVal restated_net_income := by
          unfold ratVal
          rw [le_div_iff₀ hden_q_pos, ← hrp_q]
          have hmul_q : (r_pos.val : ℚ) * 1 = (total_cash_dividends.val : ℚ) * (restated_net_income.den.val : ℚ) := by
            exact_mod_cast heq_mul
          linarith
        refine ⟨by decide, by simp, by decide, by decide, ?_, ?_, ?_⟩
        · rw [hmax_rni, min_eq_left hdiv_le_rni]; simp [ratU128Q]
        · simp [ratU128Q]
        · constructor
          · intro h; exfalso; scalar_tac
          · intro h; linarith
      | Greater =>
        have hgt_mul : total_cash_dividends.val * restated_net_income.den.val < r_pos.val * 1 := by
          simpa [h1v] using hgt_ord.mp rfl
        clear hlt_ord heq_ord hgt_ord
        simp only [WP.spec_ok]
        have hdiv_le_rni : (total_cash_dividends.val : ℚ) ≤ ratVal restated_net_income := by
          unfold ratVal
          rw [le_div_iff₀ hden_q_pos, ← hrp_q]
          have hmul_q : (total_cash_dividends.val : ℚ) * (restated_net_income.den.val : ℚ) < (r_pos.val : ℚ) * 1 := by
            exact_mod_cast hgt_mul
          linarith
        refine ⟨by decide, by simp, by decide, by decide, ?_, ?_, ?_⟩
        · rw [hmax_rni, min_eq_left hdiv_le_rni]; simp [ratU128Q]
        · simp [ratU128Q]
        · constructor
          · intro h; exfalso; scalar_tac
          · intro h; linarith

/-- Exact postcondition bundle for a successful `evaluate_wasting_asset_depletion` run. -/
structure DepletionOk (input : KernelDepletionInput)
    (periods : Slice KernelDepletionPeriod) (a : KernelDepletionAudit) : Prop where
  opening_pos : 0 < input.opening_recoverable_units.val
  period_count_pos : 0 < periods.val.length
  period_count_le_max : periods.val.length ≤ 32
  period_count_eq : a.period_count.val = periods.val.length
  extracted_eq : a.total_units_extracted.val = depExtractedSum periods.val
  reserve_conservation :
    a.total_units_extracted.val + a.remaining_recoverable_units.val = input.opening_recoverable_units.val
  reported_dep_eq : a.total_reported_depletion.val = depReportedDepSum periods.val
  cap_dev_eq : a.total_capitalized_development.val = depCapDevSum periods.val
  amort_dev_eq : a.total_amortized_development.val = depAmortDevSum periods.val
  net_dev_eq :
    a.net_capitalized_development.val =
      (a.total_capitalized_development.val : Int) - (a.total_amortized_development.val : Int)
  reported_ni_eq : a.total_reported_net_income.val = depReportedNiSum periods.val
  cash_div_eq : a.total_cash_dividends.val = depCashDivSum periods.val
  unit_cost_den_pos : 0 < a.unit_depletion_cost.den.val
  unit_cost_coprime : Nat.Coprime a.unit_depletion_cost.num.val a.unit_depletion_cost.den.val
  unit_cost_eq :
    ratU128Q a.unit_depletion_cost =
      (input.depletable_cost_base.val : ℚ) / (input.opening_recoverable_units.val : ℚ)
  true_dep_den_pos : 0 < a.total_true_depletion.den.val
  true_dep_coprime : Nat.Coprime a.total_true_depletion.num.val a.total_true_depletion.den.val
  true_dep_eq :
    ratU128Q a.total_true_depletion =
      (a.total_units_extracted.val : ℚ) * ratU128Q a.unit_depletion_cost
  dep_under_den_pos : 0 < a.depletion_understatement.den.val
  dep_under_coprime :
    Nat.Coprime a.depletion_understatement.num.val.natAbs a.depletion_understatement.den.val
  dep_under_eq :
    ratVal a.depletion_understatement =
      ratU128Q a.total_true_depletion - (a.total_reported_depletion.val : ℚ)
  overstatement_den_pos : 0 < a.total_earnings_overstatement.den.val
  overstatement_coprime :
    Nat.Coprime a.total_earnings_overstatement.num.val.natAbs a.total_earnings_overstatement.den.val
  overstatement_eq :
    ratVal a.total_earnings_overstatement =
      ratVal a.depletion_understatement + (a.net_capitalized_development.val : ℚ)
  restated_ni_den_pos : 0 < a.restated_net_income.den.val
  restated_ni_coprime :
    Nat.Coprime a.restated_net_income.num.val.natAbs a.restated_net_income.den.val
  restated_ni_eq :
    ratVal a.restated_net_income =
      (a.total_reported_net_income.val : ℚ) - ratVal a.total_earnings_overstatement
  funded_div_den_pos : 0 < a.true_earnings_funded_dividends.den.val
  funded_div_coprime :
    Nat.Coprime a.true_earnings_funded_dividends.num.val a.true_earnings_funded_dividends.den.val
  cap_ret_div_den_pos : 0 < a.capital_return_dividends.den.val
  cap_ret_div_coprime :
    Nat.Coprime a.capital_return_dividends.num.val a.capital_return_dividends.den.val
  funded_div_eq :
    ratU128Q a.true_earnings_funded_dividends =
      min (a.total_cash_dividends.val : ℚ) (max 0 (ratVal a.restated_net_income))
  div_conservation :
    ratU128Q a.true_earnings_funded_dividends + ratU128Q a.capital_return_dividends =
      (a.total_cash_dividends.val : ℚ)
  roc_flag_iff :
    a.dividend_contains_return_of_capital = true ↔
      0 < a.total_cash_dividends.val ∧ ratVal a.restated_net_income < (a.total_cash_dividends.val : ℚ)
  life_spec :
    match a.remaining_reserve_life_periods with
    | none => a.total_units_extracted.val = 0
    | some life =>
        0 < a.total_units_extracted.val ∧
        0 < life.den.val ∧ Nat.Coprime life.num.val life.den.val ∧
        ratU128Q life =
          (a.remaining_recoverable_units.val : ℚ) /
            ((a.total_units_extracted.val : ℚ) / (a.period_count.val : ℚ))

private theorem finalize_depletion_audit_spec
    (input : KernelDepletionInput) (periods : Slice KernelDepletionPeriod)
    (period_count : Std.Usize) (acc : DepletionAcc)
    (hopen : 0 < input.opening_recoverable_units.val)
    (hplen_pos : 0 < periods.val.length)
    (hplen_le : periods.val.length ≤ 32)
    (hpc_eq : period_count.val = periods.val.length)
    (hacc_ext : acc.total_extracted.val = depExtractedSum periods.val)
    (hacc_cons : acc.total_extracted.val + acc.remaining_units.val = input.opening_recoverable_units.val)
    (hacc_ni : accVal acc.reported_ni_acc = depReportedNiSum periods.val)
    (hacc_dep : acc.total_reported_dep.val = depReportedDepSum periods.val)
    (hacc_cap : acc.total_cap_dev.val = depCapDevSum periods.val)
    (hacc_am : acc.total_amort_dev.val = depAmortDevSum periods.val)
    (hacc_div : acc.total_cash_div.val = depCashDivSum periods.val) :
    finalize_depletion_audit input period_count acc ⦃ res =>
      match res with
      | core.result.Result.Err e => e = DepletionKernelError.Overflow
      | core.result.Result.Ok a => DepletionOk input periods a ⦄ := by
  unfold finalize_depletion_audit
  step as ⟨r, hr⟩
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok unit_cost =>
    dsimp only at hr
    rcases hr with ⟨_, huc_den, huc_cross, huc_cop⟩
    have huc_eq : ratU128Q unit_cost =
        (input.depletable_cost_base.val : ℚ) / (input.opening_recoverable_units.val : ℚ) :=
      dep_ratU128Q_of_reduce unit_cost input.depletable_cost_base.val
        input.opening_recoverable_units.val huc_den hopen huc_cross
    step as ⟨r1, hr1⟩
    cases r1 with
    | Err _ => simp only [WP.spec_ok]
    | Ok raw_dep =>
      dsimp only at hr1
      rcases hr1 with ⟨_, hrd_den, hrd_eq⟩
      step as ⟨r2, hr2⟩
      cases r2 with
      | Err _ => simp only [WP.spec_ok]
      | Ok true_dep =>
        dsimp only at hr2
        rcases hr2 with ⟨_, htd_den, htd_cross, htd_cop⟩
        have htd_eq : ratU128Q true_dep = (acc.total_extracted.val : ℚ) * ratU128Q unit_cost := by
          rw [dep_ratU128Q_of_reduce true_dep raw_dep.num.val raw_dep.den.val htd_den hrd_den htd_cross]
          change ratU128Q raw_dep = _
          rw [hrd_eq, huc_eq, mul_div_assoc]
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]
        | some net_dev =>
          dsimp only at ho
          step as ⟨o1, ho1⟩
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some rep_ni =>
            dsimp only at ho1
            apply dep_bind_wp (compute_depletion_earnings_restatement_spec acc.total_reported_dep
              net_dev rep_ni true_dep)
            intro r3 hr3
            cases r3 with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                bind_tc_ok, WP.spec_ok]
              exact hr3
            | Ok val3 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
              rcases val3 with ⟨du, ov, rni⟩
              rcases hr3 with ⟨hdu_den, hdu_cop, hdu_eq, hov_den, hov_cop, hov_eq, hrni_den, hrni_cop, hrni_eq⟩
              apply dep_bind_wp (decompose_dividend_return_of_capital_spec acc.total_cash_div rni hrni_den)
              intro r4 hr4
              cases r4 with
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  bind_tc_ok, WP.spec_ok]
                exact hr4
              | Ok val4 =>
                simp only [bind_tc_ok]
                rcases val4 with ⟨funded, cap_ret⟩
                rcases hr4 with ⟨hf_den, hf_cop, hc_den, hc_cop, hf_eq, hdiv_cons, hroc_iff⟩
                have hflag : decide (cap_ret.num > 0#u128) = true ↔ 0 < cap_ret.num.val := by
                  constructor
                  · intro h; have : cap_ret.num > 0#u128 := of_decide_eq_true h; scalar_tac
                  · intro h; exact decide_eq_true (by scalar_tac)
                by_cases hext : acc.total_extracted > 0#u128
                · have hext_pos : 0 < acc.total_extracted.val := by scalar_tac
                  simp only [hext, ↓reduceIte]
                  step as ⟨i_pc, hi_pc⟩
                  step as ⟨r5, hr5⟩
                  cases r5 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok life =>
                    dsimp only at hr5
                    rcases hr5 with ⟨_, _, _, hl_den, hl_cop, hl_eq⟩
                    simp only [WP.spec_ok]
                    refine ⟨hopen, hplen_pos, hplen_le, hpc_eq, hacc_ext, hacc_cons, hacc_dep,
                      hacc_cap, hacc_am, ho, by rw [ho1, hacc_ni], hacc_div,
                      huc_den, huc_cop, huc_eq, htd_den, htd_cop, htd_eq,
                      hdu_den, hdu_cop, hdu_eq, hov_den, hov_cop, hov_eq,
                      hrni_den, hrni_cop, hrni_eq, hf_den, hf_cop, hc_den, hc_cop,
                      hf_eq, hdiv_cons, by rw [hflag]; exact hroc_iff, ?_⟩
                    refine ⟨hext_pos, hl_den, hl_cop, ?_⟩
                    rw [hl_eq]
                    unfold ratU128Q
                    have h1u : ((1#u128 : Std.U128).val : ℚ) = 1 := by norm_num
                    have hipc_val : i_pc.val = period_count.val := by scalar_tac
                    have hipc_q : (i_pc.val : ℚ) = (period_count.val : ℚ) := by exact_mod_cast hipc_val
                    rw [h1u, div_one, hipc_q]
                · have hext0 : acc.total_extracted.val = 0 := by scalar_tac
                  simp only [hext, ↓reduceIte]
                  exact ⟨hopen, hplen_pos, hplen_le, hpc_eq, hacc_ext, hacc_cons, hacc_dep,
                    hacc_cap, hacc_am, ho, by rw [ho1, hacc_ni], hacc_div,
                    huc_den, huc_cop, huc_eq, htd_den, htd_cop, htd_eq,
                    hdu_den, hdu_cop, hdu_eq, hov_den, hov_cop, hov_eq,
                    hrni_den, hrni_cop, hrni_eq, hf_den, hf_cop, hc_den, hc_cop,
                    hf_eq, hdiv_cons, by rw [hflag]; exact hroc_iff, hext0⟩

/-- Theorem 1: Full functional specification of `evaluate_wasting_asset_depletion`,
    covering validation guards, reserve/earnings/dividend conservation, and
    `Nat.Coprime` on every reduced rational output. -/
@[step]
theorem evaluate_wasting_asset_depletion_spec
    (input : KernelDepletionInput) (periods : Slice KernelDepletionPeriod) :
    evaluate_wasting_asset_depletion input periods ⦃ res =>
      match res with
      | core.result.Result.Err DepletionKernelError.ZeroRecoverableReserves =>
          input.opening_recoverable_units.val = 0
      | core.result.Result.Err DepletionKernelError.EmptyPeriods =>
          0 < input.opening_recoverable_units.val ∧ periods.val.length = 0
      | core.result.Result.Err DepletionKernelError.TooManyPeriods =>
          0 < input.opening_recoverable_units.val ∧ 32 < periods.val.length
      | core.result.Result.Err DepletionKernelError.ReservesOverdrawn =>
          0 < input.opening_recoverable_units.val ∧ 0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
          input.opening_recoverable_units.val < depExtractedSum periods.val
      | core.result.Result.Err DepletionKernelError.Overflow =>
          0 < input.opening_recoverable_units.val ∧ 0 < periods.val.length ∧ periods.val.length ≤ 32
      | core.result.Result.Ok a => DepletionOk input periods a ⦄ := by
  unfold evaluate_wasting_asset_depletion
  by_cases hopen0 : input.opening_recoverable_units = 0#u128
  · simp only [hopen0, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hopen0, ↓reduceIte]
    have hopen : 0 < input.opening_recoverable_units.val := by by_contra h; exact hopen0 (by scalar_tac)
    step as ⟨b, hb⟩
    by_cases hemp : b = true
    · simp only [hemp, ↓reduceIte, WP.spec_ok]
      have hlen0 : periods.val.length = 0 := by
        have := hb.mp hemp; simpa [Slice.length] using this
      exact ⟨hopen, hlen0⟩
    · have hb_false : b = false := Bool.eq_false_iff.mpr hemp
      simp only [hb_false, Bool.false_eq_true, ↓reduceIte]
      have hlen_pos : 0 < periods.val.length := by
        by_contra h0
        have hl0 : periods.val.length = 0 := by omega
        have : b = true := hb.mpr (by simpa [Slice.length] using hl0)
        rw [hb_false] at this; cases this
      by_cases htoo : Slice.len periods > MAX_DEPLETION_PERIODS
      · simp only [htoo, ↓reduceIte, WP.spec_ok]
        have h32 : MAX_DEPLETION_PERIODS.val = 32 := by
          unfold MAX_DEPLETION_PERIODS; norm_num
        have hgt32 : 32 < periods.val.length := by
          have : MAX_DEPLETION_PERIODS.val < (Slice.len periods).val := by scalar_tac
          simpa [h32, Slice.length] using this
        exact ⟨hopen, hgt32⟩
      · simp only [htoo, ↓reduceIte]
        have h32 : MAX_DEPLETION_PERIODS.val = 32 := by
          unfold MAX_DEPLETION_PERIODS; norm_num
        have hle32 : periods.val.length ≤ 32 := by
          have : (Slice.len periods).val ≤ MAX_DEPLETION_PERIODS.val := by scalar_tac
          simpa [h32, Slice.length] using this
        have hinit : DepLoopInv input.opening_recoverable_units periods
            { total_extracted := 0#u128, remaining_units := input.opening_recoverable_units,
              reported_ni_acc := SignedAcc256.ZERO, total_reported_dep := 0#u128,
              total_cap_dev := 0#u128, total_amort_dev := 0#u128, total_cash_div := 0#u128 }
            0#usize := by
          have h0u : (0#u128 : Std.U128).val = 0 := by norm_num
          have h0z : (0#usize : Std.Usize).val = 0 := by norm_num
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h0u, h0z, depExtractedSum]
          · simp [h0u]
          · simp [h0z, accVal, SignedAcc256.ZERO, u256Val, depReportedNiSum]
          · simp [h0u, h0z, depReportedDepSum]
          · simp [h0u, h0z, depCapDevSum]
          · simp [h0u, h0z, depAmortDevSum]
          · simp [h0u, h0z, depCashDivSum]
        unfold accumulate_depletion_periods
        apply dep_bind_wp (accumulate_depletion_periods_loop_spec input.opening_recoverable_units periods
          periods.val.length _ 0#usize (by simp) hinit)
        intro r hr
        cases r with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok]
          cases e <;> simp only [DepAccDone] at hr
          · exact ⟨hopen, hlen_pos, hle32, hr⟩
          · exact ⟨hopen, hlen_pos, hle32⟩
        | Ok acc =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          rcases hr with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          apply dep_mono_wp (finalize_depletion_audit_spec input periods (Slice.len periods) acc
            hopen hlen_pos hle32 (by simp) h1 h2 h3 h4 h5 h6 h7)
          intro res hres
          cases res with
          | Err e =>
            subst hres
            exact ⟨hopen, hlen_pos, hle32⟩
          | Ok a => exact hres

/-- Theorem 2: Physical reserve exhaustion conservation and cumulative depletion
    cost ceiling (`total_true_depletion <= depletable_cost_base`). -/
theorem depletion_reserve_exhaustion_conservation
    (input : KernelDepletionInput) (periods : Slice KernelDepletionPeriod)
    (a : KernelDepletionAudit)
    (hok : evaluate_wasting_asset_depletion input periods = Result.ok (core.result.Result.Ok a)) :
    a.total_units_extracted.val + a.remaining_recoverable_units.val =
      input.opening_recoverable_units.val ∧
    a.total_units_extracted.val ≤ input.opening_recoverable_units.val ∧
    ratU128Q a.total_true_depletion ≤ (input.depletable_cost_base.val : ℚ) := by
  have hspec := evaluate_wasting_asset_depletion_spec input periods
  rw [hok, WP.spec_ok] at hspec
  have hcons := hspec.reserve_conservation
  refine ⟨hcons, by omega, ?_⟩
  rw [hspec.true_dep_eq, hspec.unit_cost_eq]
  have hopen_q : (0 : ℚ) < (input.opening_recoverable_units.val : ℚ) := by
    exact_mod_cast hspec.opening_pos
  have hext_le : (a.total_units_extracted.val : ℚ) ≤ (input.opening_recoverable_units.val : ℚ) := by
    exact_mod_cast (show a.total_units_extracted.val ≤ input.opening_recoverable_units.val by
      have := hspec.reserve_conservation; omega)
  have hcost_nn : (0 : ℚ) ≤ (input.depletable_cost_base.val : ℚ) := Nat.cast_nonneg _
  rw [mul_div_assoc', div_le_iff₀ hopen_q]
  nlinarith

/-- Theorem 3: Exact earnings-charge conservation uniting unit-of-production
    depletion understatement, net capitalized development, and restated net
    income. -/
theorem depletion_earnings_charge_conservation
    (input : KernelDepletionInput) (periods : Slice KernelDepletionPeriod)
    (a : KernelDepletionAudit)
    (hok : evaluate_wasting_asset_depletion input periods = Result.ok (core.result.Result.Ok a)) :
    ratVal a.total_earnings_overstatement =
      (ratU128Q a.total_true_depletion - (a.total_reported_depletion.val : ℚ)) +
        ((a.total_capitalized_development.val : ℚ) - (a.total_amortized_development.val : ℚ)) ∧
    ratVal a.restated_net_income + ratVal a.total_earnings_overstatement =
      (a.total_reported_net_income.val : ℚ) := by
  have hspec := evaluate_wasting_asset_depletion_spec input periods
  rw [hok, WP.spec_ok] at hspec
  refine ⟨?_, ?_⟩
  · rw [hspec.overstatement_eq, hspec.dep_under_eq, hspec.net_dev_eq]
    push_cast; ring
  · rw [hspec.restated_ni_eq]; ring

/-- Theorem 4 (Ch. 34 Anaconda Copper / Kennecott / Texas Gulf Sulphur depletion
    omission law): Omitting depletion on positive extraction of a positive cost
    base without excess development amortization strictly overstates reported
    earnings by at least true depletion. -/
theorem depletion_omission_anaconda_artifice_law
    (input : KernelDepletionInput) (periods : Slice KernelDepletionPeriod)
    (a : KernelDepletionAudit)
    (hok : evaluate_wasting_asset_depletion input periods = Result.ok (core.result.Result.Ok a))
    (hcost : 0 < input.depletable_cost_base.val)
    (hext : 0 < a.total_units_extracted.val)
    (homit : a.total_reported_depletion.val = 0)
    (hdev : 0 ≤ a.net_capitalized_development.val) :
    ratVal a.depletion_understatement = ratU128Q a.total_true_depletion ∧
    0 < ratU128Q a.total_true_depletion ∧
    ratU128Q a.total_true_depletion ≤ ratVal a.total_earnings_overstatement ∧
    ratVal a.restated_net_income < (a.total_reported_net_income.val : ℚ) := by
  have hspec := evaluate_wasting_asset_depletion_spec input periods
  rw [hok, WP.spec_ok] at hspec
  have hdu : ratVal a.depletion_understatement = ratU128Q a.total_true_depletion := by
    rw [hspec.dep_under_eq, homit]; simp
  have htd_pos : 0 < ratU128Q a.total_true_depletion := by
    rw [hspec.true_dep_eq, hspec.unit_cost_eq]
    exact mul_pos (by exact_mod_cast hext)
      (div_pos (by exact_mod_cast hcost) (by exact_mod_cast hspec.opening_pos))
  have hdev_q : (0 : ℚ) ≤ (a.net_capitalized_development.val : ℚ) := by exact_mod_cast hdev
  have hov_ge : ratU128Q a.total_true_depletion ≤ ratVal a.total_earnings_overstatement := by
    rw [hspec.overstatement_eq, hdu]; linarith
  refine ⟨hdu, htd_pos, hov_ge, ?_⟩
  rw [hspec.restated_ni_eq]; linarith

/-- Theorem 5 (Ch. 34 Marland Oil 1925-1927 drilling capitalization switch law):
    Shifting intangible drilling/development outlays between capitalization and
    immediate expense shifts reported net income and earnings overstatement by
    the exact same amount while leaving restated net income invariant. -/
theorem depletion_marland_oil_drilling_switch_law
    (input : KernelDepletionInput)
    (p1 p2 : Slice KernelDepletionPeriod) (a1 a2 : KernelDepletionAudit)
    (h1 : evaluate_wasting_asset_depletion input p1 = Result.ok (core.result.Result.Ok a1))
    (h2 : evaluate_wasting_asset_depletion input p2 = Result.ok (core.result.Result.Ok a2))
    (hext : a1.total_units_extracted.val = a2.total_units_extracted.val)
    (hdep : a1.total_reported_depletion.val = a2.total_reported_depletion.val)
    (hshift : a1.total_reported_net_income.val - a2.total_reported_net_income.val =
              a1.net_capitalized_development.val - a2.net_capitalized_development.val) :
    ratVal a1.restated_net_income = ratVal a2.restated_net_income ∧
    ratVal a1.total_earnings_overstatement - ratVal a2.total_earnings_overstatement =
      (a1.net_capitalized_development.val : ℚ) - (a2.net_capitalized_development.val : ℚ) := by
  have hs1 := evaluate_wasting_asset_depletion_spec input p1
  rw [h1, WP.spec_ok] at hs1
  have hs2 := evaluate_wasting_asset_depletion_spec input p2
  rw [h2, WP.spec_ok] at hs2
  have htd_eq : ratU128Q a1.total_true_depletion = ratU128Q a2.total_true_depletion := by
    rw [hs1.true_dep_eq, hs2.true_dep_eq, hs1.unit_cost_eq, hs2.unit_cost_eq, hext]
  have hdu_eq : ratVal a1.depletion_understatement = ratVal a2.depletion_understatement := by
    rw [hs1.dep_under_eq, hs2.dep_under_eq, htd_eq, hdep]
  have hov_diff : ratVal a1.total_earnings_overstatement - ratVal a2.total_earnings_overstatement =
      (a1.net_capitalized_development.val : ℚ) - (a2.net_capitalized_development.val : ℚ) := by
    rw [hs1.overstatement_eq, hs2.overstatement_eq, hdu_eq]; ring
  have hshift_q : (a1.total_reported_net_income.val : ℚ) - (a2.total_reported_net_income.val : ℚ) =
      (a1.net_capitalized_development.val : ℚ) - (a2.net_capitalized_development.val : ℚ) := by
    exact_mod_cast hshift
  refine ⟨?_, hov_diff⟩
  rw [hs1.restated_ni_eq, hs2.restated_ni_eq]
  linarith

/-- Theorem 6 (Ch. 34 dividend return-of-capital conservation and illusion law):
    Cash dividends decompose exhaustively into true-earnings-funded dividends
    plus return-of-capital dividends; whenever dividends are positive and
    exceed restated earnings (even if apparently covered by overstated reported
    earnings), the dividend strictly contains a return of capital. -/
theorem depletion_dividend_return_of_capital_conservation_and_illusion
    (input : KernelDepletionInput) (periods : Slice KernelDepletionPeriod)
    (a : KernelDepletionAudit)
    (hok : evaluate_wasting_asset_depletion input periods = Result.ok (core.result.Result.Ok a)) :
    ratU128Q a.true_earnings_funded_dividends + ratU128Q a.capital_return_dividends =
      (a.total_cash_dividends.val : ℚ) ∧
    (a.dividend_contains_return_of_capital = true ↔
      0 < a.total_cash_dividends.val ∧ ratVal a.restated_net_income < (a.total_cash_dividends.val : ℚ)) ∧
    (0 < a.total_cash_dividends.val →
      (a.total_reported_net_income.val : ℚ) - (a.total_cash_dividends.val : ℚ) <
        ratVal a.total_earnings_overstatement →
      a.dividend_contains_return_of_capital = true ∧ 0 < ratU128Q a.capital_return_dividends) := by
  have hspec := evaluate_wasting_asset_depletion_spec input periods
  rw [hok, WP.spec_ok] at hspec
  refine ⟨hspec.div_conservation, hspec.roc_flag_iff, ?_⟩
  intro hdiv_pos hover
  have hrni_lt : ratVal a.restated_net_income < (a.total_cash_dividends.val : ℚ) := by
    rw [hspec.restated_ni_eq]; linarith
  have hflag : a.dividend_contains_return_of_capital = true :=
    hspec.roc_flag_iff.mpr ⟨hdiv_pos, hrni_lt⟩
  have hfunded_lt : ratU128Q a.true_earnings_funded_dividends < (a.total_cash_dividends.val : ℚ) := by
    rw [hspec.funded_div_eq]
    have hdiv_q : (0 : ℚ) < (a.total_cash_dividends.val : ℚ) := by exact_mod_cast hdiv_pos
    have hmax_lt : max (0 : ℚ) (ratVal a.restated_net_income) < (a.total_cash_dividends.val : ℚ) :=
      max_lt hdiv_q hrni_lt
    exact lt_of_le_of_lt (min_le_right _ _) hmax_lt
  exact ⟨hflag, by linarith [hspec.div_conservation]⟩

/-- Theorem 7 (Ch. 34 implied remaining reserve life conservation):
    Under positive cumulative extraction, elapsed periods plus implied
    remaining reserve life equal total opening reserves divided by average
    per-period extraction rate; under zero extraction, reserve life is `none`. -/
theorem depletion_remaining_life_conservation
    (input : KernelDepletionInput) (periods : Slice KernelDepletionPeriod)
    (a : KernelDepletionAudit)
    (hok : evaluate_wasting_asset_depletion input periods = Result.ok (core.result.Result.Ok a)) :
    (a.total_units_extracted.val = 0 → a.remaining_reserve_life_periods = none) ∧
    (0 < a.total_units_extracted.val →
      ∃ life, a.remaining_reserve_life_periods = some life ∧
        (a.period_count.val : ℚ) + ratU128Q life =
          (input.opening_recoverable_units.val : ℚ) /
            ((a.total_units_extracted.val : ℚ) / (a.period_count.val : ℚ))) := by
  have hspec := evaluate_wasting_asset_depletion_spec input periods
  rw [hok, WP.spec_ok] at hspec
  have hls := hspec.life_spec
  refine ⟨?_, ?_⟩
  · intro hext0
    cases hl : a.remaining_reserve_life_periods with
    | none => rfl
    | some life => rw [hl] at hls; omega
  · intro hext_pos
    cases hl : a.remaining_reserve_life_periods with
    | none => rw [hl] at hls; omega
    | some life =>
      rw [hl] at hls
      rcases hls with ⟨_, _, _, hl_eq⟩
      refine ⟨life, rfl, ?_⟩
      rw [hl_eq]
      have hext_q : (a.total_units_extracted.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hext_pos)
      have hpc_q : (a.period_count.val : ℚ) ≠ 0 := by
        have : 0 < a.period_count.val := by rw [hspec.period_count_eq]; exact hspec.period_count_pos
        exact_mod_cast (Nat.ne_of_gt this)
      have hcons_q : (a.total_units_extracted.val : ℚ) + (a.remaining_recoverable_units.val : ℚ) =
          (input.opening_recoverable_units.val : ℚ) := by
        exact_mod_cast hspec.reserve_conservation
      rw [← hcons_q]
      field_simp [hext_q, hpc_q]

/-- Theorem 8: True unit-of-production depletion is monotone non-decreasing in
    both depletable cost base and cumulative physical units extracted (holding
    opening recoverable reserves fixed). -/
theorem depletion_cost_base_and_extraction_monotonicity
    (in1 in2 : KernelDepletionInput)
    (p1 p2 : Slice KernelDepletionPeriod) (a1 a2 : KernelDepletionAudit)
    (h1 : evaluate_wasting_asset_depletion in1 p1 = Result.ok (core.result.Result.Ok a1))
    (h2 : evaluate_wasting_asset_depletion in2 p2 = Result.ok (core.result.Result.Ok a2))
    (hopen : in1.opening_recoverable_units = in2.opening_recoverable_units)
    (hcost : in1.depletable_cost_base.val ≤ in2.depletable_cost_base.val)
    (hext : a1.total_units_extracted.val ≤ a2.total_units_extracted.val) :
    ratU128Q a1.unit_depletion_cost ≤ ratU128Q a2.unit_depletion_cost ∧
    ratU128Q a1.total_true_depletion ≤ ratU128Q a2.total_true_depletion := by
  have hs1 := evaluate_wasting_asset_depletion_spec in1 p1
  rw [h1, WP.spec_ok] at hs1
  have hs2 := evaluate_wasting_asset_depletion_spec in2 p2
  rw [h2, WP.spec_ok] at hs2
  have hopen_q : (0 : ℚ) < (in1.opening_recoverable_units.val : ℚ) := by
    exact_mod_cast hs1.opening_pos
  have huc_le : ratU128Q a1.unit_depletion_cost ≤ ratU128Q a2.unit_depletion_cost := by
    rw [hs1.unit_cost_eq, hs2.unit_cost_eq, ← hopen]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcost) (le_of_lt hopen_q)
  refine ⟨huc_le, ?_⟩
  rw [hs1.true_dep_eq, hs2.true_dep_eq]
  have huc1_nn : 0 ≤ ratU128Q a1.unit_depletion_cost := by
    rw [hs1.unit_cost_eq]; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hopen_q)
  have hext_q : (a1.total_units_extracted.val : ℚ) ≤ (a2.total_units_extracted.val : ℚ) := by
    exact_mod_cast hext
  exact mul_le_mul hext_q huc_le huc1_nn (Nat.cast_nonneg _)

end SecurityAnalysis
