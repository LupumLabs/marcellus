/-
  Machine-checked proofs of Ch. 45 near-term debt maturity walls, Stokely
  Brothers augmented current ratio compression, bank-debt concentration,
  Brooklyn-Manhattan Transit dividend-suspension cure, and Fisk Rubber
  peak-refinancing-shortfall sufficiency and sharpness (Graham and Dodd,
  Security Analysis, Ch. 45, pp. 591-600).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.Participating

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.debt_maturity

namespace SecurityAnalysis

/-- Sum of scheduled maturing funded-debt principal across horizons. -/
def matPrincSum : List KernelMaturityHorizon → ℕ
  | [] => 0
  | h :: hs => h.scheduled_principal_maturing.val + matPrincSum hs

/-- Sum of mandatory sinking-fund payments across horizons. -/
def matSinkSum : List KernelMaturityHorizon → ℕ
  | [] => 0
  | h :: hs => h.sinking_fund_payment.val + matSinkSum hs

/-- Sum of projected operating cash flow after capex across horizons. -/
def matOcfSum : List KernelMaturityHorizon → Int
  | [] => 0
  | h :: hs => h.projected_operating_cash_after_capex.val + matOcfSum hs

/-- Sum of scheduled preferred and common cash dividends across horizons. -/
def matDivSum : List KernelMaturityHorizon → ℕ
  | [] => 0
  | h :: hs => h.scheduled_dividends.val + matDivSum hs

/-- Cumulative pre-dividend cash balance immediately after horizon `k` (0-indexed). -/
def matPreCashAt (cash0 : ℕ) (l : List KernelMaturityHorizon) (k : ℕ) : Int :=
  (cash0 : Int) + matOcfSum (l.take (k + 1)) -
    ((matPrincSum (l.take (k + 1)) + matSinkSum (l.take (k + 1))) : Int)

/-- Cumulative post-dividend cash balance immediately after horizon `k` (0-indexed). -/
def matPostCashAt (cash0 : ℕ) (l : List KernelMaturityHorizon) (k : ℕ) : Int :=
  matPreCashAt cash0 l k - (matDivSum (l.take (k + 1)) : Int)

private theorem matPrincSum_take_succ (l : List KernelMaturityHorizon) (k : ℕ) (hk : k < l.length) :
    matPrincSum (l.take (k + 1)) = matPrincSum (l.take k) + l[k].scheduled_principal_maturing.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [matPrincSum]
  | cons x xs ih => simp [matPrincSum, ih]; omega

private theorem matSinkSum_take_succ (l : List KernelMaturityHorizon) (k : ℕ) (hk : k < l.length) :
    matSinkSum (l.take (k + 1)) = matSinkSum (l.take k) + l[k].sinking_fund_payment.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [matSinkSum]
  | cons x xs ih => simp [matSinkSum, ih]; omega

private theorem matOcfSum_take_succ (l : List KernelMaturityHorizon) (k : ℕ) (hk : k < l.length) :
    matOcfSum (l.take (k + 1)) = matOcfSum (l.take k) + l[k].projected_operating_cash_after_capex.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [matOcfSum]
  | cons x xs ih => simp [matOcfSum, ih]; omega

private theorem matDivSum_take_succ (l : List KernelMaturityHorizon) (k : ℕ) (hk : k < l.length) :
    matDivSum (l.take (k + 1)) = matDivSum (l.take k) + l[k].scheduled_dividends.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [matDivSum]
  | cons x xs ih => simp [matDivSum, ih]; omega

private theorem matDivSum_mono_prefix (l : List KernelMaturityHorizon) (a b : ℕ) (hab : a ≤ b) :
    matDivSum (l.take a) ≤ matDivSum (l.take b) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have h1 := ih hlt
      by_cases hbl : b < l.length
      · rw [matDivSum_take_succ l b hbl]; omega
      · have hge : l.length ≤ b := by omega
        have ht1 : l.take (b + 1) = l := List.take_of_length_le (by omega)
        have ht2 : l.take b = l := List.take_of_length_le hge
        rw [ht1]
        rw [ht2] at h1
        exact h1
    · have haeq : a = b + 1 := by omega
      rw [haeq]

private theorem dm_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem dm_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem dm_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have h2 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast hcross

private theorem dm_checked_add_wp (a b : Std.U128) :
    (lift (U128.checked_add a b)) ⦃ opt =>
      match opt with
      | none => True
      | some c => c.val = a.val + b.val ⦄ := by
  step as ⟨o, ho⟩
  cases o with
  | none => trivial
  | some c => exact ho.2.1

private theorem dm_add_u256_spec (a b : U256) :
    debt_maturity.add_u256 a b ⦃ opt =>
      match opt with
      | none => True
      | some out => u256Val out = u256Val a + u256Val b ⦄ := by
  unfold debt_maturity.add_u256
  apply dm_bind_wp (add_u256_u128_spec a b.lo)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some s =>
    dsimp only at ho
    apply dm_bind_wp (dm_checked_add_wp s.hi b.hi)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some hi =>
      dsimp only at ho1
      simp only [WP.spec_ok]
      unfold u256Val at ho ⊢
      dsimp only
      generalize (2 ^ 128 : ℕ) = R at ho ⊢
      rw [ho1]
      linarith

private theorem cmp_signed_acc256_spec (a b : SignedAcc256) :
    cmp_signed_acc256 a b ⦃ opt =>
      match opt with
      | none => True
      | some ro =>
          (ro = RatioOrdering.Less ↔ accVal a < accVal b) ∧
          (ro = RatioOrdering.Equal ↔ accVal a = accVal b) ∧
          (ro = RatioOrdering.Greater ↔ accVal b < accVal a) ⦄ := by
  unfold cmp_signed_acc256
  apply dm_bind_wp (dm_add_u256_spec a.pos b.neg)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some lhs =>
    dsimp only at ho
    apply dm_bind_wp (dm_add_u256_spec b.pos a.neg)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some rhs =>
      dsimp only at ho1
      apply dm_bind_wp (cmp_u256_spec lhs rhs)
      intro ro hro
      rcases hro with ⟨hlt, heq, hgt⟩
      simp only [WP.spec_ok]
      have h_lhs : (u256Val lhs : Int) = (u256Val a.pos : Int) + (u256Val b.neg : Int) := by
        exact_mod_cast ho
      have h_rhs : (u256Val rhs : Int) = (u256Val b.pos : Int) + (u256Val a.neg : Int) := by
        exact_mod_cast ho1
      unfold accVal
      refine ⟨?_, ?_, ?_⟩
      · rw [hlt]
        change u256Val lhs < u256Val rhs ↔ _
        have : u256Val lhs < u256Val rhs ↔ (u256Val lhs : Int) < (u256Val rhs : Int) := by
          exact_mod_cast Iff.rfl
        rw [this, h_lhs, h_rhs]; constructor <;> intro h <;> linarith
      · rw [heq]
        change u256Val lhs = u256Val rhs ↔ _
        have : u256Val lhs = u256Val rhs ↔ (u256Val lhs : Int) = (u256Val rhs : Int) := by
          exact_mod_cast Iff.rfl
        rw [this, h_lhs, h_rhs]; constructor <;> intro h <;> linarith
      · rw [hgt]
        change u256Val rhs < u256Val lhs ↔ _
        have : u256Val rhs < u256Val lhs ↔ (u256Val rhs : Int) < (u256Val lhs : Int) := by
          exact_mod_cast Iff.rfl
        rw [this, h_lhs, h_rhs]; constructor <;> intro h <;> linarith

private theorem update_min_acc_spec
    (initialized : Bool) (current_min candidate : SignedAcc256) :
    update_min_acc initialized current_min candidate ⦃ res =>
      match res with
      | core.result.Result.Err e => e = DebtMaturityKernelError.Overflow
      | core.result.Result.Ok out =>
          if initialized then accVal out = min (accVal candidate) (accVal current_min)
          else accVal out = accVal candidate ⦄ := by
  unfold update_min_acc
  by_cases hinit : initialized = true
  · simp only [hinit, ↓reduceIte]
    apply dm_bind_wp (cmp_signed_acc256_spec candidate current_min)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some ord =>
      dsimp only at ho
      rcases ho with ⟨hlt, heq, hgt⟩
      cases ord with
      | Less =>
        simp only [WP.spec_ok]
        have h : accVal candidate < accVal current_min := hlt.mp rfl
        exact (min_eq_left (le_of_lt h)).symm
      | Equal =>
        simp only [WP.spec_ok]
        have h : accVal candidate = accVal current_min := heq.mp rfl
        exact (min_eq_right (le_of_eq h.symm)).symm
      | Greater =>
        simp only [WP.spec_ok]
        have h : accVal current_min < accVal candidate := hgt.mp rfl
        exact (min_eq_right (le_of_lt h)).symm
  · have hinit_f : initialized = false := Bool.eq_false_iff.mpr hinit
    simp only [hinit_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

private theorem step_maturity_horizon_spec
    (acc : MaturityAcc) (h : KernelMaturityHorizon) (idx : Std.Usize) :
    step_maturity_horizon acc h idx ⦃ res =>
      match res with
      | core.result.Result.Err e => e = DebtMaturityKernelError.Overflow
      | core.result.Result.Ok next =>
          next.total_principal.val = acc.total_principal.val + h.scheduled_principal_maturing.val ∧
          next.total_sinking.val = acc.total_sinking.val + h.sinking_fund_payment.val ∧
          next.total_near_term.val =
            acc.total_near_term.val + (h.scheduled_principal_maturing.val + h.sinking_fund_payment.val) ∧
          accVal next.ocf_acc = accVal acc.ocf_acc + h.projected_operating_cash_after_capex.val ∧
          next.total_dividends.val = acc.total_dividends.val + h.scheduled_dividends.val ∧
          accVal next.pre_div_cash_acc =
            accVal acc.pre_div_cash_acc + h.projected_operating_cash_after_capex.val -
              ((h.scheduled_principal_maturing.val + h.sinking_fund_payment.val) : Int) ∧
          accVal next.post_div_cash_acc =
            accVal acc.post_div_cash_acc + h.projected_operating_cash_after_capex.val -
              ((h.scheduled_principal_maturing.val + h.sinking_fund_payment.val) : Int) -
              (h.scheduled_dividends.val : Int) ∧
          (if acc.initialized then
            accVal next.min_pre_div = min (accVal next.pre_div_cash_acc) (accVal acc.min_pre_div) ∧
            accVal next.min_post_div = min (accVal next.post_div_cash_acc) (accVal acc.min_post_div)
           else
            accVal next.min_pre_div = accVal next.pre_div_cash_acc ∧
            accVal next.min_post_div = accVal next.post_div_cash_acc) ∧
          (match acc.first_wall with
           | some w => next.first_wall = some w
           | none =>
               (accVal next.pre_div_cash_acc < 0 → next.first_wall = some idx) ∧
               (0 ≤ accVal next.pre_div_cash_acc → next.first_wall = none)) ∧
          next.initialized = true ⦄ := by
  unfold step_maturity_horizon
  apply dm_bind_wp (dm_checked_add_wp h.scheduled_principal_maturing h.sinking_fund_payment)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some ds =>
    dsimp only at ho
    apply dm_bind_wp (dm_checked_add_wp acc.total_principal h.scheduled_principal_maturing)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some tp =>
      dsimp only at ho1
      apply dm_bind_wp (dm_checked_add_wp acc.total_sinking h.sinking_fund_payment)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some ts =>
        dsimp only at ho2
        apply dm_bind_wp (dm_checked_add_wp acc.total_near_term ds)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some tnt =>
          dsimp only at ho3
          apply dm_bind_wp (acc_add_i128_spec acc.ocf_acc h.projected_operating_cash_after_capex)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some ocf =>
            dsimp only at ho4
            apply dm_bind_wp (dm_checked_add_wp acc.total_dividends h.scheduled_dividends)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some tdiv =>
              dsimp only at ho5
              apply dm_bind_wp (acc_add_i128_spec acc.pre_div_cash_acc h.projected_operating_cash_after_capex)
              intro o6 ho6
              cases o6 with
              | none => simp only [WP.spec_ok]
              | some pre0 =>
                dsimp only at ho6
                apply dm_bind_wp (add_u256_u128_spec pre0.neg ds)
                intro o7 ho7
                cases o7 with
                | none => simp only [WP.spec_ok]
                | some pre_neg =>
                  dsimp only at ho7
                  apply dm_bind_wp (acc_add_i128_spec acc.post_div_cash_acc h.projected_operating_cash_after_capex)
                  intro o8 ho8
                  cases o8 with
                  | none => simp only [WP.spec_ok]
                  | some post0 =>
                    dsimp only at ho8
                    apply dm_bind_wp (add_u256_u128_spec post0.neg ds)
                    intro o9 ho9
                    cases o9 with
                    | none => simp only [WP.spec_ok]
                    | some post_neg0 =>
                      dsimp only at ho9
                      apply dm_bind_wp (add_u256_u128_spec post_neg0 h.scheduled_dividends)
                      intro o10 ho10
                      cases o10 with
                      | none => simp only [WP.spec_ok]
                      | some post_neg =>
                        dsimp only at ho10
                        have hpre_val : accVal { pre0 with neg := pre_neg } =
                            accVal acc.pre_div_cash_acc + h.projected_operating_cash_after_capex.val -
                              ((h.scheduled_principal_maturing.val + h.sinking_fund_payment.val) : Int) := by
                          unfold accVal at ho6 ⊢
                          dsimp only
                          have hneg_i : (u256Val pre_neg : Int) = (u256Val pre0.neg : Int) + (ds.val : Int) := by
                            exact_mod_cast ho7
                          have hds_i : (ds.val : Int) =
                              (h.scheduled_principal_maturing.val : Int) + (h.sinking_fund_payment.val : Int) := by
                            exact_mod_cast ho
                          linarith
                        have hpost_val : accVal { post0 with neg := post_neg } =
                            accVal acc.post_div_cash_acc + h.projected_operating_cash_after_capex.val -
                              ((h.scheduled_principal_maturing.val + h.sinking_fund_payment.val) : Int) -
                              (h.scheduled_dividends.val : Int) := by
                          unfold accVal at ho8 ⊢
                          dsimp only
                          have hneg0_i : (u256Val post_neg0 : Int) = (u256Val post0.neg : Int) + (ds.val : Int) := by
                            exact_mod_cast ho9
                          have hneg_i : (u256Val post_neg : Int) = (u256Val post_neg0 : Int) + (h.scheduled_dividends.val : Int) := by
                            exact_mod_cast ho10
                          have hds_i : (ds.val : Int) =
                              (h.scheduled_principal_maturing.val : Int) + (h.sinking_fund_payment.val : Int) := by
                            exact_mod_cast ho
                          linarith
                        apply dm_bind_wp (update_min_acc_spec acc.initialized acc.min_pre_div { pre0 with neg := pre_neg })
                        intro r hr
                        cases r with
                        | Err e =>
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                            bind_tc_ok, WP.spec_ok]
                          exact hr
                        | Ok val =>
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                          apply dm_bind_wp (update_min_acc_spec acc.initialized acc.min_post_div { post0 with neg := post_neg })
                          intro r1 hr1
                          cases r1 with
                          | Err e =>
                            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                              bind_tc_ok, WP.spec_ok]
                            exact hr1
                          | Ok val1 =>
                            simp only [bind_tc_ok]
                            have hmin_pair : if acc.initialized then
                                accVal val = min (accVal { pre0 with neg := pre_neg }) (accVal acc.min_pre_div) ∧
                                accVal val1 = min (accVal { post0 with neg := post_neg }) (accVal acc.min_post_div)
                              else
                                accVal val = accVal { pre0 with neg := pre_neg } ∧
                                accVal val1 = accVal { post0 with neg := post_neg } := by
                              cases hinit : acc.initialized <;> simp only [hinit, Bool.false_eq_true, ↓reduceIte] at hr hr1 ⊢
                              · exact ⟨hr, hr1⟩
                              · exact ⟨hr, hr1⟩
                            cases hfw : acc.first_wall with
                            | some w =>
                              simp only [WP.spec_ok]
                              exact ⟨ho1, ho2, by rw [ho3, ho], ho4, ho5,
                                hpre_val, hpost_val, hmin_pair, trivial, trivial⟩
                            | none =>
                              apply dm_bind_wp (cmp_u256_spec pre0.pos pre_neg)
                              intro ro hro
                              rcases hro with ⟨hlt, heq, hgt⟩
                              cases ro with
                              | Less =>
                                have hneg_pre : accVal { pre0 with neg := pre_neg } < 0 := by
                                  have hlt_n : u256Val pre0.pos < u256Val pre_neg := hlt.mp rfl
                                  have hlt_i : (u256Val pre0.pos : Int) < (u256Val pre_neg : Int) := by
                                    exact_mod_cast hlt_n
                                  unfold accVal; dsimp only; linarith
                                simp only [WP.spec_ok]
                                exact ⟨ho1, ho2, by rw [ho3, ho], ho4, ho5,
                                  hpre_val, hpost_val, hmin_pair,
                                  ⟨fun _ => trivial, fun hge => by linarith⟩, trivial⟩
                              | Equal =>
                                have hzero_pre : accVal { pre0 with neg := pre_neg } = 0 := by
                                  have heq_n : u256Val pre0.pos = u256Val pre_neg := heq.mp rfl
                                  have heq_i : (u256Val pre0.pos : Int) = (u256Val pre_neg : Int) := by
                                    exact_mod_cast heq_n
                                  unfold accVal; dsimp only; linarith
                                simp only [WP.spec_ok]
                                exact ⟨ho1, ho2, by rw [ho3, ho], ho4, ho5,
                                  hpre_val, hpost_val, hmin_pair,
                                  ⟨fun hlt_z => by linarith, fun _ => trivial⟩, trivial⟩
                              | Greater =>
                                have hpos_pre : 0 < accVal { pre0 with neg := pre_neg } := by
                                  have hgt_n : u256Val pre_neg < u256Val pre0.pos := hgt.mp rfl
                                  have hgt_i : (u256Val pre_neg : Int) < (u256Val pre0.pos : Int) := by
                                    exact_mod_cast hgt_n
                                  unfold accVal; dsimp only; linarith
                                simp only [WP.spec_ok]
                                exact ⟨ho1, ho2, by rw [ho3, ho], ho4, ho5,
                                  hpre_val, hpost_val, hmin_pair,
                                  ⟨fun hlt_z => by linarith, fun _ => trivial⟩, trivial⟩

private def MatLoopInv (cash0 : ℕ) (horizons : Slice KernelMaturityHorizon)
    (acc : MaturityAcc) (idx : Std.Usize) : Prop :=
  idx.val ≤ horizons.val.length ∧
  acc.initialized = decide (0 < idx.val) ∧
  acc.total_principal.val = matPrincSum (horizons.val.take idx.val) ∧
  acc.total_sinking.val = matSinkSum (horizons.val.take idx.val) ∧
  acc.total_near_term.val = acc.total_principal.val + acc.total_sinking.val ∧
  accVal acc.ocf_acc = matOcfSum (horizons.val.take idx.val) ∧
  acc.total_dividends.val = matDivSum (horizons.val.take idx.val) ∧
  accVal acc.pre_div_cash_acc =
    (cash0 : Int) + accVal acc.ocf_acc - (acc.total_near_term.val : Int) ∧
  accVal acc.post_div_cash_acc =
    accVal acc.pre_div_cash_acc - (acc.total_dividends.val : Int) ∧
  (0 < idx.val →
    (∀ k < idx.val, accVal acc.min_pre_div ≤ matPreCashAt cash0 horizons.val k) ∧
    (∃ k < idx.val, accVal acc.min_pre_div = matPreCashAt cash0 horizons.val k) ∧
    (∀ k < idx.val, accVal acc.min_post_div ≤ matPostCashAt cash0 horizons.val k) ∧
    (∃ k < idx.val, accVal acc.min_post_div = matPostCashAt cash0 horizons.val k)) ∧
  (match acc.first_wall with
   | none => ∀ k < idx.val, 0 ≤ matPreCashAt cash0 horizons.val k
   | some w =>
       w.val < idx.val ∧
       matPreCashAt cash0 horizons.val w.val < 0 ∧
       ∀ k < w.val, 0 ≤ matPreCashAt cash0 horizons.val k)

private def MatAccDone (cash0 : ℕ) (horizons : Slice KernelMaturityHorizon)
    (res : core.result.Result MaturityAcc DebtMaturityKernelError) : Prop :=
  match res with
  | core.result.Result.Err e => e = DebtMaturityKernelError.Overflow
  | core.result.Result.Ok acc =>
      acc.total_principal.val = matPrincSum horizons.val ∧
      acc.total_sinking.val = matSinkSum horizons.val ∧
      acc.total_near_term.val = acc.total_principal.val + acc.total_sinking.val ∧
      accVal acc.ocf_acc = matOcfSum horizons.val ∧
      acc.total_dividends.val = matDivSum horizons.val ∧
      accVal acc.pre_div_cash_acc =
        (cash0 : Int) + accVal acc.ocf_acc - (acc.total_near_term.val : Int) ∧
      accVal acc.post_div_cash_acc =
        accVal acc.pre_div_cash_acc - (acc.total_dividends.val : Int) ∧
      (0 < horizons.val.length →
        (∀ k < horizons.val.length, accVal acc.min_pre_div ≤ matPreCashAt cash0 horizons.val k) ∧
        (∃ k < horizons.val.length, accVal acc.min_pre_div = matPreCashAt cash0 horizons.val k) ∧
        (∀ k < horizons.val.length, accVal acc.min_post_div ≤ matPostCashAt cash0 horizons.val k) ∧
        (∃ k < horizons.val.length, accVal acc.min_post_div = matPostCashAt cash0 horizons.val k)) ∧
      (match acc.first_wall with
       | none => ∀ k < horizons.val.length, 0 ≤ matPreCashAt cash0 horizons.val k
       | some w =>
           w.val < horizons.val.length ∧
           matPreCashAt cash0 horizons.val w.val < 0 ∧
           ∀ k < w.val, 0 ≤ matPreCashAt cash0 horizons.val k)

private theorem accumulate_maturity_horizons_loop_body_done_spec
    (cash0 : ℕ) (horizons : Slice KernelMaturityHorizon)
    (acc : MaturityAcc) (idx : Std.Usize)
    (hinv : MatLoopInv cash0 horizons acc idx)
    (hd : idx.val = horizons.val.length) :
    accumulate_maturity_horizons_loop.body horizons acc idx ⦃ cf =>
      ∃ res, cf = done res ∧ MatAccDone cash0 horizons res ⦄ := by
  unfold accumulate_maturity_horizons_loop.body
  have hnotlt : ¬ (idx < Slice.len horizons) := by scalar_tac
  simp only [hnotlt, ↓reduceIte, WP.spec_ok]
  refine ⟨core.result.Result.Ok acc, rfl, ?_⟩
  rcases hinv with ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have htake : horizons.val.take idx.val = horizons.val := by rw [hd, List.take_length]
  rw [htake] at h1 h2 h4 h5
  rw [hd] at h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem accumulate_maturity_horizons_loop_body_step_spec
    (cash0 : ℕ) (horizons : Slice KernelMaturityHorizon)
    (acc : MaturityAcc) (idx : Std.Usize)
    (hinv : MatLoopInv cash0 horizons acc idx)
    (hlt : idx.val < horizons.val.length) :
    accumulate_maturity_horizons_loop.body horizons acc idx ⦃ cf =>
      match cf with
      | cont (acc', idx') =>
          idx'.val = idx.val + 1 ∧ MatLoopInv cash0 horizons acc' idx'
      | done res => MatAccDone cash0 horizons res ⦄ := by
  unfold accumulate_maturity_horizons_loop.body
  have hlt_u : idx < Slice.len horizons := by scalar_tac
  simp only [hlt_u, ↓reduceIte]
  step as ⟨kmh, hkmh⟩
  apply dm_bind_wp (step_maturity_horizon_spec acc kmh idx)
  intro r hr
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, WP.spec_ok]
    exact hr
  | Ok next =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hidx_max : idx.val + 1 ≤ Usize.max := by
      have hlen : horizons.val.length ≤ Usize.max := horizons.property
      omega
    step as ⟨idx1, hidx1⟩
    rcases hinv with ⟨_, hinit, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rcases hr with ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hmin, hfw, hninit⟩
    have htp : next.total_principal.val = matPrincSum (horizons.val.take (idx.val + 1)) := by
      rw [matPrincSum_take_succ horizons.val idx.val hlt, ← h1]; simpa [hkmh] using hn1
    have hts : next.total_sinking.val = matSinkSum (horizons.val.take (idx.val + 1)) := by
      rw [matSinkSum_take_succ horizons.val idx.val hlt, ← h2]; simpa [hkmh] using hn2
    have htnt : next.total_near_term.val = next.total_principal.val + next.total_sinking.val := by
      rw [hn3, h3, hn1, hn2]; ring
    have hocf : accVal next.ocf_acc = matOcfSum (horizons.val.take (idx.val + 1)) := by
      rw [matOcfSum_take_succ horizons.val idx.val hlt, ← h4]; simpa [hkmh] using hn4
    have hdiv : next.total_dividends.val = matDivSum (horizons.val.take (idx.val + 1)) := by
      rw [matDivSum_take_succ horizons.val idx.val hlt, ← h5]; simpa [hkmh] using hn5
    have hpre_eq : accVal next.pre_div_cash_acc =
        (cash0 : Int) + accVal next.ocf_acc - (next.total_near_term.val : Int) := by
      have ht1 : (next.total_near_term.val : Int) =
          (acc.total_near_term.val : Int) +
            ((kmh.scheduled_principal_maturing.val + kmh.sinking_fund_payment.val) : Int) := by
        exact_mod_cast hn3
      linarith
    have hpost_eq : accVal next.post_div_cash_acc =
        accVal next.pre_div_cash_acc - (next.total_dividends.val : Int) := by
      have hd1 : (next.total_dividends.val : Int) =
          (acc.total_dividends.val : Int) + (kmh.scheduled_dividends.val : Int) := by
        exact_mod_cast hn5
      linarith
    have hpre_at : accVal next.pre_div_cash_acc = matPreCashAt cash0 horizons.val idx.val := by
      unfold matPreCashAt
      rw [hpre_eq, hocf, htnt, htp, hts]
      push_cast; rfl
    have hpost_at : accVal next.post_div_cash_acc = matPostCashAt cash0 horizons.val idx.val := by
      unfold matPostCashAt
      rw [hpost_eq, hpre_at, hdiv]
    have hidx1_le : idx1.val ≤ horizons.val.length := by rw [hidx1]; exact Nat.succ_le_of_lt hlt
    have hidx_lt_idx1 : idx.val < idx1.val := by rw [hidx1]; exact Nat.lt_succ_self _
    refine ⟨hidx1, hidx1_le, ?_, by rw [hidx1]; exact htp, by rw [hidx1]; exact hts, htnt,
      by rw [hidx1]; exact hocf, by rw [hidx1]; exact hdiv, hpre_eq, hpost_eq, ?_, ?_⟩
    · rw [hninit, hidx1]; simp
    · intro _
      by_cases hidx0 : idx.val = 0
      · have hinit_f : acc.initialized = false := by rw [hinit, hidx0]; decide
        simp only [hinit_f, Bool.false_eq_true, ↓reduceIte] at hmin
        have hk_eq0 : ∀ k, k < idx1.val → k = idx.val := by
          intro k hk; rw [hidx1, hidx0] at hk; rw [hidx0]; exact Nat.lt_one_iff.mp hk
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          rw [hk_eq0 k hk, hmin.1, hpre_at]
        · exact ⟨idx.val, hidx_lt_idx1, by rw [hmin.1, hpre_at]⟩
        · intro k hk
          rw [hk_eq0 k hk, hmin.2, hpost_at]
        · exact ⟨idx.val, hidx_lt_idx1, by rw [hmin.2, hpost_at]⟩
      · have hidx_pos : 0 < idx.val := Nat.pos_of_ne_zero hidx0
        have hinit_t : acc.initialized = true := by rw [hinit]; exact decide_eq_true hidx_pos
        simp only [hinit_t, ↓reduceIte] at hmin
        rcases h8 hidx_pos with ⟨hpre_le, ⟨kp, hkp_lt, hkp_eq⟩, hpost_le, ⟨kq, hkq_lt, hkq_eq⟩⟩
        have hk_lt_of_ne : ∀ k, k < idx1.val → k ≠ idx.val → k < idx.val := by
          intro k hk hne; rw [hidx1] at hk; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          rw [hmin.1]
          by_cases hkeq : k = idx.val
          · rw [hkeq, ← hpre_at]; exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hpre_le k (hk_lt_of_ne k hk hkeq))
        · rw [hmin.1]
          by_cases hcmp : accVal next.pre_div_cash_acc ≤ accVal acc.min_pre_div
          · exact ⟨idx.val, hidx_lt_idx1, by rw [min_eq_left hcmp, hpre_at]⟩
          · exact ⟨kp, Nat.lt_trans hkp_lt hidx_lt_idx1, by rw [min_eq_right (le_of_not_ge hcmp), hkp_eq]⟩
        · intro k hk
          rw [hmin.2]
          by_cases hkeq : k = idx.val
          · rw [hkeq, ← hpost_at]; exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hpost_le k (hk_lt_of_ne k hk hkeq))
        · rw [hmin.2]
          by_cases hcmp : accVal next.post_div_cash_acc ≤ accVal acc.min_post_div
          · exact ⟨idx.val, hidx_lt_idx1, by rw [min_eq_left hcmp, hpost_at]⟩
          · exact ⟨kq, Nat.lt_trans hkq_lt hidx_lt_idx1, by rw [min_eq_right (le_of_not_ge hcmp), hkq_eq]⟩
    · cases hfw_acc : acc.first_wall with
      | some w =>
        rw [hfw_acc] at h9 hfw
        rw [hfw]
        exact ⟨Nat.lt_trans h9.1 hidx_lt_idx1, h9.2.1, h9.2.2⟩
      | none =>
        rw [hfw_acc] at h9 hfw
        by_cases hneg : accVal next.pre_div_cash_acc < 0
        · rw [hfw.1 hneg]
          refine ⟨hidx_lt_idx1, by rw [← hpre_at]; exact hneg, h9⟩
        · have hge : 0 ≤ accVal next.pre_div_cash_acc := Int.not_lt.mp hneg
          rw [hfw.2 hge]
          intro k hk
          by_cases hkeq : k = idx.val
          · rw [hkeq, ← hpre_at]; exact hge
          · rw [hidx1] at hk
            exact h9 k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkeq)

private theorem accumulate_maturity_horizons_loop_spec
    (cash0 : ℕ) (horizons : Slice KernelMaturityHorizon) :
    ∀ (rem : ℕ) (acc : MaturityAcc) (idx : Std.Usize),
      horizons.val.length - idx.val = rem →
      MatLoopInv cash0 horizons acc idx →
      accumulate_maturity_horizons_loop horizons acc idx ⦃ res =>
        MatAccDone cash0 horizons res ⦄
  | 0, acc, idx, hrem, hinv => by
    have hd : idx.val = horizons.val.length := by have := hinv.1; omega
    unfold accumulate_maturity_horizons_loop
    rw [loop]
    obtain ⟨cf, hcf_eq, res, hcf_done, hdone⟩ :=
      WP.spec_imp_exists (accumulate_maturity_horizons_loop_body_done_spec cash0 horizons acc idx hinv hd)
    dsimp only
    rw [hcf_eq, hcf_done, WP.spec_ok]
    exact hdone
  | rem + 1, acc, idx, hrem, hinv => by
    have hlt : idx.val < horizons.val.length := by omega
    unfold accumulate_maturity_horizons_loop
    rw [loop]
    obtain ⟨cf, hcf_eq, hcf_post⟩ :=
      WP.spec_imp_exists (accumulate_maturity_horizons_loop_body_step_spec cash0 horizons acc idx hinv hlt)
    dsimp only
    rw [hcf_eq]
    cases cf with
    | done res =>
      simp only [WP.spec_ok]
      exact hcf_post
    | cont st =>
      rcases st with ⟨acc', idx'⟩
      rcases hcf_post with ⟨hidx', hinv'⟩
      exact accumulate_maturity_horizons_loop_spec cash0 horizons rem acc' idx' (by omega) hinv'

private theorem accumulate_maturity_horizons_spec
    (opening_cash : Std.U128) (horizons : Slice KernelMaturityHorizon) :
    accumulate_maturity_horizons opening_cash horizons ⦃ res =>
      MatAccDone opening_cash.val horizons res ⦄ := by
  unfold accumulate_maturity_horizons
  step as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok, MatAccDone]
  | some init_pos =>
    dsimp only at ho
    have hzero_u : u256Val SignedAcc256.ZERO.pos = 0 := by simp [SignedAcc256.ZERO, u256Val]
    have hzero_n : u256Val SignedAcc256.ZERO.neg = 0 := by simp [SignedAcc256.ZERO, u256Val]
    have hinit_pos : u256Val init_pos = opening_cash.val := by rw [ho, hzero_u, zero_add]
    have hinit : MatLoopInv opening_cash.val horizons
        { total_principal := 0#u128, total_sinking := 0#u128, total_near_term := 0#u128,
          ocf_acc := SignedAcc256.ZERO, total_dividends := 0#u128,
          pre_div_cash_acc := { SignedAcc256.ZERO with pos := init_pos },
          post_div_cash_acc := { SignedAcc256.ZERO with pos := init_pos },
          min_pre_div := SignedAcc256.ZERO, min_post_div := SignedAcc256.ZERO,
          first_wall := none, initialized := false } 0#usize := by
      have h0u : (0#u128 : Std.U128).val = 0 := by norm_num
      have h0z : (0#usize : Std.Usize).val = 0 := by norm_num
      refine ⟨by omega, by simp [h0z], by simp [h0u, h0z, matPrincSum],
        by simp [h0u, h0z, matSinkSum], by simp [h0u],
        by simp [h0z, accVal, SignedAcc256.ZERO, u256Val, matOcfSum],
        by simp [h0u, h0z, matDivSum], ?_, ?_, fun h => by omega, fun k hk => by omega⟩
      · unfold accVal; dsimp only
        rw [hinit_pos, hzero_n, hzero_u]
        simp [h0u]
      · unfold accVal; dsimp only
        rw [hinit_pos, hzero_n]
        simp [h0u]
    exact accumulate_maturity_horizons_loop_spec opening_cash.val horizons horizons.val.length
      _ 0#usize (by simp) hinit

private theorem optional_ratio_u128_spec (num den : Std.U128) :
    optional_ratio_u128 num den ⦃ res =>
      match res with
      | core.result.Result.Err e => e = DebtMaturityKernelError.Overflow
      | core.result.Result.Ok opt =>
          match opt with
          | none => den.val = 0
          | some r =>
              0 < den.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
              ratU128Q r = (num.val : ℚ) / (den.val : ℚ) ⦄ := by
  unfold optional_ratio_u128
  by_cases hd0 : den = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < den.val := by by_contra h; exact hd0 (by scalar_tac)
    step as ⟨r, hr⟩
    cases r with
    | Err _ => simp only [WP.spec_ok]
    | Ok r1 =>
      dsimp only at hr
      rcases hr with ⟨_, hrd_pos, hcross, hcop⟩
      simp only [WP.spec_ok]
      exact ⟨hd_pos, hrd_pos, hcop, dm_ratU128Q_of_reduce r1 num.val den.val hrd_pos hd_pos hcross⟩

/-- Exact postcondition bundle for a successful `evaluate_debt_maturity_wall` run. -/
structure DebtMaturityOk (input : KernelDebtMaturityInput)
    (horizons : Slice KernelMaturityHorizon) (a : KernelDebtMaturityAudit) : Prop where
  horizon_count_pos : 0 < horizons.val.length
  horizon_count_le_max : horizons.val.length ≤ 16
  horizon_count_eq : a.horizon_count.val = horizons.val.length
  current_assets_eq :
    a.total_current_assets.val =
      input.opening_unrestricted_cash.val + input.other_quick_current_assets.val +
        input.inventory.val + input.other_current_assets.val
  reported_cl_eq :
    a.total_reported_current_liabilities.val =
      input.trade_current_liabilities.val + input.short_term_bank_debt.val +
        input.intercompany_current_debt.val
  principal_eq : a.total_principal_maturing.val = matPrincSum horizons.val
  sinking_eq : a.total_sinking_fund_payments.val = matSinkSum horizons.val
  near_term_eq :
    a.total_near_term_maturities.val =
      a.total_principal_maturing.val + a.total_sinking_fund_payments.val
  augmented_cl_eq :
    a.augmented_current_liabilities.val =
      a.total_reported_current_liabilities.val + a.total_near_term_maturities.val
  funded_debt_eq :
    a.total_funded_debt.val =
      a.total_near_term_maturities.val + input.beyond_horizon_funded_debt.val
  ocf_eq : a.total_projected_operating_cash.val = matOcfSum horizons.val
  dividends_eq : a.total_scheduled_dividends.val = matDivSum horizons.val
  ending_pre_eq :
    a.ending_cash_before_dividends.val =
      (input.opening_unrestricted_cash.val : Int) + a.total_projected_operating_cash.val -
        (a.total_near_term_maturities.val : Int)
  ending_post_eq :
    a.ending_cash_after_dividends.val =
      a.ending_cash_before_dividends.val - (a.total_scheduled_dividends.val : Int)
  min_pre_le_all :
    ∀ k < horizons.val.length,
      a.min_cash_before_dividends.val ≤ matPreCashAt input.opening_unrestricted_cash.val horizons.val k
  min_pre_attained :
    ∃ k < horizons.val.length,
      a.min_cash_before_dividends.val = matPreCashAt input.opening_unrestricted_cash.val horizons.val k
  min_post_le_all :
    ∀ k < horizons.val.length,
      a.min_cash_after_dividends.val ≤ matPostCashAt input.opening_unrestricted_cash.val horizons.val k
  min_post_attained :
    ∃ k < horizons.val.length,
      a.min_cash_after_dividends.val = matPostCashAt input.opening_unrestricted_cash.val horizons.val k
  first_wall_spec :
    match a.first_refinancing_wall_horizon with
    | none => ∀ k < horizons.val.length, 0 ≤ matPreCashAt input.opening_unrestricted_cash.val horizons.val k
    | some w =>
        w.val < horizons.val.length ∧
        matPreCashAt input.opening_unrestricted_cash.val horizons.val w.val < 0 ∧
        ∀ k < w.val, 0 ≤ matPreCashAt input.opening_unrestricted_cash.val horizons.val k
  refinancing_iff : a.refinancing_required = true ↔ a.min_cash_before_dividends.val < 0
  div_susp_iff : a.dividend_suspension_required = true ↔ a.min_cash_after_dividends.val < 0
  div_cure_iff :
    a.dividend_suspension_cures_shortfall = true ↔
      0 ≤ a.min_cash_before_dividends.val ∧ a.min_cash_after_dividends.val < 0
  peak_shortfall_eq :
    (a.min_cash_before_dividends.val < 0 →
      (a.peak_refinancing_shortfall.val : Int) = -a.min_cash_before_dividends.val) ∧
    (0 ≤ a.min_cash_before_dividends.val → a.peak_refinancing_shortfall.val = 0)
  reported_cr_spec :
    match a.reported_current_ratio with
    | none => a.total_reported_current_liabilities.val = 0
    | some r =>
        0 < a.total_reported_current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (a.total_current_assets.val : ℚ) / (a.total_reported_current_liabilities.val : ℚ)
  augmented_cr_spec :
    match a.maturity_adjusted_current_ratio with
    | none => a.augmented_current_liabilities.val = 0
    | some r =>
        0 < a.augmented_current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (a.total_current_assets.val : ℚ) / (a.augmented_current_liabilities.val : ℚ)
  bank_share_spec :
    match a.bank_debt_share_of_current_liabilities with
    | none => a.total_reported_current_liabilities.val = 0
    | some r =>
        0 < a.total_reported_current_liabilities.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (input.short_term_bank_debt.val : ℚ) / (a.total_reported_current_liabilities.val : ℚ)
  concentration_spec :
    match a.near_term_maturity_concentration with
    | none => a.total_funded_debt.val = 0
    | some r =>
        0 < a.total_funded_debt.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (a.total_near_term_maturities.val : ℚ) / (a.total_funded_debt.val : ℚ)

private theorem finalize_maturity_audit_spec
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon)
    (horizon_count : Std.Usize) (acc : MaturityAcc)
    (hlen_pos : 0 < horizons.val.length)
    (hlen_le : horizons.val.length ≤ 16)
    (hhc_eq : horizon_count.val = horizons.val.length)
    (hdone : MatAccDone input.opening_unrestricted_cash.val horizons (core.result.Result.Ok acc)) :
    finalize_maturity_audit input horizon_count acc ⦃ res =>
      match res with
      | core.result.Result.Err e => e = DebtMaturityKernelError.Overflow
      | core.result.Result.Ok a => DebtMaturityOk input horizons a ⦄ := by
  unfold finalize_maturity_audit
  rcases hdone with ⟨hprinc, hsink, hnt, hocf, hdiv, hpre, hpost, hmins, hfw⟩
  rcases hmins hlen_pos with ⟨hmin_pre_le, hmin_pre_att, hmin_post_le, hmin_post_att⟩
  apply dm_bind_wp (dm_checked_add_wp input.opening_unrestricted_cash input.other_quick_current_assets)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some ca0 =>
    dsimp only at ho
    apply dm_bind_wp (dm_checked_add_wp ca0 input.inventory)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some ca1 =>
      dsimp only at ho1
      apply dm_bind_wp (dm_checked_add_wp ca1 input.other_current_assets)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some tot_ca =>
        dsimp only at ho2
        apply dm_bind_wp (dm_checked_add_wp input.trade_current_liabilities input.short_term_bank_debt)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some cl0 =>
          dsimp only at ho3
          apply dm_bind_wp (dm_checked_add_wp cl0 input.intercompany_current_debt)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some tot_cl =>
            dsimp only at ho4
            apply dm_bind_wp (dm_checked_add_wp tot_cl acc.total_near_term)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some aug_cl =>
              dsimp only at ho5
              apply dm_bind_wp (dm_checked_add_wp acc.total_near_term input.beyond_horizon_funded_debt)
              intro o6 ho6
              cases o6 with
              | none => simp only [WP.spec_ok]
              | some tot_fd =>
                dsimp only at ho6
                apply dm_bind_wp (acc_to_i128_spec acc.ocf_acc)
                intro o7 ho7
                cases o7 with
                | none => simp only [WP.spec_ok]
                | some tot_ocf =>
                  dsimp only at ho7
                  apply dm_bind_wp (acc_to_i128_spec acc.pre_div_cash_acc)
                  intro o8 ho8
                  cases o8 with
                  | none => simp only [WP.spec_ok]
                  | some end_pre =>
                    dsimp only at ho8
                    apply dm_bind_wp (acc_to_i128_spec acc.post_div_cash_acc)
                    intro o9 ho9
                    cases o9 with
                    | none => simp only [WP.spec_ok]
                    | some end_post =>
                      dsimp only at ho9
                      apply dm_bind_wp (acc_to_i128_spec acc.min_pre_div)
                      intro o10 ho10
                      cases o10 with
                      | none => simp only [WP.spec_ok]
                      | some min_pre =>
                        dsimp only at ho10
                        apply dm_bind_wp (acc_to_i128_spec acc.min_post_div)
                        intro o11 ho11
                        cases o11 with
                        | none => simp only [WP.spec_ok]
                        | some min_post =>
                          dsimp only at ho11
                          have hpeak_wp :
                              (if min_pre < 0#i128 then wide.abs_i128_to_u128 min_pre else ok 0#u128) ⦃ peak =>
                                (min_pre.val < 0 → (peak.val : Int) = -min_pre.val) ∧
                                (0 ≤ min_pre.val → peak.val = 0) ⦄ := by
                            by_cases hneg : min_pre < 0#i128
                            · have hlt : min_pre.val < 0 := by scalar_tac
                              simp only [hneg, ↓reduceIte]
                              apply dm_mono_wp (abs_i128_to_u128_spec min_pre)
                              intro pk hpk
                              exact ⟨fun _ => by omega, fun hge => by omega⟩
                            · have hge : 0 ≤ min_pre.val := by scalar_tac
                              simp only [hneg, ↓reduceIte, WP.spec_ok]
                              exact ⟨fun hlt => by omega, fun _ => by norm_num⟩
                          apply dm_bind_wp hpeak_wp
                          intro peak hpeak
                          apply dm_bind_wp (optional_ratio_u128_spec tot_ca tot_cl)
                          intro r hr
                          cases r with
                          | Err e =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                              bind_tc_ok, WP.spec_ok]
                            exact hr
                          | Ok r_cr =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                            apply dm_bind_wp (optional_ratio_u128_spec tot_ca aug_cl)
                            intro r1 hr1
                            cases r1 with
                            | Err e =>
                              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                bind_tc_ok, WP.spec_ok]
                              exact hr1
                            | Ok r_acr =>
                              simp only [bind_tc_ok]
                              apply dm_bind_wp (optional_ratio_u128_spec input.short_term_bank_debt tot_cl)
                              intro r2 hr2
                              cases r2 with
                              | Err e =>
                                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                  bind_tc_ok, WP.spec_ok]
                                exact hr2
                              | Ok r_bank =>
                                simp only [bind_tc_ok]
                                apply dm_bind_wp (optional_ratio_u128_spec acc.total_near_term tot_fd)
                                intro r3 hr3
                                cases r3 with
                                | Err e =>
                                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                    bind_tc_ok, WP.spec_ok]
                                  exact hr3
                                | Ok r_conc =>
                                  simp only [bind_tc_ok]
                                  have hpost_flag : decide (min_post < 0#i128) = true ↔ min_post.val < 0 := by
                                    constructor
                                    · intro h; have : min_post < 0#i128 := of_decide_eq_true h; scalar_tac
                                    · intro h; exact decide_eq_true (by scalar_tac)
                                  have hca_eq : tot_ca.val =
                                      input.opening_unrestricted_cash.val + input.other_quick_current_assets.val +
                                        input.inventory.val + input.other_current_assets.val := by
                                    rw [ho2, ho1, ho]
                                  have hcl_eq : tot_cl.val =
                                      input.trade_current_liabilities.val + input.short_term_bank_debt.val +
                                        input.intercompany_current_debt.val := by
                                    rw [ho4, ho3]
                                  by_cases hneg : min_pre < 0#i128
                                  · have hlt : min_pre.val < 0 := by scalar_tac
                                    simp only [hneg, ↓reduceIte, WP.spec_ok]
                                    exact ⟨hlen_pos, hlen_le, hhc_eq, hca_eq, hcl_eq, hprinc, hsink, hnt,
                                      ho5, ho6, by rw [ho7, hocf], hdiv,
                                      by rw [ho8, hpre, ho7], by rw [ho9, hpost, ho8],
                                      by rw [ho10]; exact hmin_pre_le, by rw [ho10]; exact hmin_pre_att,
                                      by rw [ho11]; exact hmin_post_le, by rw [ho11]; exact hmin_post_att,
                                      hfw, ⟨fun _ => hlt, fun _ => rfl⟩, hpost_flag,
                                      ⟨fun h => Bool.noConfusion h, fun h => absurd h.1 (not_le_of_gt hlt)⟩, hpeak, hr, hr1, hr2, hr3⟩
                                  · have hge : 0 ≤ min_pre.val := by scalar_tac
                                    simp only [hneg, ↓reduceIte, WP.spec_ok]
                                    exact ⟨hlen_pos, hlen_le, hhc_eq, hca_eq, hcl_eq, hprinc, hsink, hnt,
                                      ho5, ho6, by rw [ho7, hocf], hdiv,
                                      by rw [ho8, hpre, ho7], by rw [ho9, hpost, ho8],
                                      by rw [ho10]; exact hmin_pre_le, by rw [ho10]; exact hmin_pre_att,
                                      by rw [ho11]; exact hmin_post_le, by rw [ho11]; exact hmin_post_att,
                                      hfw, ⟨fun h => Bool.noConfusion h, fun h => absurd h (not_lt_of_ge hge)⟩, hpost_flag,
                                      ⟨fun h => ⟨hge, hpost_flag.mp h⟩, fun h => hpost_flag.mpr h.2⟩,
                                      hpeak, hr, hr1, hr2, hr3⟩

/-- Theorem 1: Full functional specification of `evaluate_debt_maturity_wall`,
    including validation guards, multi-horizon cash trajectory minimality,
    first-wall minimality, and `Nat.Coprime` on all four reduced ratios. -/
@[step]
theorem evaluate_debt_maturity_wall_spec
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon) :
    evaluate_debt_maturity_wall input horizons ⦃ res =>
      match res with
      | core.result.Result.Err DebtMaturityKernelError.EmptyHorizons =>
          horizons.val.length = 0
      | core.result.Result.Err DebtMaturityKernelError.TooManyHorizons =>
          16 < horizons.val.length
      | core.result.Result.Err DebtMaturityKernelError.Overflow =>
          0 < horizons.val.length ∧ horizons.val.length ≤ 16
      | core.result.Result.Ok a => DebtMaturityOk input horizons a ⦄ := by
  unfold evaluate_debt_maturity_wall
  step as ⟨b, hb⟩
  by_cases hemp : b = true
  · simp only [hemp, ↓reduceIte, WP.spec_ok]
    have := hb.mp hemp; simpa [Slice.length] using this
  · have hb_false : b = false := Bool.eq_false_iff.mpr hemp
    simp only [hb_false, Bool.false_eq_true, ↓reduceIte]
    have hlen_pos : 0 < horizons.val.length := by
      by_contra h0
      have hl0 : horizons.val.length = 0 := by omega
      have : b = true := hb.mpr (by simpa [Slice.length] using hl0)
      rw [hb_false] at this; cases this
    by_cases htoo : Slice.len horizons > MAX_MATURITY_HORIZONS
    · simp only [htoo, ↓reduceIte, WP.spec_ok]
      have h16 : MAX_MATURITY_HORIZONS.val = 16 := by unfold MAX_MATURITY_HORIZONS; norm_num
      have : MAX_MATURITY_HORIZONS.val < (Slice.len horizons).val := by scalar_tac
      simpa [h16, Slice.length] using this
    · simp only [htoo, ↓reduceIte]
      have h16 : MAX_MATURITY_HORIZONS.val = 16 := by unfold MAX_MATURITY_HORIZONS; norm_num
      have hlen_le : horizons.val.length ≤ 16 := by
        have : (Slice.len horizons).val ≤ MAX_MATURITY_HORIZONS.val := by scalar_tac
        simpa [h16, Slice.length] using this
      apply dm_bind_wp (accumulate_maturity_horizons_spec input.opening_unrestricted_cash horizons)
      intro r hr
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
        subst hr
        exact ⟨hlen_pos, hlen_le⟩
      | Ok acc =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        apply dm_mono_wp (finalize_maturity_audit_spec input horizons (Slice.len horizons) acc
          hlen_pos hlen_le (by simp) hr)
        intro res hres
        cases res with
        | Err e => subst hres; exact ⟨hlen_pos, hlen_le⟩
        | Ok a => exact hres

/-- Theorem 2: Exact telescoping cash conservation across all horizons and
    min-vs-ending dominance for both pre-dividend and post-dividend paths. -/
theorem debt_maturity_telescoping_cash_conservation
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon)
    (a : KernelDebtMaturityAudit)
    (hok : evaluate_debt_maturity_wall input horizons = Result.ok (core.result.Result.Ok a)) :
    a.ending_cash_before_dividends.val =
      (input.opening_unrestricted_cash.val : Int) + a.total_projected_operating_cash.val -
        ((a.total_principal_maturing.val + a.total_sinking_fund_payments.val) : Int) ∧
    a.ending_cash_after_dividends.val =
      a.ending_cash_before_dividends.val - (a.total_scheduled_dividends.val : Int) ∧
    a.min_cash_before_dividends.val ≤ a.ending_cash_before_dividends.val ∧
    a.min_cash_after_dividends.val ≤ a.ending_cash_after_dividends.val := by
  have hspec := evaluate_debt_maturity_wall_spec input horizons
  rw [hok, WP.spec_ok] at hspec
  have hlast_lt : horizons.val.length - 1 < horizons.val.length := by
    have := hspec.horizon_count_pos; omega
  have htake_last : horizons.val.take ((horizons.val.length - 1) + 1) = horizons.val := by
    have hlen : (horizons.val.length - 1) + 1 = horizons.val.length := by
      have := hspec.horizon_count_pos; omega
    rw [hlen, List.take_length]
  have hpre_last :
      matPreCashAt input.opening_unrestricted_cash.val horizons.val (horizons.val.length - 1) =
        a.ending_cash_before_dividends.val := by
    unfold matPreCashAt
    rw [htake_last, ← hspec.ocf_eq, ← hspec.principal_eq, ← hspec.sinking_eq,
        hspec.ending_pre_eq, hspec.near_term_eq]
    push_cast; rfl
  have hpost_last :
      matPostCashAt input.opening_unrestricted_cash.val horizons.val (horizons.val.length - 1) =
        a.ending_cash_after_dividends.val := by
    unfold matPostCashAt
    rw [hpre_last, htake_last, ← hspec.dividends_eq, ← hspec.ending_post_eq]
  refine ⟨by rw [hspec.ending_pre_eq, hspec.near_term_eq]; push_cast; rfl, hspec.ending_post_eq, ?_, ?_⟩
  · rw [← hpre_last]; exact hspec.min_pre_le_all _ hlast_lt
  · rw [← hpost_last]; exact hspec.min_post_le_all _ hlast_lt

/-- Theorem 3 (Ch. 45 Stokely Brothers augmented current-ratio compression law):
    Adding near-term funded-debt maturities and sinking funds into current
    liabilities compresses the reported current ratio, strictly whenever current
    assets and near-term maturities are both positive. -/
theorem debt_maturity_stokely_current_ratio_compression_law
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon)
    (a : KernelDebtMaturityAudit)
    (hok : evaluate_debt_maturity_wall input horizons = Result.ok (core.result.Result.Ok a))
    (hcl : 0 < a.total_reported_current_liabilities.val) :
    ∃ r_rep r_aug,
      a.reported_current_ratio = some r_rep ∧
      a.maturity_adjusted_current_ratio = some r_aug ∧
      ratU128Q r_aug ≤ ratU128Q r_rep ∧
      (0 < a.total_current_assets.val → 0 < a.total_near_term_maturities.val →
        ratU128Q r_aug < ratU128Q r_rep) := by
  have hspec := evaluate_debt_maturity_wall_spec input horizons
  rw [hok, WP.spec_ok] at hspec
  have haug_pos : 0 < a.augmented_current_liabilities.val := by
    have := hspec.augmented_cl_eq; omega
  have hrcr := hspec.reported_cr_spec
  have hacr := hspec.augmented_cr_spec
  cases hr : a.reported_current_ratio with
  | none => rw [hr] at hrcr; omega
  | some r_rep =>
    rw [hr] at hrcr
    cases ha : a.maturity_adjusted_current_ratio with
    | none => rw [ha] at hacr; omega
    | some r_aug =>
      rw [ha] at hacr
      have hcl_q : (0 : ℚ) < (a.total_reported_current_liabilities.val : ℚ) := by exact_mod_cast hcl
      have haug_q : (0 : ℚ) < (a.augmented_current_liabilities.val : ℚ) := by exact_mod_cast haug_pos
      have hcl_le_aug : (a.total_reported_current_liabilities.val : ℚ) ≤ (a.augmented_current_liabilities.val : ℚ) := by
        exact_mod_cast (show a.total_reported_current_liabilities.val ≤ a.augmented_current_liabilities.val by
          have := hspec.augmented_cl_eq; omega)
      refine ⟨r_rep, r_aug, rfl, rfl, ?_, ?_⟩
      · rw [hacr.2.2.2, hrcr.2.2.2, div_le_div_iff₀ haug_q hcl_q]
        have hca_nn : (0 : ℚ) ≤ (a.total_current_assets.val : ℚ) := Nat.cast_nonneg _
        nlinarith
      · intro hca_pos hnt_pos
        rw [hacr.2.2.2, hrcr.2.2.2, div_lt_div_iff₀ haug_q hcl_q]
        have hca_q : (0 : ℚ) < (a.total_current_assets.val : ℚ) := by exact_mod_cast hca_pos
        have hcl_lt_aug : (a.total_reported_current_liabilities.val : ℚ) < (a.augmented_current_liabilities.val : ℚ) := by
          exact_mod_cast (show a.total_reported_current_liabilities.val < a.augmented_current_liabilities.val by
            have := hspec.augmented_cl_eq; omega)
        nlinarith

/-- Theorem 4 (Ch. 45 Brooklyn-Manhattan Transit 1932 dividend-suspension
    dominance law): Suspending scheduled dividends never worsens minimum cash,
    external refinancing implies dividend suspension is required, and when
    scheduled dividends are zero, dividend suspension cannot cure a shortfall. -/
theorem debt_maturity_dividend_suspension_dominance_law
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon)
    (a : KernelDebtMaturityAudit)
    (hok : evaluate_debt_maturity_wall input horizons = Result.ok (core.result.Result.Ok a)) :
    a.min_cash_after_dividends.val ≤ a.min_cash_before_dividends.val ∧
    (a.refinancing_required = true → a.dividend_suspension_required = true) ∧
    (a.dividend_suspension_cures_shortfall = true ↔
      0 ≤ a.min_cash_before_dividends.val ∧ a.min_cash_after_dividends.val < 0) ∧
    (a.total_scheduled_dividends.val = 0 →
      a.min_cash_after_dividends.val = a.min_cash_before_dividends.val ∧
      a.dividend_suspension_cures_shortfall = false) := by
  have hspec := evaluate_debt_maturity_wall_spec input horizons
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨k0, hk0_lt, hk0_eq⟩ := hspec.min_pre_attained
  have hpost_le_pre_at : ∀ k,
      matPostCashAt input.opening_unrestricted_cash.val horizons.val k ≤
        matPreCashAt input.opening_unrestricted_cash.val horizons.val k := by
    intro k; unfold matPostCashAt; omega
  have hmin_le : a.min_cash_after_dividends.val ≤ a.min_cash_before_dividends.val := by
    have h1 := hspec.min_post_le_all k0 hk0_lt
    have h2 := hpost_le_pre_at k0
    omega
  refine ⟨hmin_le, ?_, hspec.div_cure_iff, ?_⟩
  · intro href
    have hneg := hspec.refinancing_iff.mp href
    exact hspec.div_susp_iff.mpr (by omega)
  · intro hdiv0
    have hpref_div0 : ∀ k < horizons.val.length, matDivSum (horizons.val.take (k + 1)) = 0 := by
      intro k hk
      have hm := matDivSum_mono_prefix horizons.val (k + 1) horizons.val.length (by omega)
      rw [List.take_length, ← hspec.dividends_eq, hdiv0] at hm
      omega
    obtain ⟨kp, hkp_lt, hkp_eq⟩ := hspec.min_post_attained
    have hpre_le_post : a.min_cash_before_dividends.val ≤ a.min_cash_after_dividends.val := by
      have h1 := hspec.min_pre_le_all kp hkp_lt
      have hd0 := hpref_div0 kp hkp_lt
      unfold matPostCashAt at hkp_eq
      omega
    have heq_min : a.min_cash_after_dividends.val = a.min_cash_before_dividends.val := by omega
    refine ⟨heq_min, ?_⟩
    cases hc : a.dividend_suspension_cures_shortfall with
    | false => rfl
    | true =>
      have hcontra := hspec.div_cure_iff.mp hc
      omega

/-- Theorem 5 (Ch. 45 Fisk Rubber / NY Central peak refinancing shortfall
    sufficiency and sharpness law): Injecting `peak_refinancing_shortfall` into
    opening cash eliminates every pre-dividend cash deficit across all horizons,
    and whenever the shortfall is positive, any strictly smaller injection
    leaves at least one horizon strictly negative. -/
theorem debt_maturity_peak_shortfall_sufficiency_and_sharpness
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon)
    (a : KernelDebtMaturityAudit)
    (hok : evaluate_debt_maturity_wall input horizons = Result.ok (core.result.Result.Ok a)) :
    (∀ k < horizons.val.length,
      0 ≤ matPreCashAt (input.opening_unrestricted_cash.val + a.peak_refinancing_shortfall.val) horizons.val k) ∧
    (0 < a.peak_refinancing_shortfall.val →
      ∀ c < a.peak_refinancing_shortfall.val,
        ∃ k < horizons.val.length,
          matPreCashAt (input.opening_unrestricted_cash.val + c) horizons.val k < 0) := by
  have hspec := evaluate_debt_maturity_wall_spec input horizons
  rw [hok, WP.spec_ok] at hspec
  have hshift : ∀ (delta k : ℕ),
      matPreCashAt (input.opening_unrestricted_cash.val + delta) horizons.val k =
        matPreCashAt input.opening_unrestricted_cash.val horizons.val k + (delta : Int) := by
    intro delta k; unfold matPreCashAt; push_cast; ring
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [hshift]
    have hle := hspec.min_pre_le_all k hk
    by_cases hneg : a.min_cash_before_dividends.val < 0
    · have hp := hspec.peak_shortfall_eq.1 hneg
      omega
    · have hp := hspec.peak_shortfall_eq.2 (by omega)
      omega
  · intro hp_pos c hc
    have hneg : a.min_cash_before_dividends.val < 0 := by
      by_contra hge
      have := hspec.peak_shortfall_eq.2 (by omega)
      omega
    have hp := hspec.peak_shortfall_eq.1 hneg
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := hspec.min_pre_attained
    refine ⟨k0, hk0_lt, ?_⟩
    rw [hshift, ← hk0_eq]
    omega

/-- Theorem 6: Exact equivalence between `refinancing_required` and
    `first_refinancing_wall_horizon.isSome`, plus minimality of the reported
    first refinancing wall index. -/
theorem debt_maturity_first_wall_minimality_law
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon)
    (a : KernelDebtMaturityAudit)
    (hok : evaluate_debt_maturity_wall input horizons = Result.ok (core.result.Result.Ok a)) :
    (a.refinancing_required = true ↔ a.first_refinancing_wall_horizon.isSome = true) ∧
    (∀ w, a.first_refinancing_wall_horizon = some w →
      w.val < horizons.val.length ∧
      matPreCashAt input.opening_unrestricted_cash.val horizons.val w.val < 0 ∧
      ∀ k < w.val, 0 ≤ matPreCashAt input.opening_unrestricted_cash.val horizons.val k) := by
  have hspec := evaluate_debt_maturity_wall_spec input horizons
  rw [hok, WP.spec_ok] at hspec
  have hfw := hspec.first_wall_spec
  refine ⟨?_, ?_⟩
  · rw [hspec.refinancing_iff]
    cases hw : a.first_refinancing_wall_horizon with
    | none =>
      rw [hw] at hfw
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
      obtain ⟨k0, hk0_lt, hk0_eq⟩ := hspec.min_pre_attained
      have h0 := hfw k0 hk0_lt
      omega
    | some w =>
      rw [hw] at hfw
      simp only [Option.isSome_some, iff_true]
      have hle := hspec.min_pre_le_all w.val hfw.1
      omega
  · intro w hw
    rw [hw] at hfw
    exact hfw

/-- Theorem 7: Bank-debt share of current liabilities and near-term maturity
    concentration are bounded in `[0, 1]`, with concentration equal to `1`
    whenever no funded debt matures beyond the modeled window. -/
theorem debt_maturity_concentration_and_bank_share_bounds
    (input : KernelDebtMaturityInput) (horizons : Slice KernelMaturityHorizon)
    (a : KernelDebtMaturityAudit)
    (hok : evaluate_debt_maturity_wall input horizons = Result.ok (core.result.Result.Ok a)) :
    (∀ b, a.bank_debt_share_of_current_liabilities = some b →
      0 ≤ ratU128Q b ∧ ratU128Q b ≤ 1) ∧
    (∀ c, a.near_term_maturity_concentration = some c →
      0 ≤ ratU128Q c ∧ ratU128Q c ≤ 1 ∧
      (input.beyond_horizon_funded_debt.val = 0 → ratU128Q c = 1)) := by
  have hspec := evaluate_debt_maturity_wall_spec input horizons
  rw [hok, WP.spec_ok] at hspec
  refine ⟨?_, ?_⟩
  · intro b hb
    have hbs := hspec.bank_share_spec
    rw [hb] at hbs
    rcases hbs with ⟨hcl_pos, _, _, hb_eq⟩
    have hcl_q : (0 : ℚ) < (a.total_reported_current_liabilities.val : ℚ) := by exact_mod_cast hcl_pos
    rw [hb_eq]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hcl_q), ?_⟩
    rw [div_le_iff₀ hcl_q, one_mul]
    exact_mod_cast (show input.short_term_bank_debt.val ≤ a.total_reported_current_liabilities.val by
      have := hspec.reported_cl_eq; omega)
  · intro c hc
    have hcs := hspec.concentration_spec
    rw [hc] at hcs
    rcases hcs with ⟨hfd_pos, _, _, hc_eq⟩
    have hfd_q : (0 : ℚ) < (a.total_funded_debt.val : ℚ) := by exact_mod_cast hfd_pos
    rw [hc_eq]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hfd_q), ?_, ?_⟩
    · rw [div_le_iff₀ hfd_q, one_mul]
      exact_mod_cast (show a.total_near_term_maturities.val ≤ a.total_funded_debt.val by
        have := hspec.funded_debt_eq; omega)
    · intro hbey0
      have heq : a.total_near_term_maturities.val = a.total_funded_debt.val := by
        have := hspec.funded_debt_eq; omega
      rw [heq, div_self (ne_of_gt hfd_q)]

private theorem matPrincSum_take_eq (l1 l2 : List KernelMaturityHorizon)
    (hlen : l1.length = l2.length)
    (hprinc : ∀ k (hk : k < l1.length),
      l1[k].scheduled_principal_maturing = (l2[k]'(by omega)).scheduled_principal_maturing) :
    ∀ m ≤ l1.length, matPrincSum (l1.take m) = matPrincSum (l2.take m)
  | 0, _ => by simp [matPrincSum]
  | m + 1, hm => by
    have hm_lt1 : m < l1.length := by omega
    have hm_lt2 : m < l2.length := by omega
    rw [matPrincSum_take_succ l1 m hm_lt1, matPrincSum_take_succ l2 m hm_lt2,
      matPrincSum_take_eq l1 l2 hlen hprinc m (by omega), hprinc m hm_lt1]

private theorem matOcfSum_take_eq (l1 l2 : List KernelMaturityHorizon)
    (hlen : l1.length = l2.length)
    (hocf : ∀ k (hk : k < l1.length),
      l1[k].projected_operating_cash_after_capex =
        (l2[k]'(by omega)).projected_operating_cash_after_capex) :
    ∀ m ≤ l1.length, matOcfSum (l1.take m) = matOcfSum (l2.take m)
  | 0, _ => by simp [matOcfSum]
  | m + 1, hm => by
    have hm_lt1 : m < l1.length := by omega
    have hm_lt2 : m < l2.length := by omega
    rw [matOcfSum_take_succ l1 m hm_lt1, matOcfSum_take_succ l2 m hm_lt2,
      matOcfSum_take_eq l1 l2 hlen hocf m (by omega), hocf m hm_lt1]

/-- Theorem 8 (Sinking-fund frontloading drag and opening-cash monotonicity):
    Across two equal-length horizon schedules with identical scheduled principal
    and operating cash flows where `horizons1` has at least as much cumulative
    sinking-fund outflow at every prefix as `horizons2` (frontloaded or heavier
    sinking funds) and `in1` has no more opening unrestricted cash than `in2`:
    1. Every horizon's pre-dividend cash differs by the exact sum of the
       opening-cash delta and the cumulative sinking-fund delta through that
       horizon (dollar-for-dollar sinking-fund liquidity drag).
    2. Ending pre-dividend cash differs by the opening-cash delta plus the
       total sinking-fund delta.
    3. Minimum pre-dividend cash is no greater under the frontloaded / lower-cash
       schedule, and peak refinancing shortfall is no smaller.
    4. When the two schedules are identical (`horizons1 = horizons2`), minimum
       pre-dividend cash shifts by the exact opening-cash delta. -/
theorem debt_maturity_sinking_fund_frontloading_and_cash_monotonicity
    (in1 in2 : KernelDebtMaturityInput) (horizons1 horizons2 : Slice KernelMaturityHorizon)
    (a1 a2 : KernelDebtMaturityAudit)
    (h1 : evaluate_debt_maturity_wall in1 horizons1 = Result.ok (core.result.Result.Ok a1))
    (h2 : evaluate_debt_maturity_wall in2 horizons2 = Result.ok (core.result.Result.Ok a2))
    (hlen : horizons1.val.length = horizons2.val.length)
    (hcash : in1.opening_unrestricted_cash.val ≤ in2.opening_unrestricted_cash.val)
    (hprinc : ∀ k (hk : k < horizons1.val.length),
      horizons1.val[k].scheduled_principal_maturing =
        (horizons2.val[k]'(by omega)).scheduled_principal_maturing)
    (hocf : ∀ k (hk : k < horizons1.val.length),
      horizons1.val[k].projected_operating_cash_after_capex =
        (horizons2.val[k]'(by omega)).projected_operating_cash_after_capex)
    (hsink_front : ∀ k < horizons1.val.length,
      matSinkSum (horizons2.val.take (k + 1)) ≤ matSinkSum (horizons1.val.take (k + 1))) :
    (∀ k < horizons1.val.length,
      matPreCashAt in2.opening_unrestricted_cash.val horizons2.val k -
        matPreCashAt in1.opening_unrestricted_cash.val horizons1.val k =
          ((in2.opening_unrestricted_cash.val : Int) - (in1.opening_unrestricted_cash.val : Int)) +
          ((matSinkSum (horizons1.val.take (k + 1)) : Int) -
            (matSinkSum (horizons2.val.take (k + 1)) : Int))) ∧
    a2.ending_cash_before_dividends.val - a1.ending_cash_before_dividends.val =
      ((in2.opening_unrestricted_cash.val : Int) - (in1.opening_unrestricted_cash.val : Int)) +
      ((a1.total_sinking_fund_payments.val : Int) - (a2.total_sinking_fund_payments.val : Int)) ∧
    a1.min_cash_before_dividends.val ≤ a2.min_cash_before_dividends.val ∧
    a2.peak_refinancing_shortfall.val ≤ a1.peak_refinancing_shortfall.val ∧
    (horizons1 = horizons2 →
      a2.min_cash_before_dividends.val - a1.min_cash_before_dividends.val =
        (in2.opening_unrestricted_cash.val : Int) - (in1.opening_unrestricted_cash.val : Int)) := by
  have hs1 := evaluate_debt_maturity_wall_spec in1 horizons1
  rw [h1, WP.spec_ok] at hs1
  have hs2 := evaluate_debt_maturity_wall_spec in2 horizons2
  rw [h2, WP.spec_ok] at hs2
  have hprinc_take := matPrincSum_take_eq horizons1.val horizons2.val hlen hprinc
  have hocf_take := matOcfSum_take_eq horizons1.val horizons2.val hlen hocf
  have hprefix_delta : ∀ k < horizons1.val.length,
      matPreCashAt in2.opening_unrestricted_cash.val horizons2.val k -
        matPreCashAt in1.opening_unrestricted_cash.val horizons1.val k =
          ((in2.opening_unrestricted_cash.val : Int) - (in1.opening_unrestricted_cash.val : Int)) +
          ((matSinkSum (horizons1.val.take (k + 1)) : Int) -
            (matSinkSum (horizons2.val.take (k + 1)) : Int)) := by
    intro k hk
    unfold matPreCashAt
    have hp := hprinc_take (k + 1) (by omega)
    have ho := hocf_take (k + 1) (by omega)
    rw [hp, ho]
    push_cast
    ring
  have hend_diff :
      a2.ending_cash_before_dividends.val - a1.ending_cash_before_dividends.val =
        ((in2.opening_unrestricted_cash.val : Int) - (in1.opening_unrestricted_cash.val : Int)) +
        ((a1.total_sinking_fund_payments.val : Int) - (a2.total_sinking_fund_payments.val : Int)) := by
    have hp_all : a1.total_principal_maturing.val = a2.total_principal_maturing.val := by
      have hpe := hprinc_take horizons1.val.length (le_refl _)
      rw [List.take_length, hlen, List.take_length] at hpe
      rw [hs1.principal_eq, hs2.principal_eq, hpe]
    have ho_all : a1.total_projected_operating_cash.val = a2.total_projected_operating_cash.val := by
      have hoe := hocf_take horizons1.val.length (le_refl _)
      rw [List.take_length, hlen, List.take_length] at hoe
      rw [hs1.ocf_eq, hs2.ocf_eq, hoe]
    rw [hs1.ending_pre_eq, hs2.ending_pre_eq, hs1.near_term_eq, hs2.near_term_eq, hp_all, ho_all]
    push_cast
    ring
  obtain ⟨k2, hk2_lt2, hk2_eq⟩ := hs2.min_pre_attained
  have hk2_lt1 : k2 < horizons1.val.length := by omega
  have hmin_le : a1.min_cash_before_dividends.val ≤ a2.min_cash_before_dividends.val := by
    have hle1 := hs1.min_pre_le_all k2 hk2_lt1
    have hd := hprefix_delta k2 hk2_lt1
    have hsf := hsink_front k2 hk2_lt1
    omega
  have hshort_le : a2.peak_refinancing_shortfall.val ≤ a1.peak_refinancing_shortfall.val := by
    by_cases hneg2 : a2.min_cash_before_dividends.val < 0
    · have hneg1 : a1.min_cash_before_dividends.val < 0 := by omega
      have hp1 := hs1.peak_shortfall_eq.1 hneg1
      have hp2 := hs2.peak_shortfall_eq.1 hneg2
      omega
    · have hp2 := hs2.peak_shortfall_eq.2 (by omega)
      omega
  refine ⟨hprefix_delta, hend_diff, hmin_le, hshort_le, ?_⟩
  intro hsame
  subst hsame
  obtain ⟨k1, hk1_lt, hk1_eq⟩ := hs1.min_pre_attained
  have hd1 := hprefix_delta k1 hk1_lt
  have hd2 := hprefix_delta k2 hk2_lt2
  have hle_a2 := hs2.min_pre_le_all k1 hk1_lt
  have hle_a1 := hs1.min_pre_le_all k2 hk2_lt2
  omega

end SecurityAnalysis
