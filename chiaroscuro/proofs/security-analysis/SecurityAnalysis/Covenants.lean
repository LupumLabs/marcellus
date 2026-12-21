/-
  Machine-checked proofs of Ch. 19 indenture protective covenants and exact
  dividend-distribution ceiling soundness and 1-unit sharpness
  (Graham and Dodd, Security Analysis, Ch. 19, pp. 242-248).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.covenants
open SecurityAnalysis.Generated.wide

namespace SecurityAnalysis

/-- Pure predicate specifying when a covenant balance sheet satisfies a clause
    with positive threshold denominator `clause.min_den.val > 0`. -/
def clauseSatisfied (bs : KernelCovenantBalanceSheet)
    (clause : KernelCovenantClause) : Prop :=
  match clause.kind with
  | .CurrentRatioMinimum =>
      bs.current_liabilities.val * clause.min_num.val ≤
        bs.current_assets.val * clause.min_den.val
  | .CurrentAssetsToTotalLiabilities =>
      bs.total_liabilities.val * clause.min_num.val ≤
        bs.current_assets.val * clause.min_den.val
  | .NetCurrentAssetsToFundedDebt =>
      bs.current_liabilities.val ≤ bs.current_assets.val ∧
      bs.funded_debt.val * clause.min_num.val ≤
        (bs.current_assets.val - bs.current_liabilities.val) * clause.min_den.val
  | .EarningsCoverageMinimum =>
      0 ≤ bs.earnings_before_charges.val ∧
      (bs.total_interest_charges.val * clause.min_num.val : ℤ) ≤
        bs.earnings_before_charges.val * (clause.min_den.val : ℤ)

/-- Pure predicate specifying when a cash dividend `d ≤ bs.cash_assets.val`
    (which reduces both `cash_assets` and `current_assets` by `d`) preserves
    compliance with `clause`. -/
def clauseSatisfiedAfterDividend (bs : KernelCovenantBalanceSheet)
    (clause : KernelCovenantClause) (d : ℕ) : Prop :=
  d ≤ bs.cash_assets.val ∧
  match clause.kind with
  | .CurrentRatioMinimum =>
      bs.current_liabilities.val * clause.min_num.val ≤
        (bs.current_assets.val - d) * clause.min_den.val
  | .CurrentAssetsToTotalLiabilities =>
      bs.total_liabilities.val * clause.min_num.val ≤
        (bs.current_assets.val - d) * clause.min_den.val
  | .NetCurrentAssetsToFundedDebt =>
      bs.current_liabilities.val + d ≤ bs.current_assets.val ∧
      bs.funded_debt.val * clause.min_num.val ≤
        (bs.current_assets.val - d - bs.current_liabilities.val) * clause.min_den.val
  | .EarningsCoverageMinimum =>
      0 ≤ bs.earnings_before_charges.val ∧
      (bs.total_interest_charges.val * clause.min_num.val : ℤ) ≤
        bs.earnings_before_charges.val * (clause.min_den.val : ℤ)

/-- True when a covenant remedy restricts common-stock dividends upon breach. -/
def isDividendGatingRemedy (r : KernelCovenantRemedy) : Bool :=
  match r with
  | .DividendStopper => true
  | .EventOfDefault => true
  | .NewDebtIssuanceBar => false

private theorem bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem max_slack_loop_aux :
    ∀ (span : ℕ) (available min_den : Std.U128) (target : U256)
      (lo hi : Std.U128),
      hi.val - lo.val ≤ span →
      lo.val < hi.val →
      hi.val ≤ available.val →
      u256Val target ≤ (available.val - lo.val) * min_den.val →
      (available.val - hi.val) * min_den.val < u256Val target →
      max_slack_preserving_ratio_loop available min_den target lo hi ⦃ d =>
        d.val < available.val ∧
        u256Val target ≤ (available.val - d.val) * min_den.val ∧
        (available.val - (d.val + 1)) * min_den.val < u256Val target ⦄ := by
  intro span
  induction span with
  | zero =>
    intro available min_den target lo hi hspan hlt
    omega
  | succ n ih =>
    intro available min_den target lo hi hspan hlt hhi hlo_ok hhi_bad
    unfold max_slack_preserving_ratio_loop
    rw [loop]
    have hbody : max_slack_preserving_ratio_loop.body available min_den target lo hi ⦃ cf =>
        match cf with
        | cont (lo1, hi1) =>
            hi1.val - lo1.val ≤ n ∧
            lo1.val < hi1.val ∧
            hi1.val ≤ available.val ∧
            u256Val target ≤ (available.val - lo1.val) * min_den.val ∧
            (available.val - hi1.val) * min_den.val < u256Val target
        | done d =>
            d.val < available.val ∧
            u256Val target ≤ (available.val - d.val) * min_den.val ∧
            (available.val - (d.val + 1)) * min_den.val < u256Val target ⦄ := by
      unfold max_slack_preserving_ratio_loop.body
      apply bind_wp (U128.sub_spec (x := hi) (y := lo) (by omega))
      intro diff hdiff
      have hdiff_v : diff.val = hi.val - lo.val := hdiff.1
      by_cases hgt : diff > 1#u128
      · simp only [hgt, ↓reduceIte]
        have hdiff_gt : diff.val > 1 := by
          simpa [GT.gt, UScalar.lt_equiv] using hgt
        apply bind_wp (U128.div_spec (x := diff) (y := 2#u128) (by simp))
        intro half hhalf
        have hhalf_val : half.val = diff.val / 2 := by simpa using hhalf
        apply bind_wp (U128.add_spec (x := lo) (y := half) (by scalar_tac))
        intro mid hmid
        have hmid_lo : lo.val < mid.val := by omega
        have hmid_hi : mid.val < hi.val := by omega
        apply bind_wp (U128.sub_spec (x := available) (y := mid) (by omega))
        intro rem hrem
        have hrem_v : rem.val = available.val - mid.val := hrem.1
        apply bind_wp (mul_u128_wide_spec rem min_den)
        intro lhs hlhs
        apply bind_wp (cmp_u256_spec lhs target)
        intro ro ⟨hless, heq, hgt_ro⟩
        cases ro with
        | Less =>
          simp only [bind_tc_ok, ↓reduceIte, WP.spec_ok]
          have hlt_mid : (available.val - mid.val) * min_den.val < u256Val target := by
            have h1 := hless.mp rfl
            unfold u256Val
            rw [hlhs, hrem_v] at h1
            exact h1
          exact ⟨by omega, hmid_lo, by omega, hlo_ok, hlt_mid⟩
        | Equal =>
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have hge_mid : u256Val target ≤ (available.val - mid.val) * min_den.val := by
            have h1 := heq.mp rfl
            unfold u256Val
            rw [hlhs, hrem_v] at h1
            omega
          exact ⟨by omega, hmid_hi, hhi, hge_mid, hhi_bad⟩
        | Greater =>
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have hge_mid : u256Val target ≤ (available.val - mid.val) * min_den.val := by
            have h1 := hgt_ro.mp rfl
            unfold u256Val
            rw [hlhs, hrem_v] at h1
            omega
          exact ⟨by omega, hmid_hi, hhi, hge_mid, hhi_bad⟩
      · simp only [hgt, ↓reduceIte, WP.spec_ok]
        have hdiff_le : diff.val ≤ 1 := by
          by_contra h
          have hgt' : diff > 1#u128 := by simp [GT.gt, UScalar.lt_equiv]; omega
          exact hgt hgt'
        have hhi_eq : hi.val = lo.val + 1 := by omega
        refine ⟨by omega, hlo_ok, ?_⟩
        rwa [← hhi_eq]
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq]
    cases cf with
    | cont p =>
      rcases p with ⟨lo1, hi1⟩
      rcases hcf_prop with ⟨h1, h2, h3, h4, h5⟩
      exact ih available min_den target lo1 hi1 h1 h2 h3 h4 h5
    | done d =>
      simp only [WP.spec_ok]
      exact hcf_prop

/-- **Exact Wide Binary-Search Slack Specification**:
    `max_slack_preserving_ratio available rhs min_num min_den` returns the exact
    maximum `d ≤ available` such that `(available - d) * min_den ≥ rhs * min_num`,
    and `0` when even `d = 0` breaches. When `d < available` and `d = 0` complies,
    `d + 1` strictly violates the ratio inequality. -/
@[step]
theorem max_slack_preserving_ratio_spec
    (available rhs min_num min_den : Std.U128) :
    max_slack_preserving_ratio available rhs min_num min_den ⦃ d =>
      d.val ≤ available.val ∧
      (available.val * min_den.val < rhs.val * min_num.val → d.val = 0) ∧
      (rhs.val * min_num.val ≤ available.val * min_den.val →
        rhs.val * min_num.val ≤ (available.val - d.val) * min_den.val ∧
        (d.val < available.val →
          (available.val - (d.val + 1)) * min_den.val < rhs.val * min_num.val)) ⦄ := by
  unfold max_slack_preserving_ratio
  apply bind_wp (mul_u128_wide_spec rhs min_num)
  intro target htarget
  have ht_val : u256Val target = rhs.val * min_num.val := htarget
  apply bind_wp (mul_u128_wide_spec available min_den)
  intro u hu
  apply bind_wp (cmp_u256_spec u target)
  intro ro ⟨hless, heq, hgt_ro⟩
  cases ro with
  | Less =>
    simp only [bind_tc_ok, ↓reduceIte, WP.spec_ok]
    have hlt : available.val * min_den.val < rhs.val * min_num.val := by
      have h1 := hless.mp rfl; rw [hu, htarget] at h1; exact h1
    exact ⟨Nat.zero_le _, fun _ => rfl, fun hge => by omega⟩
  | Equal =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    have hge : rhs.val * min_num.val ≤ available.val * min_den.val := by
      have h1 := heq.mp rfl; rw [hu, htarget] at h1; omega
    apply bind_wp (mul_u128_wide_spec 0#u128 min_den)
    intro u1 hu1
    have hu1_zero : u1.hi.val * 2 ^ 128 + u1.lo.val = 0 := by simpa using hu1
    apply bind_wp (cmp_u256_spec u1 target)
    intro ro1 ⟨hless1, heq1, hgt1⟩
    cases ro1 with
    | Less =>
      simp only [bind_tc_ok, ↓reduceIte]
      have ht_pos : 0 < u256Val target := by
        have h1 := hless1.mp rfl; unfold u256Val; rw [hu1_zero] at h1; exact h1
      have hav_pos : 0 < available.val := by
        by_contra h0
        have hav0 : available.val = 0 := by omega
        rw [hav0, Nat.zero_mul] at hge
        omega
      have hloop := max_slack_loop_aux available.val available min_den target 0#u128 available
        (by simp) (by simpa using hav_pos) (Nat.le_refl _) (by simpa [ht_val] using hge)
        (by simpa using ht_pos)
      exact WP.spec_mono hloop fun d ⟨hd_lt, hd_ok, hd_sharp⟩ =>
        ⟨by omega, fun hlt => by omega, fun _ =>
          ⟨by rwa [← ht_val], fun _ => by rwa [← ht_val]⟩⟩
    | Equal =>
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have ht_zero : rhs.val * min_num.val = 0 := by
        have h1 := heq1.mp rfl; rw [hu1_zero, htarget] at h1; omega
      refine ⟨Nat.le_refl _, fun hlt => by omega, fun _ => ⟨by omega, fun hlt => by omega⟩⟩
    | Greater =>
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have h1 := hgt1.mp rfl; rw [hu1_zero] at h1; omega
  | Greater =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    have hge : rhs.val * min_num.val ≤ available.val * min_den.val := by
      have h1 := hgt_ro.mp rfl; rw [hu, htarget] at h1; omega
    apply bind_wp (mul_u128_wide_spec 0#u128 min_den)
    intro u1 hu1
    have hu1_zero : u1.hi.val * 2 ^ 128 + u1.lo.val = 0 := by simpa using hu1
    apply bind_wp (cmp_u256_spec u1 target)
    intro ro1 ⟨hless1, heq1, hgt1⟩
    cases ro1 with
    | Less =>
      simp only [bind_tc_ok, ↓reduceIte]
      have ht_pos : 0 < u256Val target := by
        have h1 := hless1.mp rfl; unfold u256Val; rw [hu1_zero] at h1; exact h1
      have hav_pos : 0 < available.val := by
        by_contra h0
        have hav0 : available.val = 0 := by omega
        rw [hav0, Nat.zero_mul] at hge
        omega
      have hloop := max_slack_loop_aux available.val available min_den target 0#u128 available
        (by simp) (by simpa using hav_pos) (Nat.le_refl _) (by simpa [ht_val] using hge)
        (by simpa using ht_pos)
      exact WP.spec_mono hloop fun d ⟨hd_lt, hd_ok, hd_sharp⟩ =>
        ⟨by omega, fun hlt => by omega, fun _ =>
          ⟨by rwa [← ht_val], fun _ => by rwa [← ht_val]⟩⟩
    | Equal =>
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have ht_zero : rhs.val * min_num.val = 0 := by
        have h1 := heq1.mp rfl; rw [hu1_zero, htarget] at h1; omega
      refine ⟨Nat.le_refl _, fun hlt => by omega, fun _ => ⟨by omega, fun hlt => by omega⟩⟩
    | Greater =>
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have h1 := hgt1.mp rfl; rw [hu1_zero] at h1; omega

@[step]
private theorem clamp_to_cash_spec (cash_assets raw_slack : Std.U128) :
    clamp_to_cash cash_assets raw_slack ⦃ c =>
      c.val = min cash_assets.val raw_slack.val ⦄ := by
  unfold clamp_to_cash
  by_cases h : raw_slack < cash_assets
  · simp only [h, ↓reduceIte, WP.spec_ok]
    have hlt : raw_slack.val < cash_assets.val := by simpa [UScalar.lt_equiv] using h
    exact (Nat.min_eq_right (Nat.le_of_lt hlt)).symm
  · simp only [h, ↓reduceIte, WP.spec_ok]
    have hge : cash_assets.val ≤ raw_slack.val := by
      by_contra hlt
      exact h (by simpa [UScalar.lt_equiv] using (show raw_slack.val < cash_assets.val by omega))
    exact (Nat.min_eq_left hge).symm

/-- Postcondition for one evaluated covenant clause. -/
structure CovenantEvalPost (bs : KernelCovenantBalanceSheet)
    (clause : KernelCovenantClause) (eval : KernelCovenantEvaluation) : Prop where
  kind_eq : eval.kind = clause.kind
  remedy_eq : eval.remedy = clause.remedy
  min_num_eq : eval.min_num = clause.min_num
  min_den_eq : eval.min_den = clause.min_den
  satisfied_iff : eval.satisfied = true ↔ clauseSatisfied bs clause
  cap_le_cash : eval.clause_max_dividend.val ≤ bs.cash_assets.val
  unsat_cap_zero : eval.satisfied = false → eval.clause_max_dividend.val = 0
  sat_sound : eval.satisfied = true →
    ∀ d : ℕ, d ≤ eval.clause_max_dividend.val → clauseSatisfiedAfterDividend bs clause d
  sat_sharp : eval.satisfied = true →
    eval.clause_max_dividend.val < bs.cash_assets.val →
    ¬ clauseSatisfiedAfterDividend bs clause (eval.clause_max_dividend.val + 1)

private theorem mk_ratio_eval_post
    (bs : KernelCovenantBalanceSheet) (clause : KernelCovenantClause)
    (rhs_val : ℕ) (b : Bool) (slack cap : Std.U128)
    (hcash : bs.cash_assets.val ≤ bs.current_assets.val)
    (hkind_body : ∀ d : ℕ,
      clauseSatisfiedAfterDividend bs clause d ↔
        (d ≤ bs.cash_assets.val ∧ rhs_val * clause.min_num.val ≤ (bs.current_assets.val - d) * clause.min_den.val))
    (hsat_body : clauseSatisfied bs clause ↔
      rhs_val * clause.min_num.val ≤ bs.current_assets.val * clause.min_den.val)
    (hb_iff : b = true ↔ bs.current_assets.val * clause.min_den.val < rhs_val * clause.min_num.val)
    (hsl_le : slack.val ≤ bs.current_assets.val)
    (hsl_bad : bs.current_assets.val * clause.min_den.val < rhs_val * clause.min_num.val → slack.val = 0)
    (hsl_ok : rhs_val * clause.min_num.val ≤ bs.current_assets.val * clause.min_den.val →
      rhs_val * clause.min_num.val ≤ (bs.current_assets.val - slack.val) * clause.min_den.val ∧
      (slack.val < bs.current_assets.val →
        (bs.current_assets.val - (slack.val + 1)) * clause.min_den.val < rhs_val * clause.min_num.val))
    (hcap : cap.val = min bs.cash_assets.val slack.val) :
    CovenantEvalPost bs clause
      { kind := clause.kind, remedy := clause.remedy, min_num := clause.min_num,
        min_den := clause.min_den, satisfied := (¬ b), clause_max_dividend := cap } := by
  have hsat_iff : (decide (¬ b = true)) = true ↔
      rhs_val * clause.min_num.val ≤ bs.current_assets.val * clause.min_den.val := by
    cases b <;> simp at hb_iff ⊢ <;> omega
  have hcap_le_cash : cap.val ≤ bs.cash_assets.val := by rw [hcap]; exact Nat.min_le_left _ _
  have hcap_le_slack : cap.val ≤ slack.val := by rw [hcap]; exact Nat.min_le_right _ _
  refine
    { kind_eq := rfl
      remedy_eq := rfl
      min_num_eq := rfl
      min_den_eq := rfl
      satisfied_iff := hsat_iff.trans hsat_body.symm
      cap_le_cash := hcap_le_cash
      unsat_cap_zero := fun hns => by
        dsimp only at hns ⊢
        have hbf : b = true := by cases b <;> simp_all
        have h0 := hsl_bad (hb_iff.mp hbf)
        omega
      sat_sound := fun hs d hd => by
        dsimp only at hs hd
        have hge := hsat_iff.mp hs
        obtain ⟨hslack_ok, _⟩ := hsl_ok hge
        rw [hkind_body]
        refine ⟨by omega, ?_⟩
        have hmono : (bs.current_assets.val - slack.val) * clause.min_den.val ≤
            (bs.current_assets.val - d) * clause.min_den.val :=
          Nat.mul_le_mul_right _ (by omega)
        exact le_trans hslack_ok hmono
      sat_sharp := fun hs hlt => by
        dsimp only at hs hlt ⊢
        have hge := hsat_iff.mp hs
        obtain ⟨_, hslack_sharp⟩ := hsl_ok hge
        rw [hkind_body]
        rintro ⟨_, hbad⟩
        have hcap_eq : cap.val = slack.val := by
          rw [hcap] at hlt ⊢
          rcases Nat.le_total bs.cash_assets.val slack.val with hle | hle
          · rw [Nat.min_eq_left hle] at hlt; omega
          · exact Nat.min_eq_right hle
        have hsl_lt : slack.val < bs.current_assets.val := by omega
        have hsh := hslack_sharp hsl_lt
        rw [hcap_eq] at hbad
        omega }

/-- **Single-Clause Covenant Evaluation Specification**:
    On a valid balance sheet (`bs.cash_assets ≤ bs.current_assets`),
    `evaluate_covenant_clause` computes exact satisfaction and the exact
    sound-and-1-unit-sharp dividend ceiling for `clause`. -/
@[step]
theorem evaluate_covenant_clause_spec
    (bs : KernelCovenantBalanceSheet) (clause : KernelCovenantClause)
    (hcash : bs.cash_assets.val ≤ bs.current_assets.val) :
    evaluate_covenant_clause bs clause ⦃ eval => CovenantEvalPost bs clause eval ⦄ := by
  unfold evaluate_covenant_clause
  cases hk : clause.kind with
  | CurrentRatioMinimum =>
    dsimp only
    apply bind_wp (mul_u128_wide_spec bs.current_assets clause.min_den)
    intro lhs hlhs
    apply bind_wp (mul_u128_wide_spec bs.current_liabilities clause.min_num)
    intro rhs hrhs
    apply bind_wp (cmp_u256_spec lhs rhs)
    intro ro ⟨hless, heq, hgt_ro⟩
    have hb_spec : (match ro with
      | .Less => ok true | .Equal => ok false | .Greater => ok false) ⦃ b =>
      b = true ↔ bs.current_assets.val * clause.min_den.val < bs.current_liabilities.val * clause.min_num.val ⦄ := by
      cases ro
      · simp only [WP.spec_ok]; exact ⟨fun _ => by have h1 := hless.mp rfl; omega, fun _ => trivial⟩
      · simp only [WP.spec_ok]; exact ⟨(fun h => by cases h), (fun h => by have h1 := heq.mp rfl; omega)⟩
      · simp only [WP.spec_ok]; exact ⟨(fun h => by cases h), (fun h => by have h1 := hgt_ro.mp rfl; omega)⟩
    apply bind_wp hb_spec
    intro b hb_iff
    apply bind_wp (max_slack_preserving_ratio_spec bs.current_assets bs.current_liabilities
      clause.min_num clause.min_den)
    intro slack ⟨hsl_le, hsl_bad, hsl_ok⟩
    apply bind_wp (clamp_to_cash_spec bs.cash_assets slack)
    intro cap hcap
    simp only [WP.spec_ok]
    simpa [hk] using mk_ratio_eval_post bs clause bs.current_liabilities.val b slack cap hcash
      (fun d => by simp [clauseSatisfiedAfterDividend, hk])
      (by simp [clauseSatisfied, hk]) hb_iff hsl_le hsl_bad hsl_ok hcap
  | CurrentAssetsToTotalLiabilities =>
    dsimp only
    apply bind_wp (mul_u128_wide_spec bs.current_assets clause.min_den)
    intro lhs hlhs
    apply bind_wp (mul_u128_wide_spec bs.total_liabilities clause.min_num)
    intro rhs hrhs
    apply bind_wp (cmp_u256_spec lhs rhs)
    intro ro ⟨hless, heq, hgt_ro⟩
    have hb_spec : (match ro with
      | .Less => ok true | .Equal => ok false | .Greater => ok false) ⦃ b =>
      b = true ↔ bs.current_assets.val * clause.min_den.val < bs.total_liabilities.val * clause.min_num.val ⦄ := by
      cases ro
      · simp only [WP.spec_ok]; exact ⟨fun _ => by have h1 := hless.mp rfl; omega, fun _ => trivial⟩
      · simp only [WP.spec_ok]; exact ⟨(fun h => by cases h), (fun h => by have h1 := heq.mp rfl; omega)⟩
      · simp only [WP.spec_ok]; exact ⟨(fun h => by cases h), (fun h => by have h1 := hgt_ro.mp rfl; omega)⟩
    apply bind_wp hb_spec
    intro b hb_iff
    apply bind_wp (max_slack_preserving_ratio_spec bs.current_assets bs.total_liabilities
      clause.min_num clause.min_den)
    intro slack ⟨hsl_le, hsl_bad, hsl_ok⟩
    apply bind_wp (clamp_to_cash_spec bs.cash_assets slack)
    intro cap hcap
    simp only [WP.spec_ok]
    simpa [hk] using mk_ratio_eval_post bs clause bs.total_liabilities.val b slack cap hcash
      (fun d => by simp [clauseSatisfiedAfterDividend, hk])
      (by simp [clauseSatisfied, hk]) hb_iff hsl_le hsl_bad hsl_ok hcap
  | NetCurrentAssetsToFundedDebt =>
    dsimp only
    by_cases hca_lt : bs.current_assets < bs.current_liabilities
    · simp only [hca_lt, ↓reduceIte, WP.spec_ok]
      have hlt : bs.current_assets.val < bs.current_liabilities.val := by
        simpa [UScalar.lt_equiv] using hca_lt
      exact
        { kind_eq := hk.symm
          remedy_eq := rfl
          min_num_eq := rfl
          min_den_eq := rfl
          satisfied_iff := by
            simp only [clauseSatisfied, hk]
            exact ⟨(fun h => by cases h), (fun ⟨hle, _⟩ => by omega)⟩
          cap_le_cash := by simp
          unsat_cap_zero := fun _ => by simp
          sat_sound := fun h => by cases h
          sat_sharp := fun h => by cases h }
    · simp only [hca_lt, ↓reduceIte]
      have hcl_le : bs.current_liabilities.val ≤ bs.current_assets.val := by
        by_contra hgt
        exact hca_lt (by simpa [UScalar.lt_equiv] using
          (show bs.current_assets.val < bs.current_liabilities.val by omega))
      apply bind_wp (U128.sub_spec (x := bs.current_assets) (y := bs.current_liabilities) hcl_le)
      intro nca hnca
      apply bind_wp (mul_u128_wide_spec nca clause.min_den)
      intro lhs hlhs
      apply bind_wp (mul_u128_wide_spec bs.funded_debt clause.min_num)
      intro rhs hrhs
      apply bind_wp (cmp_u256_spec lhs rhs)
      intro ro ⟨hless, heq, hgt_ro⟩
      have hb_spec : (match ro with
        | .Less => ok true | .Equal => ok false | .Greater => ok false) ⦃ b =>
        b = true ↔ nca.val * clause.min_den.val < bs.funded_debt.val * clause.min_num.val ⦄ := by
        cases ro
        · simp only [WP.spec_ok]; exact ⟨fun _ => by have h1 := hless.mp rfl; omega, fun _ => trivial⟩
        · simp only [WP.spec_ok]; exact ⟨(fun h => by cases h), (fun h => by have h1 := heq.mp rfl; omega)⟩
        · simp only [WP.spec_ok]; exact ⟨(fun h => by cases h), (fun h => by have h1 := hgt_ro.mp rfl; omega)⟩
      apply bind_wp hb_spec
      intro b hb_iff
      apply bind_wp (max_slack_preserving_ratio_spec nca bs.funded_debt
        clause.min_num clause.min_den)
      intro slack ⟨hsl_le, hsl_bad, hsl_ok⟩
      apply bind_wp (clamp_to_cash_spec bs.cash_assets slack)
      intro cap hcap
      simp only [WP.spec_ok]
      have hcap_le_cash : cap.val ≤ bs.cash_assets.val := by rw [hcap]; exact Nat.min_le_left _ _
      have hcap_le_slack : cap.val ≤ slack.val := by rw [hcap]; exact Nat.min_le_right _ _
      have hsat_iff : (decide (¬ b = true)) = true ↔
          bs.funded_debt.val * clause.min_num.val ≤ nca.val * clause.min_den.val := by
        cases b <;> simp at hb_iff ⊢ <;> omega
      have hnca_v : nca.val = bs.current_assets.val - bs.current_liabilities.val := hnca.1
      exact
        { kind_eq := hk.symm
          remedy_eq := rfl
          min_num_eq := rfl
          min_den_eq := rfl
          satisfied_iff := by
            simp only [clauseSatisfied, hk]
            rw [← hnca_v]
            exact ⟨fun h => ⟨hcl_le, hsat_iff.mp h⟩, fun ⟨_, h⟩ => hsat_iff.mpr h⟩
          cap_le_cash := hcap_le_cash
          unsat_cap_zero := fun hns => by
            dsimp only at hns ⊢
            have hbf : b = true := by cases b <;> simp_all
            have h0 := hsl_bad (hb_iff.mp hbf)
            omega
          sat_sound := fun hs d hd => by
            dsimp only at hs hd
            have hge := hsat_iff.mp hs
            obtain ⟨hslack_ok, _⟩ := hsl_ok hge
            refine ⟨by omega, ?_⟩
            simp only [hk]
            have hsub_eq : bs.current_assets.val - d - bs.current_liabilities.val =
                nca.val - d := by omega
            refine ⟨by omega, ?_⟩
            rw [hsub_eq]
            have hmono : (nca.val - slack.val) * clause.min_den.val ≤
                (nca.val - d) * clause.min_den.val :=
              Nat.mul_le_mul_right _ (by omega)
            exact le_trans hslack_ok hmono
          sat_sharp := fun hs hlt => by
            dsimp only at hs hlt ⊢
            have hge := hsat_iff.mp hs
            obtain ⟨_, hslack_sharp⟩ := hsl_ok hge
            simp only [clauseSatisfiedAfterDividend, hk]
            rintro ⟨_, hle_after, hbad⟩
            have hcap_eq : cap.val = slack.val := by
              rw [hcap] at hlt ⊢
              rcases Nat.le_total bs.cash_assets.val slack.val with hle | hle
              · rw [Nat.min_eq_left hle] at hlt; omega
              · exact Nat.min_eq_right hle
            by_cases hsl_lt : slack.val < nca.val
            · have hsh := hslack_sharp hsl_lt
              have hsub_eq : bs.current_assets.val - (cap.val + 1) - bs.current_liabilities.val =
                  nca.val - (slack.val + 1) := by omega
              rw [hsub_eq] at hbad
              omega
            · omega }
  | EarningsCoverageMinimum =>
    dsimp only
    apply bind_wp (non_negative_i128_to_u128_spec bs.earnings_before_charges)
    intro o ho
    cases o with
    | none =>
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hneg : bs.earnings_before_charges.val < 0 := ho
      exact
        { kind_eq := hk.symm
          remedy_eq := rfl
          min_num_eq := rfl
          min_den_eq := rfl
          satisfied_iff := by
            simp only [clauseSatisfied, hk]
            exact ⟨(fun h => by cases h), (fun ⟨hnn, _⟩ => by omega)⟩
          cap_le_cash := by simp
          unsat_cap_zero := fun _ => by simp
          sat_sound := fun h => by cases h
          sat_sharp := fun h => by cases h }
    | some earnings =>
      have he_eq : (earnings.val : ℤ) = bs.earnings_before_charges.val := ho.1
      have hnn : 0 ≤ bs.earnings_before_charges.val := ho.2
      dsimp only
      simp only [bind_assoc]
      apply bind_wp (mul_u128_wide_spec earnings clause.min_den)
      intro u hu
      apply bind_wp (mul_u128_wide_spec bs.total_interest_charges clause.min_num)
      intro u1 hu1
      apply bind_wp (cmp_u256_spec u u1)
      intro ro ⟨hless, heq, hgt_ro⟩
      cases ro with
      | Less =>
        simp only [bind_tc_ok]
        have hlt : earnings.val * clause.min_den.val <
            bs.total_interest_charges.val * clause.min_num.val := by
          have h1 := hless.mp rfl; omega
        simp only [decide_eq_false (by decide : ¬ (¬ True)), Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact
          { kind_eq := hk.symm
            remedy_eq := rfl
            min_num_eq := rfl
            min_den_eq := rfl
            satisfied_iff := by
              simp only [clauseSatisfied, hk]
              refine ⟨(fun h => by cases h), (fun ⟨_, hge⟩ => ?_)⟩
              have hge_nat : bs.total_interest_charges.val * clause.min_num.val ≤
                  earnings.val * clause.min_den.val := by
                have h1 : ((bs.total_interest_charges.val * clause.min_num.val : ℕ) : ℤ) ≤
                    ((earnings.val * clause.min_den.val : ℕ) : ℤ) := by
                  simpa [← he_eq, Nat.cast_mul] using hge
                exact_mod_cast h1
              omega
            cap_le_cash := by simp
            unsat_cap_zero := fun _ => by simp
            sat_sound := fun h => by cases h
            sat_sharp := fun h => by cases h }
      | Equal =>
        simp only [bind_tc_ok]
        have hge : bs.total_interest_charges.val * clause.min_num.val ≤
            earnings.val * clause.min_den.val := by
          have h1 := heq.mp rfl; omega
        have hge_z : (bs.total_interest_charges.val * clause.min_num.val : ℤ) ≤
            bs.earnings_before_charges.val * (clause.min_den.val : ℤ) := by
          rw [← he_eq]; exact_mod_cast hge
        simp only [decide_eq_true (by decide : ¬ (false = true)), ↓reduceIte, WP.spec_ok]
        exact
          { kind_eq := hk.symm
            remedy_eq := rfl
            min_num_eq := rfl
            min_den_eq := rfl
            satisfied_iff := by simp only [clauseSatisfied, hk]; exact ⟨fun _ => ⟨hnn, hge_z⟩, fun _ => trivial⟩
            cap_le_cash := Nat.le_refl _
            unsat_cap_zero := fun h => by cases h
            sat_sound := fun _ d hd => ⟨hd, by simp only [hk]; exact ⟨hnn, hge_z⟩⟩
            sat_sharp := fun _ hlt => by dsimp only at hlt; omega }
      | Greater =>
        simp only [bind_tc_ok]
        have hge : bs.total_interest_charges.val * clause.min_num.val ≤
            earnings.val * clause.min_den.val := by
          have h1 := hgt_ro.mp rfl; omega
        have hge_z : (bs.total_interest_charges.val * clause.min_num.val : ℤ) ≤
            bs.earnings_before_charges.val * (clause.min_den.val : ℤ) := by
          rw [← he_eq]; exact_mod_cast hge
        simp only [decide_eq_true (by decide : ¬ (false = true)), ↓reduceIte, WP.spec_ok]
        exact
          { kind_eq := hk.symm
            remedy_eq := rfl
            min_num_eq := rfl
            min_den_eq := rfl
            satisfied_iff := by simp only [clauseSatisfied, hk]; exact ⟨fun _ => ⟨hnn, hge_z⟩, fun _ => trivial⟩
            cap_le_cash := Nat.le_refl _
            unsat_cap_zero := fun h => by cases h
            sat_sound := fun _ d hd => ⟨hd, by simp only [hk]; exact ⟨hnn, hge_z⟩⟩
            sat_sharp := fun _ hlt => by dsimp only at hlt; omega }

/-- Exact count of unsatisfied clause evaluations in a list. -/
def breachedEvalCount : List KernelCovenantEvaluation → ℕ
  | [] => 0
  | e :: es => (if e.satisfied then 0 else 1) + breachedEvalCount es

private theorem breachedEvalCount_append_singleton
    (l : List KernelCovenantEvaluation) (e : KernelCovenantEvaluation) :
    breachedEvalCount (l ++ [e]) = breachedEvalCount l + (if e.satisfied then 0 else 1) := by
  induction l with
  | nil => simp [breachedEvalCount]
  | cons x xs ih => simp [breachedEvalCount, ih]; omega

private theorem breachedEvalCount_eq_zero_iff (l : List KernelCovenantEvaluation) :
    breachedEvalCount l = 0 ↔ ∀ k (hk : k < l.length), (l[k]'hk).satisfied = true := by
  induction l with
  | nil => simp [breachedEvalCount]
  | cons e es ih =>
    simp only [breachedEvalCount, List.length_cons]
    constructor
    · intro h0 k hk
      have he : (if e.satisfied then 0 else 1) = 0 := by omega
      have hes : breachedEvalCount es = 0 := by omega
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        cases hsat : e.satisfied with
        | true => rfl
        | false => simp [hsat] at he
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact (ih.mp hes) k' (by omega)
    · intro hall
      have he : e.satisfied = true := hall 0 (by omega)
      have hes : breachedEvalCount es = 0 := ih.mpr (fun k' hk' => hall (k' + 1) (by omega))
      simp [he, hes]

/-- Loop invariant for `evaluate_indenture_covenants_loop`. -/
private structure CovenantLoopInv
    (bs : KernelCovenantBalanceSheet)
    (clauses : List KernelCovenantClause)
    (evals : alloc.vec.Vec KernelCovenantEvaluation)
    (breached : Std.Usize)
    (div_blocked eod new_debt : Bool)
    (max_div : Std.U128)
    (idx : ℕ) : Prop where
  idx_le : idx ≤ clauses.length
  len_eq : evals.val.length = idx
  breached_le : breached.val ≤ idx
  breached_count_eq : breached.val = breachedEvalCount evals.val
  den_pos : ∀ k (hk : k < idx), (clauses[k]'(by omega)).min_den.val > 0
  eval_ok : ∀ k (hk : k < idx),
    CovenantEvalPost bs (clauses[k]'(by omega)) (evals.val[k]'(by omega))
  div_blocked_iff : div_blocked = true ↔
    ∃ k, ∃ hk : k < idx,
      isDividendGatingRemedy (clauses[k]'(by omega)).remedy = true ∧
      ¬ clauseSatisfied bs (clauses[k]'(by omega))
  eod_iff : eod = true ↔
    ∃ k, ∃ hk : k < idx,
      (clauses[k]'(by omega)).remedy = .EventOfDefault ∧
      ¬ clauseSatisfied bs (clauses[k]'(by omega))
  new_debt_iff : new_debt = true ↔
    ∃ k, ∃ hk : k < idx,
      (clauses[k]'(by omega)).remedy = .NewDebtIssuanceBar ∧
      ¬ clauseSatisfied bs (clauses[k]'(by omega))
  max_div_le_cash : max_div.val ≤ bs.cash_assets.val
  max_div_le_gating : ∀ k (hk : k < idx),
    isDividendGatingRemedy (clauses[k]'(by omega)).remedy = true →
    max_div.val ≤ (evals.val[k]'(by omega)).clause_max_dividend.val
  max_div_attained : max_div.val = bs.cash_assets.val ∨
    ∃ k, ∃ hk : k < idx,
      isDividendGatingRemedy (clauses[k]'(by omega)).remedy = true ∧
      max_div.val = (evals.val[k]'(by omega)).clause_max_dividend.val

/-- Complete postcondition for a successful `evaluate_indenture_covenants` audit. -/
structure CovenantAuditPost
    (bs : KernelCovenantBalanceSheet)
    (clauses : List KernelCovenantClause)
    (audit : KernelCovenantAudit) : Prop where
  non_empty : 0 < clauses.length
  bounded : clauses.length ≤ MAX_COVENANT_CLAUSES.val
  cash_le_ca : bs.cash_assets.val ≤ bs.current_assets.val
  cl_le_tl : bs.current_liabilities.val ≤ bs.total_liabilities.val
  len_eq : audit.clauses.val.length = clauses.length
  den_pos : ∀ k (hk : k < clauses.length), (clauses[k]'hk).min_den.val > 0
  eval_ok : ∀ k (hk : k < clauses.length),
    CovenantEvalPost bs (clauses[k]'hk) (audit.clauses.val[k]'(by omega))
  breached_count_eq : audit.breached_clause_count.val = breachedEvalCount audit.clauses.val
  breached_zero : audit.breached_clause_count.val = 0 ↔
    ∀ k (hk : k < clauses.length), clauseSatisfied bs (clauses[k]'hk)
  div_blocked_iff : audit.dividend_blocked = true ↔
    ∃ k, ∃ hk : k < clauses.length,
      isDividendGatingRemedy (clauses[k]'hk).remedy = true ∧
      ¬ clauseSatisfied bs (clauses[k]'hk)
  eod_iff : audit.event_of_default = true ↔
    ∃ k, ∃ hk : k < clauses.length,
      (clauses[k]'hk).remedy = .EventOfDefault ∧
      ¬ clauseSatisfied bs (clauses[k]'hk)
  new_debt_iff : audit.new_debt_barred = true ↔
    ∃ k, ∃ hk : k < clauses.length,
      (clauses[k]'hk).remedy = .NewDebtIssuanceBar ∧
      ¬ clauseSatisfied bs (clauses[k]'hk)
  max_div_le_cash : audit.max_compliant_dividend.val ≤ bs.cash_assets.val
  max_div_le_gating : ∀ k (hk : k < clauses.length),
    isDividendGatingRemedy (clauses[k]'hk).remedy = true →
    audit.max_compliant_dividend.val ≤ (audit.clauses.val[k]'(by omega)).clause_max_dividend.val
  max_div_attained : audit.max_compliant_dividend.val = bs.cash_assets.val ∨
    ∃ k, ∃ hk : k < clauses.length,
      isDividendGatingRemedy (clauses[k]'hk).remedy = true ∧
      audit.max_compliant_dividend.val = (audit.clauses.val[k]'(by omega)).clause_max_dividend.val

private theorem covenant_loop_step_inv
    (bs : KernelCovenantBalanceSheet)
    (clauses : List KernelCovenantClause)
    (evals evals1 : alloc.vec.Vec KernelCovenantEvaluation)
    (breached breached1 : Std.Usize)
    (div_blocked div_blocked1 eod eod1 new_debt new_debt1 : Bool)
    (max_div max_div1 : Std.U128)
    (idx : ℕ) (hidx_lt : idx < clauses.length)
    (hden : (clauses[idx]'hidx_lt).min_den.val > 0)
    (eval : KernelCovenantEvaluation)
    (heval : CovenantEvalPost bs (clauses[idx]'hidx_lt) eval)
    (hinv : CovenantLoopInv bs clauses evals breached div_blocked eod new_debt max_div idx)
    (hevals1 : evals1.val = evals.val ++ [eval])
    (hbr1 : breached1.val = if eval.satisfied then breached.val else breached.val + 1)
    (hdb1 : div_blocked1 = if eval.satisfied then div_blocked
      else match (clauses[idx]'hidx_lt).remedy with
        | .DividendStopper => true
        | .EventOfDefault => true
        | .NewDebtIssuanceBar => div_blocked)
    (heod1 : eod1 = if eval.satisfied then eod
      else match (clauses[idx]'hidx_lt).remedy with
        | .DividendStopper => eod
        | .EventOfDefault => true
        | .NewDebtIssuanceBar => eod)
    (hnd1 : new_debt1 = if eval.satisfied then new_debt
      else match (clauses[idx]'hidx_lt).remedy with
        | .DividendStopper => new_debt
        | .EventOfDefault => new_debt
        | .NewDebtIssuanceBar => true)
    (hmd1 : max_div1.val =
      if isDividendGatingRemedy (clauses[idx]'hidx_lt).remedy then
        min max_div.val eval.clause_max_dividend.val
      else max_div.val) :
    CovenantLoopInv bs clauses evals1 breached1 div_blocked1 eod1 new_debt1 max_div1 (idx + 1) := by
  have hlen_old := hinv.len_eq
  have hlen_new : evals1.val.length = idx + 1 := by simp [hevals1, hlen_old]
  have hget_lt : ∀ k (hk : k < idx),
      evals1.val[k]'(by omega) = evals.val[k]'(by omega) := fun k hk => by
    simp only [hevals1, List.getElem_append_left (by omega : k < evals.val.length)]
  have hget_eq : evals1.val[idx]'(by omega) = eval := by
    simp [hevals1, hlen_old]
  have hsat_cur : eval.satisfied = true ↔ clauseSatisfied bs (clauses[idx]'hidx_lt) :=
    heval.satisfied_iff
  have hbr_le := hinv.breached_le
  refine
    { idx_le := by omega
      len_eq := hlen_new
      breached_le := by split_ifs at hbr1 <;> omega
      breached_count_eq := by
        rw [hevals1, breachedEvalCount_append_singleton, ← hinv.breached_count_eq]
        cases hs : eval.satisfied <;> simp [hbr1, hs]
      den_pos := fun k hk => by
        by_cases hki : k < idx
        · exact hinv.den_pos k hki
        · have hk_eq : k = idx := by omega
          subst hk_eq; exact hden
      eval_ok := fun k hk => by
        by_cases hki : k < idx
        · rw [hget_lt k hki]; exact hinv.eval_ok k hki
        · have hk_eq : k = idx := by omega
          subst hk_eq; rw [hget_eq]; exact heval
      div_blocked_iff := by
        constructor
        · intro hdb
          cases hs : eval.satisfied
          · rw [hs] at hdb1
            cases hr : (clauses[idx]'hidx_lt).remedy
            · exact ⟨idx, by omega, by simp [isDividendGatingRemedy, hr],
                fun h => by have := hsat_cur.mpr h; simp [hs] at this⟩
            · exact ⟨idx, by omega, by simp [isDividendGatingRemedy, hr],
                fun h => by have := hsat_cur.mpr h; simp [hs] at this⟩
            · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdb1
              obtain ⟨k, hk, hg, hns⟩ := hinv.div_blocked_iff.mp (hdb1 ▸ hdb)
              exact ⟨k, by omega, hg, hns⟩
          · simp only [hs, ↓reduceIte] at hdb1
            obtain ⟨k, hk, hg, hns⟩ := hinv.div_blocked_iff.mp (hdb1 ▸ hdb)
            exact ⟨k, by omega, hg, hns⟩
        · rintro ⟨k, hk, hg, hns⟩
          by_cases hki : k < idx
          · have hold : div_blocked = true := hinv.div_blocked_iff.mpr ⟨k, hki, hg, hns⟩
            cases hs : eval.satisfied
            · cases hr : (clauses[idx]'hidx_lt).remedy <;> simp [hdb1, hs, hr, hold]
            · simp [hdb1, hs, hold]
          · have hk_eq : k = idx := by omega
            subst k
            have hsf : eval.satisfied = false := by
              cases hs : eval.satisfied
              · rfl
              · exact absurd (hsat_cur.mp hs) hns
            cases hr : (clauses[idx]'hidx_lt).remedy <;>
              simp [isDividendGatingRemedy, hr] at hg <;> simp [hdb1, hsf, hr]
      eod_iff := by
        constructor
        · intro he
          cases hs : eval.satisfied
          · rw [hs] at heod1
            cases hr : (clauses[idx]'hidx_lt).remedy
            · simp only [hr, Bool.false_eq_true, ↓reduceIte] at heod1
              obtain ⟨k, hk, hre, hns⟩ := hinv.eod_iff.mp (heod1 ▸ he)
              exact ⟨k, by omega, hre, hns⟩
            · exact ⟨idx, by omega, hr,
                fun h => by have := hsat_cur.mpr h; simp [hs] at this⟩
            · simp only [hr, Bool.false_eq_true, ↓reduceIte] at heod1
              obtain ⟨k, hk, hre, hns⟩ := hinv.eod_iff.mp (heod1 ▸ he)
              exact ⟨k, by omega, hre, hns⟩
          · simp only [hs, ↓reduceIte] at heod1
            obtain ⟨k, hk, hre, hns⟩ := hinv.eod_iff.mp (heod1 ▸ he)
            exact ⟨k, by omega, hre, hns⟩
        · rintro ⟨k, hk, hre, hns⟩
          by_cases hki : k < idx
          · have hold : eod = true := hinv.eod_iff.mpr ⟨k, hki, hre, hns⟩
            cases hs : eval.satisfied
            · cases hr : (clauses[idx]'hidx_lt).remedy <;> simp [heod1, hs, hr, hold]
            · simp [heod1, hs, hold]
          · have hk_eq : k = idx := by omega
            subst hk_eq
            have hsf : eval.satisfied = false := by
              cases hs : eval.satisfied
              · rfl
              · exact absurd (hsat_cur.mp hs) hns
            simp [heod1, hsf, hre]
      new_debt_iff := by
        constructor
        · intro hnd
          cases hs : eval.satisfied
          · rw [hs] at hnd1
            cases hr : (clauses[idx]'hidx_lt).remedy
            · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hnd1
              obtain ⟨k, hk, hre, hns⟩ := hinv.new_debt_iff.mp (hnd1 ▸ hnd)
              exact ⟨k, by omega, hre, hns⟩
            · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hnd1
              obtain ⟨k, hk, hre, hns⟩ := hinv.new_debt_iff.mp (hnd1 ▸ hnd)
              exact ⟨k, by omega, hre, hns⟩
            · exact ⟨idx, by omega, hr,
                fun h => by have := hsat_cur.mpr h; simp [hs] at this⟩
          · simp only [hs, ↓reduceIte] at hnd1
            obtain ⟨k, hk, hre, hns⟩ := hinv.new_debt_iff.mp (hnd1 ▸ hnd)
            exact ⟨k, by omega, hre, hns⟩
        · rintro ⟨k, hk, hre, hns⟩
          by_cases hki : k < idx
          · have hold : new_debt = true := hinv.new_debt_iff.mpr ⟨k, hki, hre, hns⟩
            cases hs : eval.satisfied
            · cases hr : (clauses[idx]'hidx_lt).remedy <;> simp [hnd1, hs, hr, hold]
            · simp [hnd1, hs, hold]
          · have hk_eq : k = idx := by omega
            subst hk_eq
            have hsf : eval.satisfied = false := by
              cases hs : eval.satisfied
              · rfl
              · exact absurd (hsat_cur.mp hs) hns
            simp [hnd1, hsf, hre]
      max_div_le_cash := by
        have hlc := hinv.max_div_le_cash
        split_ifs at hmd1
        · rw [hmd1]; exact le_trans (Nat.min_le_left _ _) hlc
        · omega
      max_div_le_gating := fun k hk hg => by
        by_cases hki : k < idx
        · rw [hget_lt k hki]
          have hle := hinv.max_div_le_gating k hki hg
          split_ifs at hmd1
          · rw [hmd1]; exact le_trans (Nat.min_le_left _ _) hle
          · omega
        · have hk_eq : k = idx := by omega
          subst k
          rw [hget_eq]
          simp only [hg, ↓reduceIte] at hmd1
          rw [hmd1]; exact Nat.min_le_right _ _
      max_div_attained := by
        by_cases hg : isDividendGatingRemedy (clauses[idx]'hidx_lt).remedy = true
        · simp only [hg, ↓reduceIte] at hmd1
          by_cases hle : max_div.val ≤ eval.clause_max_dividend.val
          · have heq : max_div1.val = max_div.val := by rw [hmd1, Nat.min_eq_left hle]
            rcases hinv.max_div_attained with hcash | ⟨k, hk, hgk, hmk⟩
            · left; omega
            · right; refine ⟨k, by omega, hgk, ?_⟩
              rw [hget_lt k hk]; omega
          · have heq : max_div1.val = eval.clause_max_dividend.val := by
              rw [hmd1, Nat.min_eq_right (by omega)]
            right; refine ⟨idx, by omega, hg, ?_⟩
            rw [hget_eq]; exact heq
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hmd1
          rcases hinv.max_div_attained with hcash | ⟨k, hk, hgk, hmk⟩
          · left; omega
          · right; refine ⟨k, by omega, hgk, ?_⟩
            rw [hget_lt k hk]; omega }

private theorem evaluate_indenture_covenants_loop_aux :
    ∀ (rem : ℕ) (bs : KernelCovenantBalanceSheet)
      (clauses : Slice KernelCovenantClause)
      (evals : alloc.vec.Vec KernelCovenantEvaluation)
      (breached : Std.Usize)
      (div_blocked eod new_debt : Bool)
      (max_div : Std.U128)
      (idx : Std.Usize),
      clauses.val.length - idx.val ≤ rem →
      0 < clauses.val.length →
      clauses.val.length ≤ MAX_COVENANT_CLAUSES.val →
      bs.cash_assets.val ≤ bs.current_assets.val →
      bs.current_liabilities.val ≤ bs.total_liabilities.val →
      CovenantLoopInv bs clauses.val evals breached div_blocked eod new_debt max_div idx.val →
      evaluate_indenture_covenants_loop
        bs.cash_assets bs.current_assets bs.current_liabilities bs.total_liabilities
        bs.funded_debt bs.earnings_before_charges bs.total_interest_charges
        clauses evals breached div_blocked eod new_debt max_div idx ⦃ res =>
        match res with
        | .Ok audit => CovenantAuditPost bs clauses.val audit
        | .Err _ => True ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro bs clauses evals breached div_blocked eod new_debt max_div idx
      hrem hpos hmax hcash hcl hinv
    have hidx_eq : idx.val = clauses.val.length := by have := hinv.idx_le; omega
    unfold evaluate_indenture_covenants_loop
    rw [loop]
    unfold evaluate_indenture_covenants_loop.body
    dsimp only
    have hnlt : ¬(idx < Slice.len clauses) := by
      simp [UScalar.lt_equiv, hidx_eq]
    simp only [hnlt, ↓reduceIte, WP.spec_ok]
    exact
      { non_empty := hpos
        bounded := hmax
        cash_le_ca := hcash
        cl_le_tl := hcl
        len_eq := by rw [hinv.len_eq, hidx_eq]
        den_pos := fun k hk => hinv.den_pos k (by omega)
        eval_ok := fun k hk => hinv.eval_ok k (by omega)
        breached_count_eq := hinv.breached_count_eq
        breached_zero := by
          rw [hinv.breached_count_eq, breachedEvalCount_eq_zero_iff]
          constructor
          · intro hall k hk
            exact (hinv.eval_ok k (by omega)).satisfied_iff.mp
              (hall k (by rw [hinv.len_eq, hidx_eq]; exact hk))
          · intro hall k hk
            have hk_idx : k < idx.val := by rw [hinv.len_eq] at hk; exact hk
            exact (hinv.eval_ok k hk_idx).satisfied_iff.mpr (hall k (by omega))
        div_blocked_iff := by simpa [hidx_eq] using hinv.div_blocked_iff
        eod_iff := by simpa [hidx_eq] using hinv.eod_iff
        new_debt_iff := by simpa [hidx_eq] using hinv.new_debt_iff
        max_div_le_cash := hinv.max_div_le_cash
        max_div_le_gating := fun k hk hg => hinv.max_div_le_gating k (by omega) hg
        max_div_attained := by simpa [hidx_eq] using hinv.max_div_attained }
  | succ n ih =>
    intro bs clauses evals breached div_blocked eod new_debt max_div idx
      hrem hpos hmax hcash hcl hinv
    by_cases hlt : idx < Slice.len clauses
    · have hidx_lt : idx.val < clauses.val.length := by
        simpa [UScalar.lt_equiv, Slice.len_val] using hlt
      unfold evaluate_indenture_covenants_loop
      rw [loop]
      have hbody : evaluate_indenture_covenants_loop.body
          bs.cash_assets bs.current_assets bs.current_liabilities bs.total_liabilities
          bs.funded_debt bs.earnings_before_charges bs.total_interest_charges
          clauses evals breached div_blocked eod new_debt max_div idx ⦃ cf =>
          match cf with
          | cont (evals1, br1, db1, eod1, nd1, md1, idx1) =>
              idx1.val = idx.val + 1 ∧
              CovenantLoopInv bs clauses.val evals1 br1 db1 eod1 nd1 md1 idx1.val
          | done res =>
              match res with
              | .Ok audit => CovenantAuditPost bs clauses.val audit
              | .Err _ => True ⦄ := by
        unfold evaluate_indenture_covenants_loop.body
        simp only [hlt, ↓reduceIte]
        apply bind_wp (Slice.index_usize_spec clauses idx (by simpa [Slice.len_val] using hidx_lt))
        intro clause hclause
        have hclause_eq : clause = clauses.val[idx.val]'hidx_lt := hclause
        by_cases hden0 : clause.min_den = 0#u128
        · simp only [hden0, ↓reduceIte, WP.spec_ok]
        · simp only [hden0, ↓reduceIte]
          have hden_pos : (clauses.val[idx.val]'hidx_lt).min_den.val > 0 := by
            rw [← hclause_eq]
            by_contra h0
            exact hden0 (UScalar.eq_of_val_eq (by simp; omega))
          apply bind_wp (evaluate_covenant_clause_spec bs clause hcash)
          intro eval heval
          have heval_at : CovenantEvalPost bs (clauses.val[idx.val]'hidx_lt) eval := by
            rwa [← hclause_eq]
          have hbr_bound : breached.val + 1 ≤ Usize.max := by
            have := hinv.breached_le
            have hmc : MAX_COVENANT_CLAUSES.val = 32 := by
              unfold MAX_COVENANT_CLAUSES; decide
            scalar_tac
          have hidx_bound : idx.val + 1 ≤ Usize.max := by
            have hmc : MAX_COVENANT_CLAUSES.val = 32 := by
              unfold MAX_COVENANT_CLAUSES; decide
            scalar_tac
          have hvec_bound : evals.val.length < Usize.max := by
            have := hinv.len_eq
            have hmc : MAX_COVENANT_CLAUSES.val = 32 := by
              unfold MAX_COVENANT_CLAUSES; decide
            scalar_tac
          have hstep_flags :
              (if eval.satisfied then
                ok (breached, div_blocked, eod, new_debt, clause.remedy, true)
              else do
                let breached2 ← breached + 1#usize
                let (b1, b2, b3, kcr1) ←
                  match clause.remedy with
                  | .DividendStopper => ok (true, eod, new_debt, KernelCovenantRemedy.DividendStopper)
                  | .EventOfDefault => ok (true, true, new_debt, KernelCovenantRemedy.EventOfDefault)
                  | .NewDebtIssuanceBar => ok (div_blocked, eod, true, KernelCovenantRemedy.NewDebtIssuanceBar)
                ok (breached2, b1, b2, b3, kcr1, false)) ⦃ tup =>
                let (br1, db1, eod1, nd1, kcr, b_flag) := tup
                br1.val = (if eval.satisfied then breached.val else breached.val + 1) ∧
                db1 = (if eval.satisfied then div_blocked
                  else match (clauses.val[idx.val]'hidx_lt).remedy with
                    | .DividendStopper => true
                    | .EventOfDefault => true
                    | .NewDebtIssuanceBar => div_blocked) ∧
                eod1 = (if eval.satisfied then eod
                  else match (clauses.val[idx.val]'hidx_lt).remedy with
                    | .DividendStopper => eod
                    | .EventOfDefault => true
                    | .NewDebtIssuanceBar => eod) ∧
                nd1 = (if eval.satisfied then new_debt
                  else match (clauses.val[idx.val]'hidx_lt).remedy with
                    | .DividendStopper => new_debt
                    | .EventOfDefault => new_debt
                    | .NewDebtIssuanceBar => true) ∧
                kcr = (clauses.val[idx.val]'hidx_lt).remedy ∧
                b_flag = eval.satisfied ⦄ := by
            cases hs : eval.satisfied
            · simp only [Bool.false_eq_true, ↓reduceIte]
              apply bind_wp (Usize.add_spec (x := breached) (y := 1#usize) (by simpa using hbr_bound))
              intro br2 hbr2
              cases hr : clause.remedy <;> simp only [bind_tc_ok, ← hclause_eq, hr]
              · exact ⟨by simpa using hbr2, rfl, rfl, rfl, rfl, rfl⟩
              · exact ⟨by simpa using hbr2, rfl, rfl, rfl, rfl, rfl⟩
              · exact ⟨by simpa using hbr2, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [↓reduceIte, WP.spec_ok, hclause_eq]
              exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
          apply bind_wp hstep_flags
          intro ⟨br1, db1, eod1, nd1, kcr, b_flag⟩ ⟨hbr1, hdb1, heod1, hnd1, hkcr, hbf⟩
          have hstep_md :
              (match kcr with
                | .DividendStopper =>
                  if eval.clause_max_dividend < max_div then ok eval.clause_max_dividend else ok max_div
                | .EventOfDefault =>
                  if eval.clause_max_dividend < max_div then ok eval.clause_max_dividend else ok max_div
                | .NewDebtIssuanceBar => ok max_div) ⦃ md1 =>
                md1.val = if isDividendGatingRemedy (clauses.val[idx.val]'hidx_lt).remedy then
                  min max_div.val eval.clause_max_dividend.val
                else max_div.val ⦄ := by
            rw [hkcr]
            cases hr : (clauses.val[idx.val]'hidx_lt).remedy <;>
              simp only [isDividendGatingRemedy, ↓reduceIte, Bool.false_eq_true]
            · by_cases hmlt : eval.clause_max_dividend < max_div
              · simp only [hmlt, ↓reduceIte, WP.spec_ok]
                have : eval.clause_max_dividend.val < max_div.val := by simpa [UScalar.lt_equiv] using hmlt
                exact (Nat.min_eq_right (Nat.le_of_lt this)).symm
              · simp only [hmlt, ↓reduceIte, WP.spec_ok]
                have : max_div.val ≤ eval.clause_max_dividend.val := by
                  by_contra hlt'
                  exact hmlt (by simpa [UScalar.lt_equiv] using
                    (show eval.clause_max_dividend.val < max_div.val by omega))
                exact (Nat.min_eq_left this).symm
            · by_cases hmlt : eval.clause_max_dividend < max_div
              · simp only [hmlt, ↓reduceIte, WP.spec_ok]
                have : eval.clause_max_dividend.val < max_div.val := by simpa [UScalar.lt_equiv] using hmlt
                exact (Nat.min_eq_right (Nat.le_of_lt this)).symm
              · simp only [hmlt, ↓reduceIte, WP.spec_ok]
                have : max_div.val ≤ eval.clause_max_dividend.val := by
                  by_contra hlt'
                  exact hmlt (by simpa [UScalar.lt_equiv] using
                    (show eval.clause_max_dividend.val < max_div.val by omega))
                exact (Nat.min_eq_left this).symm
            · simp only [WP.spec_ok]
          apply bind_wp hstep_md
          intro md1 hmd1
          have heval_upd : { eval with satisfied := b_flag } = eval := by
            cases eval; simp_all
          rw [heval_upd]
          apply bind_wp (alloc.vec.Vec.push_spec evals eval hvec_bound)
          intro evals1 hevals1
          apply bind_wp (Usize.add_spec (x := idx) (y := 1#usize) (by simpa using hidx_bound))
          intro idx1 hidx1
          simp only [WP.spec_ok]
          have hidx1_val : idx1.val = idx.val + 1 := by simpa using hidx1
          have hinv1 := covenant_loop_step_inv bs clauses.val evals evals1 breached br1
            div_blocked db1 eod eod1 new_debt nd1 max_div md1 idx.val hidx_lt hden_pos eval
            heval_at hinv hevals1 hbr1 hdb1 heod1 hnd1 hmd1
          rw [← hidx1_val] at hinv1
          exact ⟨hidx1_val, hinv1⟩
      obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
      dsimp only
      rw [hcf_eq]
      cases cf with
      | cont tup =>
        rcases tup with ⟨evals1, br1, db1, eod1, nd1, md1, idx1⟩
        rcases hcf_prop with ⟨hidx1_val, hinv1⟩
        exact ih bs clauses evals1 br1 db1 eod1 nd1 md1 idx1 (by omega) hpos hmax hcash hcl hinv1
      | done res =>
        simp only [WP.spec_ok]
        exact hcf_prop
    · have hidx_eq : idx.val = clauses.val.length := by
        have hle := hinv.idx_le
        have hge : clauses.val.length ≤ idx.val := by
          by_contra hlt'
          exact hlt (by simpa [UScalar.lt_equiv, Slice.len_val] using
            (show idx.val < clauses.val.length by omega))
        omega
      exact ih bs clauses evals breached div_blocked eod new_debt max_div idx
        (by omega) hpos hmax hcash hcl hinv

/-- **Multi-Clause Indenture Covenant Specification**:
    For any balance sheet and slice of clauses, whenever
    `evaluate_indenture_covenants` returns `.Ok audit`, every clause verdict,
    remedy flag, and `max_compliant_dividend` satisfies `CovenantAuditPost`.
    (`.Err _` outcomes are unconstrained.) -/
@[step]
theorem evaluate_indenture_covenants_spec
    (bs : KernelCovenantBalanceSheet) (clauses : Slice KernelCovenantClause) :
    evaluate_indenture_covenants bs clauses ⦃ res =>
      match res with
      | .Ok audit => CovenantAuditPost bs clauses.val audit
      | .Err _ => True ⦄ := by
  unfold evaluate_indenture_covenants
  apply bind_wp (core.slice.Slice.is_empty_spec clauses)
  intro b hb
  cases b with
  | true => simp only [↓reduceIte, WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < clauses.val.length := by
      have hne : clauses.val.length ≠ 0 := fun h0 => by
        have : false = true := hb.mpr (by simpa [Slice.len_val] using h0)
        cases this
      omega
    by_cases hgt : Slice.len clauses > MAX_COVENANT_CLAUSES
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
    · simp only [hgt, ↓reduceIte]
      have hmax : clauses.val.length ≤ MAX_COVENANT_CLAUSES.val := by
        by_contra h
        exact hgt (by simpa [GT.gt, UScalar.lt_equiv, Slice.len_val] using
          (show MAX_COVENANT_CLAUSES.val < clauses.val.length by omega))
      by_cases hcash_gt : bs.cash_assets > bs.current_assets
      · simp only [hcash_gt, ↓reduceIte, WP.spec_ok]
      · simp only [hcash_gt, ↓reduceIte]
        have hcash : bs.cash_assets.val ≤ bs.current_assets.val := by
          by_contra h
          exact hcash_gt (by simpa [GT.gt, UScalar.lt_equiv] using
            (show bs.current_assets.val < bs.cash_assets.val by omega))
        by_cases hcl_gt : bs.current_liabilities > bs.total_liabilities
        · simp only [hcl_gt, ↓reduceIte, WP.spec_ok]
        · simp only [hcl_gt, ↓reduceIte]
          have hcl : bs.current_liabilities.val ≤ bs.total_liabilities.val := by
            by_contra h
            exact hcl_gt (by simpa [GT.gt, UScalar.lt_equiv] using
              (show bs.total_liabilities.val < bs.current_liabilities.val by omega))
          have hinit : CovenantLoopInv bs clauses.val (alloc.vec.Vec.new _) 0#usize
              false false false bs.cash_assets 0 :=
            { idx_le := Nat.zero_le _
              len_eq := by simp
              breached_le := by simp
              breached_count_eq := by simp [breachedEvalCount]
              den_pos := fun _ hk => by omega
              eval_ok := fun _ hk => by omega
              div_blocked_iff := ⟨(fun h => by cases h), (fun ⟨_, hk, _⟩ => by omega)⟩
              eod_iff := ⟨(fun h => by cases h), (fun ⟨_, hk, _⟩ => by omega)⟩
              new_debt_iff := ⟨(fun h => by cases h), (fun ⟨_, hk, _⟩ => by omega)⟩
              max_div_le_cash := Nat.le_refl _
              max_div_le_gating := fun _ hk => by omega
              max_div_attained := Or.inl rfl }
          exact evaluate_indenture_covenants_loop_aux clauses.val.length bs clauses
            (alloc.vec.Vec.new _) 0#usize false false false bs.cash_assets 0#usize
            (by simp) hpos hmax hcash hcl hinit

/-- **Dividend Ceiling Soundness**:
    Whenever an indenture audit reports dividends are not blocked, paying any
    cash dividend `d ≤ audit.max_compliant_dividend` preserves compliance with
    every `DividendStopper` and `EventOfDefault` clause and never exceeds cash. -/
theorem covenant_dividend_ceiling_sound
    (bs : KernelCovenantBalanceSheet) (clauses : Slice KernelCovenantClause) :
    evaluate_indenture_covenants bs clauses ⦃ res =>
      match res with
      | .Ok audit =>
        audit.dividend_blocked = false →
        ∀ d : ℕ, d ≤ audit.max_compliant_dividend.val →
          d ≤ bs.cash_assets.val ∧
          ∀ k (hk : k < clauses.val.length),
            isDividendGatingRemedy (clauses.val[k]'hk).remedy = true →
            clauseSatisfiedAfterDividend bs (clauses.val[k]'hk) d
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok audit =>
    intro hunblocked d hd
    have hlen := hres.len_eq
    refine ⟨le_trans hd hres.max_div_le_cash, fun k hk hg => ?_⟩
    have hsat : clauseSatisfied bs (clauses.val[k]'hk) := by
      by_contra hns
      have := hres.div_blocked_iff.mpr ⟨k, hk, hg, hns⟩
      rw [hunblocked] at this
      cases this
    have hk_eval := hres.eval_ok k hk
    have hsat_b : (audit.clauses.val[k]'(by omega)).satisfied = true :=
      hk_eval.satisfied_iff.mpr hsat
    have hd_le_k : d ≤ (audit.clauses.val[k]'(by omega)).clause_max_dividend.val :=
      le_trans hd (hres.max_div_le_gating k hk hg)
    exact hk_eval.sat_sound hsat_b d hd_le_k

/-- **Dividend Ceiling Exact 1-Unit Sharpness**:
    Whenever dividends are not blocked and `max_compliant_dividend < cash_assets`,
    paying even one additional unit (`max_compliant_dividend + 1`) strictly
    violates at least one dividend-gating (`DividendStopper` or `EventOfDefault`)
    covenant clause. -/
theorem covenant_dividend_ceiling_sharp
    (bs : KernelCovenantBalanceSheet) (clauses : Slice KernelCovenantClause) :
    evaluate_indenture_covenants bs clauses ⦃ res =>
      match res with
      | .Ok audit =>
        audit.dividend_blocked = false →
        audit.max_compliant_dividend.val < bs.cash_assets.val →
        ∃ k, ∃ hk : k < clauses.val.length,
          isDividendGatingRemedy (clauses.val[k]'hk).remedy = true ∧
          ¬ clauseSatisfiedAfterDividend bs (clauses.val[k]'hk)
            (audit.max_compliant_dividend.val + 1)
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok audit =>
    intro hunblocked hlt_cash
    have hlen := hres.len_eq
    rcases hres.max_div_attained with heq_cash | ⟨k, hk, hg, hmd_eq⟩
    · omega
    · refine ⟨k, hk, hg, ?_⟩
      have hsat : clauseSatisfied bs (clauses.val[k]'hk) := by
        by_contra hns
        have := hres.div_blocked_iff.mpr ⟨k, hk, hg, hns⟩
        rw [hunblocked] at this
        cases this
      have hk_eval := hres.eval_ok k hk
      have hsat_b : (audit.clauses.val[k]'(by omega)).satisfied = true :=
        hk_eval.satisfied_iff.mpr hsat
      rw [hmd_eq]
      exact hk_eval.sat_sharp hsat_b (by omega)

/-- **Remedy Escalation Soundness**:
    An `EventOfDefault` breach always blocks dividends, any blocked dividend
    forces `max_compliant_dividend = 0`, and zero breached clauses holds iff
    every covenant clause is satisfied. -/
theorem covenant_remedy_escalation_sound
    (bs : KernelCovenantBalanceSheet) (clauses : Slice KernelCovenantClause) :
    evaluate_indenture_covenants bs clauses ⦃ res =>
      match res with
      | .Ok audit =>
        (audit.event_of_default = true → audit.dividend_blocked = true) ∧
        (audit.dividend_blocked = true → audit.max_compliant_dividend.val = 0) ∧
        (audit.breached_clause_count.val = 0 ↔
          ∀ k (hk : k < clauses.val.length), clauseSatisfied bs (clauses.val[k]'hk))
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok audit =>
    have hlen := hres.len_eq
    refine ⟨?_, ?_, hres.breached_zero⟩
    · intro heod
      obtain ⟨k, hk, hr, hns⟩ := hres.eod_iff.mp heod
      exact hres.div_blocked_iff.mpr ⟨k, hk, by simp [isDividendGatingRemedy, hr], hns⟩
    · intro hdb
      obtain ⟨k, hk, hg, hns⟩ := hres.div_blocked_iff.mp hdb
      have hk_eval := hres.eval_ok k hk
      have hsf : (audit.clauses.val[k]'(by omega)).satisfied = false := by
        cases hs : (audit.clauses.val[k]'(by omega)).satisfied
        · rfl
        · exact absurd (hk_eval.satisfied_iff.mp hs) hns
      have hcap0 := hk_eval.unsat_cap_zero hsf
      have hle := hres.max_div_le_gating k hk hg
      omega

/-- **Threshold Monotonicity**:
    Tightening a clause's minimum ratio (`c1.min_num / c1.min_den ≤ c2.min_num / c2.min_den`,
    same kind, positive denominators) never turns a breach into satisfaction and
    never increases `clause_max_dividend`. -/
theorem covenant_threshold_monotonicity
    (bs : KernelCovenantBalanceSheet)
    (c1 c2 : KernelCovenantClause)
    (hcash : bs.cash_assets.val ≤ bs.current_assets.val)
    (hkind : c1.kind = c2.kind)
    (_hd1 : 0 < c1.min_den.val) (hd2 : 0 < c2.min_den.val)
    (htight : c1.min_num.val * c2.min_den.val ≤ c2.min_num.val * c1.min_den.val) :
    (do
      let e1 ← evaluate_covenant_clause bs c1
      let e2 ← evaluate_covenant_clause bs c2
      ok (e1, e2)) ⦃ p =>
      (p.2.satisfied = true → p.1.satisfied = true) ∧
      p.2.clause_max_dividend.val ≤ p.1.clause_max_dividend.val ⦄ := by
  apply bind_wp (evaluate_covenant_clause_spec bs c1 hcash)
  intro e1 he1
  apply bind_wp (evaluate_covenant_clause_spec bs c2 hcash)
  intro e2 he2
  simp only [WP.spec_ok]
  have htight_after : ∀ d : ℕ,
      clauseSatisfiedAfterDividend bs c2 d → clauseSatisfiedAfterDividend bs c1 d := by
    intro d ⟨hd_cash, h2⟩
    refine ⟨hd_cash, ?_⟩
    cases hk : c1.kind <;> rw [hk] at hkind <;> simp only [← hkind] at h2
    · have hmul : bs.current_liabilities.val * c1.min_num.val * c2.min_den.val ≤
          (bs.current_assets.val - d) * c1.min_den.val * c2.min_den.val := by
        calc
          bs.current_liabilities.val * c1.min_num.val * c2.min_den.val
              = bs.current_liabilities.val * (c1.min_num.val * c2.min_den.val) := by ring
          _ ≤ bs.current_liabilities.val * (c2.min_num.val * c1.min_den.val) :=
              Nat.mul_le_mul_left _ htight
          _ = bs.current_liabilities.val * c2.min_num.val * c1.min_den.val := by ring
          _ ≤ (bs.current_assets.val - d) * c2.min_den.val * c1.min_den.val :=
              Nat.mul_le_mul_right _ h2
          _ = (bs.current_assets.val - d) * c1.min_den.val * c2.min_den.val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hd2
    · rcases h2 with ⟨hle, hrat⟩
      refine ⟨hle, ?_⟩
      have hmul : bs.funded_debt.val * c1.min_num.val * c2.min_den.val ≤
          (bs.current_assets.val - d - bs.current_liabilities.val) * c1.min_den.val * c2.min_den.val := by
        calc
          bs.funded_debt.val * c1.min_num.val * c2.min_den.val
              = bs.funded_debt.val * (c1.min_num.val * c2.min_den.val) := by ring
          _ ≤ bs.funded_debt.val * (c2.min_num.val * c1.min_den.val) :=
              Nat.mul_le_mul_left _ htight
          _ = bs.funded_debt.val * c2.min_num.val * c1.min_den.val := by ring
          _ ≤ (bs.current_assets.val - d - bs.current_liabilities.val) * c2.min_den.val * c1.min_den.val :=
              Nat.mul_le_mul_right _ hrat
          _ = (bs.current_assets.val - d - bs.current_liabilities.val) * c1.min_den.val * c2.min_den.val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hd2
    · have hmul : bs.total_liabilities.val * c1.min_num.val * c2.min_den.val ≤
          (bs.current_assets.val - d) * c1.min_den.val * c2.min_den.val := by
        calc
          bs.total_liabilities.val * c1.min_num.val * c2.min_den.val
              = bs.total_liabilities.val * (c1.min_num.val * c2.min_den.val) := by ring
          _ ≤ bs.total_liabilities.val * (c2.min_num.val * c1.min_den.val) :=
              Nat.mul_le_mul_left _ htight
          _ = bs.total_liabilities.val * c2.min_num.val * c1.min_den.val := by ring
          _ ≤ (bs.current_assets.val - d) * c2.min_den.val * c1.min_den.val :=
              Nat.mul_le_mul_right _ h2
          _ = (bs.current_assets.val - d) * c1.min_den.val * c2.min_den.val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hd2
    · rcases h2 with ⟨hnn, hrat⟩
      refine ⟨hnn, ?_⟩
      have hd2_z : (0 : ℤ) < (c2.min_den.val : ℤ) := by exact_mod_cast hd2
      have htight_z : (c1.min_num.val : ℤ) * (c2.min_den.val : ℤ) ≤
          (c2.min_num.val : ℤ) * (c1.min_den.val : ℤ) := by exact_mod_cast htight
      have hmul : (bs.total_interest_charges.val * c1.min_num.val : ℤ) * (c2.min_den.val : ℤ) ≤
          bs.earnings_before_charges.val * (c1.min_den.val : ℤ) * (c2.min_den.val : ℤ) := by
        have hti_nn : (0 : ℤ) ≤ (bs.total_interest_charges.val : ℤ) := Nat.cast_nonneg _
        have hd1_nn : (0 : ℤ) ≤ (c1.min_den.val : ℤ) := Nat.cast_nonneg _
        calc
          (bs.total_interest_charges.val * c1.min_num.val : ℤ) * (c2.min_den.val : ℤ)
              = (bs.total_interest_charges.val : ℤ) * ((c1.min_num.val : ℤ) * (c2.min_den.val : ℤ)) := by ring
          _ ≤ (bs.total_interest_charges.val : ℤ) * ((c2.min_num.val : ℤ) * (c1.min_den.val : ℤ)) :=
              mul_le_mul_of_nonneg_left htight_z hti_nn
          _ = (bs.total_interest_charges.val * c2.min_num.val : ℤ) * (c1.min_den.val : ℤ) := by ring
          _ ≤ (bs.earnings_before_charges.val * (c2.min_den.val : ℤ)) * (c1.min_den.val : ℤ) :=
              mul_le_mul_of_nonneg_right hrat hd1_nn
          _ = bs.earnings_before_charges.val * (c1.min_den.val : ℤ) * (c2.min_den.val : ℤ) := by ring
      exact le_of_mul_le_mul_right hmul hd2_z
  have hsat_imp : e2.satisfied = true → e1.satisfied = true := by
    intro hs2
    have h2_0 : clauseSatisfiedAfterDividend bs c2 0 := he2.sat_sound hs2 0 (Nat.zero_le _)
    have h1_0 := htight_after 0 h2_0
    apply he1.satisfied_iff.mpr
    rcases h1_0 with ⟨_, hbody⟩
    cases hk : c1.kind <;> simp only [clauseSatisfied, hk] at hbody ⊢
    · simpa using hbody
    · simpa using hbody
    · simpa using hbody
    · exact hbody
  refine ⟨hsat_imp, ?_⟩
  cases hs2 : e2.satisfied
  · rw [he2.unsat_cap_zero hs2]; exact Nat.zero_le _
  · have hs1 : e1.satisfied = true := hsat_imp hs2
    by_contra hgt
    have hlt1 : e1.clause_max_dividend.val < bs.cash_assets.val := by
      have := he2.cap_le_cash; omega
    have hle2 : e1.clause_max_dividend.val + 1 ≤ e2.clause_max_dividend.val := by omega
    have h2_ok : clauseSatisfiedAfterDividend bs c2 (e1.clause_max_dividend.val + 1) :=
      he2.sat_sound hs2 _ hle2
    have h1_ok := htight_after _ h2_ok
    exact he1.sat_sharp hs1 hlt1 h1_ok

end SecurityAnalysis
