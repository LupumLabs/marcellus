import Max.Arithmetic.FiniteProbeRecovery

/-! # Finite causal scalar recovery with bounded raw error

The query type contains the legal reads of a single experiment. Each query has
an epoch. A policy may stop without reading, or spend one read and choose its
continuation from the actual raw response. A run uses one state throughout and
allows each raw error to vary independently within the prescribed interval.
-/

namespace Max.FiniteCausalProbeRecovery

set_option autoImplicit false

/-- A deterministic policy with a remaining read budget and a minimum epoch.
The continuation can remember the earlier raw history through its closure. -/
inductive Policy {Query : Type*} (epoch : Query → ℕ) : ℕ → ℕ → Type _
  | stop {budget earliest : ℕ} (estimate : ℝ) : Policy epoch budget earliest
  | ask {budget earliest : ℕ} (q : Query) (legal : earliest ≤ epoch q)
      (next : ℝ → Policy epoch budget (epoch q)) : Policy epoch (budget + 1) earliest

abbrev Transcript (Query : Type*) := List (Query × ℝ)

variable {Query State : Type*} {epoch : Query → ℕ} {budget earliest : ℕ}
variable {predict : Query → State → ℝ} {target : State → ℝ} {ε r : ℝ}

/-- The ordered raw record and terminal estimate prescribed by the policy. -/
inductive Follows : {budget earliest : ℕ} → Policy epoch budget earliest →
    Transcript Query → ℝ → Prop
  | stop {budget earliest : ℕ} (estimate : ℝ) :
      Follows (Policy.stop (epoch := epoch) (budget := budget) (earliest := earliest) estimate)
        [] estimate
  | ask {budget earliest : ℕ} {q : Query} {legal : earliest ≤ epoch q}
      {next : ℝ → Policy epoch budget (epoch q)} {y : ℝ}
      {rest : Transcript Query} {estimate : ℝ} (tail : Follows (next y) rest estimate) :
      Follows (Policy.ask q legal next) ((q, y) :: rest) estimate

theorem follows_length_le {policy : Policy epoch budget earliest} {log : Transcript Query}
    {estimate : ℝ} (follows : Follows policy log estimate) : log.length ≤ budget := by
  induction follows with
  | stop => exact Nat.zero_le _
  | ask _ ih => exact Nat.succ_le_succ ih

/-- Every recorded read must fit the same state. The error allowance applies
separately to every occurrence, including repetitions of a query. -/
def Run (predict : Query → State → ℝ) (ε : ℝ) (state : State)
    (policy : Policy epoch budget earliest) (log : Transcript Query) (estimate : ℝ) : Prop :=
  Follows policy log estimate ∧ ∀ read ∈ log, |read.2 - predict read.1 state| ≤ ε

/-- A run has exactly the raw product-box semantics of finite recovery. -/
theorem run_iff_follows_and_errorBox {state : State} {policy : Policy epoch budget earliest}
    {log : Transcript Query} {estimate : ℝ} :
    Run predict ε state policy log estimate ↔
      Follows policy log estimate ∧
        (fun i : Fin log.length => (log.get i).2 - predict (log.get i).1 state) ∈
          FiniteProbeRecovery.errorBox (fun _ => ε) := by
  rw [Run, FiniteProbeRecovery.mem_errorBox]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro fits i
    exact fits _ (List.get_mem log i)
  · intro fits read mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact fits ⟨i, hi⟩

@[simp] theorem run_stop_iff {state : State} {log : Transcript Query} {value estimate : ℝ} :
    Run predict ε state (Policy.stop (epoch := epoch) (budget := budget)
      (earliest := earliest) value) log estimate ↔ log = [] ∧ estimate = value := by
  constructor
  · rintro ⟨follows, _⟩
    cases follows
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨.stop _, by simp⟩

theorem run_ask_iff {state : State} {q : Query} {legal : earliest ≤ epoch q}
    {next : ℝ → Policy epoch budget (epoch q)} {log : Transcript Query} {estimate : ℝ} :
    Run predict ε state (Policy.ask q legal next) log estimate ↔
      ∃ y rest, log = (q, y) :: rest ∧ |y - predict q state| ≤ ε ∧
        Run predict ε state (next y) rest estimate := by
  constructor
  · rintro ⟨follows, fits⟩
    cases follows with
    | ask tail =>
      exact ⟨_, _, rfl, fits _ (List.mem_cons_self ..), tail,
        fun read mem => fits read (List.mem_cons_of_mem _ mem)⟩
  · rintro ⟨y, rest, rfl, first, tail, fits⟩
    refine ⟨.ask tail, ?_⟩
    intro read mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · exact fits read mem

/-- A radius bounds the absolute loss on every feasible terminal run. -/
def riskLe (predict : Query → State → ℝ) (target : State → ℝ) (ε : ℝ)
    (policy : Policy epoch budget earliest) (r : ℝ) : Prop :=
  ∀ state log estimate, Run predict ε state policy log estimate → |estimate - target state| ≤ r

theorem riskLe_ask_iff {q : Query} {legal : earliest ≤ epoch q}
    {next : ℝ → Policy epoch budget (epoch q)} :
    riskLe predict target ε (Policy.ask q legal next) r ↔
      ∀ y state, |y - predict q state| ≤ ε →
        ∀ rest estimate, Run predict ε state (next y) rest estimate →
          |estimate - target state| ≤ r := by
  constructor
  · intro risk y state fits rest estimate tail
    exact risk state ((q, y) :: rest) estimate (run_ask_iff.mpr ⟨y, rest, rfl, fits, tail⟩)
  · intro risk state log estimate run
    obtain ⟨y, rest, rfl, fits, tail⟩ := run_ask_iff.mp run
    exact risk y state fits rest estimate tail

private theorem midpoint_bounds {a b : ℝ} (gap : |a - b| ≤ 2 * ε) :
    |(a + b) / 2 - a| ≤ ε ∧ |(a + b) / 2 - b| ≤ ε := by
  obtain ⟨lower, upper⟩ := abs_le.mp gap
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem gap_le_twice_of_common_response {a b y : ℝ}
    (first : |y - a| ≤ ε) (second : |y - b| ≤ ε) : |a - b| ≤ 2 * ε := by
  obtain ⟨firstLower, firstUpper⟩ := abs_le.mp first
  obtain ⟨secondLower, secondUpper⟩ := abs_le.mp second
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Answer every selected query by the midpoint of the two predictions.
Both fixed states then admit the same policy run, including the stop decision. -/
theorem common_run_of_indistinguishable (policy : Policy epoch budget earliest)
    {hi lo : State} (overlap : ∀ q, |predict q hi - predict q lo| ≤ 2 * ε) :
    ∃ log estimate, Run predict ε hi policy log estimate ∧
      Run predict ε lo policy log estimate := by
  induction policy with
  | stop value => exact ⟨[], value, by simp, by simp⟩
  | ask q _ _ ih =>
    let y := (predict q hi + predict q lo) / 2
    obtain ⟨rest, estimate, high, low⟩ := ih y
    obtain ⟨hHi, hLo⟩ := midpoint_bounds (overlap q)
    exact ⟨(q, y) :: rest, estimate,
      run_ask_iff.mpr ⟨y, rest, rfl, hHi, high⟩,
      run_ask_iff.mpr ⟨y, rest, rfl, hLo, low⟩⟩

/-- A common pair over the complete query family lower-bounds every finite
deterministic causal policy, at any starting epoch. -/
theorem gap_le_risk_of_indistinguishable {hi lo : State}
    (overlap : ∀ q, |predict q hi - predict q lo| ≤ 2 * ε)
    {policy : Policy epoch budget earliest} (risk : riskLe predict target ε policy r) :
    |target hi - target lo| / 2 ≤ r := by
  obtain ⟨log, estimate, high, low⟩ := common_run_of_indistinguishable policy overlap
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm r 2]
  exact gap_le_twice_of_common_response (risk hi log estimate high) (risk lo log estimate low)

/-- Read one fixed query and estimate from its raw scalar. -/
def Policy.fixedOne (q : Query) (legal : earliest ≤ epoch q) (estimate : ℝ → ℝ) :
    Policy epoch (budget + 1) earliest :=
  .ask q legal fun y => .stop (estimate y)

/-- Read two fixed, chronologically ordered queries. Each raw scalar consumes
one budget slot even when the estimator only uses their mean. -/
def Policy.fixedTwo (q₁ q₂ : Query) (first : earliest ≤ epoch q₁) (ordered : epoch q₁ ≤ epoch q₂)
    (estimate : ℝ → ℝ → ℝ) : Policy epoch (budget + 2) earliest :=
  .ask q₁ first fun y₁ => fixedOne q₂ ordered (estimate y₁)

@[simp] theorem riskLe_stop_iff {estimate : ℝ} :
    riskLe predict target ε (Policy.stop (epoch := epoch) (budget := budget)
      (earliest := earliest) estimate) r ↔ ∀ state, |estimate - target state| ≤ r := by
  constructor
  · intro risk state
    exact risk state [] estimate (by simp)
  · intro risk state _ _ run
    obtain ⟨rfl, rfl⟩ := run_stop_iff.mp run
    exact risk state

theorem riskLe_fixedOne_iff {q : Query} {legal : earliest ≤ epoch q} {estimate : ℝ → ℝ} :
    riskLe predict target ε (Policy.fixedOne (budget := budget) q legal estimate) r ↔
      ∀ state y, |y - predict q state| ≤ ε → |estimate y - target state| ≤ r := by
  constructor
  · intro risk state y fits
    exact risk state [(q, y)] (estimate y) (run_ask_iff.mpr ⟨y, [], rfl, fits, by simp⟩)
  · intro risk state _ _ run
    obtain ⟨y, _, rfl, fits, tail⟩ := run_ask_iff.mp run
    obtain ⟨rfl, rfl⟩ := run_stop_iff.mp tail
    exact risk state y fits

theorem riskLe_fixedTwo_iff {q₁ q₂ : Query} {first : earliest ≤ epoch q₁}
    {ordered : epoch q₁ ≤ epoch q₂} {estimate : ℝ → ℝ → ℝ} :
    riskLe predict target ε (Policy.fixedTwo (budget := budget) q₁ q₂ first ordered estimate) r ↔
      ∀ state y₁ y₂, |y₁ - predict q₁ state| ≤ ε → |y₂ - predict q₂ state| ≤ ε →
        |estimate y₁ y₂ - target state| ≤ r := by
  constructor
  · intro risk state y₁ y₂ firstFits secondFits
    have secondRun : Run predict ε state (Policy.fixedOne (budget := budget) q₂ ordered (estimate y₁))
        [(q₂, y₂)] (estimate y₁ y₂) :=
      run_ask_iff.mpr ⟨y₂, [], rfl, secondFits, by simp⟩
    exact risk state [(q₁, y₁), (q₂, y₂)] (estimate y₁ y₂)
      (run_ask_iff.mpr ⟨y₁, [(q₂, y₂)], rfl, firstFits, secondRun⟩)
  · intro risk state _ _ run
    obtain ⟨y₁, _, rfl, firstFits, tail⟩ := run_ask_iff.mp run
    obtain ⟨y₂, _, rfl, secondFits, terminal⟩ := run_ask_iff.mp tail
    obtain ⟨rfl, rfl⟩ := run_stop_iff.mp terminal
    exact risk state y₁ y₂ firstFits secondFits

private theorem exists_fiber_center {outcomes : Set ℝ}
    (gap : ∀ a ∈ outcomes, ∀ b ∈ outcomes, |a - b| ≤ 2 * r) :
    ∃ estimate, ∀ a ∈ outcomes, |estimate - a| ≤ r := by
  by_cases nonempty : outcomes.Nonempty
  · obtain ⟨base, inFiber⟩ := nonempty
    have above : BddAbove outcomes :=
      ⟨base + 2 * r, fun a ha => by linarith [le_of_abs_le (gap a ha base inFiber)]⟩
    refine ⟨sSup outcomes - r, fun a ha => abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [le_csSup above ha]
    · have upper : sSup outcomes ≤ a + 2 * r :=
        csSup_le ⟨a, ha⟩ fun b hb => by linarith [le_of_abs_le (gap b hb a ha)]
      linarith
  · exact ⟨0, fun a ha => (nonempty ⟨a, ha⟩).elim⟩

/-- After a prescribed first query, each attainable raw response may select
its own legal second query. The pair bound keeps both states compatible with
that same first response. A branch that stops early can repeat the first query
and ignore its second answer. -/
theorem exists_two_read_policy_iff {q₁ : Query} (legal : earliest ≤ epoch q₁) :
    (∃ next : ℝ → Policy epoch 1 (epoch q₁),
      riskLe predict target ε (Policy.ask q₁ legal next) r) ↔
    ∀ y₁, (∃ state, |y₁ - predict q₁ state| ≤ ε) →
      ∃ q₂ : Query, epoch q₁ ≤ epoch q₂ ∧
        ∀ hi lo, |y₁ - predict q₁ hi| ≤ ε → |y₁ - predict q₁ lo| ≤ ε →
          |predict q₂ hi - predict q₂ lo| ≤ 2 * ε → |target hi - target lo| ≤ 2 * r := by
  constructor
  · rintro ⟨next, risk⟩ y₁ _
    have bound := (riskLe_ask_iff.mp risk) y₁
    cases branch : next y₁ with
    | stop estimate =>
      refine ⟨q₁, le_rfl, fun hi lo hiFirst loFirst _ => ?_⟩
      exact gap_le_twice_of_common_response
        (bound hi hiFirst [] estimate (by simp [branch]))
        (bound lo loFirst [] estimate (by simp [branch]))
    | ask q₂ ordered finish =>
      refine ⟨q₂, ordered, fun hi lo hiFirst loFirst overlap => ?_⟩
      let y₂ := (predict q₂ hi + predict q₂ lo) / 2
      obtain ⟨hiSecond, loSecond⟩ := midpoint_bounds overlap
      cases terminal : finish y₂ with
      | stop estimate =>
        have branchRun (state : State) (fits : |y₂ - predict q₂ state| ≤ ε) :
            Run predict ε state (next y₁) [(q₂, y₂)] estimate := by
          rw [branch]
          exact run_ask_iff.mpr ⟨y₂, [], rfl, fits, by simp [terminal]⟩
        exact gap_le_twice_of_common_response
          (bound hi hiFirst _ _ (branchRun hi hiSecond))
          (bound lo loFirst _ _ (branchRun lo loSecond))
  · intro canContinue
    classical
    have chooseQuery (y₁ : ℝ) : ∃ q₂ : Query, epoch q₁ ≤ epoch q₂ ∧
        ∀ hi lo, |y₁ - predict q₁ hi| ≤ ε → |y₁ - predict q₁ lo| ≤ ε →
          |predict q₂ hi - predict q₂ lo| ≤ 2 * ε → |target hi - target lo| ≤ 2 * r := by
      by_cases feasible : ∃ state, |y₁ - predict q₁ state| ≤ ε
      · exact canContinue y₁ feasible
      · exact ⟨q₁, le_rfl, fun hi _ hiFirst _ _ => (feasible ⟨hi, hiFirst⟩).elim⟩
    choose q₂ ordered gap using chooseQuery
    have chooseEstimate (y₁ y₂ : ℝ) : ∃ estimate, ∀ state,
        |y₁ - predict q₁ state| ≤ ε → |y₂ - predict (q₂ y₁) state| ≤ ε →
          |estimate - target state| ≤ r := by
      let outcomes : Set ℝ := {a | ∃ state, |y₁ - predict q₁ state| ≤ ε ∧
        |y₂ - predict (q₂ y₁) state| ≤ ε ∧ target state = a}
      have fiberGap : ∀ a ∈ outcomes, ∀ b ∈ outcomes, |a - b| ≤ 2 * r := by
        rintro _ ⟨hi, hiFirst, hiSecond, rfl⟩ _ ⟨lo, loFirst, loSecond, rfl⟩
        exact gap y₁ hi lo hiFirst loFirst (gap_le_twice_of_common_response hiSecond loSecond)
      obtain ⟨estimate, covers⟩ := exists_fiber_center fiberGap
      exact ⟨estimate, fun state firstFits secondFits => covers _ ⟨state, firstFits, secondFits, rfl⟩⟩
    choose estimate covers using chooseEstimate
    refine ⟨fun y₁ => Policy.fixedOne (q₂ y₁) (ordered y₁) (estimate y₁), riskLe_ask_iff.mpr ?_⟩
    intro y₁ state firstFits _ _ run
    obtain ⟨y₂, _, rfl, secondFits, tail⟩ := run_ask_iff.mp run
    obtain ⟨rfl, rfl⟩ := run_stop_iff.mp tail
    exact covers y₁ y₂ state firstFits secondFits

end Max.FiniteCausalProbeRecovery
