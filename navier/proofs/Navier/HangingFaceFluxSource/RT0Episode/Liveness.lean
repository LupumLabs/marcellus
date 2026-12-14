import Navier.HangingFaceFluxSource.RT0Episode.Run

/-! Free returns, spent ledgers, and endless sequences of returns of the native episode API.

As in `Run`, `Next` models one `ok` return of a public call on an owner, and a sequence of
`Next` returns models a caller that keeps each returned owner. A return is free when its `cost`
is zero. `Next.free_iff`: the free returns are the guard checks, accepted or refused, and the
step, close and reopen refusals with reason `WorkExhausted`. Step, close and reopen refuse with
`WorkExhausted` exactly when the owner has no remaining work, and then return that owner
(`step_exhausted_iff`, `close_exhausted_iff`, `reopen_exhausted_iff`). On a counted cut the
remaining work is zero exactly when `paid` is the origin's work limit (`Counted.spent_iff`).

With no remaining work each `Next` return is free, keeps `released`, and returns the same owner
up to the guard of a live owner (`Next.spent`, `Step.spent_run`). A reachable live owner with no
remaining work therefore stays in its window along every sequence of `Step`s, and a step on it
refuses (`Reach.spent_live`). A `Next` return from a live owner leaves its window only by a fire
(`Next.live_exit`).

Along an endless sequence of `Next` returns after a counted cut, the costs of the first `N`
returns sum to at most the remaining work at the cut, so at most that many of them are paid
(`Counted.sum_costs`, `Counted.paid_returns_le`). All but finitely many returns are free
(`Counted.eventually_free`), and the pair is eventually constant
(`Counted.eventually_constant`), since a free return keeps the pair or lowers the guard width of
a live owner. -/

open Aeneas Aeneas.Std Result WP
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

set_option autoImplicit false

/-! Free returns. -/

/-- A `Next` return of cost zero, by the call it returns from: a guard check, accepted or
refused, or a step, close or reopen refused with `WorkExhausted`. -/
inductive FreeReturn : ℕ × Phase → ℕ × Phase → Prop
  | narrowed {released : ℕ} {input : episode.Rt0EpisodeInput} {live next : episode.Rt0Episode}
      {evidence : episode.Rt0GuardEvidence}
      (returned : episode.narrow_rt0_guard live evidence = ok (.Ok (), next)) :
      FreeReturn (released, .live input live) (released, .live input next)
  | narrowRefused {released : ℕ} {input : episode.Rt0EpisodeInput}
      {live next : episode.Rt0Episode} {evidence : episode.Rt0GuardEvidence}
      {reason : episode.Rt0GuardRefusal}
      (returned : episode.narrow_rt0_guard live evidence = ok (.Err reason, next)) :
      FreeReturn (released, .live input live) (released, .live input next)
  | stepExhausted {released : ℕ} {input : episode.Rt0EpisodeInput}
      {live restart : episode.Rt0Episode}
      (returned : episode.step_rt0_episode live = ok (.Refused restart .WorkExhausted)) :
      FreeReturn (released, .live input live) (released, .live input restart)
  | closeExhausted {released : ℕ} {input : episode.Rt0EpisodeInput}
      {event refused : episode.Rt0Event}
      (returned : episode.close_rt0_event event = ok (.Err ⟨refused, .WorkExhausted⟩)) :
      FreeReturn (released, .fired input event) (released, .fired input refused)
  | reopenExhausted {released : ℕ} {closed refused : episode.Rt0Closed}
      {window : episode.Rt0Window}
      (returned : episode.reopen_rt0_episode closed window =
        ok (.Err ⟨refused, .WorkExhausted⟩)) :
      FreeReturn (released, .closed closed) (released, .closed refused)

private theorem free_of_cost {before after : ℕ × Phase} {cost : ℕ}
    (step : Next before cost after) (free : cost = 0) : FreeReturn before after := by
  cases step with
  | advance _ => exact absurd free one_ne_zero
  | @stepRefused _ _ _ _ reason returned =>
    cases reason with
    | WorkExhausted => exact .stepExhausted returned
    | _ => exact absurd free one_ne_zero
  | narrowed returned => exact .narrowed returned
  | narrowRefused returned => exact .narrowRefused returned
  | fire _ => exact absurd free one_ne_zero
  | @closeRefused _ _ _ refusal returned =>
    obtain ⟨refused, reason⟩ := refusal
    cases reason with
    | WorkExhausted => exact .closeExhausted returned
    | AmountRange => exact absurd free one_ne_zero
  | close _ => exact absurd free one_ne_zero
  | @reopenRefused _ _ _ refusal returned =>
    obtain ⟨refused, reason⟩ := refusal
    cases reason with
    | WorkExhausted => exact .reopenExhausted returned
    | _ => exact absurd free one_ne_zero
  | reopen _ => exact absurd free one_ne_zero

/-- A `Next` return costs nothing exactly when it is a `FreeReturn`. -/
theorem Next.free_iff {before after : ℕ × Phase} :
    Next before 0 after ↔ FreeReturn before after := by
  constructor
  · intro step
    exact free_of_cost step rfl
  · intro free
    cases free with
    | narrowed returned => exact .narrowed returned
    | narrowRefused returned => exact .narrowRefused returned
    | stepExhausted returned => exact .stepRefused returned
    | closeExhausted returned => exact .closeRefused returned
    | reopenExhausted returned => exact .reopenRefused returned

/-! Refusals for exhausted work. -/

/-- Without remaining work the step returns the very owner it received. -/
theorem step_without_credit {live : episode.Rt0Episode}
    (empty : live.state.work.remaining = 0#u16) :
    episode.step_rt0_episode live = ok (.Refused live .WorkExhausted) := by
  simp only [episode.step_rt0_episode, if_pos empty]

/-- With remaining work the step does not return a `WorkExhausted` refusal. -/
private theorem step_with_credit {live restart : episode.Rt0Episode}
    (credit : ¬ live.state.work.remaining = 0#u16)
    (returned : episode.step_rt0_episode live = ok (.Refused restart .WorkExhausted)) : False := by
  have enough : 0 < live.state.work.remaining.val := by scalar_tac
  obtain ⟨rest, paid, _⟩ := spec_imp_exists
    (U16.sub_spec (x := live.state.work.remaining) (y := 1#u16) (by scalar_tac))
  obtain ⟨moved, transported, _⟩ := spec_imp_exists
    (transport_spec live.state.cut.amounts live.state.repair.request.candidate)
  simp only [episode.step_rt0_episode, if_neg credit, paid, bind_tc_ok,
    leaf.CertifiedRt0Repair.impl.request, transported] at returned
  cases moved with
  | none => simp at returned
  | some amounts =>
    obtain ⟨product, hProduct, _⟩ := spec_imp_exists
      (threshold_product_spec amounts.lower_left live.state.threshold.denominator)
    simp only [hProduct, bind_tc_ok, lift] at returned
    split at returned
    · cases tick : live.state.cut.tick + 1#u32 <;> simp [tick] at returned
    · split at returned
      · simp at returned
      · cases tick : live.state.cut.tick + 1#u32 <;> simp [tick] at returned

/-- The step refuses with `WorkExhausted` exactly when the owner has no remaining work, and
then returns that owner. No bound on the clock is assumed. -/
theorem step_exhausted_iff {live restart : episode.Rt0Episode} :
    episode.step_rt0_episode live = ok (.Refused restart .WorkExhausted) ↔
      live.state.work.remaining = 0#u16 ∧ restart = live := by
  constructor
  · intro returned
    by_cases empty : live.state.work.remaining = 0#u16
    · rw [step_without_credit empty] at returned
      cases returned
      exact ⟨empty, rfl⟩
    · exact (step_with_credit empty returned).elim
  · rintro ⟨empty, rfl⟩
    exact step_without_credit empty

/-- The close refuses with `WorkExhausted` exactly when the event has no remaining work, and
then returns that event. -/
theorem close_exhausted_iff {event refused : episode.Rt0Event} :
    episode.close_rt0_event event = ok (.Err ⟨refused, .WorkExhausted⟩) ↔
      event.state.work.remaining = 0#u16 ∧ refused = event := by
  constructor
  · intro returned
    cases close_sound returned with
    | exhausted empty => exact ⟨empty, rfl⟩
  · rintro ⟨empty, rfl⟩
    exact close_without_credit empty

/-- The reopen refuses with `WorkExhausted`, for any window, exactly when the closed cut has no
remaining work, and then returns that closed cut. -/
theorem reopen_exhausted_iff {closed refused : episode.Rt0Closed} {window : episode.Rt0Window} :
    episode.reopen_rt0_episode closed window = ok (.Err ⟨refused, .WorkExhausted⟩) ↔
      closed.work.remaining = 0#u16 ∧ refused = closed := by
  constructor
  · intro returned
    have cause : OpenCause (reopenInput closed window) closed.tick closed.work .WorkExhausted :=
      (reopen_refused returned).2.2.2
    have empty : closed.work.remaining = 0#u16 := by
      cases cause with
      | exhausted empty => exact UScalar.eq_of_val_eq empty
      | cut _ _ failed => cases failed
      | geometry _ _ _ failed => cases failed
    rw [reopen_without_credit empty] at returned
    cases returned
    exact ⟨empty, rfl⟩
  · rintro ⟨empty, rfl⟩
    exact reopen_without_credit empty

/-- On a counted cut the remaining work is zero exactly when `paid` is the origin's work
limit. -/
theorem Counted.spent_iff {origin : episode.Rt0EpisodeInput} {paid released : ℕ}
    {phase : Phase} (counted : Counted origin paid released phase) :
    phase.work.remaining = 0#u16 ↔ paid = origin.work_limit.val := by
  have ledger := counted.ledger.2
  constructor
  · intro empty
    rw [empty] at ledger
    exact ledger
  · intro spent
    exact UScalar.eq_of_val_eq (by change _ = 0; omega)

/-! Spent ledgers. -/

/-- The second phase is the first, except that a live owner may carry another guard. -/
def Phase.UpToGuard : Phase → Phase → Prop
  | .live input owner, after => ∃ guard : episode.Rt0Guard,
      after = .live input ⟨{ owner.state with guard }⟩
  | .fired input event, after => after = .fired input event
  | .closed cut, after => after = .closed cut

/-- Each phase is itself up to a live guard. -/
theorem Phase.UpToGuard.refl : ∀ phase : Phase, phase.UpToGuard phase
  | .live _ owner => ⟨owner.state.guard, rfl⟩
  | .fired _ _ => rfl
  | .closed _ => rfl

/-- Equality up to a live guard composes. -/
theorem Phase.UpToGuard.trans {first second third : Phase} (one : first.UpToGuard second)
    (two : second.UpToGuard third) : first.UpToGuard third := by
  cases first with
  | live _ _ =>
    obtain ⟨_, rfl⟩ := one
    obtain ⟨guard, rfl⟩ := two
    exact ⟨guard, rfl⟩
  | fired _ _ =>
    change second = _ at one
    subst one
    exact two
  | closed _ =>
    change second = _ at one
    subst one
    exact two

/-- Owners equal up to a live guard carry the same work ledger. -/
theorem Phase.UpToGuard.work {before after : Phase} (kept : before.UpToGuard after) :
    after.work = before.work := by
  cases before with
  | live _ _ =>
    obtain ⟨_, rfl⟩ := kept
    rfl
  | fired _ _ =>
    change after = _ at kept
    rw [kept]
  | closed _ =>
    change after = _ at kept
    rw [kept]

/-- With no remaining work, each `Next` return costs nothing, keeps `released`, and returns the
same owner up to the guard of a live owner. -/
theorem Next.spent {before after : ℕ × Phase} {cost : ℕ}
    (empty : before.2.work.remaining = 0#u16) (step : Next before cost after) :
    cost = 0 ∧ after.1 = before.1 ∧ before.2.UpToGuard after.2 := by
  cases step with
  | advance returned =>
    rw [step_without_credit empty] at returned
    cases returned
  | stepRefused returned =>
    rw [step_without_credit empty] at returned
    cases returned
    exact ⟨rfl, rfl, Phase.UpToGuard.refl _⟩
  | narrowed returned =>
    obtain ⟨_, _, _, _, rfl⟩ := narrow_guard_accepts_iff.mp returned
    exact ⟨rfl, rfl, _, rfl⟩
  | narrowRefused returned =>
    rw [narrow_refused_owner returned]
    exact ⟨rfl, rfl, Phase.UpToGuard.refl _⟩
  | fire returned =>
    rw [step_without_credit empty] at returned
    cases returned
  | closeRefused returned =>
    rw [close_without_credit empty] at returned
    cases returned
    exact ⟨rfl, rfl, Phase.UpToGuard.refl _⟩
  | close returned =>
    rw [close_without_credit empty] at returned
    cases returned
  | reopenRefused returned =>
    rw [reopen_without_credit empty] at returned
    cases returned
    exact ⟨rfl, rfl, Phase.UpToGuard.refl _⟩
  | reopen returned =>
    rw [reopen_without_credit empty] at returned
    cases returned

/-- From a pair whose owner has no remaining work, each sequence of `Step`s keeps `released`
and ends at the same owner up to the guard of a live owner. -/
theorem Step.spent_run {before after : ℕ × Phase} (empty : before.2.work.remaining = 0#u16)
    (run : Relation.ReflTransGen Step before after) :
    after.1 = before.1 ∧ before.2.UpToGuard after.2 := by
  induction run with
  | refl => exact ⟨rfl, Phase.UpToGuard.refl _⟩
  | tail _ step ih =>
    obtain ⟨_, step⟩ := step
    obtain ⟨released, kept⟩ := ih
    have spent : _ = 0#u16 := (congrArg episode.Rt0Work.remaining kept.work).trans empty
    obtain ⟨_, released', kept'⟩ := Next.spent spent step
    exact ⟨released'.trans released, kept.trans kept'⟩

/-- A `Next` return from a live owner stays in its window, with the same `released`, unless it
is a fire. -/
theorem Next.live_exit {released cost : ℕ} {input : episode.Rt0EpisodeInput}
    {live : episode.Rt0Episode} {after : ℕ × Phase}
    (step : Next (released, .live input live) cost after) :
    (∃ next, after = (released, .live input next)) ∨
      ∃ event, episode.step_rt0_episode live = ok (.Fired event) ∧
        after = (released, .fired input event) := by
  cases step with
  | advance _ => exact .inl ⟨_, rfl⟩
  | stepRefused _ => exact .inl ⟨_, rfl⟩
  | narrowed _ => exact .inl ⟨_, rfl⟩
  | narrowRefused _ => exact .inl ⟨_, rfl⟩
  | fire returned => exact .inr ⟨_, returned, rfl⟩

/-- A reachable live owner with no remaining work stays in its window. Each sequence of
`Step`s from it ends at a reachable live owner of the same window input, with the same
`released`, that differs from it at most in its guard, and a step on that owner refuses with
`WorkExhausted` and returns it. Applied to each prefix of a sequence, this excludes a fire, and
hence a close and a reopen, anywhere in it. -/
theorem Reach.spent_live {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode} {after : ℕ × Phase}
    (reach : Reach origin released (.live input live))
    (empty : live.state.work.remaining = 0#u16)
    (run : Relation.ReflTransGen Step (released, .live input live) after) :
    ∃ guard : episode.Rt0Guard, after = (released, .live input ⟨{ live.state with guard }⟩) ∧
      Reach origin released after.2 ∧
      episode.step_rt0_episode ⟨{ live.state with guard }⟩ =
        ok (.Refused ⟨{ live.state with guard }⟩ .WorkExhausted) := by
  obtain ⟨same, guard, phase⟩ :=
    Step.spent_run (before := (released, .live input live)) empty run
  refine ⟨guard, Prod.ext same phase, ?_, step_without_credit empty⟩
  have later := reach.steps run
  rw [same] at later
  exact later

/-! Endless sequences of returns. -/

/-- The width in amount words of a live owner's guard band, and zero in the other phases. -/
def Phase.width : Phase → ℕ
  | .live _ owner => owner.state.guard.upper.val - owner.state.guard.lower.val
  | .fired _ _ => 0
  | .closed _ => 0

/-- A free return gives back the pair it received or lowers the guard width of a live
owner. -/
theorem FreeReturn.same_or_narrower {before after : ℕ × Phase} (free : FreeReturn before after) :
    after = before ∨ after.2.width < before.2.width := by
  cases free with
  | narrowed returned =>
    obtain ⟨proper, _, _, _, rfl⟩ := narrow_guard_accepts_iff.mp returned
    right
    have ordered := proper.ordered
    have lower := proper.lower
    have upper := proper.upper
    have strict := proper.strict
    simp only [Phase.width]
    omega
  | narrowRefused returned =>
    left
    rw [narrow_refused_owner returned]
  | stepExhausted returned =>
    left
    rw [(step_exhausted_iff.mp returned).2]
  | closeExhausted returned =>
    left
    rw [(close_exhausted_iff.mp returned).2]
  | reopenExhausted returned =>
    left
    rw [(reopen_exhausted_iff.mp returned).2]

/-- Natural costs with bounded partial sums are eventually zero. -/
theorem eventually_zero_of_sum_le (B : ℕ) :
    ∀ c : ℕ → ℕ, (∀ N, ∑ n ∈ Finset.range N, c n ≤ B) → ∃ N, ∀ n, N ≤ n → c n = 0 := by
  induction B with
  | zero =>
    intro c h
    refine ⟨0, fun n _ => ?_⟩
    have hsum := h (n + 1)
    have hle := Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _)
      (Finset.self_mem_range_succ n)
    omega
  | succ B ih =>
    intro c h
    by_cases hz : ∀ n, c n = 0
    · exact ⟨0, fun n _ => hz n⟩
    · obtain ⟨k, hk⟩ := not_forall.1 hz
      have hk1 : 1 ≤ ∑ n ∈ Finset.range (k + 1), c n := by
        have hle := Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _)
          (Finset.self_mem_range_succ k)
        omega
      obtain ⟨N, hN⟩ := ih (fun n => c (k + 1 + n)) (fun N => by
        have hsum := h (k + 1 + N)
        rw [Finset.sum_range_add] at hsum
        omega)
      refine ⟨k + 1 + N, fun n hn => ?_⟩
      have hzero := hN (n - (k + 1)) (by omega)
      rwa [show k + 1 + (n - (k + 1)) = n by omega] at hzero

/-- A sequence that, from index `N` on, either repeats or strictly lowers a natural measure
`w` at each index is eventually constant. -/
theorem eventually_constant_of_descent {α : Type} (s : ℕ → α) (w : α → ℕ) (N : ℕ)
    (descent : ∀ n, N ≤ n → s (n + 1) = s n ∨ w (s (n + 1)) < w (s n)) :
    ∃ M, ∀ n, M ≤ n → s n = s M := by
  have telescope : ∀ M, ∑ n ∈ Finset.range M, (w (s (N + n)) - w (s (N + n + 1))) +
      w (s (N + M)) ≤ w (s N) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      simp only [Finset.sum_range_succ]
      have lower : w (s (N + M + 1)) ≤ w (s (N + M)) := by
        rcases descent (N + M) (Nat.le_add_right N M) with same | lower
        · rw [same]
        · exact lower.le
      rw [show N + (M + 1) = N + M + 1 from rfl]
      omega
  obtain ⟨K, zero⟩ := eventually_zero_of_sum_le (w (s N))
    (fun n => w (s (N + n)) - w (s (N + n + 1))) fun M => by
      have := telescope M
      omega
  refine ⟨N + K, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have stalled := zero (n - N) (by omega)
    rw [show N + (n - N) = n by omega] at stalled
    rcases descent n (by omega) with same | lower
    · rw [same, ih]
    · omega

/-! In this section `s` is an endless sequence of pairs that starts at a counted cut (`counted`,
`first`), and each `s (n + 1)` is a `Next` return of cost `c n` from `s n` (`steps`). -/

section endless

variable {origin : episode.Rt0EpisodeInput} {paid released : ℕ} {phase : Phase}
variable (s : ℕ → ℕ × Phase) (c : ℕ → ℕ)

/-- The `N`-th pair of `s` is counted, with the costs of the first `N` returns added. -/
theorem Counted.extend (counted : Counted origin paid released phase)
    (first : s 0 = (released, phase)) (steps : ∀ n, Next (s n) (c n) (s (n + 1))) (N : ℕ) :
    Counted origin (paid + ∑ n ∈ Finset.range N, c n) (s N).1 (s N).2 := by
  induction N with
  | zero => simpa [first] using counted
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact ih.next (steps N)

/-- Along `s`, the costs of the first `N` returns plus the remaining work after them are the
remaining work at the counted cut. -/
theorem Counted.sum_costs (counted : Counted origin paid released phase)
    (first : s 0 = (released, phase)) (steps : ∀ n, Next (s n) (c n) (s (n + 1))) (N : ℕ) :
    ∑ n ∈ Finset.range N, c n + (s N).2.work.remaining.val = phase.work.remaining.val := by
  have later := (counted.extend s c first steps N).ledger.2
  have now := counted.ledger.2
  omega

/-- Along `s`, the number of paid returns among the first `N` is at most the remaining work
at the counted cut. -/
theorem Counted.paid_returns_le (counted : Counted origin paid released phase)
    (first : s 0 = (released, phase)) (steps : ∀ n, Next (s n) (c n) (s (n + 1))) (N : ℕ) :
    ((Finset.range N).filter (fun n => c n ≠ 0)).card ≤ phase.work.remaining.val := by
  have total := counted.sum_costs s c first steps N
  calc ((Finset.range N).filter (fun n => c n ≠ 0)).card
      = ∑ n ∈ (Finset.range N).filter (fun n => c n ≠ 0), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ n ∈ (Finset.range N).filter (fun n => c n ≠ 0), c n :=
        Finset.sum_le_sum fun _ member =>
          Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp member).2
    _ ≤ ∑ n ∈ Finset.range N, c n := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ phase.work.remaining.val := by omega

/-- Along `s`, all but finitely many returns are free. -/
theorem Counted.eventually_free (counted : Counted origin paid released phase)
    (first : s 0 = (released, phase)) (steps : ∀ n, Next (s n) (c n) (s (n + 1))) :
    ∃ N, ∀ n, N ≤ n → c n = 0 :=
  eventually_zero_of_sum_le phase.work.remaining.val c fun N => by
    have total := counted.sum_costs s c first steps N
    omega

/-- Along `s`, the pair is eventually constant: from some index on, each return gives back
the pair it received. -/
theorem Counted.eventually_constant (counted : Counted origin paid released phase)
    (first : s 0 = (released, phase)) (steps : ∀ n, Next (s n) (c n) (s (n + 1))) :
    ∃ N, ∀ n, N ≤ n → s n = s N := by
  obtain ⟨N, free⟩ := counted.eventually_free s c first steps
  refine eventually_constant_of_descent s (fun pair => pair.2.width) N fun n hn => ?_
  have step := steps n
  rw [free n hn] at step
  exact (Next.free_iff.mp step).same_or_narrower

end endless

end Navier.HangingFaceFluxSource.RT0Episode
