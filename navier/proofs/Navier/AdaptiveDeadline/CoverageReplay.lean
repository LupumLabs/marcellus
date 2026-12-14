import Navier.AdaptiveDeadline.InertReport
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A ranked forward proof retains every finite source prefix that misses.

The source supplies the reached visits, their deadline test, and the data read
by its suffix. Coverage is a pure implication from source completion.
-/

namespace Navier.AdaptiveDeadline.CoverageReplay

set_option autoImplicit false

inductive StepKind where
  | inert
  | charged

def StepKind.cost : StepKind → ℕ
  | .inert => 0
  | .charged => 1

/-- One material parameter is held fixed through every source action. The source
supplies the classification and the full batch of reached visits, including
at initialization. Inertness certifies equality of the declared suffix inputs.
The source is responsible for including every dependency of that suffix. -/
structure Policy (Material State Visit Suffix : Type*) where
  initial : Material → State → List Visit → Prop
  step : Material → StepKind → State → List Visit → State → Prop
  hit : Material → Visit → Prop
  complete : Material → State → Prop
  suffixInputs : Material → State → Suffix
  inert_preserves : ∀ {material state batch next}, step material .inert state batch next →
    suffixInputs material next = suffixInputs material state

namespace Policy

variable {Material State Visit Suffix Node : Type*}

/-- The indices record physical steps, charged steps, the state, and the
reached batches newest first. An inert step still records every visit. -/
inductive Trace (policy : Policy Material State Visit Suffix) (material : Material) :
    ℕ → ℕ → State → List Visit → Prop
  | start {state : State} {batch : List Visit} :
      policy.initial material state batch → Trace policy material 0 0 state batch
  | advance {n charged : ℕ} {state next : State} {past batch : List Visit} {kind : StepKind} :
      Trace policy material n charged state past →
      policy.step material kind state batch next →
      Trace policy material (n + 1) (charged + kind.cost) next (batch ++ past)

/-- Each checked edge retains every concrete survivor of its source action.
Charged steps decrease rank and inert steps may preserve it. Distinct
predecessors may use the same successor region. -/
structure Certificate (policy : Policy Material State Visit Suffix) (Node : Type*) where
  region : Node → Material → State → Prop
  rank : Node → ℕ
  limit : ℕ
  root : ∀ {material state batch}, policy.initial material state batch →
    (∀ visit ∈ batch, ¬ policy.hit material visit) →
    ∃ node, region node material state ∧ rank node ≤ limit
  retain : ∀ {node material state next batch kind}, region node material state →
    policy.step material kind state batch next →
    (∀ visit ∈ batch, ¬ policy.hit material visit) →
    ∃ successor, region successor material next ∧ rank successor + kind.cost ≤ rank node
  close : ∀ {node material state}, region node material state → ¬ policy.complete material state

variable {policy : Policy Material State Visit Suffix}

theorem Certificate.retain_trace (cert : Certificate policy Node) {material : Material}
    {n charged : ℕ} {state : State} {visits : List Visit}
    (trace : policy.Trace material n charged state visits)
    (misses : ∀ visit ∈ visits, ¬ policy.hit material visit) :
    ∃ node, cert.region node material state ∧ charged + cert.rank node ≤ cert.limit := by
  induction trace with
  | start initial =>
      obtain ⟨node, admitted, ranked⟩ := cert.root initial misses
      exact ⟨node, admitted, by simpa using ranked⟩
  | advance trace step ih =>
      obtain ⟨node, admitted, ranked⟩ :=
        ih fun visit found => misses visit (List.mem_append.mpr (.inr found))
      obtain ⟨successor, kept, decrease⟩ :=
        cert.retain admitted step fun visit found => misses visit (List.mem_append.mpr (.inl found))
      exact ⟨successor, kept, by omega⟩

/-- Completion is a source premise. Refusal may leave a valid incomplete trace. -/
theorem Certificate.covers_completed (cert : Certificate policy Node) {material : Material}
    {n charged : ℕ} {state : State} {visits : List Visit}
    (trace : policy.Trace material n charged state visits)
    (completed : policy.complete material state) :
    ∃ visit ∈ visits, policy.hit material visit := by
  classical
  by_contra! misses
  obtain ⟨_, retained, _⟩ := cert.retain_trace trace misses
  exact cert.close retained completed

end Policy

section Projection

variable {State Summary : Type*} (project : State → Summary)
  {concrete : Set State} {region misses : Set Summary}

/-- Forward inclusion is enough to exclude a suffix miss on the source. -/
theorem excludes_source_miss (forward : Set.MapsTo project concrete region)
    (discharge : Disjoint region misses) :
    ¬ ∃ state ∈ concrete, project state ∈ misses := by
  rintro ⟨state, reached, missed⟩
  exact Set.disjoint_left.mp discharge (forward reached) missed

/-- Recovering a physical counterexample requires a concrete no-hit predecessor.
The suffix miss predicate is expressed on the projected state. -/
theorem projected_miss_iff (forward : Set.MapsTo project concrete region)
    (predecessor : region ⊆ project '' concrete) :
    (∃ summary ∈ region, summary ∈ misses) ↔
      (∃ state ∈ concrete, project state ∈ misses) := by
  constructor
  · rintro ⟨summary, found, missed⟩
    obtain ⟨state, reached, rfl⟩ := predecessor found
    exact ⟨state, reached, missed⟩
  · rintro ⟨state, reached, missed⟩
    exact ⟨project state, forward reached, missed⟩

end Projection

namespace Controls

private def pointPolicy (first last : ℚ) : Policy Unit ℚ ℚ Unit where
  initial := fun _ time batch => time = first ∧ batch = [time]
  step := fun _ _ _ _ _ => False
  hit := fun _ time => first ≤ time ∧ time ≤ last ∧ 0 ≤ time - first
  complete := fun _ time => time = last
  suffixInputs := fun _ _ => ()
  inert_preserves := False.elim

private def pointCertificate (time : ℚ) : Policy.Certificate (pointPolicy time time) Unit where
  region := fun _ _ _ => False
  rank := fun _ => 0
  limit := 0
  root := by
    rintro _ state _ ⟨same, rfl⟩ misses
    subst state
    exact (misses time (by simp) ⟨le_rfl, le_rfl, by simp⟩).elim
  retain := fun admitted _ _ => admitted.elim
  close := fun admitted => admitted.elim

/-- The closed horizon can finish at arming, with the enabled guard exactly zero. -/
theorem zero_duration_initial_hit (time : ℚ) :
    let policy := pointPolicy time time
    policy.Trace () 0 0 time [time] ∧ policy.complete () time ∧ policy.hit () time := by
  dsimp only
  have trace : (pointPolicy time time).Trace () 0 0 time [time] := .start ⟨rfl, rfl⟩
  have complete : (pointPolicy time time).complete () time := rfl
  obtain ⟨visit, found, hit⟩ := (pointCertificate time).covers_completed trace complete
  rw [List.mem_singleton.mp found] at hit
  exact ⟨trace, complete, hit⟩

private def inertCompletion (visits : List Bool) : Policy Unit Bool Bool Unit where
  initial := fun _ state batch => state = false ∧ batch = []
  step := fun _ kind state batch next => kind = .inert ∧ state = false ∧ batch = visits ∧ next = true
  hit := fun _ visit => visit = true
  complete := fun _ state => state = true
  suffixInputs := fun _ _ => ()
  inert_preserves := fun _ => rfl

/-- A source that completes after one inert step admits a certificate precisely
when that transition registers a qualifying visit. -/
theorem inert_completion_iff (visits : List Bool) :
    (∃ Node : Type, Nonempty (Policy.Certificate (inertCompletion visits) Node)) ↔ true ∈ visits := by
  constructor
  · rintro ⟨_, ⟨cert⟩⟩
    have initial : (inertCompletion visits).Trace () 0 0 false [] := .start ⟨rfl, rfl⟩
    have step : (inertCompletion visits).step () .inert false visits true := ⟨rfl, rfl, rfl, rfl⟩
    have trace : (inertCompletion visits).Trace () 1 0 true visits := by
      simpa only [List.append_nil, Nat.zero_add, StepKind.cost] using initial.advance step
    obtain ⟨visit, found, qualifies⟩ := cert.covers_completed trace rfl
    have equal : visit = true := qualifies
    exact equal ▸ found
  · intro found
    refine ⟨Unit, ⟨{
      region := fun _ _ state => state = false
      rank := fun _ => 0
      limit := 0
      root := ?_
      retain := ?_
      close := ?_ }⟩⟩
    · rintro _ _ _ ⟨state, _⟩ _
      exact ⟨(), state, le_rfl⟩
    · rintro _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩ misses
      exact (misses true found rfl).elim
    · intro _ _ _ retained complete
      exact Bool.false_ne_true (retained.symm.trans complete)

namespace SpectatorReplay

open InertReport

inductive Stage where
  | remeshing (state : State)
  | afterA (state : State)
  | done

private def read (s : State) (label : Label) : Label × ℚ :=
  (label, s.mode.suffixScore s.spectator.imbalance label)

inductive Step (x : ℚ) : StepKind → Stage → List (Label × ℚ) → Stage → Prop where
  | remesh (s : State) (realizes : s.Realizes x) :
      Step x .inert (.remeshing s) [] (.remeshing s.advance)
  | readA (s : State) : Step x .charged (.remeshing s) [read s .a] (.afterA s)
  | readB (s : State) : Step x .charged (.afterA s) [read s .b] .done

/-- The original closed material domain supplies the entry states. At each
depth the next action can be another remesh or the first of the two probe reads. -/
def policy : Policy ℚ Stage (Label × ℚ) (Option (Side × List (Label × ℚ))) where
  initial := fun x stage batch => -1 ≤ x ∧ x ≤ 1 ∧ stage = .remeshing (State.initial x) ∧ batch = []
  step := Step
  hit := fun _ visit => 0 ≤ visit.2
  complete := fun _ stage => match stage with
    | .done => True
    | _ => False
  suffixInputs := fun _ stage => match stage with
    | .remeshing s => some (s.mode, s.suffixReads)
    | .afterA s => some (s.mode, [read s .b])
    | .done => none
  inert_preserves := by
    intro _ _ _ _ step
    cases step with
    | remesh s realizes =>
      exact congrArg (fun reads => some (s.mode, reads)) (s.run_suffix_reads 1 realizes)

/-- A missed first probe consumes one charge. The second probe then covers
every surviving material point, since one of the two reads must qualify. -/
def certificate : Policy.Certificate policy ℕ where
  region := fun rank x stage => match stage with
    | .remeshing s => rank = 1 ∧ s.Realizes x
    | .afterA s => rank = 0 ∧ s.Realizes x ∧ ¬ policy.hit x (read s .a)
    | .done => False
  rank := id
  limit := 1
  root := by
    rintro x _ _ ⟨lower, upper, rfl, rfl⟩ _
    exact ⟨1, ⟨rfl, State.initial_realizes lower upper⟩, le_rfl⟩
  retain := by
    intro rank x _ _ _ _ retained step misses
    cases step with
    | remesh s realizes =>
      obtain ⟨rfl, _⟩ := retained
      exact ⟨1, ⟨rfl, s.advance_realizes realizes⟩, le_rfl⟩
    | readA s =>
      obtain ⟨rfl, realizes⟩ := retained
      exact ⟨0, ⟨rfl, realizes, misses _ (List.mem_singleton_self _)⟩, le_rfl⟩
    | readB s =>
      obtain ⟨_, realizes, missA⟩ := retained
      have missB := misses (read s .b) (List.mem_singleton_self _)
      have found := s.covering_read realizes.balanced
      change (s.mode.coveringLabel, 1) ∈ [read s .a, read s .b] at found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      have qualifies : policy.hit x (s.mode.coveringLabel, 1) := by norm_num [policy]
      rcases found with same | same
      · exact (missA (same ▸ qualifies)).elim
      · exact (missB (same ▸ qualifies)).elim
  close := by
    intro _ _ stage retained complete
    cases stage <;> contradiction

theorem charged_miss_bound {x : ℚ} {n charged : ℕ} {stage : Stage} {visits : List (Label × ℚ)}
    (trace : policy.Trace x n charged stage visits)
    (misses : ∀ visit ∈ visits, ¬ policy.hit x visit) : charged ≤ 1 := by
  obtain ⟨rank, _, bound⟩ := certificate.retain_trace trace misses
  change charged + rank ≤ 1 at bound
  omega

private theorem remesh_trace (depth : ℕ) {x : ℚ} (lower : -1 ≤ x) (upper : x ≤ 1) :
    policy.Trace x depth 0 (.remeshing ((State.initial x).run depth)) [] := by
  have realizes := State.initial_realizes lower upper
  induction depth with
  | zero => exact .start ⟨lower, upper, rfl, rfl⟩
  | succ depth ih =>
    exact .advance ih (.remesh _ ((State.initial x).run_realizes depth realizes))

/-- Every finite depth is admitted at zero charge. The next two source steps
record the two exact suffix reads, with the mode selecting the qualifying visit. -/
theorem arbitrary_depth_replay (depth : ℕ) {x : ℚ} (lower : -1 ≤ x) (upper : x ≤ 1) :
    let entry := State.initial x
    policy.Trace x depth 0 (.remeshing (entry.run depth)) [] ∧
      policy.Trace x (depth + 2) 2 .done entry.suffixReads.reverse ∧ policy.complete x .done ∧
      ∃ visit ∈ entry.suffixReads.reverse,
        policy.hit x visit ∧ visit = (entry.mode.coveringLabel, 1) := by
  dsimp only
  have remeshed := remesh_trace depth lower upper
  let reached := (State.initial x).run depth
  have first : policy.Trace x (depth + 1) 1 (.afterA reached) [read reached .a] :=
    remeshed.advance (.readA reached)
  have second : policy.Trace x (depth + 2) 2 .done reached.suffixReads.reverse :=
    first.advance (.readB reached)
  obtain ⟨_, _, reads, _⟩ := InertReport.arbitrary_depth depth lower upper
  rw [reads] at second
  have complete : policy.complete x .done := trivial
  obtain ⟨visit, found, hit⟩ := certificate.covers_completed second complete
  refine ⟨remeshed, second, complete, visit, found, hit, ?_⟩
  have balanced := (State.initial_realizes lower upper).balanced
  simp only [List.mem_reverse, State.suffixReads, balanced, List.mem_cons,
    List.not_mem_nil, or_false] at found
  have a_ne_b : Label.a ≠ Label.b := by decide
  have b_ne_a : Label.b ≠ Label.a := a_ne_b.symm
  cases mode : (State.initial x).mode <;> rcases found with same | same <;> subst visit <;>
    norm_num [policy, mode, Side.suffixScore, Side.coveringLabel, a_ne_b, b_ne_a] at hit
  all_goals norm_num [mode, Side.suffixScore, Side.coveringLabel]

end SpectatorReplay

/-- Weakening the open edge admits a spurious missed tie. -/
theorem spurious_tie :
    (∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ x ≤ 0) ∧
      ¬ ∃ x : ℚ, 0 < x ∧ x ≤ 1 ∧ x ≤ 0 := by
  refine ⟨⟨0, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨_, openEdge, _, misses⟩
  exact (not_le_of_gt openEdge) misses

/-- This is the sharp inclusive cutoff for the displayed lower rows.
A miss in these rows requires separate evidence of physical realizability. -/
theorem charged_rows_can_miss_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {chargeA chargeB : K} (nonnegA : 0 ≤ chargeA) (nonnegB : 0 ≤ chargeB) :
    (∃ x : K, -1 ≤ x ∧ x ≤ 1 ∧
      1 / 8 + x / 2 - chargeA < 0 ∧ 1 / 8 - x / 4 - chargeB < 0) ↔
      3 / 8 < chargeA + 2 * chargeB := by
  constructor
  · rintro ⟨_, _, _, missA, missB⟩
    linarith only [missA, missB]
  · intro over
    let lo : K := max (-1) (1 / 2 - 4 * chargeB)
    let hi : K := min 1 (2 * chargeA - 1 / 4)
    have gap : lo < hi := by
      apply max_lt
      · exact lt_min (by norm_num) (by linarith only [nonnegA])
      · exact lt_min (by linarith only [nonnegB]) (by linarith only [over])
    let x := (lo + hi) / 2
    have after : lo < x := by dsimp only [x]; linarith only [gap]
    have before : x < hi := by dsimp only [x]; linarith only [gap]
    have lower : 1 / 2 - 4 * chargeB < x := (le_max_right _ _).trans_lt after
    have upper : x < 2 * chargeA - 1 / 4 := before.trans_le (min_le_right _ _)
    exact ⟨x, (le_max_left _ _).trans after.le, before.le.trans (min_le_left _ _),
      by linarith only [upper], by linarith only [lower]⟩

private def split (stock ratio : ℚ) : ℚ × ℚ :=
  (ratio * stock, (1 - ratio) * stock)

private def total (children : ℚ × ℚ) : ℚ := children.1 + children.2

private def overlap (leftA rightA leftB rightB : ℚ) : Prop :=
  max leftA leftB < min rightA rightB

private def scoreA (transfer time : ℚ) : ℚ := transfer * time - 1
private def scoreB (transfer time : ℚ) : ℚ := -transfer * time - 1

private def transfer (children : ℚ × ℚ) : ℚ := 2 - 2 * (children.1 - children.2)

/-- Both geometrically supported splits preserve the same positive macro amount. -/
theorem spectator_admission :
    overlap 0 2 0 1 ∧ overlap 0 2 1 2 ∧
      0 < (split (5 / 4) (1 / 2)).1 ∧ 0 < (split (5 / 4) (1 / 2)).2 ∧
      0 < (split (5 / 4) (3 / 4)).1 ∧ 0 < (split (5 / 4) (3 / 4)).2 ∧
      total (split (5 / 4) (1 / 2)) = 5 / 4 ∧
      total (split (5 / 4) (3 / 4)) = 5 / 4 := by
  norm_num [overlap, split, total, max_def, min_def]

/-- The two splits agree on the present stock and probe values. The future
law reads the split imbalance, and the skew split misses on the closed suffix. -/
theorem spectator_hidden_dependency :
    let even := transfer (split (5 / 4) (1 / 2))
    let skew := transfer (split (5 / 4) (3 / 4))
    scoreA even 0 = scoreA skew 0 ∧ scoreB even 0 = scoreB skew 0 ∧
      scoreA even (1 / 2) = 0 ∧
      scoreA skew 1 = -1 / 4 ∧ scoreB skew 1 = -7 / 4 ∧
      (∀ time : ℚ, 0 ≤ time → time ≤ 1 → scoreA skew time < 0 ∧ scoreB skew time < 0) := by
  norm_num [transfer, split, scoreA, scoreB]
  intro time nonnegative beforeEnd
  constructor <;> linarith

end Controls

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Policy.Certificate.retain_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Policy.Certificate.retain_trace

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Policy.Certificate.covers_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Policy.Certificate.covers_completed

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.excludes_source_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms excludes_source_miss

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.projected_miss_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms projected_miss_iff

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.zero_duration_initial_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.zero_duration_initial_hit

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.inert_completion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.inert_completion_iff

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.SpectatorReplay.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.SpectatorReplay.certificate

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.SpectatorReplay.charged_miss_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.SpectatorReplay.charged_miss_bound

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.SpectatorReplay.arbitrary_depth_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.SpectatorReplay.arbitrary_depth_replay

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.spurious_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.spurious_tie

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.charged_rows_can_miss_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.charged_rows_can_miss_iff

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.spectator_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.spectator_admission

/-- info: 'Navier.AdaptiveDeadline.CoverageReplay.Controls.spectator_hidden_dependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.spectator_hidden_dependency

end Navier.AdaptiveDeadline.CoverageReplay
