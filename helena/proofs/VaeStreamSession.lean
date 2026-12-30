import MinervaOrder.PetriSacrum

/-!
# VAE session ownership

Completed push calls are atomic observations. The lifecycle is the statement
boundary; its Petri realization preserves labels by strong bisimulation.
PCM, refusal diagnostics, and Rust-source correspondence are outside this model.
-/

namespace Helena.VaeStreamSession

open MinervaOrder MinervaOrder.PetriNet

inductive Phase | ready | finishing | closed | failed | abandoned
  deriving DecidableEq

inductive Action
  | pushOk | refuse | pushError | finish | tailOk | tailError | abandon
  deriving DecidableEq

inductive Step : Phase → Action → Phase → Prop
  | pushOk : Step .ready .pushOk .ready
  | refuse : Step .ready .refuse .ready
  | pushError : Step .ready .pushError .failed
  | finish : Step .ready .finish .finishing
  | tailOk : Step .finishing .tailOk .closed
  | tailError : Step .finishing .tailError .failed
  | abandon : Step .ready .abandon .abandoned

def lifecycle : Spine.LTS Phase Action := ⟨Step⟩

def source : Action → Phase
  | .pushOk | .refuse | .pushError | .finish | .abandon => .ready
  | .tailOk | .tailError => .finishing

def target : Action → Phase
  | .pushOk | .refuse => .ready
  | .pushError | .tailError => .failed
  | .finish => .finishing
  | .tailOk => .closed
  | .abandon => .abandoned

theorem step_iff (p q : Phase) (a : Action) :
    Step p a q ↔ p = source a ∧ q = target a := by
  constructor
  · intro h; cases h <;> exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; cases a <;> constructor

def token (owner : Phase) : Phase → ℕ := fun p => if p = owner then 1 else 0

def net : Net Phase Action where
  pre p a := token (source a) p
  post p a := token (target a) p
  initial := token .ready

theorem enabled_iff (p : Phase) (a : Action) :
    Enabled net (token p) a ↔ p = source a := by
  constructor
  · intro h
    have hsource := h (source a)
    by_contra different
    have reverse : source a ≠ p := Ne.symm different
    simp [net, token, reverse] at hsource
  · rintro rfl
    intro q
    exact Nat.le_refl _

theorem fire_token (p : Phase) (a : Action) (h : Enabled net (token p) a) :
    fire net (token p) a h = token (target a) := by
  have same := (enabled_iff p a).mp h
  subst p
  funext q
  simp [fire, net]

theorem lifecycle_bisimulation :
    Spine.Bisimulation lifecycle (system net) (fun p m => m = token p) := by
  constructor
  · intro p m related a q step
    subst m
    obtain ⟨hs, ht⟩ := (step_iff p q a).mp step
    have enabled := (enabled_iff p a).mpr hs
    refine ⟨token q, ⟨enabled, ?_⟩, rfl⟩
    rw [fire_token, ht]
  · intro m p related a m' step
    change m = token p at related
    subst m
    obtain ⟨enabled, successor⟩ := step
    refine ⟨target a, ?_, ?_⟩
    · exact (step_iff p (target a) a).mpr ⟨(enabled_iff p a).mp enabled, rfl⟩
    · change m' = token (target a)
      rw [successor, fire_token]

theorem initial_bisimilar :
    Spine.Bisimilar lifecycle (system net) .ready net.initial :=
  ⟨_, lifecycle_bisimulation, rfl⟩

theorem runs_preserve_owner {m m' : Phase → ℕ} {w : List Action}
    (run : Runs net m w m') (owner : ∃ p, m = token p) :
    ∃ p, m' = token p := by
  induction run with
  | nil => exact owner
  | cons a enabled _ ih =>
    obtain ⟨p, rfl⟩ := owner
    exact ih ⟨target a, fire_token p a enabled⟩

theorem reachable_owner {m : Phase → ℕ}
    (reach : (system net).Reach net.initial m) : ∃ p, m = token p := by
  obtain ⟨w, run⟩ := (reach_iff_runs net net.initial m).mp reach
  exact runs_preserve_owner run ⟨.ready, rfl⟩

theorem safe : Safe net := by
  intro m reachable p
  obtain ⟨owner, rfl⟩ := reachable_owner ((reachable_iff net m).mp reachable)
  simp only [token]
  split <;> omega

theorem terminal_iff_retired (p : Phase) :
    (system net).Terminal (token p) ↔ p = .closed ∨ p = .failed ∨ p = .abandoned := by
  rw [terminal_iff]
  simp only [enabled_iff]
  cases p with
  | ready =>
    constructor
    · intro h; exact False.elim (h .pushOk rfl)
    · simp
  | finishing =>
    constructor
    · intro h; exact False.elim (h .tailOk rfl)
    · simp
  | closed =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _ a; cases a <;> simp [source]
  | failed =>
    constructor
    · intro _; exact Or.inr (Or.inl rfl)
    · intro _ a; cases a <;> simp [source]
  | abandoned =>
    constructor
    · intro _; exact Or.inr (Or.inr rfl)
    · intro _ a; cases a <;> simp [source]

theorem lifecycle_terminal_iff (p : Phase) :
    lifecycle.Terminal p ↔ p = .closed ∨ p = .failed ∨ p = .abandoned := by
  rw [lifecycle_bisimulation.terminal_iff (q := token p) rfl, terminal_iff_retired]

theorem refusal_preserves_owner (h : Enabled net (token .ready) .refuse) :
    fire net (token .ready) .refuse h = token .ready :=
  fire_token .ready .refuse h

theorem failure_is_terminal (p : Phase) (a : Action)
    (failure : a = .pushError ∨ a = .tailError) (h : Enabled net (token p) a) :
    (system net).Terminal (fire net (token p) a h) := by
  rw [fire_token, terminal_iff_retired]
  rcases failure with rfl | rfl <;> exact Or.inr (Or.inl rfl)

theorem finish_consumes_ready (h : Enabled net (token .ready) .finish) :
    ¬Enabled net (fire net (token .ready) .finish h) .pushOk := by
  rw [fire_token, enabled_iff]
  decide

theorem ready_not_terminal : ¬lifecycle.Terminal .ready := by
  rw [lifecycle_terminal_iff]
  simp

/-- info: 'Helena.VaeStreamSession.step_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.step_iff

/-- info: 'Helena.VaeStreamSession.enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.enabled_iff

/-- info: 'Helena.VaeStreamSession.fire_token' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.fire_token

/-- info: 'Helena.VaeStreamSession.lifecycle_bisimulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.lifecycle_bisimulation

/-- info: 'Helena.VaeStreamSession.initial_bisimilar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.initial_bisimilar

/-- info: 'Helena.VaeStreamSession.runs_preserve_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.runs_preserve_owner

/-- info: 'Helena.VaeStreamSession.reachable_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.reachable_owner

/-- info: 'Helena.VaeStreamSession.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.safe

/-- info: 'Helena.VaeStreamSession.terminal_iff_retired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.terminal_iff_retired

/-- info: 'Helena.VaeStreamSession.lifecycle_terminal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.lifecycle_terminal_iff

/-- info: 'Helena.VaeStreamSession.refusal_preserves_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.refusal_preserves_owner

/-- info: 'Helena.VaeStreamSession.failure_is_terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.failure_is_terminal

/-- info: 'Helena.VaeStreamSession.finish_consumes_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.finish_consumes_ready

/-- info: 'Helena.VaeStreamSession.ready_not_terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.VaeStreamSession.ready_not_terminal

end Helena.VaeStreamSession
