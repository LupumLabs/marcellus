import Mathlib.Logic.Function.Iterate

/-! # Physical Whitney returns with independently chosen run depths -/

namespace Max.WhitneyReturnRuns

set_option autoImplicit false

inductive Peripheral where
  | one
  | three
  deriving DecidableEq

def Peripheral.other : Peripheral → Peripheral
  | .one => .three
  | .three => .one

theorem Peripheral.eq_other_of_ne {p q : Peripheral} (hne : p ≠ q) : q = p.other := by
  cases p <;> cases q <;> simp_all [Peripheral.other]

theorem Peripheral.ne_other (p : Peripheral) : p ≠ p.other := by
  cases p <;> decide

inductive Visit where
  | center
  | outer (p : Peripheral)
  deriving DecidableEq

inductive Bridge where
  | direct
  | throughCenter

def Bridge.visits (q : Peripheral) : Bridge → List Visit
  | .direct => [.outer q]
  | .throughCenter => [.center, .outer q]

/-- Depth counts repeats after the first occurrence. A bridge always switches labels. -/
inductive Runs : Peripheral → Type where
  | last {p : Peripheral} (depth : Nat) : Runs p
  | next {p : Peripheral} (depth : Nat) (bridge : Bridge) (rest : Runs p.other) : Runs p

def Runs.switches {p : Peripheral} : Runs p → Nat
  | .last _ => 0
  | .next _ _ rest => rest.switches + 1

def repeats (p : Peripheral) : Nat → List Visit
  | 0 => []
  | n + 1 => .center :: .outer p :: repeats p n

private def Runs.addRepeat {p : Peripheral} : Runs p → Runs p
  | .last n => .last (n + 1)
  | .next n bridge rest => .next (n + 1) bridge rest

/-- Interior visits after the first peripheral and before the final center. -/
def Runs.visits {p : Peripheral} : Runs p → List Visit
  | .last n => repeats p n
  | .next n bridge rest => repeats p n ++ (bridge.visits p.other ++ rest.visits)

@[simp] private theorem Runs.visits_addRepeat {p : Peripheral} (runs : Runs p) :
    runs.addRepeat.visits = .center :: .outer p :: runs.visits := by
  cases runs <;> rfl

/-- Consecutive visits, including the edges at both ends, must differ. -/
def ReducedAfter : Visit → List Visit → Prop
  | visit, [] => visit ≠ .center
  | visit, next :: tail => visit ≠ next ∧ ReducedAfter next tail

private theorem reducedAfter_repeats (p : Peripheral) (n : Nat) (tail : List Visit)
    (h : ReducedAfter (.outer p) tail) :
    ReducedAfter (.outer p) (repeats p n ++ tail) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨by simp, by simp, ih⟩

theorem Runs.reducedAfter {p : Peripheral} (runs : Runs p) :
    ReducedAfter (.outer p) runs.visits := by
  induction runs with
  | last n =>
    simpa [Runs.visits] using reducedAfter_repeats _ n [] (by simp [ReducedAfter])
  | @next p n bridge rest ih =>
    rw [Runs.visits]
    apply reducedAfter_repeats
    cases bridge with
    | direct => exact ⟨fun h => p.ne_other (Visit.outer.inj h), ih⟩
    | throughCenter => exact ⟨by simp, by simp, ih⟩

private theorem exists_runs_of_reduced (p : Peripheral) (tail : List Visit)
    (h : ReducedAfter (.outer p) tail) : ∃ runs : Runs p, runs.visits = tail := by
  cases ht : tail with
  | nil => exact ⟨.last 0, rfl⟩
  | cons first rest =>
    rw [ht] at h
    rcases h with ⟨hne, hreduced⟩
    cases first with
    | outer q =>
      have hpq : p ≠ q := fun hpq => hne (congrArg Visit.outer hpq)
      obtain rfl := Peripheral.eq_other_of_ne hpq
      obtain ⟨runs, rfl⟩ := exists_runs_of_reduced p.other rest hreduced
      exact ⟨.next 0 .direct runs, rfl⟩
    | center =>
      cases hr : rest with
      | nil =>
        rw [hr] at hreduced
        exact (hreduced rfl).elim
      | cons next rest =>
        rw [hr] at hreduced
        rcases hreduced with ⟨hne', hreduced⟩
        cases next with
        | center => exact (hne' rfl).elim
        | outer q =>
          obtain ⟨runs, rfl⟩ := exists_runs_of_reduced q rest hreduced
          by_cases hpq : p = q
          · subst q
            exact ⟨runs.addRepeat, runs.visits_addRepeat⟩
          · obtain rfl := Peripheral.eq_other_of_ne hpq
            exact ⟨.next 0 .throughCenter runs, rfl⟩
termination_by tail.length
decreasing_by all_goals simp_all <;> omega

theorem reduced_iff_runs {interior : List Visit} :
    ReducedAfter .center interior ↔
      ∃ (p : Peripheral) (runs : Runs p), interior = .outer p :: runs.visits := by
  constructor
  · cases interior with
    | nil => exact fun h => (h rfl).elim
    | cons first rest =>
      rintro ⟨hne, h⟩
      cases first with
      | center => exact (hne rfl).elim
      | outer p =>
        obtain ⟨runs, rfl⟩ := exists_runs_of_reduced p rest h
        exact ⟨p, runs, rfl⟩
  · rintro ⟨p, runs, rfl⟩
    exact ⟨by simp, runs.reducedAfter⟩

section Replay

variable {V : Visit → Type*}

/-- Transfers are indexed by their target and source spaces. -/
abbrev Transfer (V : Visit → Type*) := (target source : Visit) → V source → V target

def replay (transfer : Transfer V) (start : Visit) : List Visit → V start → V .center
  | [], x => transfer .center start x
  | next :: tail, x => replay transfer next tail (transfer next start x)

theorem exists_reduced_replay (transfer : Transfer V) (self : ∀ v x, transfer v v x = x)
    (start : Visit) (interior : List Visit) :
    ∃ reduced : List Visit, (ReducedAfter start reduced ∨ start = .center ∧ reduced = []) ∧
      replay transfer start reduced = replay transfer start interior := by
  induction interior generalizing start with
  | nil =>
    by_cases h : start = .center
    · exact ⟨[], Or.inr ⟨h, rfl⟩, rfl⟩
    · exact ⟨[], Or.inl h, rfl⟩
  | cons next tail ih =>
    obtain ⟨reduced, legal, eq⟩ := ih next
    by_cases h : start = next
    · subst next
      exact ⟨reduced, legal, by simpa [replay, self] using eq⟩
    · rcases legal with hr | ⟨rfl, rfl⟩
      · exact ⟨next :: reduced, Or.inl ⟨h, hr⟩, by simp only [replay, eq]⟩
      · refine ⟨[], Or.inl h, ?_⟩
        ext x
        change transfer .center start x = replay transfer .center tail (transfer .center start x)
        rw [← eq]
        exact (self _ _).symm

def excursion (transfer : Transfer V) (p : Peripheral) (x : V (.outer p)) : V (.outer p) :=
  transfer (.outer p) .center (transfer .center (.outer p) x)

def Bridge.apply (bridge : Bridge) (transfer : Transfer V) (p : Peripheral)
    (x : V (.outer p)) : V (.outer p.other) :=
  match bridge with
  | .direct => transfer (.outer p.other) (.outer p) x
  | .throughCenter => transfer (.outer p.other) .center (transfer .center (.outer p) x)

def Runs.apply (transfer : Transfer V) {p : Peripheral} :
    Runs p → V (.outer p) → V .center
  | .last n, x => transfer .center (.outer p) ((excursion transfer p)^[n] x)
  | .next n bridge rest, x => rest.apply transfer
      (bridge.apply transfer p ((excursion transfer p)^[n] x))

private theorem replay_repeats (transfer : Transfer V) (p : Peripheral) (n : Nat)
    (tail : List Visit) (x : V (.outer p)) :
    replay transfer (.outer p) (repeats p n ++ tail) x =
      replay transfer (.outer p) tail ((excursion transfer p)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simpa only [repeats, List.cons_append, replay, excursion, Function.iterate_succ_apply]
      using ih (excursion transfer p x)

theorem Runs.apply_eq_replay (transfer : Transfer V) {p : Peripheral} (runs : Runs p)
    (x : V (.outer p)) :
    runs.apply transfer x = replay transfer (.outer p) runs.visits x := by
  induction runs with
  | last n =>
    simpa only [Runs.apply, Runs.visits, List.append_nil, replay] using
      (replay_repeats transfer _ n [] x).symm
  | @next p n bridge rest ih =>
    rw [Runs.apply, Runs.visits, replay_repeats, ih]
    cases bridge <;> rfl

/-- Every raw return is identity or a typed run product, and every run product is physical. -/
theorem replay_iff_runs (transfer : Transfer V) (self : ∀ v x, transfer v v x = x)
    (finish : V .center → V .center) :
    (∃ interior, finish = replay transfer .center interior) ↔
      finish = id ∨ ∃ (p : Peripheral) (runs : Runs p),
        finish = fun x => runs.apply transfer (transfer (.outer p) .center x) := by
  constructor
  · rintro ⟨interior, rfl⟩
    obtain ⟨reduced, legal, eq⟩ := exists_reduced_replay transfer self .center interior
    rw [← eq]
    rcases legal with hr | ⟨_, rfl⟩
    · obtain ⟨p, runs, rfl⟩ := reduced_iff_runs.mp hr
      exact Or.inr ⟨p, runs, funext fun x => (runs.apply_eq_replay transfer _).symm⟩
    · exact Or.inl (funext fun x => self .center x)
  · rintro (rfl | ⟨p, runs, rfl⟩)
    · exact ⟨[], funext fun x => (self .center x).symm⟩
    · exact ⟨.outer p :: runs.visits, funext fun x => runs.apply_eq_replay transfer _⟩

end Replay

end Max.WhitneyReturnRuns
