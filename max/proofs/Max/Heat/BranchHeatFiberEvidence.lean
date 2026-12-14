import Max.Heat.BranchHeatVirtualSubstitution

/-! # Checked evidence for a quadratic fiber with positive compliance

A certificate names a point or a right germ by its seed atom and branch. For
exclusion, blocker rows follow the enabled inventory in seed order. The sign
inputs use the existing degree-at-most-four column interface.
-/

namespace Max.BranchHeatFiberEvidence

open BranchHeatVirtualSubstitution
open BranchHeatVirtualSubstitution.Param
open Polynomial

set_option autoImplicit false

noncomputable section

/-- The strict atom for positive compliance. -/
def positiveAtom : Atom := ⟨⟨0, -1, 0⟩, true⟩

private theorem leftTail_sign : Candidate.leftTail.signFor positiveAtom.q = .pos := by
  have one : sgn (1 : ℝ) = .pos := sgn_pos zero_lt_one
  simp [Candidate.signFor, positiveAtom, lex, one]

/-- With positive compliance, a real fit is detected by the points and right germs. -/
theorem fiber_iff_points_and_germs (A : List Atom) (positive : positiveAtom ∈ A) :
    (∃ x : ℝ, feasibleAt A x) ↔ ∃ s ∈ (candidates A).tail, success A s := by
  rw [fiber_iff]
  constructor
  · rintro ⟨s, hs, pass⟩
    change s ∈ .leftTail :: (candidates A).tail at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · have bad := pass.2 positiveAtom positive
      rw [leftTail_sign] at bad
      simp [accepts] at bad
    · exact ⟨s, hs, pass⟩
  · rintro ⟨s, hs, pass⟩
    exact ⟨s, List.mem_cons_of_mem _ hs, pass⟩

/-- The rational family underlying `positiveAtom` at every retained value. -/
def positiveCompliance : Requirement :=
  ⟨⟨0, C (-1), 0, by simp, by simp, by simp⟩, true⟩

@[simp] theorem positiveCompliance_specialize (t : ℝ) :
    positiveCompliance.specialize t = positiveAtom := by
  simp [positiveCompliance, positiveAtom, Requirement.specialize, Family.specialize]

structure Fiber where
  atoms : List Requirement
  positive : positiveCompliance ∈ atoms

def Fiber.Feasible (F : Fiber) (t : ℝ) : Prop :=
  ∃ x : ℝ, feasibleAt (F.atoms.map (fun p => p.specialize t)) x

inductive Branch where
  | linear
  | quadratic (plus : Bool)
  deriving DecidableEq, Repr

inductive Position where
  | point
  | rightGerm
  deriving DecidableEq, Repr

structure CandidateKey where
  seed : ℕ
  branch : Branch
  position : Position
  deriving DecidableEq, Repr

structure Blocker where
  candidate : CandidateKey
  atom : ℕ
  deriving DecidableEq, Repr

inductive Evidence where
  | fit (candidate : CandidateKey)
  | constantRefutation (atom : ℕ)
  | blockers (rows : List Blocker)

inductive Verdict where
  | fit
  | excluded
  | rejected
  deriving DecidableEq, Repr

def Verdict.Claim (v : Verdict) (F : Fiber) (t : ℝ) : Prop :=
  match v with
  | .fit => F.Feasible t
  | .excluded => ¬ F.Feasible t
  | .rejected => True

private def position (right : Bool) : Position := if right then .rightGerm else .point

private def selectorKey (seed : ℕ) : Selector → Option CandidateKey
  | .leftTail => none
  | .linear _ right => some ⟨seed, .linear, position right⟩
  | .quadratic _ plus right => some ⟨seed, .quadratic plus, position right⟩

private def seedEntries (seed : ℕ) (p : Requirement) : List (CandidateKey × Selector) :=
  (selectors p.q).filterMap fun s => (selectorKey seed s).map fun key => (key, s)

private def resolve (A : List Requirement) (key : CandidateKey) : Option Selector :=
  (A[key.seed]?).bind fun p =>
    ((seedEntries key.seed p).find? (fun entry => decide (entry.1 = key))).map Prod.snd

private def enabledEntries (A : List Requirement) (o : Oracle) : List (CandidateKey × Selector) :=
  ((List.finRange A.length).flatMap fun (i : Fin A.length) => seedEntries i (A.get i)).filter
    fun entry => decide (entry.2.guard o)

/-- The checker derives these keys from the admitted atoms and discriminant signs.
A double root keeps both quadratic orientations from `Param.selectors`. -/
def inventory (F : Fiber) (o : Oracle) : List CandidateKey :=
  (enabledEntries F.atoms o).map Prod.fst

private def rejectsAtom (A : List Requirement) (o : Oracle) (s : Selector) (atom : ℕ) : Bool :=
  match A[atom]? with
  | none => false
  | some p => !acceptBit p.strict (s.test o p.q)

private def checkBlockers (A : List Requirement) (o : Oracle) :
    List (CandidateKey × Selector) → List Blocker → Bool
  | [], [] => true
  | (key, s) :: entries, row :: rows =>
      decide (key = row.candidate) && rejectsAtom A o s row.atom && checkBlockers A o entries rows
  | _, _ => false

/-- The positivity atom supplies the enabled root at zero used to read constant atoms. -/
private def origin : Selector := .linear positiveCompliance.q false

private def checkConstant (A : List Requirement) (o : Oracle) (atom : ℕ) : Bool :=
  match A[atom]? with
  | none => false
  | some p => decide (p.q.a = 0 ∧ p.q.b.coeff 0 = 0) && !acceptBit p.strict (origin.test o p.q)

/-- A fit checks the selected candidate against every atom. An exclusion checks
one submitted blocker at every enabled key, or one constant refutation. -/
def check (F : Fiber) (o : Oracle) : Evidence → Verdict
  | .fit key =>
    match resolve F.atoms key with
    | none => .rejected
    | some s =>
      if decide (s.guard o) && F.atoms.all (fun p => acceptBit p.strict (s.test o p.q)) then
        .fit
      else .rejected
  | .constantRefutation atom => if checkConstant F.atoms o atom then .excluded else .rejected
  | .blockers rows =>
    if checkBlockers F.atoms o (enabledEntries F.atoms o) rows then .excluded else .rejected

private theorem getElem_mem {A : List Requirement} {atom : ℕ} {p : Requirement}
    (h : A[atom]? = some p) : p ∈ A := by
  obtain ⟨bound, eqn⟩ := List.getElem?_eq_some_iff.mp h
  rw [← eqn]
  exact A.get_mem ⟨atom, bound⟩

private theorem seedEntry_mem {seed : ℕ} {p : Requirement} {key : CandidateKey} {s : Selector}
    (h : (key, s) ∈ seedEntries seed p) : s ∈ selectors p.q := by
  obtain ⟨t, ht, eqn⟩ := List.mem_filterMap.mp h
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp eqn
  have eqn : t = s := congrArg Prod.snd same
  exact eqn ▸ ht

private theorem emit_mem {A : List Requirement} {p : Requirement} {s : Selector}
    (hp : p ∈ A) (hs : s ∈ selectors p.q) : s ∈ emit A :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, hs⟩)

private theorem resolve_mem {A : List Requirement} {key : CandidateKey} {s : Selector}
    (h : resolve A key = some s) : s ∈ emit A := by
  cases hp : A[key.seed]? with
  | none => simp [resolve, hp] at h
  | some p =>
    simp only [resolve, hp, Option.bind_some] at h
    obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact emit_mem (getElem_mem hp) (seedEntry_mem (List.mem_of_find?_eq_some found))

private theorem enabledEntry {A : List Requirement} {o : Oracle} {s : Selector}
    (hs : s ∈ emit A) (tail : s ≠ .leftTail) (guard : s.guard o) :
    ∃ key, (key, s) ∈ enabledEntries A o := by
  obtain ⟨p, hp, hsel⟩ := List.mem_flatMap.mp ((List.mem_cons.mp hs).resolve_left tail)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  have keyed : ∃ key, selectorKey i s = some key := by
    cases s <;> first | contradiction | exact ⟨_, rfl⟩
  obtain ⟨key, hkey⟩ := keyed
  refine ⟨key, List.mem_filter.mpr ⟨?_, decide_eq_true guard⟩⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_filterMap.mpr ⟨s, hsel, by simp [hkey]⟩⟩

private theorem rejectsAtom_sound {A : List Requirement} {o : Oracle} {s : Selector} {atom : ℕ}
    (h : rejectsAtom A o s atom = true) :
    ∃ p ∈ A, acceptBit p.strict (s.test o p.q) = false := by
  cases hp : A[atom]? with
  | none => simp [rejectsAtom, hp] at h
  | some p => exact ⟨p, getElem_mem hp, by simpa [rejectsAtom, hp] using h⟩

private theorem checkBlockers_sound {A : List Requirement} {o : Oracle}
    {entries : List (CandidateKey × Selector)} {rows : List Blocker}
    (h : checkBlockers A o entries rows = true) :
    rows.map Blocker.candidate = entries.map Prod.fst ∧
      ∀ entry ∈ entries, ∃ p ∈ A, acceptBit p.strict (entry.2.test o p.q) = false := by
  induction entries generalizing rows with
  | nil =>
    cases rows with
    | nil => simp
    | cons => simp [checkBlockers] at h
  | cons entry rest ih =>
    rcases entry with ⟨key, s⟩
    cases rows with
    | nil => simp [checkBlockers] at h
    | cons row rows =>
      simp only [checkBlockers, Bool.and_eq_true] at h
      obtain ⟨keys, blocked⟩ := ih h.2
      refine ⟨by simp [keys, of_decide_eq_true h.1.1], ?_⟩
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact rejectsAtom_sound h.1.2
      · exact blocked entry he

/-- An accepted blocker list has exactly the checker-derived enabled keys. -/
theorem checked_blocker_keys {F : Fiber} {o : Oracle} {rows : List Blocker}
    (h : check F o (.blockers rows) = .excluded) :
    rows.map Blocker.candidate = inventory F o := by
  simp only [check] at h
  split at h
  · rename_i passed
    exact (checkBlockers_sound passed).1
  · contradiction

private theorem test_eq_actual {A : List Requirement} {o : Oracle} {t : ℝ}
    (exactSigns : ∀ c ∈ queriedColumns A, o c = actual t c) {s : Selector} {p : Requirement}
    (hs : s ∈ emit A) (hp : p ∈ A) : s.test o p.q = s.test (actual t) p.q :=
  (s.code p.q).run_congr o (actual t) fun c hc => exactSigns c
    (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hc⟩)⟩)

private theorem leftTail_test {F : Fiber} {o : Oracle} {t : ℝ}
    (exactSigns : ∀ c ∈ queriedColumns F.atoms, o c = actual t c) :
    Selector.leftTail.test o positiveCompliance.q = .pos := by
  rw [test_eq_actual exactSigns (show Selector.leftTail ∈ emit F.atoms from List.mem_cons_self)
    F.positive, test_correct Selector.leftTail t True.intro]
  have quad := congrArg Atom.q (positiveCompliance_specialize t)
  exact (congrArg (Candidate.leftTail.signFor) quad).trans leftTail_sign

private theorem checkConstant_sound {F : Fiber} {o : Oracle} {t : ℝ} {atom : ℕ}
    (exactSigns : ∀ c ∈ queriedColumns F.atoms, o c = actual t c)
    (h : checkConstant F.atoms o atom = true) : ¬ F.Feasible t := by
  cases hp : F.atoms[atom]? with
  | none => simp [checkConstant, hp] at h
  | some p =>
    simp only [checkConstant, hp, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    have hmem := getElem_mem hp
    have zeroSlope : p.q.b = 0 := by rw [p.q.linear h.1.1, h.1.2, C_0]
    have hOrigin : origin ∈ emit F.atoms :=
      emit_mem F.positive (by norm_num [origin, positiveCompliance, selectors])
    have guard : origin.guard (actual t) := by
      norm_num [origin, positiveCompliance, Selector.guard]
    intro ⟨x, fit⟩
    have accepted := (accepts_sgn p.strict ((p.q.specialize t).eval x)).mpr
      (fit (p.specialize t) (List.mem_map_of_mem hmem))
    have test : origin.test (actual t) p.q = sgn ((p.q.specialize t).eval x) := by
      rw [test_correct _ _ guard]
      change (RootChoice.linear (positiveCompliance.q.specialize t)).signAt _ = _
      rw [RootChoice.signAt_correct]
      · simp [Family.specialize, Quad.eval, h.1.1, zeroSlope]
      · exact (guard_correct origin t).mp guard
    rw [test_eq_actual exactSigns hOrigin hmem, test] at h
    cases hs : p.strict <;> cases hsign : sgn ((p.q.specialize t).eval x) <;>
      simp [accepts, acceptBit, hs, hsign] at accepted h

/-- A returned mathematical verdict is valid in the selected real embedding.
Agreement on the existing finite `queriedColumns` list suffices. -/
theorem check_sound (F : Fiber) (o : Oracle) (t : ℝ)
    (exactSigns : ∀ c ∈ queriedColumns F.atoms, o c = actual t c) (e : Evidence) :
    (check F o e).Claim F t := by
  have evaluate_iff := evaluate_iff_of_columns F.atoms o t exactSigns
  cases e with
  | fit key =>
    cases h : resolve F.atoms key with
    | none => simp [check, h, Verdict.Claim]
    | some s =>
      simp only [check, h]
      split
      · rename_i pass
        exact evaluate_iff.mp (List.any_eq_true.mpr ⟨s, resolve_mem h, pass⟩)
      · exact True.intro
  | constantRefutation atom =>
    simp only [check]
    split
    · rename_i h
      exact checkConstant_sound exactSigns h
    · exact True.intro
  | blockers rows =>
    simp only [check]
    split
    · rename_i h
      change ¬ F.Feasible t
      intro fit
      obtain ⟨s, hs, pass⟩ := List.any_eq_true.mp (evaluate_iff.mpr fit)
      simp only [Bool.and_eq_true] at pass
      obtain ⟨guard, accepted⟩ := pass
      by_cases tail : s = .leftTail
      · subst s
        have hpos := List.all_eq_true.mp accepted positiveCompliance F.positive
        rw [leftTail_test exactSigns] at hpos
        contradiction
      · obtain ⟨key, hkey⟩ := enabledEntry hs tail (of_decide_eq_true guard)
        obtain ⟨p, hp, blocked⟩ := (checkBlockers_sound h).2 (key, s) hkey
        exact Bool.false_ne_true (blocked.symm.trans (List.all_eq_true.mp accepted p hp))
    · exact True.intro

end

end Max.BranchHeatFiberEvidence
