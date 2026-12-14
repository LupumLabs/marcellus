import Max.Fracture.CollectiveFractureDirichlet
import Max.Fracture.CollectiveFractureStress
import Mathlib.Tactic.Linarith

/-! Finite rupture covers and checked energy brackets. -/

namespace Max.CollectiveFracture

set_option autoImplicit false

/-- Each split must cover both decisions for an undecided current edge. -/
inductive LowerEvidence (V E : Type*) where
  | dirichlet (displacement : V → ℚ)
  | stress (lo hi : ℚ) (force offset : E → ℚ)
  | split (edge : E) (ruptured retained : LowerEvidence V E)

structure Candidate (V E : Type*) where
  crack : Finset E
  displacement : V → ℚ

def Candidate.realDisplacement {V E : Type*} (candidate : Candidate V E) (v : V) : ℝ :=
  candidate.displacement v

namespace Context

variable {E : Type*} [DecidableEq E]

def rupture (ctx : Context E) (e : E) : Context E := ⟨insert e ctx.broken, ctx.intact⟩

def retain (ctx : Context E) (e : E) : Context E := ⟨ctx.broken, insert e ctx.intact⟩

theorem covers_rupture {ctx : Context E} {current crack : Finset E} {e : E}
    (covered : ctx.Covers current crack) (broken : e ∈ crack) :
    (ctx.rupture e).Covers current crack :=
  ⟨covered.1, Finset.insert_subset_iff.mpr ⟨broken, covered.2.1⟩, covered.2.2⟩

theorem covers_retain {ctx : Context E} {current crack : Finset E} {e : E}
    (covered : ctx.Covers current crack) (intact : e ∉ crack) :
    (ctx.retain e).Covers current crack :=
  ⟨covered.1, covered.2.1, Finset.disjoint_insert_left.mpr ⟨intact, covered.2.2⟩⟩

end Context

namespace Instance

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (A : Instance V E)

def checkCover (ctx : Context E) : LowerEvidence V E → Option ℚ
  | .dirichlet u => A.checkDirichlet ctx u
  | .stress lo hi p c => A.checkStress ctx lo hi p c
  | .split e broken intact =>
    if e ∈ A.current ∧ e ∉ ctx.broken ∧ e ∉ ctx.intact then do
      let brokenBound ← checkCover (ctx.rupture e) broken
      let intactBound ← checkCover (ctx.retain e) intact
      pure (min brokenBound intactBound)
    else none

theorem checkCover_sound (ctx : Context E) (proof : LowerEvidence V E) (bound : ℚ)
    (passed : A.checkCover ctx proof = some bound) : A.LowerBound ctx (bound : ℝ) := by
  induction proof generalizing ctx bound with
  | dirichlet u => exact A.checkDirichlet_sound ctx u bound passed
  | stress lo hi p c => exact A.checkStress_sound ctx lo hi p c bound passed
  | split e broken intact brokenIH intactIH =>
    by_cases undecided : e ∈ A.current ∧ e ∉ ctx.broken ∧ e ∉ ctx.intact
    · cases brokenPass : A.checkCover (ctx.rupture e) broken with
      | none => simp [checkCover, undecided, brokenPass] at passed
      | some brokenBound =>
        cases intactPass : A.checkCover (ctx.retain e) intact with
        | none => simp [checkCover, undecided, brokenPass, intactPass] at passed
        | some intactBound =>
          have bound_eq : min brokenBound intactBound = bound := by
            simpa [checkCover, undecided, brokenPass, intactPass] using passed
          subst bound
          intro crack u covered feasible
          by_cases cut : e ∈ crack
          · have lower := brokenIH (ctx.rupture e) brokenBound brokenPass crack u
              (Context.covers_rupture covered cut) feasible
            have child : ((min brokenBound intactBound : ℚ) : ℝ) ≤ (brokenBound : ℝ) := by
              exact_mod_cast min_le_left brokenBound intactBound
            exact child.trans lower
          · have lower := intactIH (ctx.retain e) intactBound intactPass crack u
              (Context.covers_retain covered cut) feasible
            have child : ((min brokenBound intactBound : ℚ) : ℝ) ≤ (intactBound : ℝ) := by
              exact_mod_cast min_le_right brokenBound intactBound
            exact child.trans lower
    · simp [checkCover, undecided] at passed

end Instance

/-- A lower proof bound to the same model and candidate that provide the upper score. -/
structure VerifiedBracket {V E : Type*} (A : Instance V E) [DecidableEq E]
    (candidate : Candidate V E) where
  lower : ℚ
  admissible : candidate.crack ⊆ A.current
  feasible : A.Feasible candidate.realDisplacement
  covers : A.LowerBound Context.root (lower : ℝ)

namespace VerifiedBracket

variable {V E : Type*} {A : Instance V E} [DecidableEq E] {candidate : Candidate V E}

def upper (_ : VerifiedBracket A candidate) : ℚ :=
  A.energy candidate.crack candidate.displacement

theorem real_score (bracket : VerifiedBracket A candidate) :
    (bracket.upper : ℝ) = A.energy candidate.crack candidate.realDisplacement := by
  simp [upper, Instance.energy, Instance.elastic, Instance.drop, Instance.charge,
    Candidate.realDisplacement]

theorem lower_le_upper (bracket : VerifiedBracket A candidate) : bracket.lower ≤ bracket.upper := by
  have lower := bracket.covers candidate.crack candidate.realDisplacement
    ⟨bracket.admissible, Finset.empty_subset _, disjoint_bot_left⟩ bracket.feasible
  rw [← bracket.real_score] at lower
  exact_mod_cast lower

theorem within_tolerance (bracket : VerifiedBracket A candidate) (epsilon : ℚ)
    (gap : bracket.upper - bracket.lower ≤ epsilon) (crack : Finset E) (u : V → ℝ)
    (admissible : crack ⊆ A.current) (feasible : A.Feasible u) :
    A.energy candidate.crack candidate.realDisplacement ≤ A.energy crack u + (epsilon : ℝ) := by
  have lower := bracket.covers crack u
    ⟨admissible, Finset.empty_subset _, disjoint_bot_left⟩ feasible
  have gapReal : (bracket.upper : ℝ) - bracket.lower ≤ (epsilon : ℝ) := by exact_mod_cast gap
  rw [← bracket.real_score]
  linarith

theorem exact_optimum (bracket : VerifiedBracket A candidate) (equal : bracket.upper = bracket.lower)
    (crack : Finset E) (u : V → ℝ) (admissible : crack ⊆ A.current) (feasible : A.Feasible u) :
    A.energy candidate.crack candidate.realDisplacement ≤ A.energy crack u := by
  have h := bracket.within_tolerance 0 (by rw [equal, sub_self]) crack u admissible feasible
  simpa using h

end VerifiedBracket

namespace Instance

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

def checkBracket (A : Instance V E) (candidate : Candidate V E) (proof : LowerEvidence V E) :
    Option (VerifiedBracket A candidate) :=
  if passes : candidate.crack ⊆ A.current ∧ A.checkFeasible candidate.displacement = true then
    match result : A.checkCover Context.root proof with
    | none => none
    | some lower =>
      some ⟨lower, passes.1, fun v a anchor => by
        change (candidate.displacement v : ℝ) = (a : ℝ)
        exact_mod_cast (A.checkFeasible_eq_true_iff candidate.displacement).mp passes.2 v a anchor,
        A.checkCover_sound Context.root proof lower result⟩
  else none

end Instance

end Max.CollectiveFracture
