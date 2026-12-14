import Mathlib.Data.Fin.VecNotation
import Navier.SharedPriorEndpoint.PrefixCertificate

/-! The four-atom control prices a constraint shared by two public reports.
A grouped sweep certifies the exact root value of the executed controller. -/

namespace Navier.SharedPriorEndpoint.SharedPriorControl

open scoped BigOperators
open Policy
open IntervalSweep (Term)
open Navier.PersistentConditioning.Continuation.Weights (readout_apply)

inductive Node
  | start
  | stopped

def detected : Set (Fin 4) := {a | a.val = 0 ∨ a.val = 2}

/-- False reports the left half. True reports the right half. The two reports
reach the same stop and each half has one latent detecting atom. -/
def controller : Controller (Fin 4) Node Unit (fun _ => Bool) where
  action
    | .start => some ()
    | .stopped => none
  observe := fun _ a => decide (2 ≤ a.val)
  detect := fun _ a => decide (a.val = 0 ∨ a.val = 2)
  next := fun _ _ _ => .stopped
  rank
    | .start => 1
    | .stopped => 0
  decreases := by
    intro node request prescribed report
    cases node
    · decide
    · contradiction

def ranges : BackwardCertificate controller where
  domain := fun _ => Set.univ
  unpaid
    | .start => detected
    | .stopped => ∅
  stop := by
    intro node stopped
    cases node
    · contradiction
    · rfl
  edge_coverage := fun _ _ => Set.subset_univ _
  request := by
    intro node request prescribed
    cases node
    · ext a
      simp [controller, detected]
    · contradiction

def rootPrefix : Prefix controller .start .start := .nil _

def childPrefix (right : Bool) : Prefix controller .start .stopped :=
  .cons () rfl right (.nil Node.stopped)

private theorem root_report : (rootPrefix.certifiedRegions ranges).report = Set.univ := rfl

private theorem root_hit : (rootPrefix.certifiedRegions ranges).hit = detected := by
  simp [rootPrefix, Prefix.certifiedRegions, Prefix.jointHitRegion, Prefix.events,
    Prefix.eventsFrom, PrefixEvents.initial, ranges]

private def rootIntervals : IntervalRegions (rootPrefix.certifiedRegions ranges) where
  report := [Term.uniform 4 1]
  hit := [⟨0, 1, by decide, 1⟩, ⟨2, 3, by decide, 1⟩]
  report_exact := by
    intro a
    classical
    simp [indicator, root_report]
  hit_exact := by
    intro a
    classical
    fin_cases a <;> simp (config := {decide := true}) [indicator, root_hit, detected, Term.coeff]

/-- The left report has mass one half, and atoms 0 and 3 have equal mass. -/
def input : Fin 2 → IntervalConstraint 4 :=
  ![⟨[⟨0, 2, by decide, 1⟩], 1 / 2, .equal⟩,
    ⟨[⟨0, 1, by decide, 1⟩, ⟨3, 4, by decide, -1⟩], 0, .equal⟩]

def law (i : Fin 2) : Constraint (Fin 4) := (input i).toConstraint

def prior (p : ℚ) : Fin 4 → ℚ := ![p / 2, (1 - p) / 2, (1 - p) / 2, p / 2]

theorem prior_feasible {p : ℚ} (lo : 0 ≤ p) (hi : p ≤ 1) : Feasible law (prior p) := by
  constructor
  · intro a
    have two_nonneg : (0 : ℚ) ≤ 2 := by norm_num
    have first_mass := div_nonneg lo two_nonneg
    have second_mass := div_nonneg (sub_nonneg.mpr hi) two_nonneg
    fin_cases a <;> first | exact first_mass | exact second_mass
  · simp [prior, Fin.sum_univ_four]
    ring
  · intro i
    fin_cases i
    all_goals
      simp (config := {decide := true}) [law, input, Constraint.holds,
        IntervalConstraint.toConstraint, readout_apply, Fin.sum_univ_four, prior, Term.coeff]
    ring

private def dual (direction : Direction) : Dual law where
  normalization := match direction with
    | .upper => 1 / 2
    | .lower => -1 / 2
  price := match direction with
    | .upper => ![-1, 1]
    | .lower => ![1, -1]
  admitted := by
    intro i
    fin_cases i <;> trivial

private theorem sweep_accepts (direction : Direction) :
    IntervalSweep.check (rootIntervals.residualTerms input (dual direction) direction (1 / 2)) =
      true := by
  cases direction <;> decide_cbv

private theorem zero_cost (direction : Direction) : (dual direction).cost ≤ 0 := by
  cases direction <;> decide_cbv

private theorem root_report_mass {w : Fin 4 → ℚ} (feasible : Feasible law w) :
    (rootPrefix.certifiedRegions ranges).reportMass w = 1 := by
  classical
  simp [Regions.reportMass, root_report, indicator, readout_apply, feasible.normalized]

private theorem uniform_hit_mass :
    (rootPrefix.certifiedRegions ranges).hitMass (prior (1 / 2)) = 1 / 2 := by
  classical
  simp (config := {decide := true}) [Regions.hitMass, root_hit, indicator, detected,
    readout_apply, Fin.sum_univ_four, prior]
  ring

/-- The sweep and the uniform feasible prior assess both root directions with zero gap. -/
theorem root_half (direction : Direction) :
    EndpointAssessment law (rootPrefix.executionRegions 1) direction (1 / 2) 0 := by
  have feasible : Feasible law (prior (1 / 2)) := prior_feasible (by norm_num) (by norm_num)
  have report := root_report_mass feasible
  have positive : 0 < (rootPrefix.certifiedRegions ranges).reportMass (prior (1 / 2)) := by
    rw [report]
    norm_num
  refine assess_ordered_prefix rootPrefix ranges (horizon := 1) (by decide) (by decide)
    Set.Subset.rfl rootIntervals input (dual direction)
    (sweep_accepts direction) (zero_cost direction) feasible positive ?_
  rw [← (rootPrefix.certifiedRegions ranges).slack_mul_eq positive, report, uniform_hit_mass]
  cases direction <;> norm_num [Direction.slack]

theorem root_value (w : Fin 4 → ℚ) (feasible : Feasible law w) :
    (rootPrefix.executionRegions 1).hitMass w / (rootPrefix.executionRegions 1).reportMass w =
      1 / 2 := by
  have regions := rootPrefix.certifiedRegions_eq_execution ranges (horizon := 1)
    (by decide) (by decide) Set.Subset.rfl
  have positive : 0 < (rootPrefix.executionRegions 1).reportMass w := by
    rw [← regions, root_report_mass feasible]
    norm_num
  exact le_antisymm (sub_nonneg.mp ((root_half .upper).universal w feasible positive))
    (sub_nonneg.mp ((root_half .lower).universal w feasible positive))

/-- Each report has a feasible prior with positive report mass and hit ratio one.
The left witness is supported on atoms 0 and 3, and the right on 1 and 2. -/
theorem child_upper_attainer (right : Bool) :
    let w := prior (if right then 0 else 1)
    let r := (childPrefix right).executionRegions 1
    Feasible law w ∧ r.reportMass w = 1 / 2 ∧ r.hitMass w / r.reportMass w = 1 := by
  dsimp only
  have regions := (childPrefix right).certifiedRegions_eq_execution ranges (horizon := 1)
    (by simp [childPrefix, Prefix.length]) (by simp [controller]) Set.Subset.rfl
  rw [← regions]
  have masses :
      let w := prior (if right then 0 else 1)
      let r := (childPrefix right).certifiedRegions ranges
      r.reportMass w = 1 / 2 ∧ r.hitMass w = 1 / 2 := by
    classical
    cases right <;>
      simp (config := {decide := true}) [Regions.reportMass, Regions.hitMass, indicator,
        readout_apply, Fin.sum_univ_four, prior, childPrefix, Prefix.certifiedRegions,
        Prefix.jointHitRegion, Prefix.events, Prefix.eventsFrom, PrefixEvents.initial,
        PrefixEvents.step, ranges, controller]
  obtain ⟨report, hit⟩ := masses
  refine ⟨prior_feasible (by cases right <;> norm_num) (by cases right <;> norm_num), report, ?_⟩
  rw [report, hit]
  norm_num

/-- Take each atom's mass from the upper witness for its own public report. -/
def pastedPrior : Fin 4 → ℚ := fun a => prior (if controller.observe () a then 0 else 1) a

theorem pasted_prior_infeasible : ¬ Feasible law pastedPrior := by
  intro feasible
  have coupling := feasible.holds 1
  simp (config := {decide := true}) [pastedPrior, controller, prior, law, input, Constraint.holds,
    IntervalConstraint.toConstraint, readout_apply, Fin.sum_univ_four, Term.coeff] at coupling

end Navier.SharedPriorEndpoint.SharedPriorControl
