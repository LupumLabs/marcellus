import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Existence
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.RawResidual
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Interval

/-! The signed tolerance result for two reciprocal Radau solves. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Aeneas Aeneas.Std Result
open NavierReciprocalGraphDecisionSource
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def DecisionSound (answer : GraphHeightToleranceDecision) (difference : ℝ) : Prop :=
  match answer with
  | .WithinTolerance => |difference| ≤ 1 / 10000000
  | .ExceedsTolerance => 1 / 10000000 < |difference|
  | .Inconclusive => True
  | .Invalid => False

theorem classify_sound (lower upper : Std.I64) (answer : GraphHeightToleranceDecision) {difference : ℝ}
    (bounds : (Bounds.mk (metres lower) (metres upper)).Contains difference)
    (called : classify lower upper HEIGHT_TOLERANCE_FM = ok answer) :
    DecisionSound answer difference := by
  let t := HEIGHT_TOLERANCE_FM
  have positive : 0 ≤ t.val := by norm_num [t, HEIGHT_TOLERANCE_FM]
  have order : lower.val ≤ upper.val := by
    have endpoints : (lower.val : ℝ) / 1000000000000000 ≤ (upper.val : ℝ) / 1000000000000000 :=
      bounds.1.trans bounds.2
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000000000000)).1 endpoints
  have scale {a b : ℤ} (h : a ≤ b) :
      (a : ℝ) / 1000000000000000 ≤ (b : ℝ) / 1000000000000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  have scaleStrict {a b : ℤ} (h : a < b) :
      (a : ℝ) / 1000000000000000 < (b : ℝ) / 1000000000000000 :=
    div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)
  rw [classify_eq, Result.ok.injEq] at called
  rw [← called]
  change DecisionSound (outcome lower.val upper.val t.val) difference
  simp only [outcome, not_lt_of_ge order, not_lt_of_ge positive, or_false, if_false]
  split_ifs with within exceeds
  · apply abs_le.mpr
    have first := scale within.1
    have last := scale within.2
    rw [Int.cast_neg, neg_div] at first
    change -metres t ≤ metres lower at first
    change metres upper ≤ metres t at last
    have pair : -metres t ≤ difference ∧ difference ≤ metres t :=
      ⟨first.trans bounds.1, bounds.2.trans last⟩
    simpa only [t, tolerance_metres] using pair
  · change 1 / 10000000 < |difference|
    apply lt_abs.mpr
    rcases exceeds with above | below
    · left
      have h : metres t < metres lower := scaleStrict above
      simpa only [t, tolerance_metres] using h.trans_le bounds.1
    · right
      have h := scaleStrict below
      rw [Int.cast_neg, neg_div] at h
      change metres upper < -metres t at h
      have result := neg_lt_neg (bounds.2.trans_lt h)
      simpa only [neg_neg, t, tolerance_metres] using result
  · trivial

section Branches

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

structure BranchBounds where
  center : Bounds
  budgetUpper : ℝ
  dualUpper : ℝ
  radius : ℝ

def BranchBounds.interval (check : BranchBounds) : Bounds := check.center.inflate check.radius

/-- Each branch independently encloses the endpoint of its exact weak
equations. The radius is the product of the residual and dual observer norms. -/
theorem branch_interval_contains (s : Metric V H) (K : V →L[ℝ] V)
    (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (B : V →L[ℝ] H)
    (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind : Fin 2 → V) (approximate exactStage : Fin 2 → Z)
    (solves : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) exactStage)
    (observer : H) (check : BranchBounds)
    (center : check.center.Contains (inner ℝ observer (s.state (approximate 1)).snd))
    (budget : s.budget K B D old wind approximate ≤ check.budgetUpper)
    (dual : ‖observer‖ ^ 2 ≤ check.dualUpper)
    (radius : 4 * check.budgetUpper * check.dualUpper ≤ check.radius ^ 2)
    (radius_nonnegative : 0 ≤ check.radius) :
    check.interval.Contains (inner ℝ observer (exactStage 1).snd) := by
  have observed := s.observer_error K viscosity B D duration old wind approximate exactStage solves observer
  have nonnegative : 0 ≤ s.budget K B D old wind approximate := by
    unfold Metric.budget
    simp only [← Metric.riesz_norm_square, weight_words.1, weight_words.2]
    positivity
  rw [inner_sub_right] at observed
  apply Bounds.inflate_contains center _ radius_nonnegative
  refine observed.trans (le_trans ?_ radius)
  exact mul_le_mul (mul_le_mul_of_nonneg_left budget (by norm_num)) dual (sq_nonneg _)
    (mul_nonneg (by norm_num) (nonnegative.trans budget))

theorem checked_two_branch_decision [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]
    (s : Metric V H) (K : V →L[ℝ] V) (viscosity : ∀ v, 0 ≤ inner ℝ v (K v))
    (full filtered : V →L[ℝ] H)
    (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind : Fin 2 → V)
    (approxFull approxFiltered : Fin 2 → Z) (observer : H) (f t : BranchBounds)
    (fullCenter : f.center.Contains (inner ℝ observer (s.state (approxFull 1)).snd))
    (filteredCenter : t.center.Contains (inner ℝ observer (s.state (approxFiltered 1)).snd))
    (fullBudget : s.budget K full D old wind approxFull ≤ f.budgetUpper)
    (filteredBudget : s.budget K filtered D old wind approxFiltered ≤ t.budgetUpper)
    (fullDual : ‖observer‖ ^ 2 ≤ f.dualUpper) (filteredDual : ‖observer‖ ^ 2 ≤ t.dualUpper)
    (fullRadius : 4 * f.budgetUpper * f.dualUpper ≤ f.radius ^ 2) (fullNonnegative : 0 ≤ f.radius)
    (filteredRadius : 4 * t.budgetUpper * t.dualUpper ≤ t.radius ^ 2) (filteredNonnegative : 0 ≤ t.radius)
    (lower upper : Std.I64)
    (floor : lower.val = ⌊(f.interval.sub t.interval).lower * 1000000000000000⌋)
    (ceil : upper.val = ⌈(f.interval.sub t.interval).upper * 1000000000000000⌉)
    (answer : GraphHeightToleranceDecision) (called : classify lower upper HEIGHT_TOLERANCE_FM = ok answer) :
    let rhs := fun j => WithLp.toLp 2 (s.dual (wind j), (0 : H))
    ∃ exactFull exactFiltered,
      Stages (s.viscous K) (s.flux full) D (s.state old) rhs exactFull ∧
      Stages (s.viscous K) (s.flux filtered) D (s.state old) rhs exactFiltered ∧
      let difference := inner ℝ observer ((exactFull 1).snd - (exactFiltered 1).snd)
      (Bounds.mk (metres lower) (metres upper)).Contains difference ∧ DecisionSound answer difference := by
  let rhs := fun j => WithLp.toLp 2 (s.dual (wind j), (0 : H))
  obtain ⟨exactFull, hf, _⟩ := exact_stages_exists_unique (s.viscous K) (s.viscous_nonneg K viscosity)
    (s.flux full) D duration (s.state old) rhs
  obtain ⟨exactFiltered, ht, _⟩ := exact_stages_exists_unique (s.viscous K) (s.viscous_nonneg K viscosity)
    (s.flux filtered) D duration (s.state old) rhs
  have fullBounds := branch_interval_contains s K viscosity full D duration old wind approxFull exactFull hf
    observer f fullCenter fullBudget fullDual fullRadius fullNonnegative
  have filteredBounds := branch_interval_contains s K viscosity filtered D duration old wind approxFiltered
    exactFiltered ht observer t filteredCenter filteredBudget filteredDual filteredRadius filteredNonnegative
  have bounds := Bounds.femtometres_contains (Bounds.sub_contains fullBounds filteredBounds) lower upper floor ceil
  refine ⟨exactFull, exactFiltered, hf, ht, ?_⟩
  rw [inner_sub_right]
  exact ⟨bounds, classify_sound lower upper answer bounds called⟩

end Branches
end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
