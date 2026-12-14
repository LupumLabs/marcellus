import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Both conditional readouts use one law on the same finite material catalogue.
The projective lift has bounded readouts and may have unbounded total weight. -/

namespace Navier.SharedPriorContrast.ProjectivePrior

set_option autoImplicit false
open scoped BigOperators

variable {F Atom Inequality Equality : Type*}
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype Atom]

def evaluate (row weights : Atom → F) : F := ∑ atom, row atom * weights atom

def total (weights : Atom → F) : F := ∑ atom, weights atom

def divide (weights : Atom → F) (s : F) : Atom → F := fun atom => weights atom / s

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem evaluate_divide (row weights : Atom → F) (s : F) :
    evaluate row (divide weights s) = evaluate row weights / s := by
  simp only [evaluate, divide, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem total_divide (weights : Atom → F) (s : F) :
    total (divide weights s) = total weights / s := by
  simp only [total, divide, div_eq_mul_inv, Finset.sum_mul]

structure ReportRows (F Atom : Type*) [Zero F] [LE F] where
  report : Atom → F
  jointHit : Atom → F
  contained : ∀ atom, 0 ≤ jointHit atom ∧ jointHit atom ≤ report atom

structure Law (F Atom Inequality Equality : Type*) where
  upperRow : Inequality → Atom → F
  upperBound : Inequality → F
  equalityRow : Equality → Atom → F
  equalityValue : Equality → F

namespace ReportRows

variable (first second : ReportRows F Atom)

def sumMass (weights : Atom → F) : F :=
  evaluate first.report weights + evaluate second.report weights

def CommonPositive (weights : Atom → F) : Prop :=
  0 < evaluate first.report weights ∧ 0 < evaluate second.report weights

theorem hit_bounds (weights : Atom → F) (nonnegative : ∀ atom, 0 ≤ weights atom) :
    0 ≤ evaluate first.jointHit weights ∧ evaluate first.jointHit weights ≤ evaluate first.report weights :=
  ⟨Finset.sum_nonneg fun atom _ => mul_nonneg (first.contained atom).1 (nonnegative atom),
    Finset.sum_le_sum fun atom _ =>
      mul_le_mul_of_nonneg_right (first.contained atom).2 (nonnegative atom)⟩

omit [IsStrictOrderedRing F] in
theorem sumMass_divide (weights : Atom → F) (s : F) :
    first.sumMass second (divide weights s) = first.sumMass second weights / s := by
  simp only [sumMass, evaluate_divide, add_div]

theorem commonPositive_divide {weights : Atom → F} {s : F} (positive : 0 < s) :
    first.CommonPositive second (divide weights s) ↔ first.CommonPositive second weights := by
  have division (n : F) : 0 < n / s ↔ 0 < n := by
    calc
      0 < n / s ↔ (0 : F) / s < n / s := by rw [zero_div]
      _ ↔ 0 < n := div_lt_div_iff_of_pos_right positive
  simp only [CommonPositive, evaluate_divide, division]

def contrast (weights : Atom → F) : F :=
  evaluate first.jointHit weights / evaluate first.report weights -
    evaluate second.jointHit weights / evaluate second.report weights

def slack (e : F) (weights : Atom → F) : F :=
  e * evaluate first.report weights * evaluate second.report weights -
    evaluate first.jointHit weights * evaluate second.report weights +
    evaluate second.jointHit weights * evaluate first.report weights

omit [IsStrictOrderedRing F] in
theorem contrast_divide {weights : Atom → F} {s : F} (positive : 0 < s)
    (both : first.CommonPositive second weights) :
    first.contrast second (divide weights s) = first.contrast second weights := by
  simp only [contrast, evaluate_divide]
  field_simp [positive.ne', both.1.ne', both.2.ne']

/-- The signed test means a conditional bound on the common-positive domain. -/
theorem bound_iff_slack {weights : Atom → F} (both : first.CommonPositive second weights) (e : F) :
    first.contrast second weights ≤ e ↔ 0 ≤ first.slack second e weights := by
  have denom : 0 < evaluate first.report weights * evaluate second.report weights :=
    mul_pos both.1 both.2
  have cleared : (e - first.contrast second weights) *
      (evaluate first.report weights * evaluate second.report weights) =
      first.slack second e weights := by
    unfold contrast slack
    field_simp [both.1.ne', both.2.ne']
    ring
  rw [← cleared, mul_nonneg_iff_of_pos_right denom, sub_nonneg]

theorem slack_at_left_null {weights : Atom → F} (nonnegative : ∀ atom, 0 ≤ weights atom)
    (vanishes : evaluate first.report weights = 0) (e : F) :
    first.slack second e weights = 0 := by
  have bounds := first.hit_bounds weights nonnegative
  have hitZero : evaluate first.jointHit weights = 0 := le_antisymm (bounds.2.trans_eq vanishes) bounds.1
  simp [slack, vanishes, hitZero]

theorem slack_at_right_null {weights : Atom → F} (nonnegative : ∀ atom, 0 ≤ weights atom)
    (vanishes : evaluate second.report weights = 0) (e : F) :
    first.slack second e weights = 0 := by
  have bounds := second.hit_bounds weights nonnegative
  have hitZero : evaluate second.jointHit weights = 0 := le_antisymm (bounds.2.trans_eq vanishes) bounds.1
  simp [slack, vanishes, hitZero]

end ReportRows

namespace Law

variable (law : Law F Atom Inequality Equality) (first second : ReportRows F Atom)

structure Feasible (weights : Atom → F) : Prop where
  nonnegative : ∀ atom, 0 ≤ weights atom
  one : total weights = 1
  upper : ∀ i, evaluate (law.upperRow i) weights ≤ law.upperBound i
  equality : ∀ i, evaluate (law.equalityRow i) weights = law.equalityValue i

/-- Source constraints are homogeneous in the lift. The two reports share its scale. -/
structure Lifted (weights : Atom → F) : Prop where
  nonnegative : ∀ atom, 0 ≤ weights atom
  normalized : first.sumMass second weights = 1
  upper : ∀ i, evaluate (law.upperRow i) weights ≤ law.upperBound i * total weights
  equality : ∀ i, evaluate (law.equalityRow i) weights = law.equalityValue i * total weights

theorem lift {weights : Atom → F} (feasible : law.Feasible weights)
    (positive : 0 < first.sumMass second weights) :
    law.Lifted first second (divide weights (first.sumMass second weights)) where
  nonnegative := fun atom => div_nonneg (feasible.nonnegative atom) positive.le
  normalized := by rw [first.sumMass_divide, div_self positive.ne']
  upper := by
    intro i
    rw [evaluate_divide, total_divide, feasible.one, mul_one_div]
    exact (div_le_div_iff_of_pos_right positive).2 (feasible.upper i)
  equality := by
    intro i
    rw [evaluate_divide, total_divide, feasible.one, feasible.equality, mul_one_div]

theorem Lifted.total_positive {weights : Atom → F} (lifted : law.Lifted first second weights) :
    0 < total weights := by
  have nonnegative : 0 ≤ total weights := Finset.sum_nonneg fun atom _ => lifted.nonnegative atom
  by_contra! nonpositive
  have allZero (atom : Atom) : weights atom = 0 :=
    le_antisymm ((Finset.single_le_sum (fun j _ => lifted.nonnegative j)
      (Finset.mem_univ atom)).trans nonpositive) (lifted.nonnegative atom)
  have impossible := lifted.normalized
  simp [ReportRows.sumMass, evaluate, allZero] at impossible

theorem recover {weights : Atom → F} (lifted : law.Lifted first second weights) :
    law.Feasible (divide weights (total weights)) ∧
      0 < first.sumMass second (divide weights (total weights)) := by
  have positive := lifted.total_positive
  refine ⟨⟨fun atom => div_nonneg (lifted.nonnegative atom) positive.le, ?_, ?_, ?_⟩, ?_⟩
  · rw [total_divide, div_self positive.ne']
  · intro i
    rw [evaluate_divide]
    exact (div_le_iff₀ positive).2 (lifted.upper i)
  · intro i
    rw [evaluate_divide]
    exact (div_eq_iff positive.ne').2 (lifted.equality i)
  · rw [first.sumMass_divide, lifted.normalized]
    exact one_div_pos.mpr positive

/-- The lift and its inverse are exact on the declared domains. -/
def projective :
    {w : Atom → F // law.Feasible w ∧ 0 < first.sumMass second w} ≃
      {x : Atom → F // law.Lifted first second x} where
  toFun w := ⟨divide w.val (first.sumMass second w.val), law.lift first second w.property.1 w.property.2⟩
  invFun x := ⟨divide x.val (total x.val), law.recover first second x.property⟩
  left_inv w := by
    apply Subtype.ext
    change divide (divide w.val (first.sumMass second w.val))
      (total (divide w.val (first.sumMass second w.val))) = w.val
    rw [total_divide, w.property.1.one]
    funext atom
    dsimp only [divide]
    field_simp [w.property.2.ne']
  right_inv x := by
    apply Subtype.ext
    change divide (divide x.val (total x.val))
      (first.sumMass second (divide x.val (total x.val))) = x.val
    rw [first.sumMass_divide, x.property.normalized]
    funext atom
    dsimp only [divide]
    field_simp [x.property.total_positive.ne']

private def average (left right : Atom → F) : Atom → F :=
  divide (fun atom => left atom + right atom) 2

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem evaluate_average (row left right : Atom → F) :
    evaluate row (average left right) = (evaluate row left + evaluate row right) / 2 := by
  rw [average, evaluate_divide]
  simp only [evaluate, mul_add, Finset.sum_add_distrib]

private theorem feasible_average {left right : Atom → F}
    (leftOk : law.Feasible left) (rightOk : law.Feasible right) :
    law.Feasible (average left right) where
  nonnegative := fun atom => div_nonneg
    (add_nonneg (leftOk.nonnegative atom) (rightOk.nonnegative atom)) (by norm_num)
  one := by
    have averageTotal : total (average left right) = (total left + total right) / 2 := by
      rw [average, total_divide]
      simp only [total, Finset.sum_add_distrib]
    rw [averageTotal, leftOk.one, rightOk.one]
    norm_num
  upper := by intro i; rw [evaluate_average]; linarith only [leftOk.upper i, rightOk.upper i]
  equality := by intro i; rw [evaluate_average, leftOk.equality, rightOk.equality]; ring

/-- Individual positive witnesses yield one jointly positive law by averaging. -/
theorem common_support_iff :
    (∃ w, law.Feasible w ∧ first.CommonPositive second w) ↔
      (∃ w, law.Feasible w ∧ 0 < evaluate first.report w) ∧
      (∃ w, law.Feasible w ∧ 0 < evaluate second.report w) := by
  constructor
  · rintro ⟨w, feasible, both⟩
    exact ⟨⟨w, feasible, both.1⟩, ⟨w, feasible, both.2⟩⟩
  · rintro ⟨⟨left, leftOk, positiveLeft⟩, ⟨right, rightOk, positiveRight⟩⟩
    refine ⟨average left right, law.feasible_average leftOk rightOk, ?_, ?_⟩
    · rw [evaluate_average]
      obtain ⟨lower, upper⟩ := first.hit_bounds right rightOk.nonnegative
      linarith only [positiveLeft, lower.trans upper]
    · rw [evaluate_average]
      obtain ⟨lower, upper⟩ := second.hit_bounds left leftOk.nonnegative
      linarith only [positiveRight, lower.trans upper]

/-- Projective bounding preserves all jointly possible conditional contrasts. -/
theorem bound_iff_lifted (e : F) :
    (∀ w, law.Feasible w → first.CommonPositive second w → first.contrast second w ≤ e) ↔
      (∀ x, law.Lifted first second x → first.CommonPositive second x → first.contrast second x ≤ e) := by
  constructor
  · intro bound x lifted both
    have scale := lifted.total_positive
    have recovered := (law.recover first second lifted).1
    have positiveReports := (first.commonPositive_divide second scale).2 both
    have result := bound _ recovered positiveReports
    rwa [first.contrast_divide second scale both] at result
  · intro bound w feasible both
    have scale : 0 < first.sumMass second w := add_pos both.1 both.2
    have lifted := law.lift first second feasible scale
    have positiveReports := (first.commonPositive_divide second scale).2 both
    have result := bound _ lifted positiveReports
    rwa [first.contrast_divide second scale both] at result

end Law

namespace Controls

private def visible : ReportRows ℚ (Fin 2) where
  report := ![1, 0]
  jointHit := ![1, 0]
  contained := by intro atom; fin_cases atom <;> norm_num

private def freeLaw : Law ℚ (Fin 2) Empty Empty where
  upperRow := Empty.elim
  upperBound := Empty.elim
  equalityRow := Empty.elim
  equalityValue := Empty.elim

/-- The protected readouts stay fixed while a negative coefficient of any
positive magnitude on the shared-null atom produces unbounded error. -/
theorem null_amplifies {error cap : ℚ} (small : 0 < error) (limit : 0 ≤ cap) :
    ∃ weights : Fin 2 → ℚ, freeLaw.Lifted visible visible weights ∧
      evaluate visible.report weights = 1 / 2 ∧ cap < error * weights 1 := by
  let nullMass := (cap + 1) / error
  let weights : Fin 2 → ℚ := ![1 / 2, nullMass]
  have safeNull : 0 ≤ nullMass := div_nonneg (by linarith only [limit]) small.le
  have cancels : error * nullMass = cap + 1 := by
    dsimp only [nullMass]
    field_simp [small.ne']
  refine ⟨weights, ⟨?_, ?_, fun i => i.elim, fun i => i.elim⟩, ?_, ?_⟩
  · intro atom
    fin_cases atom
    · norm_num [weights]
    · exact safeNull
  · norm_num [ReportRows.sumMass, evaluate, visible, weights, Fin.sum_univ_succ]
  · norm_num [evaluate, visible, weights, Fin.sum_univ_succ]
  · change cap < error * nullMass
    rw [cancels]
    linarith

end Controls

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.ReportRows.bound_iff_slack' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReportRows.bound_iff_slack

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.ReportRows.slack_at_left_null' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReportRows.slack_at_left_null

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.ReportRows.slack_at_right_null' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReportRows.slack_at_right_null

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.Law.projective' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.projective

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.Law.common_support_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.common_support_iff

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.Law.bound_iff_lifted' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.bound_iff_lifted

/-- info: 'Navier.SharedPriorContrast.ProjectivePrior.Controls.null_amplifies' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.null_amplifies

end Navier.SharedPriorContrast.ProjectivePrior
