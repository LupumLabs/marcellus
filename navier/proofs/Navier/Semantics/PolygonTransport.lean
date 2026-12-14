import Navier.Semantics.AffineTransport

/-! A continuous node-to-node path on the normalized interval. The endpoint
residuals include the physical duration in the supplied conservative operator. -/

namespace Navier.Semantics.PolygonTransport

open AmountComparison Set

noncomputable section

variable {P : Type*} [Fintype P]

def path (first last : P → ℝ) (parameter : ℝ) : P → ℝ :=
  AffineTransport.path first (last - first) parameter

def residual (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (first last : P → ℝ) (parameter : ℝ) : P → ℝ :=
  last - first - operator (path first last parameter)

def budget (firstResidual lastResidual parameter : ℝ) : ℝ :=
  (parameter - parameter ^ 2 / 2) * firstResidual +
    (parameter ^ 2 / 2) * lastResidual

omit [Fintype P] in
theorem path_zero (first last : P → ℝ) : path first last 0 = first := by
  simp [path, AffineTransport.path]

omit [Fintype P] in
theorem path_one (first last : P → ℝ) : path first last 1 = last := by
  simp [path, AffineTransport.path]

omit [Fintype P] in
theorem path_convex (first last : P → ℝ) (parameter : ℝ) :
    path first last parameter = (1 - parameter) • first + parameter • last := by
  ext i
  simp only [path, AffineTransport.path, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

omit [Fintype P] in
theorem path_continuous (first last : P → ℝ) : Continuous (path first last) := by
  unfold path AffineTransport.path
  fun_prop

omit [Fintype P] in
theorem path_same (node : P → ℝ) (parameter : ℝ) : path node node parameter = node := by
  simp [path, AffineTransport.path]

omit [Fintype P] in
/-- A normalized node path can represent a zero-time physical cut only if its
two stored nodes coincide, even before continuity of the physical path is asked for. -/
theorem zero_duration_factorization (first last : P → ℝ) (physical : ℝ → P → ℝ)
    (represents : ∀ parameter ∈ Icc 0 1, path first last parameter = physical (0 * parameter)) :
    first = last := by
  have start := represents 0 ⟨le_rfl, by norm_num⟩
  have finish := represents 1 ⟨by norm_num, le_rfl⟩
  simp only [path_zero, path_one, zero_mul] at start finish
  exact start.trans finish.symm

omit [Fintype P] in
theorem residual_interpolate (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (first last : P → ℝ) (parameter : ℝ) :
    residual operator first last parameter =
      (1 - parameter) • residual operator first last 0 +
        parameter • residual operator first last 1 := by
  ext i
  simp only [residual, path, AffineTransport.path, map_add, map_sub, map_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem residual_bound (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (first last : P → ℝ) {parameter : ℝ} (within : parameter ∈ Icc 0 1) :
    amount (residual operator first last parameter) ≤
      (1 - parameter) * amount (residual operator first last 0) +
        parameter * amount (residual operator first last 1) := by
  rw [residual_interpolate]
  simpa only [amount_smul, abs_of_nonneg (sub_nonneg.mpr within.2),
    abs_of_nonneg within.1] using
    amount_add ((1 - parameter) • residual operator first last 0)
      (parameter • residual operator first last 1)

theorem budget_nonnegative {firstResidual lastResidual parameter : ℝ}
    (firstNonnegative : 0 ≤ firstResidual) (lastNonnegative : 0 ≤ lastResidual)
    (within : parameter ∈ Icc 0 1) : 0 ≤ budget firstResidual lastResidual parameter := by
  have coefficient : 0 ≤ parameter - parameter ^ 2 / 2 := by
    nlinarith [mul_nonneg within.1 (sub_nonneg.mpr within.2)]
  exact add_nonneg (mul_nonneg coefficient firstNonnegative)
    (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) lastNonnegative)

theorem budget_terminal (firstResidual lastResidual : ℝ) :
    budget firstResidual lastResidual 1 = (firstResidual + lastResidual) / 2 := by
  unfold budget
  ring

theorem budget_le_terminal {firstResidual lastResidual parameter : ℝ}
    (firstNonnegative : 0 ≤ firstResidual) (lastNonnegative : 0 ≤ lastResidual)
    (within : parameter ∈ Icc 0 1) :
    budget firstResidual lastResidual parameter ≤ (firstResidual + lastResidual) / 2 := by
  have firstCoefficient : parameter - parameter ^ 2 / 2 ≤ 1 / 2 := by
    nlinarith [sq_nonneg (1 - parameter)]
  have lastCoefficient : parameter ^ 2 / 2 ≤ 1 / 2 := by
    nlinarith [mul_nonneg within.1 (sub_nonneg.mpr within.2)]
  have bound := add_le_add
    (mul_le_mul_of_nonneg_right firstCoefficient firstNonnegative)
    (mul_le_mul_of_nonneg_right lastCoefficient lastNonnegative)
  unfold budget
  nlinarith [bound]

theorem budget_derivative (firstResidual lastResidual parameter : ℝ) :
    HasDerivAt (budget firstResidual lastResidual)
      ((1 - parameter) * firstResidual + parameter * lastResidual) parameter := by
  convert! (((hasDerivAt_id parameter).sub
    (((hasDerivAt_id parameter).pow 2).div_const 2)).mul_const firstResidual).add
    ((((hasDerivAt_id parameter).pow 2).div_const 2).mul_const lastResidual) using 1
  simp

variable [DecidableEq P]

omit [Fintype P] in
theorem metzler_smul (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (metzler : Minerva.Petri.Metzler operator) {duration : ℝ} (nonnegative : 0 ≤ duration) :
    Minerva.Petri.Metzler (duration • operator) := by
  intro i j different
  change 0 ≤ duration * operator (Pi.single j 1) i
  exact mul_nonneg nonnegative (metzler i j different)

omit [DecidableEq P] in
theorem mass_smul (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (mass : ∀ q, ∑ i, operator q i = 0) (duration : ℝ) (q : P → ℝ) :
    ∑ i, (duration • operator) q i = 0 := by
  change ∑ i, duration * operator q i = 0
  rw [← Finset.mul_sum, mass, mul_zero]

theorem trajectory_error (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (metzler : Minerva.Petri.Metzler operator) (mass : ∀ q, ∑ i, operator q i = 0)
    (first last : P → ℝ) {reference : ℝ → P → ℝ} {initialError : ℝ}
    (continuous : ∀ i, ContinuousOn (fun parameter => reference parameter i) (Icc 0 1))
    (derivative : ∀ parameter ∈ Ico 0 1, ∀ i,
      HasDerivWithinAt (fun value => reference value i)
        (operator (reference parameter) i) (Ici parameter) parameter)
    (initial : amount (first - reference 0) ≤ initialError) :
    ∀ parameter ∈ Icc 0 1, amount (path first last parameter - reference parameter) ≤
      initialError + budget (amount (residual operator first last 0))
        (amount (residual operator first last 1)) parameter := by
  apply trajectory_bound (e := fun parameter => path first last parameter - reference parameter)
    (v := fun parameter => operator (path first last parameter - reference parameter) +
      residual operator first last parameter)
    (D := fun parameter => (1 - parameter) * amount (residual operator first last 0) +
      parameter * amount (residual operator first last 1))
    (fun i => (by unfold path AffineTransport.path; fun_prop :
      ContinuousOn (fun parameter => path first last parameter i) (Icc 0 1)).sub (continuous i))
    ?_ ?_ ?_ (by unfold budget; fun_prop) ?_
  · intro parameter within i
    convert! ((((hasDerivAt_id parameter).mul_const (last i - first i)).const_add
      (first i)).hasDerivWithinAt (s := Ici parameter)).sub (derivative parameter within i) using 1
    simp only [residual, map_sub, Pi.add_apply, Pi.sub_apply]
    ring
  · intro parameter within
    obtain ⟨δ, positive, contracts⟩ := euler_contracts operator metzler mass
    refine ⟨δ, positive, ?_⟩
    intro step nonnegative small
    rw [smul_add, ← add_assoc]
    apply (amount_add _ _).trans
    rw [amount_smul, abs_of_nonneg nonnegative]
    exact add_le_add (contracts step nonnegative small _)
      (mul_le_mul_of_nonneg_left (residual_bound operator first last
        ⟨within.1, within.2.le⟩) nonnegative)
  · simpa [path, AffineTransport.path, budget] using initial
  · intro parameter _
    exact ((budget_derivative _ _ parameter).const_add initialError).hasDerivWithinAt

theorem trajectory_uniform (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (metzler : Minerva.Petri.Metzler operator) (mass : ∀ q, ∑ i, operator q i = 0)
    (first last : P → ℝ) {reference : ℝ → P → ℝ} {initialError : ℝ}
    (continuous : ∀ i, ContinuousOn (fun parameter => reference parameter i) (Icc 0 1))
    (derivative : ∀ parameter ∈ Ico 0 1, ∀ i,
      HasDerivWithinAt (fun value => reference value i)
        (operator (reference parameter) i) (Ici parameter) parameter)
    (initial : amount (first - reference 0) ≤ initialError) :
    ∀ parameter ∈ Icc 0 1, amount (path first last parameter - reference parameter) ≤
      initialError + (amount (residual operator first last 0) +
        amount (residual operator first last 1)) / 2 := by
  intro parameter within
  exact (trajectory_error operator metzler mass first last continuous derivative initial
    parameter within).trans (add_le_add le_rfl (budget_le_terminal
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) within))

end
end Navier.Semantics.PolygonTransport

/-! Exact axiom reports for every public declaration in this module. -/

/-- info: 'Navier.Semantics.PolygonTransport.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.path

/-- info: 'Navier.Semantics.PolygonTransport.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.residual

/-- info: 'Navier.Semantics.PolygonTransport.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.budget

/-- info: 'Navier.Semantics.PolygonTransport.path_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.path_zero

/-- info: 'Navier.Semantics.PolygonTransport.path_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.path_one

/-- info: 'Navier.Semantics.PolygonTransport.path_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.path_convex

/-- info: 'Navier.Semantics.PolygonTransport.path_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.path_continuous

/-- info: 'Navier.Semantics.PolygonTransport.path_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.path_same

/-- info: 'Navier.Semantics.PolygonTransport.zero_duration_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.zero_duration_factorization

/-- info: 'Navier.Semantics.PolygonTransport.residual_interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.residual_interpolate

/-- info: 'Navier.Semantics.PolygonTransport.residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.residual_bound

/-- info: 'Navier.Semantics.PolygonTransport.budget_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.budget_nonnegative

/-- info: 'Navier.Semantics.PolygonTransport.budget_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.budget_terminal

/-- info: 'Navier.Semantics.PolygonTransport.budget_le_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.budget_le_terminal

/-- info: 'Navier.Semantics.PolygonTransport.budget_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.budget_derivative

/-- info: 'Navier.Semantics.PolygonTransport.metzler_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.metzler_smul

/-- info: 'Navier.Semantics.PolygonTransport.mass_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.mass_smul

/-- info: 'Navier.Semantics.PolygonTransport.trajectory_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.trajectory_error

/-- info: 'Navier.Semantics.PolygonTransport.trajectory_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PolygonTransport.trajectory_uniform
