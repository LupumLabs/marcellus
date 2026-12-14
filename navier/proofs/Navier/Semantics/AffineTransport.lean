import Navier.Semantics.AmountComparison
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Affine reconstruction error for conservative Metzler dynamics. -/

namespace Navier.Semantics.AffineTransport

open AmountComparison Set

noncomputable section

variable {P : Type*} [Fintype P]

def path (source slope : P → ℝ) (time : ℝ) : P → ℝ := source + time • slope

def defect (operator : (P → ℝ) →L[ℝ] (P → ℝ)) (source slope : P → ℝ) (time : ℝ) : P → ℝ :=
  slope - operator (path source slope time)

def budget (intercept slope time : ℝ) : ℝ := time * intercept + time ^ 2 / 2 * slope

omit [Fintype P] in
theorem defect_split (operator : (P → ℝ) →L[ℝ] (P → ℝ)) (source slope : P → ℝ) (time : ℝ) :
    defect operator source slope time = (slope - operator source) + (-time) • operator slope := by
  ext i
  simp only [defect, path, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem defect_bound (operator : (P → ℝ) →L[ℝ] (P → ℝ)) (source slope : P → ℝ)
    {time : ℝ} (nonnegative : 0 ≤ time) :
    amount (defect operator source slope time) ≤
      amount (slope - operator source) + time * amount (operator slope) := by
  rw [defect_split]
  simpa only [amount_smul, abs_neg, abs_of_nonneg nonnegative] using
    amount_add (slope - operator source) ((-time) • operator slope)

theorem budget_derivative (intercept slope time : ℝ) :
    HasDerivAt (budget intercept slope) (intercept + time * slope) time := by
  convert! ((hasDerivAt_id time).mul_const intercept).add
    ((((hasDerivAt_id time).pow 2).div_const 2).mul_const slope) using 1
  simp

variable [DecidableEq P]

theorem trajectory_error (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (metzler : Minerva.Petri.Metzler operator) (mass : ∀ q, ∑ i, operator q i = 0)
    (source slope : P → ℝ) {reference : ℝ → P → ℝ} {h initialError : ℝ}
    (continuous : ∀ i, ContinuousOn (fun t => reference t i) (Icc 0 h))
    (derivative : ∀ t ∈ Ico 0 h, ∀ i,
      HasDerivWithinAt (fun u => reference u i) (operator (reference t) i) (Ici t) t)
    (initial : amount (source - reference 0) ≤ initialError) :
    ∀ t ∈ Icc 0 h, amount (path source slope t - reference t) ≤
      initialError + budget (amount (slope - operator source)) (amount (operator slope)) t := by
  let residual := defect operator source slope
  apply trajectory_bound (e := fun t => path source slope t - reference t)
    (v := fun t => operator (path source slope t - reference t) + residual t)
    (D := fun t => amount (slope - operator source) + t * amount (operator slope))
    (fun i => (by unfold path; fun_prop : ContinuousOn (fun t => path source slope t i) (Icc 0 h)).sub (continuous i))
    ?_ ?_ ?_ (by unfold budget; fun_prop) ?_
  · intro t ht i
    convert! ((((hasDerivAt_id t).mul_const (slope i)).const_add (source i)).hasDerivWithinAt
      (s := Ici t)).sub (derivative t ht i) using 1
    simp only [residual, defect, map_sub, Pi.add_apply, Pi.sub_apply]
    ring
  · intro t ht
    obtain ⟨δ, positive, contracts⟩ := euler_contracts operator metzler mass
    refine ⟨δ, positive, ?_⟩
    intro step nonnegative small
    rw [smul_add, ← add_assoc]
    apply (amount_add _ _).trans
    rw [amount_smul, abs_of_nonneg nonnegative]
    exact add_le_add (contracts step nonnegative small _)
      (mul_le_mul_of_nonneg_left (defect_bound operator source slope ht.1) nonnegative)
  · simpa [path, budget] using initial
  · intro t _
    exact ((budget_derivative _ _ t).const_add initialError).hasDerivWithinAt

theorem endpoint_error (operator : (P → ℝ) →L[ℝ] (P → ℝ))
    (metzler : Minerva.Petri.Metzler operator) (mass : ∀ q, ∑ i, operator q i = 0)
    (source slope actual : P → ℝ) {reference : ℝ → P → ℝ} {h initialError : ℝ}
    (duration : 0 ≤ h) (continuous : ∀ i, ContinuousOn (fun t => reference t i) (Icc 0 h))
    (derivative : ∀ t ∈ Ico 0 h, ∀ i,
      HasDerivWithinAt (fun u => reference u i) (operator (reference t) i) (Ici t) t)
    (initial : amount (source - reference 0) ≤ initialError) :
    amount (actual - reference h) ≤ initialError +
      budget (amount (slope - operator source)) (amount (operator slope)) h +
      amount (actual - path source slope h) :=
  (AmountComparison.endpoint_error actual (path source slope h) (reference h)).trans
    (add_le_add (trajectory_error operator metzler mass source slope continuous derivative initial h
      ⟨duration, le_rfl⟩) le_rfl)

end
end Navier.Semantics.AffineTransport

/-- info: 'Navier.Semantics.AffineTransport.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.path
/-- info: 'Navier.Semantics.AffineTransport.defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.defect
/-- info: 'Navier.Semantics.AffineTransport.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.budget
/-- info: 'Navier.Semantics.AffineTransport.defect_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.defect_split
/-- info: 'Navier.Semantics.AffineTransport.defect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.defect_bound
/-- info: 'Navier.Semantics.AffineTransport.budget_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.budget_derivative
/-- info: 'Navier.Semantics.AffineTransport.trajectory_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.trajectory_error
/-- info: 'Navier.Semantics.AffineTransport.endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AffineTransport.endpoint_error
