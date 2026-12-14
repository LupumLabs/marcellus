import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Basic

/-! Exact replay boundaries for rational trace transfers and shared energy budgets. -/

namespace Max.TraceTransferCertificates

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

noncomputable section

abbrev Trace := ℝ × ℝ

def traceCoordinates (z : Trace) : Fin 2 → ℝ := Fin.cases z.1 (fun _ => z.2)

@[simp] theorem traceCoordinates_first (z : Trace) : traceCoordinates z 0 = z.1 := rfl

@[simp] theorem traceCoordinates_second (z : Trace) : traceCoordinates z 1 = z.2 := rfl

private theorem traceCoordinates_smul (a : ℝ) (z : Trace) (i : Fin 2) :
    traceCoordinates (a • z) i = a * traceCoordinates z i :=
  Fin.cases rfl (fun _ => rfl) i

def traceNormSq (z : Trace) : ℝ := z.1 ^ 2 + z.2 ^ 2

@[simp] theorem traceNormSq_zero : traceNormSq 0 = 0 := by simp [traceNormSq]

theorem traceNormSq_nonnegative (z : Trace) : 0 ≤ traceNormSq z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem traceNormSq_positive {z : Trace} (nonzero : z ≠ 0) : 0 < traceNormSq z := by
  by_cases first : z.1 = 0
  · have second : z.2 ≠ 0 := fun zero => nonzero (Prod.ext first zero)
    simpa [traceNormSq, first] using sq_pos_of_ne_zero second
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero first) (sq_nonneg _)

theorem traceNormSq_smul (a : ℝ) (z : Trace) :
    traceNormSq (a • z) = a ^ 2 * traceNormSq z := by
  change (a * z.1) ^ 2 + (a * z.2) ^ 2 = a ^ 2 * (z.1 ^ 2 + z.2 ^ 2)
  ring

/-- Both local inequalities use one rational polynomial whose degree exceeds
the denominator degree by six. -/
structure RationalTransfer where
  numerator : MvPolynomial (Fin 2) ℚ
  exponent : ℕ
  homogeneous : numerator.IsHomogeneous (6 + 2 * exponent)

namespace RationalTransfer

variable (transfer : RationalTransfer)

def evalNumerator (z : Trace) : ℝ :=
  transfer.numerator.eval₂ (Rat.castHom ℝ) (traceCoordinates z)

theorem evalNumerator_smul (a : ℝ) (z : Trace) :
    transfer.evalNumerator (a • z) =
      a ^ (6 + 2 * transfer.exponent) * transfer.evalNumerator z := by
  unfold evalNumerator
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d inSupport => ?_
  have degree : (∑ i : Fin 2, d i) = 6 + 2 * transfer.exponent := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finsupp.sum_fintype d (fun _ n => n) (fun _ => rfl)] using
      transfer.homogeneous (MvPolynomial.mem_support_iff.mp inSupport)
  simp_rw [traceCoordinates_smul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, degree]
  ring

@[simp] theorem evalNumerator_zero : transfer.evalNumerator 0 = 0 := by
  simpa [zero_pow (by omega : 6 + 2 * transfer.exponent ≠ 0)] using
    transfer.evalNumerator_smul 0 0

def denominator (z : Trace) : ℝ := traceNormSq z ^ transfer.exponent

theorem denominator_nonnegative (z : Trace) : 0 ≤ transfer.denominator z :=
  pow_nonneg (traceNormSq_nonnegative z) _

theorem denominator_positive {z : Trace} (nonzero : z ≠ 0) :
    0 < transfer.denominator z :=
  pow_pos (traceNormSq_positive nonzero) _

/-- The designated value at zero is part of the transfer semantics. -/
def value (z : Trace) : ℝ :=
  if z = 0 then 0 else transfer.evalNumerator z / transfer.denominator z

@[simp] theorem value_zero : transfer.value 0 = 0 := by simp [value]

theorem value_eq_div (z : Trace) :
    transfer.value z = transfer.evalNumerator z / transfer.denominator z := by
  by_cases zero : z = 0
  · simp [zero]
  · simp [value, zero]

theorem denominator_mul_value (z : Trace) :
    transfer.denominator z * transfer.value z = transfer.evalNumerator z := by
  by_cases zero : z = 0
  · simp [zero]
  · rw [value_eq_div, mul_div_cancel₀ _ (transfer.denominator_positive zero).ne']

variable {X Y : Type*} {left : X → Trace → ℝ} {right : Y → Trace → ℝ}

/-- The cleared local forms can be verified by any exact nonnegativity proof. -/
structure Cleared (left : X → Trace → ℝ) (right : Y → Trace → ℝ) : Prop where
  left_nonnegative : ∀ x z, 0 ≤ transfer.denominator z * left x z + transfer.evalNumerator z
  right_nonnegative : ∀ y z, 0 ≤ transfer.denominator z * right y z - transfer.evalNumerator z

/-- Replay also verifies the original local residuals on the zero trace fiber. -/
structure Accepted (left : X → Trace → ℝ) (right : Y → Trace → ℝ) : Prop where
  cleared : transfer.Cleared left right
  left_zero_nonnegative : ∀ x, 0 ≤ left x 0
  right_zero_nonnegative : ∀ y, 0 ≤ right y 0

theorem clearing_vanishes_at_zero (positiveExponent : 0 < transfer.exponent) (a b : ℝ) :
    transfer.denominator 0 * a + transfer.evalNumerator 0 = 0 ∧
      transfer.denominator 0 * b - transfer.evalNumerator 0 = 0 := by
  simp [denominator, zero_pow (Nat.ne_of_gt positiveExponent)]

private theorem left_clearing_identity (x : X) (z : Trace) :
    transfer.denominator z * (left x z + transfer.value z) =
      transfer.denominator z * left x z + transfer.evalNumerator z := by
  rw [mul_add, transfer.denominator_mul_value]

private theorem right_clearing_identity (y : Y) (z : Trace) :
    transfer.denominator z * (right y z - transfer.value z) =
      transfer.denominator z * right y z - transfer.evalNumerator z := by
  rw [mul_sub, transfer.denominator_mul_value]

theorem Cleared.left_off_zero {transfer : RationalTransfer} (cleared : transfer.Cleared left right)
    (x : X) {z : Trace} (nonzero : z ≠ 0) : 0 ≤ left x z + transfer.value z := by
  apply nonneg_of_mul_nonneg_right _ (transfer.denominator_positive nonzero)
  rw [transfer.left_clearing_identity]
  exact cleared.left_nonnegative x z

theorem Cleared.right_off_zero {transfer : RationalTransfer} (cleared : transfer.Cleared left right)
    (y : Y) {z : Trace} (nonzero : z ≠ 0) : 0 ≤ right y z - transfer.value z := by
  apply nonneg_of_mul_nonneg_right _ (transfer.denominator_positive nonzero)
  rw [transfer.right_clearing_identity]
  exact cleared.right_nonnegative y z

/-- For exponent zero the denominator is one on the zero trace fiber too. -/
theorem Cleared.accepted_of_exponent_zero {transfer : RationalTransfer}
    (cleared : transfer.Cleared left right) (exponentZero : transfer.exponent = 0) :
    transfer.Accepted left right := by
  refine ⟨cleared, ?_, ?_⟩
  · intro x
    simpa [denominator, exponentZero] using cleared.left_nonnegative x 0
  · intro y
    simpa [denominator, exponentZero] using cleared.right_nonnegative y 0

/-- The checked conditions are equivalent to the desired pointwise bounds for
the specified transfer, including at the shared origin. -/
theorem accepted_iff : transfer.Accepted left right ↔
    (∀ x z, 0 ≤ left x z + transfer.value z) ∧ (∀ y z, 0 ≤ right y z - transfer.value z) := by
  constructor
  · intro accepted
    constructor
    · intro x z
      by_cases zero : z = 0
      · simpa [zero] using accepted.left_zero_nonnegative x
      · exact accepted.cleared.left_off_zero x zero
    · intro y z
      by_cases zero : z = 0
      · simpa [zero] using accepted.right_zero_nonnegative y
      · exact accepted.cleared.right_off_zero y zero
  · rintro ⟨leftBound, rightBound⟩
    refine ⟨⟨?_, ?_⟩, fun x => by simpa using leftBound x 0, fun y => by simpa using rightBound y 0⟩
    · intro x z
      rw [← transfer.left_clearing_identity]
      exact mul_nonneg (transfer.denominator_nonnegative z) (leftBound x z)
    · intro y z
      rw [← transfer.right_clearing_identity]
      exact mul_nonneg (transfer.denominator_nonnegative z) (rightBound y z)

theorem Accepted.joint_nonnegative {transfer : RationalTransfer}
    (accepted : transfer.Accepted left right) (x : X) (y : Y) (z : Trace) :
    0 ≤ left x z + right y z := by
  obtain ⟨leftBound, rightBound⟩ := transfer.accepted_iff.mp accepted
  linarith only [leftBound x z, rightBound y z]

theorem value_smul (a : ℝ) (z : Trace) :
    transfer.value (a • z) = a ^ 6 * transfer.value z := by
  by_cases zero : a = 0
  · simp [zero]
  rw [value_eq_div, value_eq_div, evalNumerator_smul, denominator, denominator, traceNormSq_smul,
    pow_add, pow_mul, mul_pow]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ zero))]

private theorem nonnegative_at_zero {f : ℝ → ℝ} (continuous : ContinuousAt f 0)
    (offZero : ∀ a, a ≠ 0 → 0 ≤ f a) : 0 ≤ f 0 := by
  have limit : ContinuousWithinAt f ({0}ᶜ : Set ℝ) 0 := continuous.continuousWithinAt
  apply ge_of_tendsto limit
  exact eventually_nhdsWithin_iff.2 (Eventually.of_forall fun a ha => offZero a ha)

/-- Recover the zero fiber by approaching it along one nonzero trace ray.
On the ray, the transfer is a sixth power times its value at the fixed trace. -/
theorem Cleared.accepted_of_continuous {transfer : RationalTransfer}
    (cleared : transfer.Cleared left right)
    (leftContinuous : ∀ x, ContinuousAt (left x) 0)
    (rightContinuous : ∀ y, ContinuousAt (right y) 0) :
    transfer.Accepted left right := by
  let axis : Trace := (1, 0)
  have axisNonzero : axis ≠ 0 := by
    intro zero
    have first := congrArg Prod.fst zero
    norm_num [axis] at first
  have rayContinuous : Continuous (fun a : ℝ => a • axis) := continuous_id.smul continuous_const
  have transferOnRay : Continuous (fun a : ℝ => a ^ 6 * transfer.value axis) :=
    (continuous_id.pow 6).mul continuous_const
  refine ⟨cleared, ?_, ?_⟩
  · intro x
    have residualOnRay : ContinuousAt (fun a : ℝ => left x (a • axis)) 0 := by
      exact (leftContinuous x).comp_of_eq rayContinuous.continuousAt (zero_smul ℝ axis)
    have continuous : ContinuousAt (fun a : ℝ => left x (a • axis) + a ^ 6 * transfer.value axis) 0 :=
      residualOnRay.add transferOnRay.continuousAt
    have bound := nonnegative_at_zero continuous (by
      intro a nonzero
      simpa only [transfer.value_smul] using cleared.left_off_zero x (smul_ne_zero nonzero axisNonzero))
    simpa using bound
  · intro y
    have residualOnRay : ContinuousAt (fun a : ℝ => right y (a • axis)) 0 := by
      exact (rightContinuous y).comp_of_eq rayContinuous.continuousAt (zero_smul ℝ axis)
    have continuous : ContinuousAt (fun a : ℝ => right y (a • axis) - a ^ 6 * transfer.value axis) 0 :=
      residualOnRay.sub transferOnRay.continuousAt
    have bound := nonnegative_at_zero continuous (by
      intro a nonzero
      simpa only [transfer.value_smul] using cleared.right_off_zero y (smul_ne_zero nonzero axisNonzero))
    simpa using bound

end RationalTransfer

/-- The projection uses one shared budget for both energy constraints. -/
theorem energy_budget_iff {left right : ℝ} (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) :
    left + right ≤ 1 ↔ ∃ τ : ℝ, τ ∈ Set.Icc 0 1 ∧ left ≤ τ ∧ right ≤ 1 - τ := by
  constructor
  · intro total
    refine ⟨left, ⟨leftNonnegative, ?_⟩, le_rfl, ?_⟩
    · linarith only [total, rightNonnegative]
    · linarith only [total]
  · rintro ⟨τ, _, leftBound, rightBound⟩
    linarith only [leftBound, rightBound]

structure PatchForms (X Y : Type*) where
  leftEnergy : X → Trace → ℝ
  rightEnergy : Y → Trace → ℝ
  leftMoment : X → Trace → ℝ
  rightMoment : Y → Trace → ℝ
  leftEnergy_nonnegative : ∀ x z, 0 ≤ leftEnergy x z
  rightEnergy_nonnegative : ∀ y z, 0 ≤ rightEnergy y z

namespace PatchForms

variable {X Y : Type*} (forms : PatchForms X Y)

def energy (x : X) (y : Y) (z : Trace) : ℝ := forms.leftEnergy x z + forms.rightEnergy y z

def moment (x : X) (y : Y) (z : Trace) : ℝ := forms.leftMoment x z + forms.rightMoment y z

theorem additive_bound_of_rational_transfer {transfer : RationalTransfer} {target : ℝ}
    (accepted : transfer.Accepted
      (fun x z => target * forms.leftEnergy x z ^ 3 - forms.leftMoment x z)
      (fun y z => target * forms.rightEnergy y z ^ 3 - forms.rightMoment y z))
    (x : X) (y : Y) (z : Trace) :
    forms.moment x y z ≤ target * (forms.leftEnergy x z ^ 3 + forms.rightEnergy y z ^ 3) := by
  rw [moment, mul_add]
  linarith only [accepted.joint_nonnegative x y z]

theorem energy_nonnegative (x : X) (y : Y) (z : Trace) : 0 ≤ forms.energy x y z :=
  add_nonneg (forms.leftEnergy_nonnegative x z) (forms.rightEnergy_nonnegative y z)

theorem unit_energy_iff_budget (x : X) (y : Y) (z : Trace) :
    forms.energy x y z ≤ 1 ↔
      ∃ τ : ℝ, τ ∈ Set.Icc 0 1 ∧ forms.leftEnergy x z ≤ τ ∧ forms.rightEnergy y z ≤ 1 - τ :=
  energy_budget_iff (forms.leftEnergy_nonnegative x z) (forms.rightEnergy_nonnegative y z)

/-- A split of the lifted constant objective on the common trace and budget.
The local proofs apply on each local energy domain. -/
structure LiftedCertificate (target : ℝ) where
  split : Trace → ℝ → ℝ
  left_nonnegative : ∀ x z τ, τ ∈ Set.Icc 0 1 → forms.leftEnergy x z ≤ τ →
    0 ≤ split z τ - forms.leftMoment x z
  right_nonnegative : ∀ y z τ, τ ∈ Set.Icc 0 1 → forms.rightEnergy y z ≤ 1 - τ →
    0 ≤ target - split z τ - forms.rightMoment y z

theorem LiftedCertificate.unit_energy_bound {forms : PatchForms X Y} {target : ℝ}
    (certificate : forms.LiftedCertificate target) (x : X) (y : Y) (z : Trace)
    (unitEnergy : forms.energy x y z ≤ 1) : forms.moment x y z ≤ target := by
  obtain ⟨τ, interval, leftBound, rightBound⟩ := (forms.unit_energy_iff_budget x y z).mp unitEnergy
  unfold moment
  linarith only [certificate.left_nonnegative x z τ interval leftBound,
    certificate.right_nonnegative y z τ interval rightBound]

/-- Scaling takes a positive-energy state to the unit energy sphere. The zero
energy case only requires that its total moment be nonpositive. -/
theorem full_bound_of_unit_energy_bound [SMul ℝ X] [SMul ℝ Y] {target : ℝ}
    (quadratic : ∀ (a : ℝ) x y z,
      forms.energy (a • x) (a • y) (a • z) = a ^ 2 * forms.energy x y z)
    (sextic : ∀ (a : ℝ) x y z,
      forms.moment (a • x) (a • y) (a • z) = a ^ 6 * forms.moment x y z)
    (zeroEnergy : ∀ x y z, forms.energy x y z = 0 → forms.moment x y z ≤ 0)
    (unitBound : ∀ x y z, forms.energy x y z ≤ 1 → forms.moment x y z ≤ target)
    (x : X) (y : Y) (z : Trace) : forms.moment x y z ≤ target * forms.energy x y z ^ 3 := by
  rcases (forms.energy_nonnegative x y z).eq_or_lt with zero | positive
  · simpa [← zero] using zeroEnergy x y z zero.symm
  · let e := forms.energy x y z
    let a := (Real.sqrt e)⁻¹
    have rootNonzero : Real.sqrt e ≠ 0 := (Real.sqrt_pos.2 positive).ne'
    have normalization : a ^ 2 * e = 1 := calc
      _ = a ^ 2 * (Real.sqrt e) ^ 2 := congrArg (a ^ 2 * ·) (Real.sq_sqrt positive.le).symm
      _ = (a * Real.sqrt e) ^ 2 := (mul_pow ..).symm
      _ = 1 := by simp [a, rootNonzero]
    have scaledBound := unitBound (a • x) (a • y) (a • z) (by rw [quadratic, normalization])
    rw [sextic] at scaledBound
    have undoScaling : e ^ 3 * a ^ 6 = 1 := calc
      _ = (a ^ 2 * e) ^ 3 := by ring
      _ = 1 := by rw [normalization, one_pow]
    calc
      forms.moment x y z = e ^ 3 * (a ^ 6 * forms.moment x y z) := by
        rw [← mul_assoc, undoScaling, one_mul]
      _ ≤ e ^ 3 * target := mul_le_mul_of_nonneg_left scaledBound (pow_nonneg positive.le _)
      _ = target * forms.energy x y z ^ 3 := mul_comm _ _

/-- For a nonnegative target, the unit-energy and full-space inequalities
have the same feasibility threshold. -/
theorem unit_energy_bound_iff_full_bound [SMul ℝ X] [SMul ℝ Y] {target : ℝ}
    (targetNonnegative : 0 ≤ target)
    (quadratic : ∀ (a : ℝ) x y z,
      forms.energy (a • x) (a • y) (a • z) = a ^ 2 * forms.energy x y z)
    (sextic : ∀ (a : ℝ) x y z,
      forms.moment (a • x) (a • y) (a • z) = a ^ 6 * forms.moment x y z)
    (zeroEnergy : ∀ x y z, forms.energy x y z = 0 → forms.moment x y z ≤ 0) :
    (∀ x y z, forms.energy x y z ≤ 1 → forms.moment x y z ≤ target) ↔
      ∀ x y z, forms.moment x y z ≤ target * forms.energy x y z ^ 3 := by
  refine ⟨forms.full_bound_of_unit_energy_bound quadratic sextic zeroEnergy, ?_⟩
  intro full x y z unitEnergy
  calc
    forms.moment x y z ≤ target * forms.energy x y z ^ 3 := full x y z
    _ ≤ target * 1 ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (forms.energy_nonnegative x y z) unitEnergy _) targetNonnegative
    _ = target := by rw [one_pow, mul_one]

end PatchForms

end

end Max.TraceTransferCertificates
