import Max.BackwardEuler.PeriodLift
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# An exact rational period-correction certificate

The checker uses the assembled baseline and observation, the physical metrics,
and an embedding of the allowed corrections. A normal-equation witness and a
weighted Gram factor certify the correction without a numerical pseudoinverse.
-/

namespace Max.PeriodLift

open Matrix

set_option autoImplicit false

section Matrices

variable {m n p : Type*} [Fintype m] [Fintype n]

/-- Squared metric norm evaluated on exact coordinates. -/
def energy (metric : Matrix n n ℚ) (x : n → ℚ) : ℚ :=
  x ⬝ᵥ (metric *ᵥ x)

/-- The load that preserves signed work is the transfer transpose applied to
the current covector. -/
theorem transpose_work (transfer : Matrix m n ℚ) (current : m → ℚ) (field : n → ℚ) :
    current ⬝ᵥ (transfer *ᵥ field) = (transferᵀ *ᵥ current) ⬝ᵥ field := by
  rw [dotProduct_mulVec, mulVec_transpose]

theorem energy_pullback (metric : Matrix m m ℚ) (embed : Matrix m n ℚ) (x : n → ℚ) :
    energy (embedᵀ * metric * embed) x = energy metric (embed *ᵥ x) := by
  unfold energy
  rw [← mulVec_mulVec, ← mulVec_mulVec, transpose_work, transpose_transpose]

private theorem energy_debit (inputMetric : Matrix n n ℚ) (metric : Matrix m m ℚ)
    (lift : Matrix m n ℚ) (boundSq : ℚ) (x : n → ℚ) :
    energy (boundSq • inputMetric - liftᵀ * metric * lift) x =
      boundSq * energy inputMetric x - energy metric (lift *ᵥ x) := by
  simp only [energy, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, transpose_work, transpose_transpose]

/-- The exact normal equation proves perpendicularity even when the rows
of the period map are dependent. Positive definiteness makes this lift a
minimum by `IsMinimumLift.minimal`. -/
theorem orthogonal_lift_of_normal_equation [Fintype p] [DecidableEq m] [DecidableEq n]
    [DecidableEq p]
    {A : Matrix p m ℚ} {D : Matrix p n ℚ} {metric : Matrix m m ℚ}
    {lift : Matrix m n ℚ} {multipliers : Matrix p n ℚ}
    (realizes : A * lift = D) (normal : metric * lift = Aᵀ * multipliers) :
    IsMinimumLift metric.toBilin' A.toLin' D.toLin' lift.toLin' := by
  constructor
  · apply LinearMap.ext
    intro x
    change A *ᵥ (lift *ᵥ x) = D *ᵥ x
    rw [mulVec_mulVec, realizes]
  · intro x z kernel
    change A *ᵥ z = 0 at kernel
    rw [toBilin'_apply', toLin'_apply, mulVec_mulVec, normal, ← mulVec_mulVec,
      transpose_work, transpose_transpose, kernel, zero_dotProduct]

/-- A semidefinite Gram margin at a metric-minimum lift is equivalent to
existence of any feasible lift at the same squared threshold. -/
theorem minimum_gram_iff [DecidableEq m] [DecidableEq n] [DecidableEq p]
    {A : Matrix p m ℚ} {D : Matrix p n ℚ} {lift : Matrix m n ℚ}
    {inputMetric : Matrix n n ℚ} {metric : Matrix m m ℚ} {boundSq : ℚ}
    (inputPositive : inputMetric.PosDef) (positive : metric.PosDef)
    (minimum : IsMinimumLift metric.toBilin' A.toLin' D.toLin' lift.toLin') :
    (boundSq • inputMetric - liftᵀ * metric * lift).PosSemidef ↔
      ∃ other : Matrix m n ℚ, A * other = D ∧
        ∀ x, energy metric (other *ᵥ x) ≤ boundSq * energy inputMetric x := by
  constructor
  · intro margin
    have realizes : A * lift = D := by
      apply mulVec_injective
      funext x
      simpa only [toLin'_apply, mulVec_mulVec] using minimum.period_eq x
    refine ⟨lift, realizes, fun x => sub_nonneg.mp ?_⟩
    rw [← energy_debit]
    simpa only [energy, star_trivial] using margin.dotProduct_mulVec_nonneg x
  · rintro ⟨other, realizes, bounded⟩
    have hermitian : (boundSq • inputMetric - liftᵀ * metric * lift).IsHermitian := by
      have scaled : (boundSq • inputMetric).IsHermitian := inputPositive.1.smul (k := boundSq) rfl
      have pulled : (liftᵀ * metric * lift).IsHermitian := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          isHermitian_conjTranspose_mul_mul lift positive.1
      exact scaled.sub pulled
    refine PosSemidef.of_dotProduct_mulVec_nonneg hermitian fun x => ?_
    rw [star_trivial, ← energy, energy_debit]
    have symmetry := Matrix.isSymm_toBilin'_iff_isSymm.2 (Matrix.isHermitian_iff_isSymm.1 positive.1)
    have posForm (y : m → ℚ) (nonzero : y ≠ 0) : 0 < metric.toBilin' y y := by
      simpa only [toBilin'_apply', star_trivial] using positive.dotProduct_mulVec_pos nonzero
    have feasible : A.toLin' (other *ᵥ x) = D.toLin' x := by
      rw [toLin'_apply, toLin'_apply, mulVec_mulVec, realizes]
    have cost : energy metric (lift *ᵥ x) ≤ energy metric (other *ᵥ x) := by
      simpa only [toBilin'_apply', toLin'_apply, energy] using
        minimum.minimal symmetry posForm x feasible
    exact sub_nonneg.mpr (cost.trans (bounded x))

end Matrices

/-- A pair's assembled baseline, observation and preservation equations.
The embedding supplies the allowed correction space. -/
structure Problem (inputs volts allowed periods constraints : Nat) where
  inputMetric : Matrix (Fin inputs) (Fin inputs) ℚ
  voltageMetric : Matrix (Fin volts) (Fin volts) ℚ
  baseline : Matrix (Fin volts) (Fin inputs) ℚ
  observation : Matrix (Fin periods) (Fin inputs) ℚ
  linkPeriods : Matrix (Fin periods) (Fin volts) ℚ
  allowedEmbedding : Matrix (Fin volts) (Fin allowed) ℚ
  preserve : Matrix (Fin constraints) (Fin volts) ℚ

/-- The normal multipliers and the weighted Gram factor are supplied
witnesses, checked by rational arithmetic. -/
structure Certificate (inputs allowed periods : Nat) where
  lift : Matrix (Fin allowed) (Fin inputs) ℚ
  multipliers : Matrix (Fin periods) (Fin inputs) ℚ
  boundSq : ℚ
  factorRows : Nat
  factor : Matrix (Fin factorRows) (Fin inputs) ℚ
  weights : Fin factorRows → ℚ

namespace Problem

variable {inputs volts allowed periods constraints : Nat}
  (problem : Problem inputs volts allowed periods constraints)

def periodMap : Matrix (Fin periods) (Fin allowed) ℚ :=
  problem.linkPeriods * problem.allowedEmbedding

def defect : Matrix (Fin periods) (Fin inputs) ℚ :=
  problem.observation - problem.linkPeriods * problem.baseline

def liftMetric : Matrix (Fin allowed) (Fin allowed) ℚ :=
  problem.allowedEmbeddingᵀ * problem.voltageMetric * problem.allowedEmbedding

def corrected (cert : Certificate inputs allowed periods) : Matrix (Fin volts) (Fin inputs) ℚ :=
  problem.baseline + problem.allowedEmbedding * cert.lift

theorem corrected_sub_baseline (cert : Certificate inputs allowed periods) :
    problem.corrected cert - problem.baseline = problem.allowedEmbedding * cert.lift := by
  unfold corrected
  abel

def gramMargin (cert : Certificate inputs allowed periods) : Matrix (Fin inputs) (Fin inputs) ℚ :=
  cert.boundSq • problem.inputMetric - cert.liftᵀ * problem.liftMetric * cert.lift

/-- The physical metrics and the independence of the allowed voltage
coordinates are separately justified by the model. -/
structure ValidMetrics : Prop where
  inputPositive : problem.inputMetric.PosDef
  voltagePositive : problem.voltageMetric.PosDef
  allowedInjective : Function.Injective problem.allowedEmbedding.mulVec

theorem ValidMetrics.liftPositive {problem : Problem inputs volts allowed periods constraints}
    (valid : problem.ValidMetrics) : problem.liftMetric.PosDef := by
  simpa only [liftMetric, conjTranspose_eq_transpose_of_trivial] using
    valid.voltagePositive.conjTranspose_mul_mul_same valid.allowedInjective

def CheckEquations (cert : Certificate inputs allowed periods) : Prop :=
  problem.preserve * problem.allowedEmbedding = 0 ∧
    problem.periodMap * cert.lift = problem.defect ∧
    problem.liftMetric * cert.lift = problem.periodMapᵀ * cert.multipliers ∧
    0 ≤ cert.boundSq ∧
    (∀ i, 0 ≤ cert.weights i) ∧
    problem.gramMargin cert = cert.factorᵀ * diagonal cert.weights * cert.factor

instance (cert : Certificate inputs allowed periods) : Decidable (problem.CheckEquations cert) := by
  unfold CheckEquations
  infer_instance

/-- A Boolean check of the supplied exact rational equalities and signs. -/
def check (cert : Certificate inputs allowed periods) : Bool :=
  decide (problem.CheckEquations cert)

theorem check_eq_true {cert : Certificate inputs allowed periods} :
    problem.check cert = true ↔ problem.CheckEquations cert :=
  decide_eq_true_iff

/-- The accepted correction satisfies the original preservation and period
equations, is metric-orthogonal to the period kernel, and obeys its quadratic
bound. Physical minimality requires `ValidMetrics`. -/
structure CheckedTransfer (cert : Certificate inputs allowed periods) : Prop where
  preserves : problem.preserve * (problem.corrected cert - problem.baseline) = 0
  observes : problem.linkPeriods * problem.corrected cert = problem.observation
  stationary : IsMinimumLift problem.liftMetric.toBilin' problem.periodMap.toLin'
    problem.defect.toLin' cert.lift.toLin'
  boundNonnegative : 0 ≤ cert.boundSq
  correctionBound : ∀ field,
    energy problem.voltageMetric ((problem.corrected cert - problem.baseline) *ᵥ field) ≤
      cert.boundSq * energy problem.inputMetric field

theorem check_sound {cert : Certificate inputs allowed periods}
    (accepted : problem.check cert = true) : problem.CheckedTransfer cert := by
  obtain ⟨preserves, realizes, normal, bound, weights, gram⟩ := (problem.check_eq_true).1 accepted
  have stationary := orthogonal_lift_of_normal_equation realizes normal
  have margin : (problem.gramMargin cert).PosSemidef := by
    rw [gram]
    have diagonalNonnegative : (diagonal cert.weights).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_diagonal _) fun x => ?_
      simp only [star_trivial, dotProduct, mulVec_diagonal]
      apply Finset.sum_nonneg
      intro i _
      rw [← mul_assoc, mul_comm (x i), mul_assoc]
      exact mul_nonneg (weights i) (mul_self_nonneg _)
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      diagonalNonnegative.conjTranspose_mul_mul_same cert.factor
  have exactBound : ∀ x, energy problem.liftMetric (cert.lift *ᵥ x) ≤
      cert.boundSq * energy problem.inputMetric x := by
    intro x
    rw [← sub_nonneg, ← energy_debit]
    simpa only [gramMargin, energy, star_trivial] using margin.dotProduct_mulVec_nonneg x
  refine ⟨?_, ?_, stationary, bound, ?_⟩
  · rw [corrected_sub_baseline, ← Matrix.mul_assoc, preserves, Matrix.zero_mul]
  · rw [corrected, Matrix.mul_add, ← Matrix.mul_assoc, ← periodMap, realizes, defect]
    abel
  · intro field
    rw [corrected_sub_baseline, ← mulVec_mulVec, ← energy_pullback]
    exact exactBound field

/-- Every feasible correction on the supplied allowed space must pay at
least the certified lift's energy on each admitted field. -/
theorem CheckedTransfer.energy_minimal {cert : Certificate inputs allowed periods}
    (accepted : problem.CheckedTransfer cert) (valid : problem.ValidMetrics)
    (field : Fin inputs → ℚ) {other : Fin allowed → ℚ}
    (realizes : problem.periodMap *ᵥ other = problem.defect *ᵥ field) :
    energy problem.voltageMetric ((problem.corrected cert - problem.baseline) *ᵥ field) ≤
      energy problem.voltageMetric (problem.allowedEmbedding *ᵥ other) := by
  rw [corrected_sub_baseline, ← mulVec_mulVec]
  simp only [← energy_pullback problem.voltageMetric problem.allowedEmbedding]
  have positive := valid.liftPositive
  have symmetry := Matrix.isSymm_toBilin'_iff_isSymm.2 (Matrix.isHermitian_iff_isSymm.1 positive.1)
  have posForm (y : Fin allowed → ℚ) (nonzero : y ≠ 0) : 0 < problem.liftMetric.toBilin' y y := by
    simpa only [toBilin'_apply', star_trivial] using positive.dotProduct_mulVec_pos nonzero
  simpa only [toBilin'_apply', toLin'_apply, energy, liftMetric] using
    accepted.stationary.minimal symmetry posForm field realizes

/-- The transpose on a period current is the transpose of the intended
observation. The claim uses the same link map that enforces the periods. -/
theorem CheckedTransfer.port_adjoint {cert : Certificate inputs allowed periods}
    (accepted : problem.CheckedTransfer cert) :
    (problem.corrected cert)ᵀ * problem.linkPeriodsᵀ = problem.observationᵀ := by
  rw [← transpose_mul, accepted.observes]

end Problem
end Max.PeriodLift

/-- info: 'Max.PeriodLift.minimum_gram_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.minimum_gram_iff

/-- info: 'Max.PeriodLift.Problem.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.Problem.check_sound

/-- info: 'Max.PeriodLift.Problem.CheckedTransfer.energy_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.Problem.CheckedTransfer.energy_minimal

/-- info: 'Max.PeriodLift.Problem.CheckedTransfer.port_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.Problem.CheckedTransfer.port_adjoint
