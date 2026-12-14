import Max.Whitney.ConservativeTransfer
import Max.Frontiers.MixedPairing
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Exact rational evidence for an energy budget on a registered transfer. -/

namespace Max.ConservativeTransfer

open Matrix Module
open Max.MixedPairing (energy mixed mixed_transpose weightedGram_nonnegative)

set_option autoImplicit false

structure Problem (inputs outputs rows : Nat) where
  sourceMetric : Matrix (Fin inputs) (Fin inputs) ℚ
  targetMetric : Matrix (Fin outputs) (Fin outputs) ℚ
  sourceRows : Matrix (Fin rows) (Fin inputs) ℚ
  targetRows : Matrix (Fin rows) (Fin outputs) ℚ

/-- Metric solves for every observation row and a factor of the dual slack. -/
structure DualCertificate (inputs outputs rows : Nat) where
  sourceLift : Matrix (Fin inputs) (Fin rows) ℚ
  targetLift : Matrix (Fin outputs) (Fin rows) ℚ
  factorRows : Nat
  factor : Matrix (Fin factorRows) (Fin rows) ℚ
  weights : Fin factorRows → ℚ

/-- Two metric solves for a single linear combination of observation rows. -/
structure DualProbe (inputs outputs rows : Nat) where
  covector : Fin rows → ℚ
  sourceLift : Fin inputs → ℚ
  targetLift : Fin outputs → ℚ

namespace Problem

variable {inputs outputs rows : Nat} (problem : Problem inputs outputs rows)

/-- Some transfer preserves the rows and meets the squared energy budget for every input. -/
def Admits (boundSq : ℚ) : Prop :=
  ∃ transfer : Matrix (Fin outputs) (Fin inputs) ℚ,
    problem.targetRows * transfer = problem.sourceRows ∧
    ∀ x, energy problem.targetMetric (transfer *ᵥ x) ≤ boundSq * energy problem.sourceMetric x

/-- Check the metric solves and a weighted Gram factor of the dual slack.
Soundness requires positive definite metrics from the registered model. -/
def checkUpper (boundSq : ℚ) (cert : DualCertificate inputs outputs rows) : Bool :=
  decide (0 ≤ boundSq ∧ problem.sourceMetric * cert.sourceLift = problem.sourceRowsᵀ ∧
    problem.targetMetric * cert.targetLift = problem.targetRowsᵀ ∧
    (∀ i, 0 ≤ cert.weights i) ∧
    boundSq • (problem.targetRows * cert.targetLift) - problem.sourceRows * cert.sourceLift =
      cert.factorᵀ * diagonal cert.weights * cert.factor)

/-- Check two metric solves and a strict dual inequality. Success rules out every
transfer at this budget when both state metrics are positive definite. -/
def checkObstruction (boundSq : ℚ) (probe : DualProbe inputs outputs rows) : Bool :=
  decide (0 ≤ boundSq ∧
    problem.sourceMetric *ᵥ probe.sourceLift = problem.sourceRowsᵀ *ᵥ probe.covector ∧
    problem.targetMetric *ᵥ probe.targetLift = problem.targetRowsᵀ *ᵥ probe.covector ∧
    boundSq * energy problem.targetMetric probe.targetLift < energy problem.sourceMetric probe.sourceLift)

private theorem admits_iff_linear (boundSq : ℚ) : problem.Admits boundSq ↔
    ∃ transfer : (Fin inputs → ℚ) →ₗ[ℚ] (Fin outputs → ℚ),
      problem.targetRows.toLin'.comp transfer = problem.sourceRows.toLin' ∧
      ∀ x, problem.targetMetric.toBilin' (transfer x) (transfer x) ≤
        boundSq * problem.sourceMetric.toBilin' x x := by
  constructor
  · rintro ⟨transfer, preserves, bounded⟩
    refine ⟨transfer.toLin', ?_, fun x => ?_⟩
    · rw [← toLin'_mul, preserves]
    · simpa only [toBilin'_apply', toLin'_apply, mixed] using bounded x
  · rintro ⟨transfer, preserves, bounded⟩
    refine ⟨LinearMap.toMatrix' transfer, ?_, fun x => ?_⟩
    · apply toLin'.injective
      simpa only [toLin'_mul, toLin'_toMatrix'] using preserves
    · simpa only [toBilin'_apply', LinearMap.toMatrix'_mulVec, mixed] using bounded x

private theorem form_symm {n : Nat} {M : Matrix (Fin n) (Fin n) ℚ} (positive : M.PosDef) :
    M.toBilin'.IsSymm :=
  isSymm_toBilin'_iff_isSymm.2 (isHermitian_iff_isSymm.1 positive.1)

private theorem form_positive {n : Nat} {M : Matrix (Fin n) (Fin n) ℚ} (positive : M.PosDef)
    (x : Fin n → ℚ) (nonzero : x ≠ 0) : 0 < M.toBilin' x x := by
  simpa only [toBilin'_apply', star_trivial] using positive.dotProduct_mulVec_pos nonzero

private def dualCoordinates (n : Nat) : Dual ℚ (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun φ i := φ (Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dual_apply_eq_dot {n : Nat} (φ : Dual ℚ (Fin n → ℚ)) (v : Fin n → ℚ) :
    φ v = dualCoordinates n φ ⬝ᵥ v := by
  calc
    φ v = φ (∑ i, Pi.single i (v i)) := congrArg φ (LinearMap.sum_single_apply _ v).symm
    _ = dualCoordinates n φ ⬝ᵥ v := by
      unfold dotProduct
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have scaled : v i • Pi.single i (1 : ℚ) = Pi.single i (v i) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [← scaled, map_smul]
      exact mul_comm _ _

private theorem pairing_of_solve {n p : Nat} {M : Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin p) (Fin n) ℚ} {u : Fin n → ℚ} {v : Fin p → ℚ}
    (symmetric : M.IsSymm) (solves : M *ᵥ u = Aᵀ *ᵥ v) (x : Fin n → ℚ) :
    M.toBilin' u x = v ⬝ᵥ (A *ᵥ x) := by
  rw [toBilin'_apply']
  change mixed M u x = mixed A v x
  rw [mixed_transpose M, mixed_transpose A, symmetric.eq, solves]

private theorem solve_lift {n p : Nat} {M : Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin p) (Fin n) ℚ} {lift : Matrix (Fin n) (Fin p) ℚ}
    (solves : M * lift = Aᵀ) (v : Fin p → ℚ) : M *ᵥ (lift *ᵥ v) = Aᵀ *ᵥ v := by
  rw [mulVec_mulVec, solves]

private theorem represented_rows {n p : Nat} {M : Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin p) (Fin n) ℚ} {lift : Matrix (Fin n) (Fin p) ℚ}
    (symmetric : M.IsSymm) (solves : M * lift = Aᵀ) (φ : Dual ℚ (Fin p → ℚ)) (x : Fin n → ℚ) :
    M.toBilin' (lift.toLin'.comp (dualCoordinates p) φ) x = φ (A.toLin' x) := by
  rw [LinearMap.comp_apply, toLin'_apply, toLin'_apply, dual_apply_eq_dot φ (A *ᵥ x)]
  exact pairing_of_solve symmetric (solve_lift solves _) x

private theorem dual_energy {n p : Nat} {M : Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin p) (Fin n) ℚ} {lift : Matrix (Fin n) (Fin p) ℚ}
    (symmetric : M.IsSymm) (solves : M * lift = Aᵀ) (v : Fin p → ℚ) :
    M.toBilin' (lift *ᵥ v) (lift *ᵥ v) = energy (A * lift) v := by
  rw [pairing_of_solve symmetric (solve_lift solves v)]
  change v ⬝ᵥ (A *ᵥ (lift *ᵥ v)) = v ⬝ᵥ ((A * lift) *ᵥ v)
  rw [mulVec_mulVec]

/-- A checked dual slack gives a transfer without requiring independent observation rows. -/
theorem admits_of_checkUpper {boundSq : ℚ} {cert : DualCertificate inputs outputs rows}
    (sourcePositive : problem.sourceMetric.PosDef) (targetPositive : problem.targetMetric.PosDef)
    (checked : problem.checkUpper boundSq cert = true) : problem.Admits boundSq := by
  unfold checkUpper at checked
  obtain ⟨nonnegative, sourceSolve, targetSolve, weights, slack⟩ := of_decide_eq_true checked
  have sourceSymm := isHermitian_iff_isSymm.1 sourcePositive.1
  have targetSymm := isHermitian_iff_isSymm.1 targetPositive.1
  apply (problem.admits_iff_linear boundSq).2
  apply (exists_bounded_transfer_iff problem.sourceMetric.toBilin' problem.targetMetric.toBilin'
    (form_symm sourcePositive) (form_symm targetPositive) (form_positive sourcePositive)
    (form_positive targetPositive) problem.sourceRows.toLin' problem.targetRows.toLin'
    (cert.sourceLift.toLin'.comp (dualCoordinates rows))
    (cert.targetLift.toLin'.comp (dualCoordinates rows))
    (represented_rows sourceSymm sourceSolve) (represented_rows targetSymm targetSolve)
    boundSq nonnegative).2
  intro φ
  simp only [LinearMap.comp_apply, toLin'_apply, dual_energy sourceSymm sourceSolve,
    dual_energy targetSymm targetSolve]
  have margin := weightedGram_nonnegative _ cert.factor cert.weights weights slack
    (dualCoordinates rows φ)
  simp only [mixed, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at margin
  exact sub_nonneg.mp margin

/-- A checked probe refutes the budget even if other observation combinations are attainable. -/
theorem not_admits_of_checkObstruction {boundSq : ℚ} {probe : DualProbe inputs outputs rows}
    (sourcePositive : problem.sourceMetric.PosDef) (targetPositive : problem.targetMetric.PosDef)
    (checked : problem.checkObstruction boundSq probe = true) : ¬ problem.Admits boundSq := by
  unfold checkObstruction at checked
  obtain ⟨nonnegative, sourceSolve, targetSolve, strict⟩ := of_decide_eq_true checked
  rw [problem.admits_iff_linear]
  exact no_bounded_transfer_of_dual_probe problem.sourceMetric.toBilin' problem.targetMetric.toBilin'
    (form_symm targetPositive) (form_positive sourcePositive) (form_positive targetPositive)
    problem.sourceRows.toLin' problem.targetRows.toLin' (dotProductBilin ℚ ℚ probe.covector)
    probe.sourceLift probe.targetLift
    (pairing_of_solve (isHermitian_iff_isSymm.1 sourcePositive.1) sourceSolve)
    (pairing_of_solve (isHermitian_iff_isSymm.1 targetPositive.1) targetSolve)
    boundSq nonnegative (by simpa only [toBilin'_apply', mixed] using strict)

end Problem

end Max.ConservativeTransfer

/-- info: 'Max.ConservativeTransfer.Problem.admits_of_checkUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ConservativeTransfer.Problem.admits_of_checkUpper

/-- info: 'Max.ConservativeTransfer.Problem.not_admits_of_checkObstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ConservativeTransfer.Problem.not_admits_of_checkObstruction
