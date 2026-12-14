import Max.Contact.UnilateralFrictionGram
import Max.Contact.UnilateralFrictionSynthesis

/-! # Rational dual exclusions for unequal circular friction cones

Force and moment multipliers form an adjoint on each source Gram block.
Exact rational diagonal factors certify nonnegativity on all real Gram
lifts. A negative pairing with the required force and moment excludes a
physical scatter.
-/

namespace Max.UnilateralFrictionGramDual

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionGram
  UnilateralFrictionSynthesis UnilateralWrenchEnergy

set_option autoImplicit false

variable {K I n : Type*}

/-- Entrywise matrix pairing. -/
def frobenius [CommSemiring K] [Fintype n] (A B : Matrix n n K) : K :=
  trace (Aᵀ * B)

private theorem frobenius_add_left [CommSemiring K] [Fintype n] (A B C : Matrix n n K) :
    frobenius (A + B) C = frobenius A C + frobenius B C := by
  rw [frobenius, transpose_add, Matrix.add_mul, trace_add]
  rfl

private theorem frobenius_sum [CommSemiring K] [Fintype n] [Fintype I]
    (C : Matrix n n K) (A : I → Matrix n n K) :
    frobenius C (∑ i, A i) = ∑ i, frobenius C (A i) := by
  simp only [frobenius, Matrix.mul_sum, trace_sum]

private theorem frobenius_smul [CommSemiring K] [Fintype n] (C A : Matrix n n K) (a : K) :
    frobenius C (a • A) = a * frobenius C A := by
  simp only [frobenius, Matrix.mul_smul, trace_smul, smul_eq_mul]

private theorem frobenius_mul [CommSemiring K] [Fintype n] (M C A : Matrix n n K) :
    frobenius (Mᵀ * C) A = frobenius C (M * A) := by
  simp only [frobenius, transpose_mul, transpose_transpose, Matrix.mul_assoc]

private theorem reconstruct_transpose [Field K] (μ ν : K) (Q : Gram K) :
    reconstruct μ ν Qᵀ = reconstruct μ ν Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reconstruct, Matrix.cons_val_two] <;> ring

/-- Compute the adjoint entry by pairing with the reconstruction of one
matrix unit. Reconstruction uses the symmetric part of its input. -/
def adjoint [Field K] (μ ν : K) (C : Block K) : Gram K :=
  of fun i j => frobenius C (reconstruct μ ν (single i j 1))

theorem adjoint_isSymm [Field K] (μ ν : K) (C : Block K) : (adjoint μ ν C).IsSymm := by
  ext i j
  change frobenius C (reconstruct μ ν (single j i 1)) =
    frobenius C (reconstruct μ ν (single i j 1))
  rw [← transpose_single, reconstruct_transpose]

theorem adjoint_pairing [Field K] (μ ν : K) (C : Block K) (Q : Gram K) :
    frobenius (adjoint μ ν C) Q = frobenius C (reconstruct μ ν Q) := by
  have expansion : reconstruct μ ν Q = ∑ i, ∑ j, Q i j • reconstruct μ ν (single i j 1) := by
    change reconstructLinear μ ν Q =
      ∑ i, ∑ j, Q i j • reconstructLinear μ ν (single i j 1)
    have unit (i j : Fin 4) : single i j (Q i j) = Q i j • single i j (1 : K) := by
      rw [smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [matrix_eq_sum_single Q]
    simp only [map_sum, unit, map_smul]
  rw [expansion]
  simp_rw [frobenius_sum, frobenius_smul]
  change (∑ j, ∑ i, frobenius C (reconstruct μ ν (single i j 1)) * Q i j) = _
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The adjoint of one source's contribution to the force and moment equations. -/
def sourceAdjoint [Field K] (μ ν : K) (p : Vec3 K) (U V : Block K) : Gram K :=
  adjoint μ ν (U + (momentMatrix p)ᵀ * V)

/-- The pairing of the dual matrices with the prescribed force and moment. -/
def rhsPairing [CommRing K] (q : Vec3 K) (U V : Block K) : K :=
  frobenius U 1 + frobenius V (momentMatrix q)

theorem sourceAdjoint_pairing [Field K] (μ ν : K) (p : Vec3 K) (U V : Block K)
    (Q : Gram K) :
    frobenius (sourceAdjoint μ ν p U V) Q =
      frobenius U (reconstruct μ ν Q) + frobenius V (momentMatrix p * reconstruct μ ν Q) := by
  rw [sourceAdjoint, adjoint_pairing, frobenius_add_left, frobenius_mul]

/-- Resultant balance fixes the weighted Gram trace before imposing moment
balance. The identity holds for every reconstructed family. -/
theorem trace_mass_of_resultant [Field K] [CharZero K] [Fintype I] (μ : K) (ν : I → K)
    (hν : ∀ i, ν i ≠ 0) (Q : I → Gram K)
    (force : ConservesResultant (fun i => reconstruct μ (ν i) (Q i))) :
    ∑ i, trace (Q i) / ν i = 4 := by
  have normal : ∑ i, reconstruct μ (ν i) (Q i) 0 0 = 1 := by
    change (∑ i, reconstruct μ (ν i) (Q i)) = 1 at force
    simpa only [Matrix.sum_apply, Matrix.one_apply_eq] using congrArg (fun A : Block K => A 0 0) force
  have perSource (i : I) : trace (Q i) / ν i = 4 * reconstruct μ (ν i) (Q i) 0 0 := by
    rw [trace_reconstruct μ (ν i) (hν i), div_eq_iff (hν i)]
    ring
  simp only [perSource, ← Finset.mul_sum, normal, mul_one]

private theorem frobenius_single [CommSemiring K] [Fintype n] [DecidableEq n]
    (i j : n) (A : Matrix n n K) : frobenius (single i j 1) A = A i j := by
  simp only [frobenius, transpose_single, trace_single_mul, one_smul]

/-- The dual selecting the normal entry of resultant has a positive definite
adjoint at each positive-friction source. Its right-hand-side pairing is one. -/
theorem normal_dual_posDef (μ ν : ℝ) (hν : 0 < ν) (p q : Vec3 ℝ) :
    (sourceAdjoint μ ν p (single 0 0 1) 0).PosDef ∧ rhsPairing q (single 0 0 1) 0 = 1 := by
  have normalAdjoint : sourceAdjoint μ ν p (single 0 0 1) 0 =
      (4 * ν)⁻¹ • (1 : Gram ℝ) := by
    rw [sourceAdjoint, Matrix.mul_zero, add_zero]
    ext i j
    rw [adjoint, of_apply, frobenius_single, Matrix.smul_apply, smul_eq_mul]
    calc
      reconstruct μ ν (single i j 1) 0 0 = (4 * ν)⁻¹ * trace (single i j (1 : ℝ)) := by
        rw [trace_reconstruct μ ν hν.ne', ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ = _ := by
        by_cases h : i = j
        · subst j
          simp
        · simp [h]
  refine ⟨normalAdjoint.symm ▸ Matrix.PosDef.one.smul (by positivity), ?_⟩
  rw [rhsPairing, frobenius_single]
  simp [frobenius]

private theorem frobenius_real [Fintype n] (A B : Matrix n n ℚ) :
    ((frobenius A B : ℚ) : ℝ) = frobenius (realMatrix A) (realMatrix B) := by
  change Rat.castHom ℝ (trace (Aᵀ * B)) = _
  rw [AddMonoidHom.map_trace, Matrix.map_mul (f := Rat.castHom ℝ)]
  rfl

private theorem real_adjoint (μ ν : ℚ) (C : Block ℚ) :
    realMatrix (adjoint μ ν C) = adjoint (μ : ℝ) ν (realMatrix C) := by
  ext i j
  change ((frobenius C (reconstruct μ ν (single i j 1)) : ℚ) : ℝ) = _
  rw [frobenius_real, reconstruct_real]
  simp only [adjoint, of_apply, realMatrix, map_single, map_one]

private theorem real_sourceAdjoint (μ ν : ℚ) (p : Vec3 ℚ) (U V : Block ℚ) :
    realMatrix (sourceAdjoint μ ν p U V) =
      sourceAdjoint (μ : ℝ) ν (realPoint p) (realMatrix U) (realMatrix V) := by
  rw [sourceAdjoint, real_adjoint, sourceAdjoint]
  let castBlock : Block ℚ →+* Block ℝ := (Rat.castHom ℝ).mapMatrix
  congr 1
  change castBlock (U + (momentMatrix p)ᵀ * V) = _
  rw [map_add, map_mul]
  change realMatrix U + (realMatrix (momentMatrix p))ᵀ * realMatrix V = _
  rw [real_momentMatrix]

private theorem rhsPairing_real (q : Vec3 ℚ) (U V : Block ℚ) :
    ((rhsPairing q U V : ℚ) : ℝ) = rhsPairing (realPoint q) (realMatrix U) (realMatrix V) := by
  simp only [rhsPairing, Rat.cast_add, frobenius_real, real_momentMatrix]
  rw [show realMatrix (1 : Block ℚ) = 1 from map_one ((Rat.castHom ℝ).mapMatrix)]

/-- A proposed separating force and moment pair, with rational diagonal
factorizations of the computed adjoints. Zero pivots are allowed. -/
structure RationalDual (I : Type*) where
  force : Block ℚ
  moment : Block ℚ
  rows : I → Gram ℚ
  pivots : I → Fin 4 → ℚ

/-- Replay the dual with exact rational arithmetic. -/
def checkDual [Fintype I] (μ : ℚ) (ν : I → ℚ) (p : I → Vec3 ℚ) (q : Vec3 ℚ)
    (w : RationalDual I) : Bool :=
  @decide (0 < μ ∧ (∀ i, 0 < ν i) ∧ rhsPairing q w.force w.moment < 0 ∧
    ∀ i, NonnegativeDiagonalFactor (sourceAdjoint μ (ν i) (p i) w.force w.moment)
      (w.rows i) (w.pivots i)) (by unfold NonnegativeDiagonalFactor; infer_instance)

private theorem frobenius_nonneg_of_factor {D Q B : Gram ℝ} {d : Fin 4 → ℝ}
    (factor : NonnegativeDiagonalFactor D B d) (psd : Q.PosSemidef) : 0 ≤ frobenius D Q := by
  have projected : (B * Q * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using psd.mul_mul_conjTranspose_same B
  have symmetric := (isHermitian_iff_isSymm.mp factor.posSemidef.isHermitian).eq
  calc
    0 ≤ trace (diagonal d * (B * Q * Bᵀ)) :=
      Finset.sum_nonneg fun i _ => by
        rw [diag_apply, diagonal_mul]
        exact mul_nonneg (factor.2 i) projected.diag_nonneg
    _ = trace (((diagonal d * B) * Q) * Bᵀ) := by simp only [Matrix.mul_assoc]
    _ = trace (Bᵀ * ((diagonal d * B) * Q)) := trace_mul_comm _ _
    _ = frobenius D Q := by rw [frobenius, symmetric, factor.1, energyGram]; simp only [Matrix.mul_assoc]

/-- A replayed dual excludes all real positive semidefinite Gram families
whose reconstructed blocks meet the two balance equations. -/
theorem checkDual_excludes_grams [Fintype I] {μ : ℚ} {ν : I → ℚ} {p : I → Vec3 ℚ} {q : Vec3 ℚ}
    {w : RationalDual I} (pass : checkDual μ ν p q w = true) :
    ¬∃ Q : I → Gram ℝ, (∀ i, (Q i).PosSemidef) ∧
      ConservesResultant (fun i => reconstruct (μ : ℝ) (ν i) (Q i)) ∧
      BalancesMoment (fun i => realPoint (p i)) (realPoint q)
        (fun i => reconstruct (μ : ℝ) (ν i) (Q i)) := by
  simp only [checkDual, decide_eq_true_eq] at pass
  obtain ⟨_, _, negative, factors⟩ := pass
  rintro ⟨Q, psd, force, moment⟩
  let A (i : I) := reconstruct (μ : ℝ) (ν i) (Q i)
  let U := realMatrix w.force
  let V := realMatrix w.moment
  let sites (i : I) := realPoint (p i)
  let target := realPoint q
  have beta : rhsPairing target U V < 0 := by
    rw [← rhsPairing_real]
    exact_mod_cast negative
  have term (i : I) : 0 ≤ frobenius U (A i) + frobenius V (momentMatrix (sites i) * A i) := by
    have factor := (factors i).real
    rw [real_sourceAdjoint] at factor
    have nonnegative := frobenius_nonneg_of_factor factor (psd i)
    rwa [sourceAdjoint_pairing] at nonnegative
  change (∑ i, A i) = 1 at force
  change (∑ i, momentMatrix (sites i) * A i) = momentMatrix target at moment
  have nonnegative : 0 ≤ rhsPairing target U V := by
    rw [rhsPairing, ← force, ← moment, frobenius_sum, frobenius_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => term i
  exact (not_lt_of_ge nonnegative) beta

/-- Acceptance excludes every real family of source blocks satisfying the
registered force, moment, and all-load cone requirements. -/
theorem checkDual_sound [Fintype I] {μ : ℚ} {ν : I → ℚ} {p : I → Vec3 ℚ} {q : Vec3 ℚ}
    {w : RationalDual I} (pass : checkDual μ ν p q w = true) :
    ¬∃ A : I → Block ℝ, Feasible (μ : ℝ) (fun i => (ν i : ℝ))
      (fun i => realPoint (p i)) (realPoint q) A := by
  have positive := pass
  simp only [checkDual, decide_eq_true_eq] at positive
  obtain ⟨hμ, hν, _, _⟩ := positive
  rintro ⟨A, force, moment, maps⟩
  have lifts (i : I) : ∃ Q : Gram ℝ, Q.PosSemidef ∧ reconstruct (μ : ℝ) (ν i) Q = A i :=
    (mapsCone_iff_gram _ _ (by exact_mod_cast hμ) (by exact_mod_cast hν i) _).mp (maps i)
  choose Q psd reconstruction using lifts
  apply checkDual_excludes_grams pass
  exact ⟨Q, psd, by simpa only [reconstruction] using force, by simpa only [reconstruction] using moment⟩

end Max.UnilateralFrictionGramDual

/-- info: 'Max.UnilateralFrictionGramDual.adjoint_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionGramDual.adjoint_pairing

/-- info: 'Max.UnilateralFrictionGramDual.checkDual_excludes_grams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionGramDual.checkDual_excludes_grams

/-- info: 'Max.UnilateralFrictionGramDual.checkDual_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionGramDual.checkDual_sound
