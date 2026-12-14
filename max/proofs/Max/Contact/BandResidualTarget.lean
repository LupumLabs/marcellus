import Max.BackwardEuler.PassiveFeedback
import Max.Contact.ResidualTarget
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Exact interval squares and load compatibility for polynomial residual and target maps. -/

namespace Max.BandResidualTarget

set_option autoImplicit false

open Matrix Polynomial
open scoped Matrix

noncomputable section

/-- The original residual and target, with constant metrics and rational band endpoints. -/
structure Model (n r z : Type*) where
  lower : ℚ
  upper : ℚ
  residual : Matrix r n ℚ[X]
  target : Matrix z n ℚ[X]
  residualMetric : Matrix r r ℚ
  targetMetric : Matrix z z ℚ

variable {n r z : Type*} {m : Model n r z} {K : Type*} [Field K] [CharZero K]

/-- Evaluate exact rational coefficients in the field of the parameter. -/
abbrev evalAt (t : K) : ℚ[X] →+* K := eval₂RingHom (Rat.castHom K) t

@[simp] theorem evalAt_C (t : K) (q : ℚ) : evalAt t (C q) = (q : K) := eval₂_C _ _

@[simp] theorem evalAt_X (t : K) : evalAt t X = t := eval₂_X _ _

def Model.residualAt [Fintype n] (m : Model n r z) (t : K) : (n → K) →ₗ[K] r → K :=
  (m.residual.map (evalAt t)).mulVecLin

def Model.targetAt [Fintype n] (m : Model n r z) (t : K) : (n → K) →ₗ[K] z → K :=
  (m.target.map (evalAt t)).mulVecLin

/-- The bilinear form represented by a rational coefficient matrix. -/
def metricForm (K : Type*) [Field K] [CharZero K] {i : Type*} [Fintype i]
    (M : Matrix i i ℚ) : LinearMap.BilinForm K (i → K) :=
  (M.map (Rat.castHom K)).toBilin'Aux

@[simp] theorem metricForm_apply {i : Type*} [Fintype i] (M : Matrix i i ℚ) (x y : i → K) :
    metricForm K M x y = x ⬝ᵥ M.map (Rat.castHom K) *ᵥ y := by
  classical
  simpa only [metricForm, Matrix.toBilin'Aux_eq] using
    (M.map (Rat.castHom K)).toBilin'_apply' x y

variable [LinearOrder K]

def Model.band (m : Model n r z) (K : Type*) [Field K] [LinearOrder K] : Set K :=
  Set.Icc (m.lower : K) (m.upper : K)

/-- An inequality between the evaluated quadratic forms on the closed band. -/
structure Model.HasQuadraticBound [Fintype n] [Fintype r] [Fintype z]
    (m : Model n r z) (K : Type*) [Field K] [CharZero K] [LinearOrder K] (g : ℚ) : Prop where
  gainNonneg : 0 ≤ g
  bound : ∀ t ∈ m.band K, ∀ x,
    metricForm K m.targetMetric (m.targetAt t x) (m.targetAt t x) ≤
      (g : K) * metricForm K m.residualMetric (m.residualAt t x) (m.residualAt t x)

/-- Both original forms are symmetric and strictly positive on nonzero vectors. -/
structure Model.HasMetrics [Fintype r] [Fintype z]
    (m : Model n r z) (K : Type*) [Field K] [CharZero K] [LinearOrder K] : Prop where
  residual : PassiveFeedback.IsMetric (metricForm K m.residualMetric)
  target : PassiveFeedback.IsMetric (metricForm K m.targetMetric)

/-- A uniform squared gain in the original residual and target metrics. -/
structure Model.HasGain [Fintype n] [Fintype r] [Fintype z]
    (m : Model n r z) (K : Type*) [Field K] [CharZero K] [LinearOrder K] (g : ℚ) : Prop where
  metrics : m.HasMetrics K
  quadraticBound : m.HasQuadraticBound K g

/-- The given load admits a field at every parameter in the closed band. -/
def Model.Compatible [Fintype n] (m : Model n r z) (K : Type*)
    [Field K] [CharZero K] [LinearOrder K] (b : r → ℚ[X]) : Prop :=
  ∀ t ∈ m.band K, evalAt t ∘ b ∈ LinearMap.range (m.residualAt t)

/-- The coefficient matrix of the difference between the scaled residual and target forms. -/
def Model.slack [Fintype r] [Fintype z] (m : Model n r z) (g : ℚ) : Matrix n n ℚ[X] :=
  C g • (m.residualᵀ * m.residualMetric.map C * m.residual) -
    m.targetᵀ * m.targetMetric.map C * m.target

/-- The matrix for a weighted sum of squares of the given rows. -/
def weightedSquares {S : Type*} [CommSemiring S] {k : ℕ}
    (w : Fin k → S) (A : Matrix (Fin k) n S) : Matrix n n S :=
  Aᵀ * diagonal w * A

def intervalWeight (l u : ℚ) : ℚ[X] := (X - C l) * (C u - X)

/-- An exact coefficient identity for the slack and the signs of its row weights. -/
structure GainCertificate [Fintype r] [Fintype z] (m : Model n r z) (g : ℚ) where
  plainCount : ℕ
  intervalCount : ℕ
  plainWeights : Fin plainCount → ℚ
  intervalWeights : Fin intervalCount → ℚ
  plainRows : Matrix (Fin plainCount) n ℚ[X]
  intervalRows : Matrix (Fin intervalCount) n ℚ[X]
  gainNonneg : 0 ≤ g
  plainNonneg : ∀ i, 0 ≤ plainWeights i
  intervalNonneg : ∀ i, 0 ≤ intervalWeights i
  identity : m.slack g = weightedSquares (C ∘ plainWeights) plainRows +
    intervalWeight m.lower m.upper • weightedSquares (C ∘ intervalWeights) intervalRows

private theorem map_matrix_smul {S L i j : Type*} [CommSemiring S] [CommSemiring L]
    (f : S →+* L) (a : S) (A : Matrix i j S) :
    (a • A).map f = f a • A.map f :=
  A.map_smulₛₗ f f a (fun _ => f.map_mul _ _)

omit [LinearOrder K] in
private theorem map_constantMatrix {i j : Type*} (t : K) (A : Matrix i j ℚ) :
    (A.map C).map (evalAt t) = A.map (Rat.castHom K) := by
  ext i j
  exact evalAt_C t (A i j)

omit [LinearOrder K] in
private theorem map_weightedSquares {k : ℕ} (t : K) (w : Fin k → ℚ)
    (A : Matrix (Fin k) n ℚ[X]) :
    (weightedSquares (C ∘ w) A).map (evalAt t) =
      weightedSquares (fun i => (w i : K)) (A.map (evalAt t)) := by
  rw [weightedSquares, weightedSquares, Matrix.map_mul, Matrix.map_mul, transpose_map,
    diagonal_map (map_zero (evalAt t))]
  simp only [Function.comp_def, evalAt_C]

private theorem pullback_quad {S : Type*} [CommSemiring S] [Fintype n] {i : Type*}
    [Fintype i] (A : Matrix i n S) (M : Matrix i i S) (x : n → S) :
    x ⬝ᵥ (Aᵀ * M * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

section Gain

variable [IsStrictOrderedRing K]

omit [CharZero K] in
private theorem weightedSquares_nonneg [Fintype n] {k : ℕ} {w : Fin k → K}
    (nonnegative : ∀ i, 0 ≤ w i) (A : Matrix (Fin k) n K) (x : n → K) :
    0 ≤ x ⬝ᵥ (weightedSquares w A) *ᵥ x := by
  rw [weightedSquares, pullback_quad]
  unfold dotProduct
  simp only [mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by
    rw [mul_left_comm, ← pow_two]
    exact mul_nonneg (nonnegative i) (sq_nonneg _)

/-- Evaluation of the interval-square identity gives a quadratic-form inequality. -/
theorem GainCertificate.quadratic_bound [Fintype n] [Fintype r] [Fintype z] {g : ℚ}
    (cert : GainCertificate m g) : m.HasQuadraticBound K g := by
  refine ⟨cert.gainNonneg, fun t ht x => ?_⟩
  have identity := congrArg (fun A : Matrix n n ℚ[X] => A.map (evalAt t)) cert.identity
  change (m.slack g).map (evalAt t) = _ at identity
  simp only [Model.slack, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _),
    map_matrix_smul, map_weightedSquares, Matrix.map_mul, transpose_map, map_constantMatrix]
    at identity
  have weight : 0 ≤ (t - (m.lower : K)) * ((m.upper : K) - t) :=
    mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  have energies := congrArg (fun A : Matrix n n K => x ⬝ᵥ A *ᵥ x) identity
  change x ⬝ᵥ _ *ᵥ x = x ⬝ᵥ _ *ᵥ x at energies
  simp only [sub_mulVec, smul_mulVec, add_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_add, smul_eq_mul, pullback_quad, evalAt_C, intervalWeight, map_mul,
    map_sub, evalAt_X] at energies
  have hp := weightedSquares_nonneg (fun i => Rat.cast_nonneg.mpr (cert.plainNonneg i))
    (cert.plainRows.map (evalAt t)) x
  have hi := weightedSquares_nonneg (fun i => Rat.cast_nonneg.mpr (cert.intervalNonneg i))
    (cert.intervalRows.map (evalAt t)) x
  simpa only [metricForm_apply, Model.targetAt, Model.residualAt, Matrix.mulVecLin_apply] using
    (sub_nonneg.mp (energies.symm ▸ add_nonneg hp (mul_nonneg weight hi)))

/-- The coefficient certificate gives a squared gain in independently validated metrics. -/
theorem GainCertificate.sound [Fintype n] [Fintype r] [Fintype z] {g : ℚ}
    (cert : GainCertificate m g) (metrics : m.HasMetrics K) : m.HasGain K g :=
  ⟨metrics, cert.quadratic_bound⟩

end Gain

/-- A polynomial numerator solves the original equation wherever the denominator is nonzero. -/
structure GenericLift [Fintype n] (m : Model n r z) (b : r → ℚ[X]) where
  denominator : ℚ[X]
  numerator : n → ℚ[X]
  nonzero : denominator ≠ 0
  identity : m.residual *ᵥ numerator = denominator • b

omit [LinearOrder K] in
private theorem eval_mulVec [Fintype n] (t : K) (A : Matrix r n ℚ[X]) (v : n → ℚ[X]) :
    evalAt t ∘ (A *ᵥ v) = (A.map (evalAt t)) *ᵥ (evalAt t ∘ v) :=
  funext (RingHom.map_mulVec (evalAt t) A v)

/-- A solve at each in-band denominator root completes the generic polynomial lift. -/
theorem GenericLift.compatible_of_root_solutions [Fintype n] {b : r → ℚ[X]}
    (lift : GenericLift m b)
    (solve : ∀ t ∈ m.band K, evalAt t lift.denominator = 0 →
      evalAt t ∘ b ∈ LinearMap.range (m.residualAt t)) : m.Compatible K b := by
  intro t ht
  by_cases root : evalAt t lift.denominator = 0
  · exact solve t ht root
  have solution : m.residualAt t (evalAt t ∘ lift.numerator) =
      evalAt t lift.denominator • (evalAt t ∘ b) := by
    rw [Model.residualAt, Matrix.mulVecLin_apply, ← eval_mulVec, lift.identity]
    funext i
    exact (evalAt t).map_mul lift.denominator (b i)
  refine ⟨(evalAt t lift.denominator)⁻¹ • (evalAt t ∘ lift.numerator), ?_⟩
  change m.residualAt t (_ • (evalAt t ∘ lift.numerator)) = evalAt t ∘ b
  simp only [map_smul, solution, smul_smul, inv_mul_cancel₀ root, one_smul]

/-- Exact event solutions cover the entire closed band when every in-band root is listed. -/
theorem GenericLift.compatible_of_events [Fintype n] {b : r → ℚ[X]} {count : ℕ}
    (lift : GenericLift m b) (events : Fin count → K)
    (coverage : ∀ t ∈ m.band K, evalAt t lift.denominator = 0 → t ∈ Set.range events)
    (solves : ∀ i, evalAt (events i) ∘ b ∈ LinearMap.range (m.residualAt (events i))) :
    m.Compatible K b :=
  lift.compatible_of_root_solutions fun t ht root => by
    obtain ⟨i, rfl⟩ := coverage t ht root
    exact solves i

/-- The power identity sends every denominator root to a root of `h`.
The polynomial solution modulo `h` therefore gives all the required event solutions. -/
theorem GenericLift.compatible_of_compressed_events [Fintype n] {b : r → ℚ[X]}
    (lift : GenericLift m b) {h cofactor : ℚ[X]} {k : ℕ} (positive : 0 < k)
    (coverage : h ^ k = lift.denominator * cofactor) {e : n → ℚ[X]} {H : r → ℚ[X]}
    (solves : m.residual *ᵥ e - b = h • H) : m.Compatible K b := by
  apply lift.compatible_of_root_solutions
  intro t _ root
  have hroot : evalAt t h = 0 := by
    have eq := congrArg (evalAt t) coverage
    rw [map_pow, map_mul, root, zero_mul] at eq
    exact (pow_eq_zero_iff positive.ne').mp eq
  refine ⟨evalAt t ∘ e, ?_⟩
  change m.residualAt t (evalAt t ∘ e) = evalAt t ∘ b
  funext i
  have eq := congrArg (evalAt t) (congrFun solves i)
  change evalAt t ((m.residual *ᵥ e) i - b i) = evalAt t (h * H i) at eq
  rw [map_sub, map_mul, hroot, zero_mul, RingHom.map_mulVec] at eq
  exact sub_eq_zero.mp eq

/-- The certified bound controls a correction measured in the original equation. -/
theorem Model.HasGain.target_error_le [Fintype n] [Fintype r] [Fintype z] {g : ℚ}
    (gain : m.HasGain K g) {t : K} (ht : t ∈ m.band K) {b : r → K} {y : n → K}
    (solution : m.residualAt t y = b) (estimate : n → K) :
    metricForm K m.targetMetric (m.targetAt t estimate - m.targetAt t y)
      (m.targetAt t estimate - m.targetAt t y) ≤
    (g : K) * metricForm K m.residualMetric (m.residualAt t estimate - b)
      (m.residualAt t estimate - b) :=
  ResidualTarget.target_error_le (metricForm K m.residualMetric) (metricForm K m.targetMetric)
    (gain.quadraticBound.bound t ht) solution estimate

variable [IsStrictOrderedRing K]

/-- A certified gain in valid metrics and a compatible load give one exact target at each point. -/
theorem gain_and_unique_target [Fintype n] [Fintype r] [Fintype z] {g : ℚ} {b : r → ℚ[X]}
    (cert : GainCertificate m g) (compatible : m.Compatible K b) (metrics : m.HasMetrics K) :
    m.HasGain K g ∧ ∀ t ∈ m.band K,
      ∃! value, ∃ y, m.residualAt t y = evalAt t ∘ b ∧ m.targetAt t y = value := by
  have gain := cert.sound metrics
  refine ⟨gain, fun t ht => ?_⟩
  obtain ⟨y, solution⟩ := compatible t ht
  refine ⟨m.targetAt t y, ⟨y, solution, rfl⟩, ?_⟩
  rintro value ⟨v, solves, rfl⟩
  have hidden : m.residualAt t (v - y) = 0 := by rw [map_sub, solves, solution, sub_self]
  have descends := ResidualTarget.annihilates_kernel_of_bound
    (metricForm K m.residualMetric) (metricForm K m.targetMetric) gain.metrics.target.pos
    (gain.quadraticBound.bound t ht) hidden
  exact sub_eq_zero.mp (by simpa only [map_sub] using descends)

end

end Max.BandResidualTarget

/-- info: 'Max.BandResidualTarget.GainCertificate.quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.GainCertificate.quadratic_bound

/-- info: 'Max.BandResidualTarget.GainCertificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.GainCertificate.sound

/-- info: 'Max.BandResidualTarget.GenericLift.compatible_of_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.GenericLift.compatible_of_events

/-- info: 'Max.BandResidualTarget.GenericLift.compatible_of_compressed_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.GenericLift.compatible_of_compressed_events

/-- info: 'Max.BandResidualTarget.Model.HasGain.target_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.Model.HasGain.target_error_le

/-- info: 'Max.BandResidualTarget.gain_and_unique_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.gain_and_unique_target
