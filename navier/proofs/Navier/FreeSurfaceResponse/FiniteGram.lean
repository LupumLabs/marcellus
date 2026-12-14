import Navier.FreeSurfaceResponse.Matrices
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! Positivity of the actual polynomial-family mass and strain matrices.

Independence is over the reals after the rational polynomials are mapped to
real polynomials. No scalar-extension theorem, orthogonality, native basis,
floating-point assembly or physical-time identification is assumed or proved.
-/

namespace Navier.FreeSurfaceResponse.FiniteGram

open Matrix Polynomial MeasureTheory
open Navier.Semantics FreeSurfaceVertical FreeSurfaceModeFamily
open scoped BigOperators RealInnerProductSpace ComplexOrder

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def realPolynomialL2 (P : Polynomial ℝ) : L2 :=
  (continuous_memLp (show Continuous (fun r => P.eval r) by fun_prop)).toLp
    (fun r => P.eval r)

def evaluationLinear : Polynomial ℝ →ₗ[ℝ] L2 where
  toFun := realPolynomialL2
  map_add' P R := by
    have hP := continuous_memLp (show Continuous (fun r => P.eval r) by fun_prop)
    have hR := continuous_memLp (show Continuous (fun r => R.eval r) by fun_prop)
    simpa only [realPolynomialL2, Polynomial.eval_add, Pi.add_def] using hP.toLp_add hR
  map_smul' a P := by
    have hP := continuous_memLp (show Continuous (fun r => P.eval r) by fun_prop)
    simpa only [realPolynomialL2, Polynomial.eval_smul, Pi.smul_def, RingHom.id_apply]
      using hP.toLp_const_smul a

theorem evaluation_injective : Function.Injective evaluationLinear := by
  intro P R same
  have hP := continuous_memLp (show Continuous (fun r => P.eval r) by fun_prop)
  have hR := continuous_memLp (show Continuous (fun r => R.eval r) by fun_prop)
  have almost : (fun r => P.eval r) =ᵐ[unitMeasure] (fun r => R.eval r) :=
    (hP.toLp_eq_toLp_iff hR).mp same
  have pointwise : Set.EqOn (fun r => P.eval r) (fun r => R.eval r)
      (Set.Icc (0 : ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) (by norm_num : (0 : ℝ) ≠ 1)
      almost (by fun_prop) (by fun_prop)
  apply Polynomial.eq_of_infinite_eval_eq
  exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono (by
    intro r inside
    exact pointwise inside)

theorem evaluation_rational (P : Polynomial ℚ) :
    evaluationLinear (realPolynomial P) = polynomialL2 P := rfl

theorem value_evaluation (P : ClampedPolynomial) :
    P.profile.valueL2 = evaluationLinear (realPolynomial P.polynomial) := rfl

def values {n : ℕ} (beta : Fin n → ClampedPolynomial) : Fin n → L2 :=
  fun i => (beta i).profile.valueL2

def slopes {n : ℕ} (beta : Fin n → ClampedPolynomial) : Fin n → L2 :=
  fun i => (beta i).profile.slopeL2

def relativeSquare (p : Parameters) (k : Frequency) : ℝ :=
  p.waveSquare k * p.physical.1.depth ^ 2

def curvatures {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) : Fin n → L2 :=
  fun i => (beta i).profile.secondL2 + relativeSquare p k • values beta i

def physicalMass {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => massEntry p k (beta i) (beta j)

def physicalStrain {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => strainEntry p k (beta i) (beta j)

def mass {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) : Matrix (Fin n) (Fin n) ℝ :=
  (p.physical.1.density * p.physical.1.depth)⁻¹ • physicalMass p k beta

def strain {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) : Matrix (Fin n) (Fin n) ℝ :=
  (p.physical.1.depth / p.physical.1.viscosity) • physicalStrain p k beta

theorem waveSquare_positive (p : Parameters) (k : Frequency) : 0 < p.waveSquare k := by
  rw [← p.waveNumber_sq k]
  exact sq_pos_of_pos (p.waveNumber_pos k)

theorem relativeSquare_positive (p : Parameters) (k : Frequency) :
    0 < relativeSquare p k :=
  mul_pos (waveSquare_positive p k) (pow_pos p.physical.2.depth 2)

theorem values_independent {n : ℕ} (beta : Fin n → ClampedPolynomial)
    (independent : LinearIndependent ℝ (fun i => realPolynomial (beta i).polynomial)) :
    LinearIndependent ℝ (values beta) := by
  rw [Fintype.linearIndependent_iff] at independent ⊢
  intro a zero i
  apply independent a ?_ i
  apply evaluation_injective
  simpa only [map_sum, map_smul, map_zero, values, value_evaluation] using zero

theorem physicalMass_gram {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) :
    physicalMass p k beta =
      (p.physical.1.density * p.physical.1.depth) • Matrix.gram ℝ (values beta) +
      (p.physical.1.density / (p.waveSquare k * p.physical.1.depth)) •
        Matrix.gram ℝ (slopes beta) := by
  ext i j
  simp only [physicalMass, massEntry_meaning, poloidalMass, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply, values, slopes]

theorem physicalStrain_gram {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) :
    physicalStrain p k beta =
      (4 * p.physical.1.viscosity / p.physical.1.depth) • Matrix.gram ℝ (slopes beta) +
      (p.physical.1.viscosity / (p.waveSquare k * p.physical.1.depth ^ 3)) •
        Matrix.gram ℝ (curvatures p k beta) := by
  ext i j
  simp only [physicalStrain, strainEntry_meaning, poloidalStrain, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply, curvatures, slopes,
    relativeSquare, values]

theorem mass_gram {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) :
    mass p k beta = Matrix.gram ℝ (values beta) +
      (relativeSquare p k)⁻¹ • Matrix.gram ℝ (slopes beta) := by
  have density := p.physical.2.density.ne'
  have depth := p.physical.2.depth.ne'
  have wave := (waveSquare_positive p k).ne'
  have valueCoefficient : (p.physical.1.density * p.physical.1.depth)⁻¹ *
      (p.physical.1.density * p.physical.1.depth) = 1 := inv_mul_cancel₀ (mul_ne_zero density depth)
  have slopeCoefficient : (p.physical.1.density * p.physical.1.depth)⁻¹ *
      (p.physical.1.density / (p.waveSquare k * p.physical.1.depth)) =
      (relativeSquare p k)⁻¹ := by
    dsimp [relativeSquare]
    field_simp
  simp only [mass, physicalMass_gram, smul_add, smul_smul,
    valueCoefficient, one_smul, slopeCoefficient]

theorem strain_gram {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) :
    strain p k beta = (4 : ℝ) • Matrix.gram ℝ (slopes beta) +
      (relativeSquare p k)⁻¹ • Matrix.gram ℝ (curvatures p k beta) := by
  have viscosity := p.physical.2.viscosity.ne'
  have depth := p.physical.2.depth.ne'
  have wave := (waveSquare_positive p k).ne'
  have slopeCoefficient : (p.physical.1.depth / p.physical.1.viscosity) *
      (4 * p.physical.1.viscosity / p.physical.1.depth) = 4 := by
    field_simp
  have curvatureCoefficient : (p.physical.1.depth / p.physical.1.viscosity) *
      (p.physical.1.viscosity / (p.waveSquare k * p.physical.1.depth ^ 3)) =
      (relativeSquare p k)⁻¹ := by
    dsimp [relativeSquare]
    field_simp
  simp only [strain, physicalStrain_gram, smul_add, smul_smul,
    slopeCoefficient, curvatureCoefficient]

theorem mass_positive {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial)
    (independent : LinearIndependent ℝ (fun i => realPolynomial (beta i).polynomial)) :
    (mass p k beta).PosDef := by
  rw [mass_gram]
  exact (Matrix.posDef_gram_of_linearIndependent (values_independent beta independent)).add_posSemidef
    ((Matrix.posSemidef_gram ℝ (slopes beta)).smul
      (inv_nonneg.mpr (relativeSquare_positive p k).le))

theorem physicalMass_positive {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial)
    (independent : LinearIndependent ℝ (fun i => realPolynomial (beta i).polynomial)) :
    (physicalMass p k beta).PosDef := by
  rw [physicalMass_gram]
  exact ((Matrix.posDef_gram_of_linearIndependent (values_independent beta independent)).smul
    (mul_pos p.physical.2.density p.physical.2.depth)).add_posSemidef
      ((Matrix.posSemidef_gram ℝ (slopes beta)).smul
        (div_nonneg p.physical.2.density.le
          (mul_nonneg (waveSquare_positive p k).le p.physical.2.depth.le)))

theorem strain_nonnegative {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) : (strain p k beta).PosSemidef := by
  rw [strain_gram]
  exact ((Matrix.posSemidef_gram ℝ (slopes beta)).smul (by norm_num : (0 : ℝ) ≤ 4)).add
    ((Matrix.posSemidef_gram ℝ (curvatures p k beta)).smul
      (inv_nonneg.mpr (relativeSquare_positive p k).le))

theorem physicalStrain_nonnegative {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) : (physicalStrain p k beta).PosSemidef := by
  rw [physicalStrain_gram]
  exact ((Matrix.posSemidef_gram ℝ (slopes beta)).smul
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) p.physical.2.viscosity.le)
      p.physical.2.depth.le)).add
      ((Matrix.posSemidef_gram ℝ (curvatures p k beta)).smul
        (div_nonneg p.physical.2.viscosity.le
          (mul_nonneg (waveSquare_positive p k).le (pow_nonneg p.physical.2.depth.le 3))))

private theorem gram_quadratic {n : ℕ} (v : Fin n → L2) (x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.gram ℝ v *ᵥ x) = ‖∑ i, x i • v i‖ ^ 2 := by
  simpa using Matrix.star_dotProduct_gram_mulVec v x x

theorem mass_quadratic {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) (x : Fin n → ℝ) :
    x ⬝ᵥ (mass p k beta *ᵥ x) = ‖∑ i, x i • values beta i‖ ^ 2 +
      (relativeSquare p k)⁻¹ * ‖∑ i, x i • slopes beta i‖ ^ 2 := by
  rw [mass_gram, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, gram_quadratic, gram_quadratic]
  rfl

theorem strain_quadratic {n : ℕ} (p : Parameters) (k : Frequency)
    (beta : Fin n → ClampedPolynomial) (x : Fin n → ℝ) :
    x ⬝ᵥ (strain p k beta *ᵥ x) = 4 * ‖∑ i, x i • slopes beta i‖ ^ 2 +
      (relativeSquare p k)⁻¹ * ‖∑ i, x i • curvatures p k beta i‖ ^ 2 := by
  rw [strain_gram, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    gram_quadratic, gram_quadratic]
  rfl

namespace Examples

theorem initial_independent :
    LinearIndependent ℝ (fun i => realPolynomial (initialBasis i).polynomial) := by
  rw [Fintype.linearIndependent_iff]
  intro a zero i
  have degreeThree := congrArg (fun P : Polynomial ℝ => P.coeff 3) zero
  have secondZero : a 1 = 0 := by
    simpa [Fin.sum_univ_two, initialBasis, beta0, beta1, realPolynomial] using degreeThree
  have degreeTwo := congrArg (fun P : Polynomial ℝ => P.coeff 2) zero
  have firstZero : a 0 = 0 := by
    simpa [Fin.sum_univ_two, initialBasis, beta0, beta1, realPolynomial, secondZero] using degreeTwo
  fin_cases i
  · exact firstZero
  · exact secondZero

theorem initial_nonorthogonal :
    inner ℝ (values initialBasis 0) (values initialBasis 1) = -(1/30 : ℝ) := by
  simp only [values, ClampedPolynomial.valueL2, polynomialL2_inner]
  change (valueMoment 0 1 : ℝ) = _
  rw [(initial_moments 0 1).1]
  norm_num

theorem initial_mass_positive (p : Parameters) (k : Frequency) :
    (mass p k initialBasis).PosDef := mass_positive p k initialBasis initial_independent

def duplicated : Fin 2 → ClampedPolynomial := fun _ => beta0

theorem duplicated_mass_not_positive (p : Parameters) (k : Frequency) :
    ¬(physicalMass p k duplicated).PosDef := by
  let x : Fin 2 → ℝ := ![1,-1]
  have nonzero : x ≠ 0 := by
    intro same
    have coordinate := congrFun same 0
    norm_num [x] at coordinate
  have zero : x ⬝ᵥ (physicalMass p k duplicated *ᵥ x) = 0 := by
    simp [physicalMass, duplicated, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x]
  intro positive
  have strictlyPositive : 0 < x ⬝ᵥ (physicalMass p k duplicated *ᵥ x) := by
    simpa using positive.dotProduct_mulVec_pos nonzero
  rw [zero] at strictlyPositive
  exact (lt_irrefl (0 : ℝ)) strictlyPositive

def emptyFamily : Fin 0 → ClampedPolynomial := Fin.elim0

theorem empty_mass_positive (p : Parameters) (k : Frequency) :
    (mass p k emptyFamily).PosDef := by
  apply mass_positive
  rw [Fintype.linearIndependent_iff]
  intro a zero i
  exact Fin.elim0 i

end Examples

end
end Navier.FreeSurfaceResponse.FiniteGram
