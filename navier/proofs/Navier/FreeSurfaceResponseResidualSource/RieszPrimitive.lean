import Navier.FreeSurfaceResponseResidualSource.RieszIdentity
import Navier.FreeSurfaceResponseResidualSource.RieszScaling
import Navier.FreeSurfaceResponse.ResidualCoercivity

/-! Full-test pure stiffness in the original primitive coordinates. -/

namespace Navier.FreeSurfaceResponseResidualSource.RieszPrimitive

open Polynomial MeasureTheory
open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePolynomialDenotation
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse
open ResidualPath ResidualDualBound ResidualCoercivity ResidualPolynomial
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def witness (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) : V p.semanticPoint k :=
  primitiveTest p k f g

theorem witness_coordinates (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) (phase : Fin 2) :
    (strainCoordinates p.semanticPoint k).symm (witness p k f g phase) =
      WithLp.toLp 2 ![f phase, p.waveNumber k • g phase] := by
  simp only [witness, primitiveTest, modalVelocity, PiLp.toLp_apply, modalScalar,
    ContinuousLinearEquiv.symm_apply_apply, modalData, ofSecond_second]

theorem witness_add (p : Parameters) (k : Frequency) (f g a b : Fin 2 → L2) :
    witness p k (fun phase => f phase + a phase) (fun phase => g phase + b phase) =
      witness p k f g + witness p k a b := by
  apply PiLp.ext
  intro phase
  apply (strainCoordinates p.semanticPoint k).symm.injective
  change (strainCoordinates p.semanticPoint k).symm
      (witness p k (fun phase => f phase + a phase) (fun phase => g phase + b phase) phase) =
    (strainCoordinates p.semanticPoint k).symm (witness p k f g phase + witness p k a b phase)
  rw [map_add, witness_coordinates, witness_coordinates, witness_coordinates]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [smul_add]

theorem witness_smul (p : Parameters) (k : Frequency) (s : ℝ) (f g : Fin 2 → L2) :
    witness p k (fun phase => s • f phase) (fun phase => s • g phase) = s • witness p k f g := by
  apply PiLp.ext
  intro phase
  apply (strainCoordinates p.semanticPoint k).symm.injective
  change (strainCoordinates p.semanticPoint k).symm
      (witness p k (fun phase => s • f phase) (fun phase => s • g phase) phase) =
    (strainCoordinates p.semanticPoint k).symm (s • witness p k f g phase)
  rw [map_smul, witness_coordinates, witness_coordinates]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [smul_smul, mul_comm]

def witnessPath (p : Parameters) (k : Frequency) (f g : Fin 3 → Fin 2 → L2) (theta : ℝ) :
    V p.semanticPoint k := ResidualMoments.path (fun i => witness p k (f i) (g i)) theta

theorem witnessPath_continuous (p : Parameters) (k : Frequency) (f g : Fin 3 → Fin 2 → L2) :
    Continuous (witnessPath p k f g) := ResidualMoments.path_continuous _

theorem witnessPath_primitives (p : Parameters) (k : Frequency) (f g : Fin 3 → Fin 2 → L2)
    (theta : ℝ) :
    witnessPath p k f g theta = witness p k
      (fun phase => ResidualMoments.path (fun i => f i phase) theta)
      (fun phase => ResidualMoments.path (fun i => g i phase) theta) := by
  simp only [witnessPath, ResidualMoments.path, Fin.sum_univ_three]
  rw [witness_add, witness_add, witness_smul, witness_smul, witness_smul]

def poloidalStiffness (p : Parameters) (k : Frequency) (f : L2) : L2 :=
  (p.physical.1.viscosity / (p.waveSquare k * p.physical.1.depth ^ 3)) • f +
    (p.physical.1.viscosity / p.physical.1.depth) •
      ((4 : ℝ) • Kstar (K f) + K (K f) + Kstar (Kstar f)) +
    (p.physical.1.viscosity * p.waveSquare k * p.physical.1.depth) •
      Kstar (Kstar (K (K f)))

def transverseStiffness (p : Parameters) (k : Frequency) (g : L2) : L2 :=
  (p.physical.1.viscosity * p.waveSquare k / p.physical.1.depth) • g +
    (p.physical.1.viscosity * p.physical.1.depth * p.waveSquare k ^ 2) • Kstar (K g)

def phasePoloidalStiffness (p : Parameters) (k : Frequency) (f : Fin 2 → L2) : PhaseL2 :=
  WithLp.toLp 2 (fun phase => poloidalStiffness p k (f phase))

def phaseTransverseStiffness (p : Parameters) (k : Frequency) (g : Fin 2 → L2) : PhaseL2 :=
  WithLp.toLp 2 (fun phase => transverseStiffness p k (g phase))

theorem poloidalStiffness_apply (p : Parameters) (k : Frequency) (f a : L2) :
    inner ℝ (poloidalStiffness p k f) a = poloidalStrain p k (ofSecond f) (ofSecond a) := by
  have depth := p.physical.2.depth
  have frequency := waveSquare_pos p k
  simp only [poloidalStiffness, poloidalStrain, ofSecond_slope, ofSecond_second,
    ofSecond_value, inner_add_left, real_inner_smul_left, inner_add_right,
    inner_smul_right, adjoint_inner]
  field_simp [depth.ne', frequency.ne']
  ring

theorem transverseStiffness_apply (p : Parameters) (k : Frequency) (g b : L2) :
    inner ℝ (transverseStiffness p k g) b = transverseStrain p k (ofSecond g) (ofSecond b) := by
  simp only [transverseStiffness, transverseStrain, ofSecond_slope, ofSecond_second,
    inner_add_left, real_inner_smul_left, adjoint_inner]

/-- Both phases and every longitudinal/transverse vertical test are retained. -/
theorem stiffness_representation (p : Parameters) (k : Frequency) (f g a b : Fin 2 → L2) :
    inner ℝ (witness p k f g) (primitiveTest p k a b) =
      inner ℝ (phasePoloidalStiffness p k f) (WithLp.toLp 2 a) +
      inner ℝ (phaseTransverseStiffness p k g) (WithLp.toLp 2 b) := by
  change inner ℝ (modalVelocity p k (fun phase => ofSecond (f phase))
    (fun phase => ofSecond (g phase))) (primitiveTest p k a b) = _
  rw [primitiveTest_strain]
  simp only [phasePoloidalStiffness, phaseTransverseStiffness, PiLp.inner_apply,
    poloidalStiffness_apply, transverseStiffness_apply, Finset.sum_add_distrib]

theorem defect_representation (p : Parameters) (k : Frequency)
    (R : StrongDual ℝ (V p.semanticPoint k)) (fp ft : PhaseL2) (f g : Fin 2 → L2)
    (represented : ∀ a b : Fin 2 → L2, R (primitiveTest p k a b) =
      inner ℝ fp (WithLp.toLp 2 a) + inner ℝ ft (WithLp.toLp 2 b))
    (a b : Fin 2 → L2) :
    RieszIdentity.defect R (witness p k f g) (primitiveTest p k a b) =
      inner ℝ (fp - phasePoloidalStiffness p k f) (WithLp.toLp 2 a) +
      inner ℝ (ft - phaseTransverseStiffness p k g) (WithLp.toLp 2 b) := by
  simp only [RieszIdentity.defect, sub_apply, innerSL_apply_apply,
    represented, stiffness_representation, inner_sub_left]
  ring

theorem pairing_representation (p : Parameters) (k : Frequency)
    (R : StrongDual ℝ (V p.semanticPoint k)) (fp ft : PhaseL2) (f g : Fin 2 → L2)
    (represented : ∀ a b : Fin 2 → L2, R (primitiveTest p k a b) =
      inner ℝ fp (WithLp.toLp 2 a) + inner ℝ ft (WithLp.toLp 2 b)) :
    RieszIdentity.pairing R (witness p k f g) =
      inner ℝ ((2 : ℝ) • fp - phasePoloidalStiffness p k f) (WithLp.toLp 2 f) +
      inner ℝ ((2 : ℝ) • ft - phaseTransverseStiffness p k g) (WithLp.toLp 2 g) := by
  have action : R (witness p k f g) =
      inner ℝ fp (WithLp.toLp 2 f) + inner ℝ ft (WithLp.toLp 2 g) := represented f g
  have energy : ‖witness p k f g‖ ^ 2 =
      inner ℝ (phasePoloidalStiffness p k f) (WithLp.toLp 2 f) +
      inner ℝ (phaseTransverseStiffness p k g) (WithLp.toLp 2 g) := by
    rw [← real_inner_self_eq_norm_sq]
    exact stiffness_representation p k f g f g
  unfold RieszIdentity.pairing
  rw [action, energy]
  simp only [inner_sub_left, real_inner_smul_left]
  ring

private theorem weighted_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (scale : ℝ) (positive : 0 < scale) (x y : E) :
    2 * inner ℝ x y ≤ scale * ‖x‖ ^ 2 + ‖y‖ ^ 2 / scale := by
  have nonnegative := sq_nonneg ‖scale • x - y‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left] at nonnegative
  apply (mul_le_mul_iff_right₀ positive).mp
  have cancel := div_mul_cancel₀ (‖y‖ ^ 2) positive.ne'
  nlinarith

def remainderMajorant (p : Parameters) (k : Frequency) (fp ft : PhaseL2) : ℝ :=
  uniformPoloidalFactor p k * ‖fp‖ ^ 2 + transverseFactor p k * ‖ft‖ ^ 2

/-- This is the original full V norm; no finite inverse is a premise. -/
theorem norm_square_le_of_representation (p : Parameters) (k : Frequency)
    (R : StrongDual ℝ (V p.semanticPoint k)) (fp ft : PhaseL2)
    (represented : ∀ f g : Fin 2 → L2, R (primitiveTest p k f g) =
      inner ℝ fp (WithLp.toLp 2 f) + inner ℝ ft (WithLp.toLp 2 g)) :
    ‖R‖ ^ 2 ≤ remainderMajorant p k fp ft := by
  let v := (InnerProductSpace.toDual ℝ (V p.semanticPoint k)).symm R
  have vnorm : ‖v‖ = ‖R‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map R
  have self : R v = ‖R‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq, vnorm]
  obtain ⟨f, g, same⟩ := primitiveTest_surjective p k v
  have hp := uniformPoloidalFactor_pos p k
  have ht := transverseFactor_pos p k
  have hf : ‖(WithLp.toLp 2 f : PhaseL2)‖ ^ 2 / uniformPoloidalFactor p k ≤
      ∑ phase, poloidalEnergy p k (f phase) := by
    apply (div_le_iff₀ hp).2
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    exact Finset.sum_le_sum (fun phase _ => by
      simpa only [mul_comm] using poloidal_uniform_coercive p k (f phase))
  have hg : ‖(WithLp.toLp 2 g : PhaseL2)‖ ^ 2 / transverseFactor p k ≤
      ∑ phase, transverseEnergy p k (g phase) := by
    apply (div_le_iff₀ ht).2
    simpa only [mul_comm] using phase_transverse_coercive p k g
  have first := weighted_pairing _ hp fp (WithLp.toLp 2 f)
  have second := weighted_pairing _ ht ft (WithLp.toLp 2 g)
  have energy := primitiveTest_energy p k f g
  rw [same, vnorm, Finset.sum_add_distrib] at energy
  have action := represented f g
  rw [same, self] at action
  unfold remainderMajorant
  linarith

def remainderCharge (p : Parameters) (k : Frequency) (H : ℝ)
    (sp st : Fin 3 → PhaseL2) : ℝ :=
  H * (uniformPoloidalFactor p k * ResidualMoments.gram sp +
    transverseFactor p k * ResidualMoments.gram st)

theorem remainderMajorant_integral (p : Parameters) (k : Frequency) (H : ℝ) (positive : 0 < H)
    (sp st : Fin 3 → PhaseL2) :
    (∫ time in (0 : ℝ)..H, remainderMajorant p k
      (ResidualMoments.path sp (time / H)) (ResidualMoments.path st (time / H))) =
      remainderCharge p k H sp st := by
  unfold remainderMajorant
  rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,
      ResidualMoments.physical_norm_square_integral H positive]
    unfold remainderCharge
    ring
  · exact Continuous.intervalIntegrable (by unfold ResidualMoments.path; fun_prop) _ _
  · exact Continuous.intervalIntegrable (by unfold ResidualMoments.path; fun_prop) _ _

theorem remainder_integral_bound (p : Parameters) (k : Frequency) (H : ℝ) (positive : 0 < H)
    (R : ℝ → StrongDual ℝ (V p.semanticPoint k)) (z : ℝ → V p.semanticPoint k)
    (hR : Continuous R) (hz : Continuous z) (sp st : Fin 3 → PhaseL2)
    (represented : ∀ (theta : ℝ) (f g : Fin 2 → L2),
      RieszIdentity.defect (R theta) (z theta) (primitiveTest p k f g) =
        inner ℝ (ResidualMoments.path sp theta) (WithLp.toLp 2 f) +
        inner ℝ (ResidualMoments.path st theta) (WithLp.toLp 2 g)) :
    RieszIdentity.remainderIntegral H R z ≤ remainderCharge p k H sp st := by
  rw [← remainderMajorant_integral p k H positive sp st]
  apply intervalIntegral.integral_mono_on positive.le
  · exact (((RieszIdentity.defect_continuous R z hR hz).comp
      (continuous_id.div_const H)).norm.pow 2).intervalIntegrable _ _
  · exact Continuous.intervalIntegrable
      (by unfold remainderMajorant ResidualMoments.path; fun_prop) _ _
  · intro time _
    exact norm_square_le_of_representation p k _ _ _ (represented (time / H))

def poloidalOperator (component : Fin 3) (q : Polynomial ℚ) : Polynomial ℚ :=
  if component = 0 then q else if component = 1 then
    (4 : ℚ) • backwardRat (forwardRat q) + forwardRat (forwardRat q) + backwardRat (backwardRat q)
  else backwardRat (backwardRat (forwardRat (forwardRat q)))

def transverseOperator (component : Fin 2) (q : Polynomial ℚ) : Polynomial ℚ :=
  if component = 0 then q else backwardRat (forwardRat q)

def poloidalMatrix (component row column : ℕ) : ℤ :=
  if component = 0 then
    if row = column then RieszScaling.fourthScale else 0
  else if component = 1 then
    (if row = 0 then (((RieszScaling.fourthScale / ((column + 1) * (column + 2))) * (column + 5) : ℕ) : ℤ) else 0) -
    (if row = 1 then ((RieszScaling.fourthScale / (column + 1) : ℕ) : ℤ) else 0) -
    (if row = column + 2 then ((2 * (RieszScaling.fourthScale / ((column + 1) * (column + 2))) : ℕ) : ℤ) else 0)
  else
    (if row = 0 then ((RieszScaling.fourthScale / ((column + 1) * (column + 2) * (column + 4)) : ℕ) : ℤ) else 0) -
    (if row = 1 then ((RieszScaling.fourthScale / ((column + 1) * (column + 2) * (column + 3)) : ℕ) : ℤ) else 0) +
    (if row = column + 4 then ((RieszScaling.fourthScale /
      ((column + 1) * (column + 2) * (column + 3) * (column + 4)) : ℕ) : ℤ) else 0)

def transverseMatrix (component row column : ℕ) : ℤ :=
  if component = 0 then
    if row = column then RieszScaling.pairScale else 0
  else
    (if row = 0 then ((RieszScaling.pairScale / ((column + 1) * (column + 2)) : ℕ) : ℤ) else 0) -
    (if row = column + 2 then ((RieszScaling.pairScale / ((column + 1) * (column + 2)) : ℕ) : ℤ) else 0)

theorem poloidal_matrix_meaning (component : Fin 3) (column : Fin 8) (row : ℕ) :
    (poloidalMatrix component.val row column.val : ℚ) =
      (((RieszScaling.fourthScale : ℚ) •
        poloidalOperator component (monomial column.val 1)).coeff row) := by
  fin_cases component <;> fin_cases column <;>
    norm_num [poloidalMatrix, poloidalOperator, RieszScaling.fourthScale, backwardRat,
      forwardRat_add, forwardRat_sub, forwardRat_smul, forwardRat_monomial, forwardRat_C,
      forwardRat_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_monomial,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_smul, Polynomial.coeff_monomial,
      Polynomial.coeff_C, Polynomial.coeff_one, eq_comm]
  all_goals split_ifs <;> norm_num

theorem transverse_matrix_meaning (component : Fin 2) (column : Fin 8) (row : ℕ) :
    (transverseMatrix component.val row column.val : ℚ) =
      (((RieszScaling.pairScale : ℚ) •
        transverseOperator component (monomial column.val 1)).coeff row) := by
  fin_cases component <;> fin_cases column <;>
    norm_num [transverseMatrix, transverseOperator, RieszScaling.pairScale, backwardRat,
      forwardRat_add, forwardRat_sub, forwardRat_smul, forwardRat_monomial, forwardRat_C,
      forwardRat_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_monomial,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_smul, Polynomial.coeff_monomial,
      Polynomial.coeff_C, Polynomial.coeff_one, eq_comm]
  all_goals split_ifs <;> norm_num

theorem backward_smul (a : ℚ) (q : Polynomial ℚ) :
    backwardRat (a • q) = a • backwardRat q := by
  simp only [backwardRat, forwardRat_smul, Polynomial.eval_smul, smul_sub, Polynomial.smul_C]

theorem poloidalOperator_add (component : Fin 3) (p q : Polynomial ℚ) :
    poloidalOperator component (p + q) = poloidalOperator component p + poloidalOperator component q := by
  by_cases first : component = 0
  · simp only [poloidalOperator, if_pos first]
  · by_cases second : component = 1
    · simp only [poloidalOperator, if_neg first, if_pos second, forwardRat_add,
        backward_add, smul_add]
      module
    · simp only [poloidalOperator, if_neg first, if_neg second, forwardRat_add, backward_add]

theorem poloidalOperator_smul (component : Fin 3) (a : ℚ) (q : Polynomial ℚ) :
    poloidalOperator component (a • q) = a • poloidalOperator component q := by
  by_cases first : component = 0
  · simp only [poloidalOperator, if_pos first]
  · by_cases second : component = 1
    · simp only [poloidalOperator, if_neg first, if_pos second, forwardRat_smul, backward_smul,
        smul_add, smul_smul]
      module
    · simp only [poloidalOperator, if_neg first, if_neg second, forwardRat_smul, backward_smul]

theorem transverseOperator_add (component : Fin 2) (p q : Polynomial ℚ) :
    transverseOperator component (p + q) = transverseOperator component p + transverseOperator component q := by
  by_cases first : component = 0
  · simp only [transverseOperator, if_pos first]
  · simp only [transverseOperator, if_neg first, forwardRat_add, backward_add]

theorem transverseOperator_smul (component : Fin 2) (a : ℚ) (q : Polynomial ℚ) :
    transverseOperator component (a • q) = a • transverseOperator component q := by
  by_cases first : component = 0
  · simp only [transverseOperator, if_pos first]
  · simp only [transverseOperator, if_neg first, forwardRat_smul, backward_smul]

def poloidalLinear (component : Fin 3) : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun := poloidalOperator component
  map_add' := poloidalOperator_add component
  map_smul' := poloidalOperator_smul component

def transverseLinear (component : Fin 2) : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun := transverseOperator component
  map_add' := transverseOperator_add component
  map_smul' := transverseOperator_smul component

theorem poloidal_matrix_sum (component : Fin 3) (c : Fin 8 → ℚ) (row : ℕ) :
    (((RieszScaling.fourthScale : ℚ) •
      poloidalOperator component (ResidualMoments.spatial c)).coeff row) =
      ∑ column : Fin 8, (poloidalMatrix component.val row column.val : ℚ) * c column := by
  change (((RieszScaling.fourthScale : ℚ) •
    poloidalLinear component (∑ column : Fin 8, monomial column.val (c column))).coeff row) = _
  rw [map_sum, Finset.smul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro column _
  have monomial_shape : monomial column.val (c column) = c column • monomial column.val (1 : ℚ) := by
    rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [monomial_shape, map_smul, smul_smul]
  change ((RieszScaling.fourthScale : ℚ) * c column) *
    (poloidalOperator component (monomial column.val 1)).coeff row = _
  rw [poloidal_matrix_meaning]
  simp only [Polynomial.coeff_smul, smul_eq_mul]
  ring

theorem transverse_matrix_sum (component : Fin 2) (c : Fin 8 → ℚ) (row : ℕ) :
    (((RieszScaling.pairScale : ℚ) •
      transverseOperator component (ResidualMoments.spatial c)).coeff row) =
      ∑ column : Fin 8, (transverseMatrix component.val row column.val : ℚ) * c column := by
  change (((RieszScaling.pairScale : ℚ) •
    transverseLinear component (∑ column : Fin 8, monomial column.val (c column))).coeff row) = _
  rw [map_sum, Finset.smul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro column _
  have monomial_shape : monomial column.val (c column) = c column • monomial column.val (1 : ℚ) := by
    rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [monomial_shape, map_smul, smul_smul]
  change ((RieszScaling.pairScale : ℚ) * c column) *
    (transverseOperator component (monomial column.val 1)).coeff row = _
  rw [transverse_matrix_meaning]
  simp only [Polynomial.coeff_smul, smul_eq_mul]
  ring

theorem poloidal_matrix_outside (component : ℕ) (column : Fin 8) (row : ℕ) (above : 12 ≤ row) :
    poloidalMatrix component row column.val = 0 := by
  have zero : row ≠ 0 := by omega
  have one : row ≠ 1 := by omega
  have same : row ≠ column.val := by omega
  have twice : row ≠ column.val + 2 := by omega
  have fourth : row ≠ column.val + 4 := by omega
  simp [poloidalMatrix, zero, one, same, twice, fourth]

theorem transverse_matrix_outside (component : ℕ) (column : Fin 8) (row : ℕ) (above : 10 ≤ row) :
    transverseMatrix component row column.val = 0 := by
  have zero : row ≠ 0 := by omega
  have same : row ≠ column.val := by omega
  have twice : row ≠ column.val + 2 := by omega
  simp [transverseMatrix, zero, same, twice]

theorem poloidal_matrix_bounds : ∀ (component : Fin 3) (row : Fin 12) (column : Fin 8),
    -415800 ≤ poloidalMatrix component.val row.val column.val ∧
      poloidalMatrix component.val row.val column.val ≤ 415800 := by decide

theorem transverse_matrix_bounds : ∀ (component : Fin 2) (row : Fin 10) (column : Fin 8),
    -2520 ≤ transverseMatrix component.val row.val column.val ∧
      transverseMatrix component.val row.val column.val ≤ 2520 := by decide

def poloidalPolynomial (r : RationalParameters) (k : Frequency) (f : Polynomial ℚ) : Polynomial ℚ :=
  (r.viscosity / (r.lambda k * r.depth ^ 3)) • f +
    (r.viscosity / r.depth) • poloidalOperator 1 f +
    (r.viscosity * r.lambda k * r.depth) • poloidalOperator 2 f

def transversePolynomial (r : RationalParameters) (k : Frequency) (g : Polynomial ℚ) : Polynomial ℚ :=
  (r.viscosity * r.lambda k / r.depth) • g +
    (r.viscosity * r.depth * r.lambda k ^ 2) • transverseOperator 1 g

theorem poloidalPolynomial_denotes (r : RationalParameters) (k : Frequency) (f : Polynomial ℚ) :
    rational (poloidalPolynomial r k f) = poloidalStiffness r.parameters k (rational f) := by
  simp [poloidalPolynomial, poloidalOperator, poloidalStiffness, rational_add, rational_smul,
    ← K_rational, ← Kstar_rational, r.lambda_cast, RationalParameters.parameters]

theorem transversePolynomial_denotes (r : RationalParameters) (k : Frequency) (g : Polynomial ℚ) :
    rational (transversePolynomial r k g) = transverseStiffness r.parameters k (rational g) := by
  simp [transversePolynomial, transverseOperator, transverseStiffness, rational_add, rational_smul,
    ← K_rational, ← Kstar_rational, r.lambda_cast, RationalParameters.parameters]

end
end Navier.FreeSurfaceResponseResidualSource.RieszPrimitive
