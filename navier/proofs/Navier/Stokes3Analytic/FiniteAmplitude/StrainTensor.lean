import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Frobenius estimates for the real three-dimensional advection energy pairings. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude.StrainTensor

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius

set_option autoImplicit false

noncomputable section

abbrev Vector3 := EuclideanSpace ℝ (Fin 3)
abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Frobenius contraction of real matrices. -/
def contract (A B : Matrix3) : ℝ :=
  ∑ ij : Fin 3 × Fin 3, A ij.1 ij.2 * B ij.1 ij.2

def selfTensor (p : Vector3) : Matrix3 := Matrix.vecMulVec p p

def mixedTensor (p q : Vector3) : Matrix3 :=
  Matrix.vecMulVec p q + Matrix.vecMulVec q p

def deviatoric (A : Matrix3) : Matrix3 := A - (A.trace / 3) • (1 : Matrix3)

def symmetricPart (A : Matrix3) : Matrix3 := Matrix.of fun i j => (A i j + A j i) / 2

private theorem contract_sum (A B : Matrix3) :
    contract A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [contract, Fintype.sum_prod_type]

theorem contract_self (A : Matrix3) : contract A A = ‖A‖ ^ 2 := by
  have h : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := by positivity
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt h]
  simp only [contract_sum, pow_two]

theorem abs_contract_le (A B : Matrix3) : |contract A B| ≤ ‖A‖ * ‖B‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [sq_abs, mul_pow, ← contract_self A, ← contract_self B]
  simpa only [contract, ← pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ij : Fin 3 × Fin 3 => A ij.1 ij.2) (fun ij => B ij.1 ij.2))

@[simp] theorem trace_deviatoric (A : Matrix3) : (deviatoric A).trace = 0 := by
  simp [deviatoric, Matrix.trace_fin_three]

theorem selfTensor_isSymm (p : Vector3) : (selfTensor p).IsSymm := by
  ext i j
  simp [selfTensor, Matrix.vecMulVec_apply, mul_comm]

theorem mixedTensor_isSymm (p q : Vector3) : (mixedTensor p q).IsSymm := by
  ext i j
  simp [mixedTensor, Matrix.vecMulVec_apply]
  ring

theorem deviatoric_isSymm {A : Matrix3} (hA : A.IsSymm) : (deviatoric A).IsSymm := by
  rw [Matrix.IsSymm] at hA ⊢
  rw [deviatoric, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA]

theorem symmetricPart_isSymm (A : Matrix3) : (symmetricPart A).IsSymm := by
  ext i j
  simp [symmetricPart, add_comm]

@[simp] theorem trace_symmetricPart (A : Matrix3) : (symmetricPart A).trace = A.trace := by
  simp [Matrix.trace_fin_three, symmetricPart]

/-- Pressure terms vanish in the Frobenius pairing against trace-free strain. -/
theorem contract_deviatoric (A S : Matrix3) :
    contract (deviatoric A) S = contract A S - A.trace / 3 * S.trace := by
  simp [contract_sum, deviatoric, Matrix.trace_fin_three, Matrix.one_apply, Fin.sum_univ_three]
  ring

theorem contract_symmetricPart {A : Matrix3} (hA : A.IsSymm) (G : Matrix3) :
    contract A (symmetricPart G) = contract A G := by
  have h (i j : Fin 3) : A j i = A i j := congrFun (congrFun hA i) j
  simp only [contract_sum, symmetricPart, Matrix.of_apply, Fin.sum_univ_three, h]
  ring

/-- The exact pointwise squared norm of the deviatoric self tensor. -/
theorem deviatoric_self_norm_sq (p : Vector3) :
    ‖deviatoric (selfTensor p)‖ ^ 2 = (2 / 3 : ℝ) * ‖p‖ ^ 4 := by
  rw [← contract_self, show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring,
    EuclideanSpace.real_norm_sq_eq]
  simp [contract_sum, deviatoric, selfTensor, Matrix.vecMulVec_apply, Matrix.one_apply,
    dotProduct, Fin.sum_univ_three]
  ring

/-- The exact pointwise squared norm of the deviatoric symmetrized mixed tensor. -/
theorem deviatoric_mixed_norm_sq (p q : Vector3) :
    ‖deviatoric (mixedTensor p q)‖ ^ 2 =
      2 * ‖p‖ ^ 2 * ‖q‖ ^ 2 + (2 / 3 : ℝ) * (dotProduct p q) ^ 2 := by
  rw [← contract_self, EuclideanSpace.real_norm_sq_eq p, EuclideanSpace.real_norm_sq_eq q]
  simp [contract_sum, deviatoric, mixedTensor, Matrix.vecMulVec_apply, Matrix.one_apply,
    dotProduct, Fin.sum_univ_three]
  ring

theorem deviatoric_self_norm (p : Vector3) :
    ‖deviatoric (selfTensor p)‖ = Real.sqrt (2 / 3) * ‖p‖ ^ 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  rw [deviatoric_self_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  ring

theorem deviatoric_mixed_norm_le (p q : Vector3) :
    ‖deviatoric (mixedTensor p q)‖ ≤ Real.sqrt (8 / 3) * ‖p‖ * ‖q‖ := by
  have hdot : (dotProduct p q) ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    simpa only [dotProduct, EuclideanSpace.real_norm_sq_eq] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => p i) (fun i => q i))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [deviatoric_mixed_norm_sq, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3)]
  linarith only [hdot]

theorem abs_contract_selfTensor_le (p : Vector3) (S : Matrix3) (hS : S.trace = 0) :
    |contract (selfTensor p) S| ≤ Real.sqrt (2 / 3) * ‖p‖ ^ 2 * ‖S‖ := by
  have h := abs_contract_le (deviatoric (selfTensor p)) S
  simpa only [contract_deviatoric, hS, mul_zero, sub_zero, deviatoric_self_norm] using h

theorem abs_contract_mixedTensor_le (p q : Vector3) (S : Matrix3) (hS : S.trace = 0) :
    |contract (mixedTensor p q) S| ≤ Real.sqrt (8 / 3) * ‖p‖ * ‖q‖ * ‖S‖ := by
  have h := (abs_contract_le (deviatoric (mixedTensor p q)) S).trans
    (mul_le_mul_of_nonneg_right (deviatoric_mixed_norm_le p q) (norm_nonneg S))
  simpa only [contract_deviatoric, hS, mul_zero, sub_zero] using h

/-- The transpose cross term is the only difference from one half of the full squared norm. -/
theorem symmetricPart_norm_sq (G : Matrix3) :
    ‖symmetricPart G‖ ^ 2 = (‖G‖ ^ 2 + contract G Gᵀ) / 2 := by
  rw [← contract_self (symmetricPart G), ← contract_self G]
  simp [contract_sum, symmetricPart, Fin.sum_univ_three]
  ring

private theorem symmetricPart_norm_le (G : Matrix3) : ‖symmetricPart G‖ ≤ ‖G‖ := by
  have h := (le_abs_self _).trans (abs_contract_le G Gᵀ)
  rw [Matrix.frobenius_norm_transpose, ← pow_two] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [symmetricPart_norm_sq]
  linarith only [h]

private theorem continuous_contract :
    Continuous (fun AB : Matrix3 × Matrix3 => contract AB.1 AB.2) :=
  continuous_finsetSum _ fun ij _ =>
    (continuous_fst.matrix_elem ij.1 ij.2).mul (continuous_snd.matrix_elem ij.1 ij.2)

private theorem continuous_vector_apply (i : Fin 3) : Continuous (fun p : Vector3 => p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

private theorem continuous_selfTensor : Continuous selfTensor :=
  continuous_matrix fun i j => (continuous_vector_apply i).mul (continuous_vector_apply j)

private theorem continuous_mixedTensor :
    Continuous (fun pq : Vector3 × Vector3 => mixedTensor pq.1 pq.2) :=
  continuous_matrix fun i j =>
    (((continuous_vector_apply i).comp continuous_fst).mul
      ((continuous_vector_apply j).comp continuous_snd)).add
    (((continuous_vector_apply i).comp continuous_snd).mul
      ((continuous_vector_apply j).comp continuous_fst))

private theorem continuous_symmetricPart : Continuous symmetricPart :=
  continuous_matrix fun i j =>
    ((continuous_id.matrix_elem i j).add (continuous_id.matrix_elem j i)).div_const 2

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The square root of the integrated squared norm. With physical volume normalized to
mass one, this is the physical RMS norm. -/
def rms {E : Type*} [Norm E] (μ : Measure X) (v : X → E) : ℝ :=
  Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)

private theorem memLp_symmetricPart {G : X → Matrix3} (hG : MemLp G 2 μ) :
    MemLp (fun x => symmetricPart (G x)) 2 μ :=
  hG.mono (continuous_symmetricPart.comp_aestronglyMeasurable hG.1)
    (Filter.Eventually.of_forall fun x => symmetricPart_norm_le (G x))

/-- The symmetric-gradient RMS normalization for a solenoidal field. The premise
`hperiodic` supplies the gradient identity obtained by periodic integration by parts. -/
theorem rms_symmetricPart_of_periodic_solenoidal {G : X → Matrix3}
    (hG : MemLp G 2 μ) (htrace : ∀ᵐ x ∂μ, (G x).trace = 0)
    (hperiodic : (∫ x, contract (G x) (G x)ᵀ ∂μ) = ∫ x, (G x).trace ^ 2 ∂μ) :
    rms μ (fun x => symmetricPart (G x)) = rms μ G / Real.sqrt 2 := by
  have hgt : Continuous (fun A : Matrix3 => Aᵀ) :=
    continuous_matrix fun i j => continuous_id.matrix_elem j i
  have hcrossInt : Integrable (fun x => contract (G x) (G x)ᵀ) μ := by
    refine (hG.norm.integrable_mul hG.norm).mono'
      (continuous_contract.comp_aestronglyMeasurable
        (hG.1.prodMk (hgt.comp_aestronglyMeasurable hG.1))) ?_
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Pi.mul_apply, Matrix.frobenius_norm_transpose] using
        abs_contract_le (G x) (G x)ᵀ
  have hcross : (∫ x, contract (G x) (G x)ᵀ ∂μ) = 0 := by
    rw [hperiodic, ← integral_zero]
    refine integral_congr_ae ?_
    filter_upwards [htrace] with x hx
    simp [hx]
  have h :
      (∫ x, ‖symmetricPart (G x)‖ ^ 2 ∂μ) = (∫ x, ‖G x‖ ^ 2 ∂μ) / 2 := by
    simp_rw [symmetricPart_norm_sq, div_eq_mul_inv]
    rw [integral_mul_const, integral_add hG.norm.integrable_sq hcrossInt, hcross, add_zero]
  simp only [rms]
  rw [h, Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _))]

private theorem abs_integral_le_mul_rms {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {v : X → E} {w : X → F}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ᵐ x ∂μ, |f x| ≤ c * (‖v x‖ * ‖w x‖)) :
    |∫ x, f x ∂μ| ≤ c * rms μ v * rms μ w := by
  have hprod : Integrable (fun x => c * (‖v x‖ * ‖w x‖)) μ :=
    (hv.norm.integrable_mul hw.norm).const_mul c
  have hfint : Integrable f μ := hprod.mono' hf (by simpa only [Real.norm_eq_abs] using hbound)
  have hv2 : MemLp (fun x => ‖v x‖) (ENNReal.ofReal 2) μ := by simpa using hv.norm
  have hw2 : MemLp (fun x => ‖w x‖) (ENNReal.ofReal 2) μ := by simpa using hw.norm
  have hholder : (∫ x, ‖v x‖ * ‖w x‖ ∂μ) ≤ rms μ v * rms μ w := by
    simpa only [rms, Real.rpow_two, ← Real.sqrt_eq_rpow] using
      (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun x => norm_nonneg (v x))
        (Filter.Eventually.of_forall fun x => norm_nonneg (w x)) hv2 hw2)
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
    _ ≤ ∫ x, c * (‖v x‖ * ‖w x‖) ∂μ := integral_mono_ae hfint.abs hprod hbound
    _ ≤ c * rms μ v * rms μ w := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hholder hc

private theorem self_rms_factor : Real.sqrt (2 / 3) / Real.sqrt 2 = 1 / Real.sqrt 3 := by
  rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2 / 3),
    show (2 / 3 : ℝ) / 2 = 3⁻¹ by norm_num, Real.sqrt_inv, one_div]

private theorem mixed_rms_factor : Real.sqrt (8 / 3) / Real.sqrt 2 = 2 / Real.sqrt 3 := by
  rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 8 / 3),
    show (8 / 3 : ℝ) / 2 = 2 ^ 2 * 3⁻¹ by norm_num,
    Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_inv, div_eq_mul_inv]

/-- The even production bound for the divergence-form tensor integral.
For a physical energy test, the pairing with projected advection equals
this integral when periodic integration by parts and the solenoidal Leray pairing apply. -/
theorem abs_integral_contract_selfTensor_le {p : X → Vector3} {G : X → Matrix3} {M : ℝ}
    (hp : MemLp p 2 μ) (hG : MemLp G 2 μ)
    (hM : 0 ≤ M) (hsup : ∀ᵐ x ∂μ, ‖p x‖ ≤ M)
    (htrace : ∀ᵐ x ∂μ, (G x).trace = 0)
    (hperiodic : (∫ x, contract (G x) (G x)ᵀ ∂μ) = ∫ x, (G x).trace ^ 2 ∂μ) :
    |∫ x, contract (selfTensor (p x)) (G x) ∂μ| ≤
      (M * rms μ p / Real.sqrt 3) * rms μ G := by
  let S := fun x => symmetricPart (G x)
  have hmeasure : AEStronglyMeasurable (fun x => contract (selfTensor (p x)) (G x)) μ :=
    continuous_contract.comp_aestronglyMeasurable
      ((continuous_selfTensor.comp_aestronglyMeasurable hp.1).prodMk hG.1)
  have hbound : ∀ᵐ x ∂μ, |contract (selfTensor (p x)) (G x)| ≤
      (Real.sqrt (2 / 3) * M) * (‖p x‖ * ‖S x‖) := by
    filter_upwards [htrace, hsup] with x hxtrace hxsup
    rw [← contract_symmetricPart (selfTensor_isSymm (p x))]
    refine (abs_contract_selfTensor_le (p x) (S x) (by simpa [S] using hxtrace)).trans ?_
    rw [pow_two]
    calc
      _ ≤ Real.sqrt (2 / 3) * (M * ‖p x‖) * ‖S x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxsup (norm_nonneg _)) (Real.sqrt_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (Real.sqrt (2 / 3) * M) * rms μ p * rms μ S :=
      abs_integral_le_mul_rms hp (memLp_symmetricPart hG) hmeasure (by positivity) hbound
    _ = _ := by
      dsimp only [S]
      rw [rms_symmetricPart_of_periodic_solenoidal hG htrace hperiodic]
      calc
        _ = (Real.sqrt (2 / 3) / Real.sqrt 2) * M * rms μ p * rms μ G := by ring
        _ = _ := by
          rw [self_rms_factor]
          ring

/-- The odd return bound for the symmetrized divergence-form tensor integral. -/
theorem abs_integral_contract_mixedTensor_le {p q : X → Vector3} {G : X → Matrix3} {M : ℝ}
    (hp : AEStronglyMeasurable p μ) (hq : MemLp q 2 μ) (hG : MemLp G 2 μ)
    (hM : 0 ≤ M) (hsup : ∀ᵐ x ∂μ, ‖p x‖ ≤ M)
    (htrace : ∀ᵐ x ∂μ, (G x).trace = 0)
    (hperiodic : (∫ x, contract (G x) (G x)ᵀ ∂μ) = ∫ x, (G x).trace ^ 2 ∂μ) :
    |∫ x, contract (mixedTensor (p x) (q x)) (G x) ∂μ| ≤
      (2 * M * rms μ q / Real.sqrt 3) * rms μ G := by
  let S := fun x => symmetricPart (G x)
  have hmeasure : AEStronglyMeasurable (fun x => contract (mixedTensor (p x) (q x)) (G x)) μ :=
    continuous_contract.comp_aestronglyMeasurable
      ((continuous_mixedTensor.comp_aestronglyMeasurable (hp.prodMk hq.1)).prodMk hG.1)
  have hbound : ∀ᵐ x ∂μ, |contract (mixedTensor (p x) (q x)) (G x)| ≤
      (Real.sqrt (8 / 3) * M) * (‖q x‖ * ‖S x‖) := by
    filter_upwards [htrace, hsup] with x hxtrace hxsup
    rw [← contract_symmetricPart (mixedTensor_isSymm (p x) (q x))]
    refine (abs_contract_mixedTensor_le (p x) (q x) (S x) (by simpa [S] using hxtrace)).trans ?_
    calc
      _ ≤ Real.sqrt (8 / 3) * M * ‖q x‖ * ‖S x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxsup (Real.sqrt_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (Real.sqrt (8 / 3) * M) * rms μ q * rms μ S :=
      abs_integral_le_mul_rms hq (memLp_symmetricPart hG) hmeasure (by positivity) hbound
    _ = _ := by
      dsimp only [S]
      rw [rms_symmetricPart_of_periodic_solenoidal hG htrace hperiodic]
      calc
        _ = (Real.sqrt (8 / 3) / Real.sqrt 2) * M * rms μ q * rms μ G := by ring
        _ = _ := by
          rw [mixed_rms_factor]
          ring

end Integral

private def e0 : Vector3 := EuclideanSpace.single 0 1

private theorem e0_norm : ‖e0‖ = 1 := by simp [e0]

private theorem axisTensor_trace : (selfTensor e0).trace = 1 := by
  simp [selfTensor, Matrix.trace_vecMulVec, e0, dotProduct, Fin.sum_univ_three]

private theorem axisTensor_norm : ‖selfTensor e0‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [← contract_self]
  norm_num [contract_sum, selfTensor, Matrix.vecMulVec_apply, e0, Pi.single_apply,
    Fin.sum_univ_three]

private theorem mixed_contract_self (p : Vector3) (S : Matrix3) :
    contract (mixedTensor p p) S = 2 * contract (selfTensor p) S := by
  simp [contract_sum, mixedTensor, selfTensor, Fin.sum_univ_three]
  ring

/-- Collinear vectors and their nonzero deviatoric tensor attain both pointwise constants. -/
theorem pointwise_constants_attained :
    ∃ (p : Vector3) (S : Matrix3), ‖p‖ = 1 ∧ S.IsSymm ∧ S.trace = 0 ∧ S ≠ 0 ∧
      |contract (selfTensor p) S| = Real.sqrt (2 / 3) * ‖p‖ ^ 2 * ‖S‖ ∧
      |contract (mixedTensor p p) S| = Real.sqrt (8 / 3) * ‖p‖ * ‖p‖ * ‖S‖ := by
  let S := deviatoric (selfTensor e0)
  have htrace : S.trace = 0 := trace_deviatoric _
  have hnorm : ‖S‖ = Real.sqrt (2 / 3) := by
    rw [show S = deviatoric (selfTensor e0) by rfl, deviatoric_self_norm, e0_norm]
    ring
  have hSn : S ≠ 0 := norm_pos_iff.1 (by rw [hnorm]; positivity)
  have hcontract : contract (selfTensor e0) S = ‖S‖ ^ 2 := by
    rw [← contract_self S]
    symm
    change contract (deviatoric (selfTensor e0)) S = _
    rw [contract_deviatoric, htrace, mul_zero, sub_zero]
  have hfactor : Real.sqrt (8 / 3) = 2 * Real.sqrt (2 / 3) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  refine ⟨e0, S, e0_norm, deviatoric_isSymm (selfTensor_isSymm e0), htrace, hSn, ?_, ?_⟩
  · rw [hcontract, abs_of_nonneg (sq_nonneg _), hnorm, e0_norm]
    ring
  · rw [mixed_contract_self, hcontract, abs_of_nonneg (by positivity), hfactor, hnorm, e0_norm]
    ring

/-- The unit axial projector is symmetric with trace one and violates both pointwise bounds. -/
theorem trace_condition_counterexample :
    ∃ (p : Vector3) (S : Matrix3), S.IsSymm ∧ S.trace = 1 ∧
      Real.sqrt (2 / 3) * ‖p‖ ^ 2 * ‖S‖ < |contract (selfTensor p) S| ∧
      Real.sqrt (8 / 3) * ‖p‖ * ‖p‖ * ‖S‖ < |contract (mixedTensor p p) S| := by
  refine ⟨e0, selfTensor e0, selfTensor_isSymm e0, axisTensor_trace, ?_, ?_⟩
  · have h : Real.sqrt (2 / 3) < 1 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    simpa [contract_self, e0_norm, axisTensor_norm] using h
  · have h : Real.sqrt (8 / 3) < 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    simpa [mixed_contract_self, contract_self, e0_norm, axisTensor_norm] using h

/-- The longitudinal mode `(sin x₁, 0, 0)` has symmetric gradient equal to its full
gradient, and the RMS normalization by `√2` fails over a period. Its transpose
cross term still equals the squared divergence. -/
theorem longitudinal_periodic_gradient_counterexample :
    let μ : Measure ℝ :=
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let G : ℝ → Matrix3 := fun x => deriv Real.sin x • selfTensor e0
    Function.Periodic Real.sin (2 * Real.pi) ∧ MemLp G 2 μ ∧
      (∫ x, contract (G x) (G x)ᵀ ∂μ) = (∫ x, (G x).trace ^ 2 ∂μ) ∧
      rms μ G / Real.sqrt 2 < rms μ (fun x => symmetricPart (G x)) := by
  dsimp only
  simp only [Real.deriv_sin]
  let G : ℝ → Matrix3 := fun x => Real.cos x • selfTensor e0
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let μ : Measure ℝ := ENNReal.ofReal ((2 * Real.pi)⁻¹) • μ₀
  change Function.Periodic Real.sin (2 * Real.pi) ∧ MemLp G 2 μ ∧
    (∫ x, contract (G x) (G x)ᵀ ∂μ) = (∫ x, (G x).trace ^ 2 ∂μ) ∧
    rms μ G / Real.sqrt 2 < rms μ (fun x => symmetricPart (G x))
  have hs (x : ℝ) : (G x)ᵀ = G x := by
    change (Real.cos x • selfTensor e0)ᵀ = Real.cos x • selfTensor e0
    rw [Matrix.transpose_smul, show (selfTensor e0)ᵀ = selfTensor e0 from selfTensor_isSymm e0]
  have hn (x : ℝ) : ‖G x‖ ^ 2 = Real.cos x ^ 2 := by
    simp [G, norm_smul, axisTensor_norm, Real.norm_eq_abs]
  have hsym : (fun x => symmetricPart (G x)) = G := by
    funext x
    ext i j
    have h := congrFun (congrFun (hs x) i) j
    change G x j i = G x i j at h
    simp [symmetricPart, h]
  have hG : MemLp G 2 μ := by
    have hmeasurable : AEStronglyMeasurable G μ :=
      Real.continuous_cos.aestronglyMeasurable.smul_const (selfTensor e0)
    refine (memLp_two_iff_integrable_sq_norm hmeasurable).2 ?_
    simp_rw [hn]
    exact ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi)).1.smul_measure
      ENNReal.ofReal_ne_top
  have hcos : (∫ x, Real.cos x ^ 2 ∂μ₀) = Real.pi := by
    rw [show (∫ x, Real.cos x ^ 2 ∂μ₀) = ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ 2 from
      (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm]
    rw [integral_cos_sq, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    ring
  have hrms : rms μ G = Real.sqrt (1 / 2) := by
    dsimp only [rms, μ]
    simp_rw [hn]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hcos, smul_eq_mul]
    congr 1
    field_simp [Real.pi_ne_zero]
  refine ⟨Real.sin_periodic, hG, ?_, ?_⟩
  · simp_rw [hs, contract_self, hn]
    congr 1
    funext x
    simp [G, Matrix.trace_smul, axisTensor_trace]
  · rw [hsym, hrms]
    exact div_lt_self (Real.sqrt_pos.2 (by norm_num)) Real.one_lt_sqrt_two

end

end Navier.Stokes3Analytic.FiniteAmplitude.StrainTensor
