import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Singleton patches in a rank-one current model

The model adds the unnormalized all-ones outer product to unit resistance. In dimension
`n > 0`, coefficient `γ` here corresponds to coefficient `n * γ` on the normalized mean
projector. The energy obstructions require a physical subspace with this energy and
the indicated patch decompositions. Transferring an eigenvalue to the full system also
requires invariance under the physical preconditioned operator. -/

namespace Mhd.CurrentPatchEnergy

open Matrix
open scoped BigOperators

variable {index : Type*} [Fintype index] [DecidableEq index]

def operator (γ : ℚ) : Matrix index index ℚ :=
  1 + γ • vecMulVec 1 1

def energy (γ : ℚ) (x : index → ℚ) : ℚ :=
  x ⬝ᵥ (operator γ *ᵥ x)

theorem operator_action (γ : ℚ) (x : index → ℚ) :
    operator γ *ᵥ x = x + (γ * ∑ i, x i) • 1 := by
  rw [operator, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, one_dotProduct,
    op_smul_eq_smul, smul_smul]

theorem energy_eq (γ : ℚ) (x : index → ℚ) :
    energy γ x = (∑ i, (x i) ^ 2) + γ * (∑ i, x i) ^ 2 := by
  rw [energy, operator_action, dotProduct_add, dotProduct_smul, dotProduct_one]
  simp only [dotProduct, smul_eq_mul, pow_two, mul_assoc]

theorem operator_posDef (γ : ℚ) (coupling : 0 ≤ γ) :
    (operator (index := index) γ).PosDef := by
  have mean : (vecMulVec (1 : index → ℚ) 1).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (1 : index → ℚ)
  exact PosDef.one.add_posSemidef (mean.smul coupling)

/-- The energy of the injected pieces of the singleton split. -/
def singletonSplitEnergy (γ : ℚ) (x : index → ℚ) : ℚ :=
  ∑ i, energy γ (Pi.single i (x i))

/-- Every coordinate belongs to exactly one singleton patch. -/
theorem singleton_cover_count (i : index) :
    (Finset.univ.filter fun j => (Pi.single j 1 : index → ℚ) i ≠ 0).card = 1 := by
  have membership : (Finset.univ.filter fun j => (Pi.single j 1 : index → ℚ) i ≠ 0) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  rw [membership, Finset.card_singleton]

/-- The singleton decomposition exists and is forced by the assembled vector. -/
theorem singleton_cover (x : index → ℚ) : (∑ i, Pi.single i (x i)) = x := by
  funext i
  rw [Finset.sum_apply, Finset.sum_pi_single, if_pos (Finset.mem_univ i)]

theorem singleton_action (γ : ℚ) (i : index) (value : ℚ) :
    (operator γ *ᵥ Pi.single i value) i = (1 + γ) * value := by
  rw [operator_action, Finset.sum_pi_single']
  simp [add_mul]

/-- The inverse of the restricted scalar block solves the Galerkin row exactly. -/
theorem singleton_inverse_exact {γ : ℚ} (coupling : 0 ≤ γ) (i : index) (load : ℚ) :
    (operator γ *ᵥ Pi.single i ((1 + γ)⁻¹ * load)) i = load := by
  have positive : 0 < 1 + γ := add_pos_of_pos_of_nonneg one_pos coupling
  rw [singleton_action, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul]

theorem singletonSplitEnergy_eq (γ : ℚ) (x : index → ℚ) :
    singletonSplitEnergy γ x = (1 + γ) * ∑ i, (x i) ^ 2 := by
  rw [singletonSplitEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [energy, single_dotProduct, singleton_action]
  ring

theorem cancellation_energies (γ : ℚ) :
    energy γ (![1, -1] : Fin 2 → ℚ) = 2 ∧
      singletonSplitEnergy γ (![1, -1] : Fin 2 → ℚ) = 2 * (1 + γ) := by
  constructor
  · norm_num [energy_eq, Fin.sum_univ_two]
  · norm_num [singletonSplitEnergy_eq, Fin.sum_univ_two]
    ring

/-- Every singleton decomposition fails the proposed bound for some coupling, in dimension two. -/
theorem no_parameter_uniform_decomposition (bound : ℚ) :
    ∃ γ : ℚ, 0 ≤ γ ∧ ∀ w : Fin 2 → ℚ,
      (∑ i, Pi.single i (w i)) = ![1, -1] →
      bound * energy γ (![1, -1] : Fin 2 → ℚ) < singletonSplitEnergy γ w := by
  let γ := max bound 0
  refine ⟨γ, le_max_right _ _, fun w assembled => ?_⟩
  rw [singleton_cover] at assembled
  subst w
  obtain ⟨globalEnergy, localEnergy⟩ := cancellation_energies γ
  rw [globalEnergy, localEnergy]
  have comparison : bound ≤ γ := le_max_left _ _
  linarith

theorem aligned_energies (n : ℕ) (γ : ℚ) :
    energy γ (1 : Fin n → ℚ) = n + γ * (n : ℚ) ^ 2 ∧
      singletonSplitEnergy γ (1 : Fin n → ℚ) = (1 + γ) * n := by
  simp [energy_eq, singletonSplitEnergy_eq]

theorem aligned_synthesis_ratio {n : ℕ} (nonempty : 0 < n) :
    energy 1 (1 : Fin n → ℚ) / singletonSplitEnergy 1 (1 : Fin n → ℚ) =
      (1 + (n : ℚ)) / 2 := by
  obtain ⟨globalEnergy, localEnergy⟩ := aligned_energies n 1
  have count : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr nonempty.ne'
  rw [globalEnergy, localEnergy, one_mul]
  field_simp [count]
  ring

/-- At fixed unnormalized coupling one, the synthesis constant grows with dimension. -/
theorem no_dimension_uniform_synthesis (bound : ℚ) :
    ∃ n : ℕ, 0 < n ∧
      bound * singletonSplitEnergy 1 (1 : Fin n → ℚ) < energy 1 (1 : Fin n → ℚ) := by
  obtain ⟨n, large⟩ := exists_nat_gt (max (2 * bound) 0)
  have nonempty : (0 : ℚ) < n := (le_max_right _ _).trans_lt large
  refine ⟨n, by exact_mod_cast nonempty, ?_⟩
  obtain ⟨globalEnergy, localEnergy⟩ := aligned_energies n 1
  rw [globalEnergy, localEnergy]
  have gap := mul_lt_mul_of_pos_right ((le_max_left _ _).trans_lt large) nonempty
  nlinarith

/-- The sum of the singleton inverse actions. -/
def singletonPreconditioner (γ : ℚ) : Matrix index index ℚ :=
  (1 + γ)⁻¹ • 1

theorem singletonPreconditioner_action (γ : ℚ) (x : index → ℚ) :
    singletonPreconditioner γ *ᵥ x = ∑ i, Pi.single i ((1 + γ)⁻¹ * x i) := by
  rw [singletonPreconditioner, smul_mulVec, one_mulVec, singleton_cover]
  rfl

variable {coarse : Type*} [Fintype coarse]

/-- An additive coarse correction with prolongation `P` and coarse action `K`. -/
def twoLevelPreconditioner (γ : ℚ) (P : Matrix index coarse ℚ) (K : Matrix coarse coarse ℚ) :
    Matrix index index ℚ :=
  singletonPreconditioner γ + P * K * Pᵀ

theorem twoLevel_posDef {γ : ℚ} (coupling : 0 ≤ γ) (P : Matrix index coarse ℚ)
    {K : Matrix coarse coarse ℚ} (coarseNonneg : K.PosSemidef) :
    (twoLevelPreconditioner γ P K).PosDef := by
  have diagonal : (singletonPreconditioner (index := index) γ).PosDef :=
    PosDef.one.smul (inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos coupling))
  apply diagonal.add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using coarseNonneg.mul_mul_conjTranspose_same P

/-- A mean-zero vector invisible to the coarse restriction retains the singleton eigenvalue. -/
theorem twoLevel_eigenvector (γ : ℚ) (P : Matrix index coarse ℚ) (K : Matrix coarse coarse ℚ)
    {x : index → ℚ} (meanZero : ∑ i, x i = 0) (coarseZero : Pᵀ *ᵥ x = 0) :
    twoLevelPreconditioner γ P K *ᵥ (operator γ *ᵥ x) = (1 + γ)⁻¹ • x := by
  rw [operator_action, meanZero, mul_zero, zero_smul, add_zero]
  simp only [twoLevelPreconditioner, singletonPreconditioner, add_mulVec, smul_mulVec,
    one_mulVec, ← mulVec_mulVec, coarseZero, mulVec_zero, add_zero]

/-- The coarse mean direction leaves the opposite-sign mode unchanged in dimension two. -/
theorem mean_coarse_retains_cancellation (γ : ℚ) (K : Matrix Unit Unit ℚ) :
    let P : Matrix (Fin 2) Unit ℚ := vecMulVec 1 1
    let x : Fin 2 → ℚ := ![1, -1]
    x ≠ 0 ∧ twoLevelPreconditioner γ P K *ᵥ (operator γ *ᵥ x) = (1 + γ)⁻¹ • x := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro zero
    have first := congrFun zero (0 : Fin 2)
    norm_num at first
  · have meanZero : (∑ i, (![1, -1] : Fin 2 → ℚ) i) = 0 := by norm_num [Fin.sum_univ_two]
    apply twoLevel_eigenvector _ _ _ meanZero
    rw [transpose_vecMulVec, vecMulVec_mulVec, one_dotProduct, op_smul_eq_smul, meanZero, zero_smul]

/-- Fewer than `n - 1` coarse coordinates leave a nonzero mean-zero vector invisible
to the coarse restriction, for any choice of prolongation and coarse action. -/
theorem twoLevel_rank_obstruction (γ : ℚ) (P : Matrix index coarse ℚ)
    (K : Matrix coarse coarse ℚ) (underEnriched : Fintype.card coarse + 1 < Fintype.card index) :
    ∃ x : index → ℚ, x ≠ 0 ∧
      twoLevelPreconditioner γ P K *ᵥ (operator γ *ᵥ x) = (1 + γ)⁻¹ • x := by
  let constraints : (index → ℚ) →ₗ[ℚ] ((Unit ⊕ coarse) → ℚ) :=
    (fromRows (vecMulVec 1 1) Pᵀ).mulVecLin
  have dimension : Module.finrank ℚ ((Unit ⊕ coarse) → ℚ) < Module.finrank ℚ (index → ℚ) := by
    simpa [Module.finrank_pi, Fintype.card_sum, add_comm] using underEnriched
  obtain ⟨x, inKernel, nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := constraints) dimension)
  have zero := LinearMap.mem_ker.mp inKernel
  change fromRows (vecMulVec (1 : Unit → ℚ) 1) Pᵀ *ᵥ x = 0 at zero
  rw [fromRows_mulVec, vecMulVec_mulVec, one_dotProduct, op_smul_eq_smul] at zero
  have meanZero : ∑ i, x i = 0 := by simpa using congrFun zero (Sum.inl ())
  have coarseZero : Pᵀ *ᵥ x = 0 := funext fun i => congrFun zero (Sum.inr i)
  exact ⟨x, nonzero, twoLevel_eigenvector γ P K meanZero coarseZero⟩

/-- For an under-enriched coarse dimension, the retained eigenvalue can lie below any
positive bound even when the prolongation and coarse action depend on the coupling. -/
theorem no_parameter_uniform_twoLevel_lower_bound
    (underEnriched : Fintype.card coarse + 1 < Fintype.card index)
    {bound : ℚ} (positive : 0 < bound) :
    ∃ γ : ℚ, 0 ≤ γ ∧ (1 + γ)⁻¹ < bound ∧
      ∀ (P : Matrix index coarse ℚ) (K : Matrix coarse coarse ℚ), ∃ x : index → ℚ, x ≠ 0 ∧
        twoLevelPreconditioner γ P K *ᵥ (operator γ *ᵥ x) = (1 + γ)⁻¹ • x := by
  have invPositive := inv_pos.mpr positive
  have gap : (1 + bound⁻¹)⁻¹ < bound := by
    calc
      (1 + bound⁻¹)⁻¹ < (bound⁻¹)⁻¹ :=
        (inv_lt_inv₀ (add_pos one_pos invPositive) invPositive).mpr (lt_one_add _)
      _ = bound := inv_inv _
  exact ⟨bound⁻¹, invPositive.le, gap, fun P K => twoLevel_rank_obstruction _ P K underEnriched⟩

/-- info: 'Mhd.CurrentPatchEnergy.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_eq

/-- info: 'Mhd.CurrentPatchEnergy.singleton_inverse_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_inverse_exact

/-- info: 'Mhd.CurrentPatchEnergy.singletonSplitEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonSplitEnergy_eq

/-- info: 'Mhd.CurrentPatchEnergy.no_parameter_uniform_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_parameter_uniform_decomposition

/-- info: 'Mhd.CurrentPatchEnergy.aligned_synthesis_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aligned_synthesis_ratio

/-- info: 'Mhd.CurrentPatchEnergy.no_dimension_uniform_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_dimension_uniform_synthesis

/-- info: 'Mhd.CurrentPatchEnergy.twoLevel_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoLevel_posDef

/-- info: 'Mhd.CurrentPatchEnergy.mean_coarse_retains_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mean_coarse_retains_cancellation

/-- info: 'Mhd.CurrentPatchEnergy.twoLevel_rank_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoLevel_rank_obstruction

/-- info: 'Mhd.CurrentPatchEnergy.no_parameter_uniform_twoLevel_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_parameter_uniform_twoLevel_lower_bound

end Mhd.CurrentPatchEnergy
