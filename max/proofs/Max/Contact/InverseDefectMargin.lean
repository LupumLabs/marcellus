import Max.Frontiers.MixedPairing
import Max.Whitney.WorkCurlBudget
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A squared lower margin from an inverse defect and two checked Gram slacks. -/

namespace Max.InverseDefectMargin

open LinearMap (BilinForm)
open Matrix MixedPairing

set_option autoImplicit false

section Forms

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

theorem lower (M : BilinForm K V) (mass : M.IsPosSemidef) (x y e p : V)
    {η γ β : K} (hη : 0 ≤ η) (hγ : 0 < γ) (hβ : 0 < β) (threshold : β * γ ≤ 1 - η)
    (decompose : x = e + p) (defect : M e e ≤ η ^ 2 * M x x)
    (action : M p p ≤ γ ^ 2 * M y y) :
    β ^ 2 * M x x ≤ M y y := by
  by_contra! small
  have xx := mass.isNonneg.nonneg x
  have yy := mass.isNonneg.nonneg y
  have xx_pos : 0 < M x x := by
    by_contra! hz
    rw [le_antisymm hz xx, mul_zero] at small
    exact (not_lt_of_ge yy) small
  have e_sq : M e x ^ 2 ≤ (η * M x x) ^ 2 := calc
    _ ≤ M e e * M x x := WorkCurlBudget.pairing_sq_le_energy mass _ _
    _ ≤ (η ^ 2 * M x x) * M x x := mul_le_mul_of_nonneg_right defect xx
    _ = _ := by ring
  have e_bound : M e x ≤ η * M x x :=
    (abs_le_of_sq_le_sq' e_sq (mul_nonneg hη xx)).2
  have p_sq : M p x ^ 2 < (β * γ * M x x) ^ 2 := calc
    _ ≤ M p p * M x x := WorkCurlBudget.pairing_sq_le_energy mass _ _
    _ ≤ (γ ^ 2 * M y y) * M x x := mul_le_mul_of_nonneg_right action xx
    _ < (γ ^ 2 * (β ^ 2 * M x x)) * M x x :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left small (sq_pos_of_pos hγ)) xx_pos
    _ = _ := by ring
  have p_bound : M p x < β * γ * M x x := by
    by_contra! reversed
    have nonnegative := mul_nonneg (mul_nonneg hβ.le hγ.le) xx
    have squares := mul_le_mul reversed reversed nonnegative (nonnegative.trans reversed)
    exact (not_le_of_gt p_sq) (by simpa only [pow_two] using squares)
  have expand : M x x = M e x + M p x := by
    conv_lhs => rw [show M x x = (M x) x from rfl,
      show M x = M (e + p) from congrArg M decompose, map_add, LinearMap.add_apply]
  linarith only [expand, e_bound, p_bound, mul_le_mul_of_nonneg_right threshold xx]

end Forms

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem positive_mass (M F : Matrix n n ℚ) (w : n → ℚ) {μ : ℚ}
    (floor : 0 < μ) (weights : ∀ i, 0 ≤ w i)
    (identity : M - μ • 1 = Fᵀ * diagonal w * F) : M.PosDef := by
  have hermitian : (Fᵀ * diagonal w * F).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    simp [Matrix.IsSymm, Matrix.mul_assoc]
  have mass_eq : M = μ • 1 + Fᵀ * diagonal w * F := by
    rw [← identity, add_sub_cancel]
  rw [mass_eq]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x nonzero => ?_
  · exact (isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm])).add hermitian
  have positive : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp nonzero))
  have nonnegative := weightedGram_nonnegative _ F w weights rfl x
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos floor positive) nonnegative

private theorem norm_bound (M X F : Matrix n n ℚ) (w : n → ℚ) (a : ℚ)
    (weights : ∀ i, 0 ≤ w i)
    (slack : a ^ 2 • M - Xᵀ * (M * X) = Fᵀ * diagonal w * F) (x : n → ℚ) :
    energy M (X *ᵥ x) ≤ a ^ 2 * energy M x := by
  have order := (energyLe_iff_slack (Xᵀ * (M * X)) (a ^ 2 • M)).mpr
    (weightedGram_nonnegative _ F w weights slack) x
  rw [← Matrix.mul_assoc, energy_pullback] at order
  simpa only [energy, mixed, smul_mulVec, dotProduct_smul, smul_eq_mul] using order

/-- On mass-represented outputs, the checked defect identities give a uniform lower margin. -/
theorem matrix_lower (M A R E P F G : Matrix n n ℚ) (w v : n → ℚ) {η γ β : ℚ}
    (mass : M.PosDef) (hη : 0 ≤ η) (hγ : 0 < γ) (hβ : 0 < β) (threshold : β * γ ≤ 1 - η)
    (defect : R * A + E = 1) (action : R * M = P)
    (defectWeights : ∀ i, 0 ≤ w i) (actionWeights : ∀ i, 0 ≤ v i)
    (defectSlack : η ^ 2 • M - Eᵀ * (M * E) = Fᵀ * diagonal w * F)
    (actionSlack : γ ^ 2 • M - Pᵀ * (M * P) = Gᵀ * diagonal v * G)
    {x y : n → ℚ} (represents : M *ᵥ y = A *ᵥ x) :
    β ^ 2 * energy M x ≤ energy M y := by
  have semidefinite : M.toBilin'.IsPosSemidef := by
    refine ⟨?_, ⟨fun x => ?_⟩⟩
    · exact isSymm_toBilin'_iff_isSymm.mpr (isHermitian_iff_isSymm.mp mass.isHermitian)
    · simpa only [toBilin'_apply', star_trivial] using mass.posSemidef.dotProduct_mulVec_nonneg x
  have parts : x = E *ᵥ x + P *ᵥ y := calc
    _ = (R * A + E) *ᵥ x := by rw [defect, one_mulVec]
    _ = _ := by rw [add_mulVec, ← mulVec_mulVec, ← represents, mulVec_mulVec, action, add_comm]
  have e := norm_bound M E F w η defectWeights defectSlack x
  have p := norm_bound M P G v γ actionWeights actionSlack y
  simp only [energy, mixed, ← toBilin'_apply'] at e p ⊢
  exact lower M.toBilin' semidefinite x y _ _ hη hγ hβ threshold parts e p

end Matrices

end Max.InverseDefectMargin
