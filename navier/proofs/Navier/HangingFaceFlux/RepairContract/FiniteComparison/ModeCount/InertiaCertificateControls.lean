import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.InertiaCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.MassChain

/-! Controls for the inertia certificates, each check decided by `decide +kernel`. For a real
matrix `A`, `modeCount A.toQuadraticForm' 0 0` is `sigNeg` of `x ↦ xᵀ A x`
(`modeCount_zero_zero`).

* A factor and weights rounded to two decimals pass `check` on a `3 × 3` matrix, with one
  negative weight and a nonzero residual; the exact factor with its inverse passes
  `checkAttained`, so the count is one.
* Dominance cannot be dropped: a symmetric residual with positive diagonal that is not
  dominant comes with no negative weight, yet the count is one.
* The right inverse cannot be dropped: a singular factor with zero residual has two negative
  weights, yet the count is one.
* For forms on the chain space of two positions with the values of `chainMass 1 2 2` (the
  lane's chain of the physical primitive mass, degrees `2, 4`, `h = 1`) and of
  `chainInner 2`, which exist (`chainForms_exist`), the certificates give mode count one below
  `1/20` and zero below `1/200`. No detector or entrance-frame Gram matrix is concrete in the
  repository. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Controls

open Finset Matrix

private theorem toQuadraticForm'_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    A.toQuadraticForm' x - 0 * (0 : QuadraticForm ℝ (Fin n → ℝ)) x =
      LinearMap.id (R := ℝ) x ⬝ᵥ A *ᵥ LinearMap.id (R := ℝ) x := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- With zero reference and threshold the mode count is the negative index. -/
theorem modeCount_zero_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    modeCount A.toQuadraticForm' 0 0 = sigNeg A.toQuadraticForm' := by
  simp [modeCount]

/-! ### Rounded factor -/

/-- `A = [[2, 1, 0], [1, -1, 1], [0, 1, 3]]` with its factor and weights rounded to two
decimals. The exact weights are `2, -3/2, 11/3`. -/
def roundedCertificate : RatInertiaCertificate 3 where
  A := !![2, 1, 0; 1, -1, 1; 0, 1, 3]
  L := !![1, 1 / 2, 0; 0, 1, -67 / 100; 0, 0, 1]
  d := ![2, -38 / 25, 183 / 50]

/-- The exact factor of the same `A` with its inverse. -/
def exactCertificate : RatInertiaCertificate 3 where
  A := !![2, 1, 0; 1, -1, 1; 0, 1, 3]
  L := !![1, 1 / 2, 0; 0, 1, -2 / 3; 0, 0, 1]
  d := ![2, -3 / 2, 11 / 3]
  inverse := some !![1, -1 / 2, -1 / 3; 0, 1, 2 / 3; 0, 0, 1]

theorem roundedCertificate_data :
    roundedCertificate.check = true ∧ roundedCertificate.negCount = 1 ∧
      (∀ i j, roundedCertificate.residual i j =
        !![0, 0, 0; 0, 1 / 50, -23 / 1250; 0, -23 / 1250, 2791 / 125000] i j) ∧
      exactCertificate.checkAttained = true ∧ exactCertificate.negCount = 1 ∧
      exactCertificate.A = roundedCertificate.A := by
  decide +kernel

/-- The rounded factor bounds the count by one, and the exact factor attains it. -/
theorem rounded_factor_control :
    modeCount roundedCertificate.realA.toQuadraticForm' 0 0 ≤ roundedCertificate.negCount ∧
      modeCount roundedCertificate.realA.toQuadraticForm' 0 0 = 1 := by
  obtain ⟨hcheck, -, -, hexact, hneg, hA⟩ := roundedCertificate_data
  refine ⟨roundedCertificate.modeCount_le_of_check hcheck LinearMap.id
    (toQuadraticForm'_shift _), ?_⟩
  have hreal : roundedCertificate.realA = exactCertificate.realA := by
    rw [RatInertiaCertificate.realA, RatInertiaCertificate.realA, hA]
  rw [hreal, ← hneg]
  exact exactCertificate.modeCount_eq_of_checkAttained hexact (LinearEquiv.refl ℝ _)
    (toQuadraticForm'_shift _)

/-! ### Dominance -/

/-- `A = [[1, 2], [2, 1]]` with `L = 1` and weights `1/2, 1/2`: the residual
`[[1/2, 2], [2, 1/2]]` is symmetric with positive diagonal and not dominant. -/
def nondominantCertificate : RatInertiaCertificate 2 where
  A := !![1, 2; 2, 1]
  L := 1
  d := ![1 / 2, 1 / 2]

/-- The exact factor `x₀² + 4 x₀ x₁ + x₁² = (x₀ + 2 x₁)² - 3 x₁²` of the same `A`. -/
def indefiniteCertificate : RatInertiaCertificate 2 where
  A := !![1, 2; 2, 1]
  L := !![1, 2; 0, 1]
  d := ![1, -3]
  inverse := some !![1, -2; 0, 1]

theorem nondominantCertificate_data :
    (∀ i j, nondominantCertificate.A i j = nondominantCertificate.A j i) ∧
      (∀ i j, nondominantCertificate.residual i j = nondominantCertificate.residual j i) ∧
      (∀ i, 0 < nondominantCertificate.residual i i) ∧
      nondominantCertificate.check = false ∧ nondominantCertificate.negCount = 0 ∧
      indefiniteCertificate.checkAttained = true ∧ indefiniteCertificate.negCount = 1 ∧
      indefiniteCertificate.A = nondominantCertificate.A := by
  decide +kernel

/-- Dominance cannot be dropped: with a symmetric residual that fails only dominance, the bound
of `modeCount_le_of_check` fails, since the count is one. -/
theorem dominance_control :
    modeCount nondominantCertificate.realA.toQuadraticForm' 0 0 = 1 ∧
      ¬ modeCount nondominantCertificate.realA.toQuadraticForm' 0 0 ≤
        nondominantCertificate.negCount := by
  obtain ⟨-, -, -, -, hzero, hexact, hneg, hA⟩ := nondominantCertificate_data
  have hreal : nondominantCertificate.realA = indefiniteCertificate.realA := by
    rw [RatInertiaCertificate.realA, RatInertiaCertificate.realA, hA]
  have hcount : modeCount nondominantCertificate.realA.toQuadraticForm' 0 0 = 1 := by
    rw [hreal, ← hneg]
    exact indefiniteCertificate.modeCount_eq_of_checkAttained hexact (LinearEquiv.refl ℝ _)
      (toQuadraticForm'_shift _)
  rw [hcount, hzero]
  exact ⟨rfl, by decide⟩

/-! ### Right inverse -/

/-- `A = [[-2, -2], [-2, -2]] = Lᵀ diag(-1, -1) L` with the singular `L = [[1, 1], [1, 1]]`. -/
def singularCertificate : RatInertiaCertificate 2 where
  A := !![-2, -2; -2, -2]
  L := !![1, 1; 1, 1]
  d := ![-1, -1]

/-- The exact factor `-2 (x₀ + x₁)²` of the same `A` with an invertible `L`. -/
def regularCertificate : RatInertiaCertificate 2 where
  A := !![-2, -2; -2, -2]
  L := !![1, 1; 0, 1]
  d := ![-2, 0]
  inverse := some !![1, -1; 0, 1]

theorem singularCertificate_data :
    singularCertificate.check = true ∧ (∀ i j, singularCertificate.residual i j = 0) ∧
      singularCertificate.negCount = 2 ∧ regularCertificate.checkAttained = true ∧
      regularCertificate.negCount = 1 ∧ regularCertificate.A = singularCertificate.A := by
  decide +kernel

/-- The right inverse cannot be dropped: with zero residual and the singular factor, which has
no right inverse, the count one lies below the two negative weights. -/
theorem inverse_control :
    (¬ ∃ M, singularCertificate.realL * M = 1) ∧
      modeCount singularCertificate.realA.toQuadraticForm' 0 0 = 1 ∧
      modeCount singularCertificate.realA.toQuadraticForm' 0 0 < singularCertificate.negCount := by
  obtain ⟨-, -, htwo, hexact, hneg, hA⟩ := singularCertificate_data
  have hreal : singularCertificate.realA = regularCertificate.realA := by
    rw [RatInertiaCertificate.realA, RatInertiaCertificate.realA, hA]
  have hcount : modeCount singularCertificate.realA.toQuadraticForm' 0 0 = 1 := by
    rw [hreal, ← hneg]
    exact regularCertificate.modeCount_eq_of_checkAttained hexact (LinearEquiv.refl ℝ _)
      (toQuadraticForm'_shift _)
  refine ⟨fun ⟨M, hM⟩ => ?_, hcount, by rw [hcount, htwo]; decide⟩
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two] at hdet
  simp [RatInertiaCertificate.realL, singularCertificate] at hdet

/-! ### Physical mass chain -/

/-- Coordinates `z p = c p / √(2 j_p - 1)` on the chain space of two positions with `j₀ = 2`,
degrees `2, 4`. -/
noncomputable def chainCoords : chainSpace 2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (chainSpaceEquiv 2).trans (LinearEquiv.piCongrRight fun i : Fin 2 =>
    LinearEquiv.smulOfNeZero ℝ ℝ (chainScale 2 i)⁻¹ (inv_ne_zero (chainScale_pos le_rfl i).ne'))

theorem chainCoords_apply (c : chainSpace 2) (i : Fin 2) :
    chainCoords c i = (c : ℕ → ℝ) i / chainScale 2 i := by
  simp [chainCoords, chainSpaceEquiv, div_eq_inv_mul]

/-- In the coordinates `z`, `chainMass 1 2 2 c - t chainInner 2 c c` has the matrix
`[[3/10 - 3t, -1/20], [-1/20, 7/90 - 7t]]`. -/
theorem chain_shift (t : ℝ) (c : chainSpace 2) :
    chainMass 1 2 2 c - t * chainInner 2 c c =
      chainCoords c ⬝ᵥ !![3 / 10 - 3 * t, -1 / 20; -1 / 20, 7 / 90 - 7 * t] *ᵥ chainCoords c := by
  have hc2 : (c : ℕ → ℝ) 2 = 0 := c.2 2 le_rfl
  have hs0 : chainScale 2 0 ^ 2 = 3 := by
    rw [chainScale_sq le_rfl]
    norm_num [chainDegree]
  have hs1 : chainScale 2 1 ^ 2 = 7 := by
    rw [chainScale_sq le_rfl]
    norm_num [chainDegree]
  have h0 := (chainScale_pos le_rfl 0).ne'
  have h1 := (chainScale_pos le_rfl 1).ne'
  rw [chainMass_eq_differenceSum 1 le_rfl 2 c hc2]
  simp only [chainInner, chainDegree, Finset.sum_range_succ, Finset.sum_range_zero, dotProduct,
    mulVec, Fin.sum_univ_two, chainCoords_apply, hc2]
  have hc0 : (c : ℕ → ℝ) 0 = chainScale 2 0 * ((c : ℕ → ℝ) 0 / chainScale 2 0) := by
    field_simp
  have hc1 : (c : ℕ → ℝ) 1 = chainScale 2 1 * ((c : ℕ → ℝ) 1 / chainScale 2 1) := by
    field_simp
  set z0 := (c : ℕ → ℝ) 0 / chainScale 2 0
  set z1 := (c : ℕ → ℝ) 1 / chainScale 2 1
  rw [hc0, hc1]
  simp
  linear_combination (-t * z0 ^ 2) * hs0 + (-t * z1 ^ 2) * hs1

/-- The shifted chain matrix at `1/20`, with its exact factor and inverse. -/
def chainCertificate : RatInertiaCertificate 2 where
  A := !![3 / 20, -1 / 20; -1 / 20, -49 / 180]
  L := !![1, -1 / 3; 0, 1]
  d := ![3 / 20, -13 / 45]
  inverse := some !![1, 1 / 3; 0, 1]

/-- The shifted chain matrix at `1/200`, with its factor and weights rounded to three
decimals. -/
def chainFloorCertificate : RatInertiaCertificate 2 where
  A := !![57 / 200, -1 / 20; -1 / 20, 77 / 1800]
  L := !![1, -9 / 50; 0, 1]
  d := ![7 / 25, 33 / 1000]

theorem chainCertificate_data :
    chainCertificate.checkAttained = true ∧ chainCertificate.negCount = 1 ∧
      chainFloorCertificate.check = true ∧ chainFloorCertificate.negCount = 0 := by
  decide +kernel

/-- Forms with the chain values exist: the pullbacks of the matrices at `t = 0`. -/
theorem chainForms_exist :
    ∃ QB QR : QuadraticForm ℝ (chainSpace 2),
      (∀ c, QB c = chainMass 1 2 2 c) ∧ ∀ c, QR c = chainInner 2 c c := by
  refine ⟨(!![3 / 10, -1 / 20; -1 / 20, 7 / 90] : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'.comp
    chainCoords.toLinearMap, (Matrix.toQuadraticForm' 1).comp (chainSpaceEquiv 2).toLinearMap,
    fun c => ?_, fun c => ?_⟩
  · have h := chain_shift 0 c
    simp only [zero_mul, sub_zero, mul_zero] at h
    rw [h]
    simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
  · simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', chainInner, chainSpaceEquiv,
      Finset.sum_range_succ]

/-- Lane control. For forms with the values of the physical chain mass of degrees `2, 4` with
`h = 1` and of the Euclidean chain pairing, the mode count is one below `1/20` (zero residual
and a right inverse) and zero below `1/200` (a rounded factor with nonnegative weights). -/
theorem chainMass_modeCount_control {QB QR : QuadraticForm ℝ (chainSpace 2)}
    (hB : ∀ c, QB c = chainMass 1 2 2 c) (hR : ∀ c, QR c = chainInner 2 c c) :
    modeCount QB QR (1 / 20) = 1 ∧ modeCount QB QR (1 / 200) = 0 := by
  obtain ⟨hexact, hone, hfloor, hzero⟩ := chainCertificate_data
  constructor
  · rw [← hone]
    refine chainCertificate.modeCount_eq_of_checkAttained hexact chainCoords fun c => ?_
    rw [hB, hR, chain_shift]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [RatInertiaCertificate.realA, chainCertificate]
  · have h := chainFloorCertificate.modeCount_le_of_check (QB := QB) (QR := QR) (c := 1 / 200)
      hfloor chainCoords.toLinearMap
      fun c => by
        rw [hB, hR, chain_shift]
        congr 2
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [RatInertiaCertificate.realA, chainFloorCertificate]
    omega

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Controls
