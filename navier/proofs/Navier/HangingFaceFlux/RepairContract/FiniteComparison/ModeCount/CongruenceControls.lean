import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceCertificate

/-! Controls for the congruence certificates. Each drops one hypothesis of
`inertia_of_signedDominant` or `IntCongruence.modeCount_eq_of_check` and exhibits a matrix whose
conclusion fails; the integer conditions are decided by `decide +kernel`.

* Strict dominance (`weak_dominance_control`): `[[1, 1], [1, 1]]` is symmetric and
  `∑_{j ≠ i} |W i j| ≤ |W i i|` on both rows, with two positive diagonal entries and `sigPos = 1`.
* Symmetry (`symmetry_control`): the `6 × 6` matrix with diagonal `20` and `19` in column `0` of
  rows `1` to `5` is signed dominant, not symmetric, has no negative diagonal entry, and its form
  takes the value `-820` at `(-19, 8, 8, 8, 8, 8)`, so `sigNeg ≥ 1`.
* Square congruence (`rectangular_control`): for `S = diag(1, -1)` and the `2 × 1` matrix
  `C = (1, 0)ᵀ`, `Cᵀ S C = [1]` is signed dominant with no negative diagonal entry, while
  `sigNeg ≥ 1`.
* Positive scale (`scale_control`): `check` accepts `diag(1, 2, -3)` with `C = 1` and one negative
  diagonal entry, yet with `q = -1` the mode count is `2`.
* Linear equivalence (`equivalence_control`): `check` accepts `diag(1, -1)` with `C = 1` and one
  negative diagonal entry; through the linear map `x ↦ (x₀, 0)`, which is not an equivalence, the
  mode count is `0`. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceControls

open Finset Matrix QuadraticMap

/-- A form that is nonpositive at a nonzero vector leaves at most `finrank - 1` positive
directions. -/
theorem sigPos_add_one_le {n : Type*} [Fintype n] {Q : QuadraticForm ℝ (n → ℝ)} {v : n → ℝ}
    (hv : v ≠ 0) (hQ : Q v ≤ 0) : sigPos Q + 1 ≤ Fintype.card n := by
  have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := ℝ ∙ v) fun x hx => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [QuadraticMap.map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg a) hQ
  rwa [finrank_span_singleton hv, Module.finrank_fintype_fun_eq_card] at h

/-- A form that is negative at some vector has `sigNeg ≥ 1`. -/
theorem one_le_sigNeg {n : Type*} [Fintype n] {Q : QuadraticForm ℝ (n → ℝ)} {v : n → ℝ}
    (hQ : Q v < 0) : 1 ≤ sigNeg Q := by
  have hv : v ≠ 0 := fun h => by simp [h] at hQ
  have h := le_sigNeg_of_negDef Q (V := ℝ ∙ v) fun ⟨x, hx⟩ hx0 => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have ha : a ≠ 0 := fun h => hx0 (by simp [h])
    rw [QuadraticMap.restrict_apply, QuadraticMap.neg_apply, QuadraticMap.map_smul, smul_eq_mul]
    nlinarith [mul_self_pos.mpr ha]
  rwa [finrank_span_singleton hv] at h

theorem cast_form {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    (W.map ((↑) : ℤ → ℝ)).toQuadraticForm' (fun i => (x i : ℝ)) = ((x ⬝ᵥ W *ᵥ x : ℤ) : ℝ) := by
  rw [matrixForm_apply]
  simp [dotProduct, mulVec, Int.cast_sum, Int.cast_mul]

/-! ### Strict dominance -/

/-- `[[1, 1], [1, 1]]`. -/
def weakMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 1]

theorem weakMatrix_data :
    (∀ i, ∑ j ∈ univ.erase i, |weakMatrix i j| ≤ |weakMatrix i i|) ∧
      ¬ IntSignedDominant weakMatrix ∧ (∀ i j, weakMatrix i j = weakMatrix j i) ∧
      (univ.filter fun i => 0 < weakMatrix i i).card = 2 ∧
      ((![1, -1] : Fin 2 → ℤ) ⬝ᵥ weakMatrix *ᵥ ![1, -1] : ℤ) = 0 := by
  decide +kernel

/-- Weak dominance does not suffice. `[[1, 1], [1, 1]]` cast to `ℝ` is symmetric with
`∑_{j ≠ i} |W i j| ≤ |W i i|` on both rows and two positive diagonal entries, while
`sigPos` of its form is below two. -/
theorem weak_dominance_control :
    (weakMatrix.map ((↑) : ℤ → ℝ)).IsSymm ∧
      (∀ i, ∑ j ∈ univ.erase i, |weakMatrix.map ((↑) : ℤ → ℝ) i j| ≤
        |weakMatrix.map ((↑) : ℤ → ℝ) i i|) ∧
      sigPos (weakMatrix.map ((↑) : ℤ → ℝ)).toQuadraticForm' <
        (univ.filter fun i => 0 < weakMatrix.map ((↑) : ℤ → ℝ) i i).card := by
  obtain ⟨hweak, -, hsymm, hcard, hnull⟩ := weakMatrix_data
  refine ⟨?_, fun i => ?_, ?_⟩
  · exact IsSymm.map (Matrix.ext fun i j => hsymm j i) _
  · simp only [map_apply]
    exact_mod_cast hweak i
  · have hfilter : (univ.filter fun i => 0 < weakMatrix.map ((↑) : ℤ → ℝ) i i) =
        univ.filter fun i => 0 < weakMatrix i i := Finset.filter_congr fun i _ => by simp
    rw [hfilter, hcard]
    have hv : (fun i => ((![1, -1] : Fin 2 → ℤ) i : ℝ)) ≠ 0 := fun h => by
      have := congrFun h 0
      simp at this
    have h := sigPos_add_one_le hv (le_of_eq (by rw [cast_form, hnull, Int.cast_zero]))
    simp only [Fintype.card_fin] at h
    omega

/-! ### Symmetry -/

/-- Diagonal `20`, entry `19` in column `0` of rows `1` to `5`, zero elsewhere. -/
def leaningMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if i = j then 20 else if j = 0 then 19 else 0

/-- The congruence with `C = 1`. -/
def leaning : IntCongruence 6 := ⟨leaningMatrix, 1⟩

theorem leaning_data :
    IntSignedDominant leaning.congruence ∧ leaning.check = false ∧ leaning.negCount = 0 ∧
      ((![-19, 8, 8, 8, 8, 8] : Fin 6 → ℤ) ⬝ᵥ leaningMatrix *ᵥ ![-19, 8, 8, 8, 8, 8] : ℤ) =
        -820 := by
  decide +kernel

/-- Symmetry cannot be dropped. The nonsymmetric `leaningMatrix` with `C = 1` has a signed
dominant congruence and no negative diagonal entry, while `sigNeg` of its form is at least one;
`check` refuses it. -/
theorem symmetry_control :
    IntSignedDominant leaning.congruence ∧ leaning.check = false ∧ leaning.negCount = 0 ∧
      1 ≤ sigNeg leaning.realS.toQuadraticForm' := by
  obtain ⟨hdom, hcheck, hneg, hval⟩ := leaning_data
  refine ⟨hdom, hcheck, hneg, one_le_sigNeg (v := fun i => ((![-19, 8, 8, 8, 8, 8] :
    Fin 6 → ℤ) i : ℝ)) ?_⟩
  change (leaningMatrix.map ((↑) : ℤ → ℝ)).toQuadraticForm' _ < 0
  rw [cast_form, hval]
  norm_num

/-! ### Square congruence -/

/-- `diag(1, -1)`. -/
def splitMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- The rectangular `C = (1, 0)ᵀ`. -/
def tallColumn : Matrix (Fin 2) (Fin 1) ℤ := !![1; 0]

theorem tall_data :
    IntSignedDominant (tallColumnᵀ * splitMatrix * tallColumn) ∧
      (univ.filter fun i => (tallColumnᵀ * splitMatrix * tallColumn) i i < 0).card = 0 ∧
      (∀ i j, splitMatrix i j = splitMatrix j i) ∧
      ((![0, 1] : Fin 2 → ℤ) ⬝ᵥ splitMatrix *ᵥ ![0, 1] : ℤ) = -1 := by
  decide +kernel

/-- The congruence must be square. For `S = diag(1, -1)` and `C = (1, 0)ᵀ`, `Cᵀ S C` is signed
dominant with no negative diagonal entry and `S` is symmetric, while `sigNeg` of the form of `S`
is at least one. -/
theorem rectangular_control :
    IntSignedDominant (tallColumnᵀ * splitMatrix * tallColumn) ∧
      (univ.filter fun i => (tallColumnᵀ * splitMatrix * tallColumn) i i < 0).card = 0 ∧
      (∀ i j, splitMatrix i j = splitMatrix j i) ∧
      1 ≤ sigNeg (splitMatrix.map ((↑) : ℤ → ℝ)).toQuadraticForm' := by
  obtain ⟨hdom, hneg, hsymm, hval⟩ := tall_data
  refine ⟨hdom, hneg, hsymm, one_le_sigNeg (v := fun i => ((![0, 1] : Fin 2 → ℤ) i : ℝ)) ?_⟩
  rw [cast_form, hval]
  norm_num

/-! ### Positive scale -/

/-- `diag(1, 2, -3)` with `C = 1`. -/
def threeDiag : IntCongruence 3 := ⟨diagonal ![1, 2, -3], 1⟩

theorem threeDiag_data :
    threeDiag.check = true ∧ threeDiag.negCount = 1 ∧ threeDiag.posCount = 2 := by
  decide +kernel

/-- The scale must be positive. `check` accepts `diag(1, 2, -3)` with `C = 1` and one negative
diagonal entry; for `QB = -(form of S)`, `QR = 0` and `c = 0` the hypothesis of
`modeCount_eq_of_check` holds with `q = -1` and `e = id`, and the mode count is `2`. -/
theorem scale_control :
    threeDiag.check = true ∧ threeDiag.negCount = 1 ∧
      (∀ x, (-threeDiag.realS.toQuadraticForm') x - 0 * (0 : QuadraticForm ℝ (Fin 3 → ℝ)) x =
        (-1 : ℝ)⁻¹ * (x ⬝ᵥ threeDiag.realS *ᵥ x)) ∧
      modeCount (-threeDiag.realS.toQuadraticForm') 0 0 = 2 := by
  obtain ⟨hcheck, hneg, hpos⟩ := threeDiag_data
  refine ⟨hcheck, hneg, fun x => by simp [matrixForm_apply], ?_⟩
  simp only [modeCount, zero_smul, sub_zero]
  rw [sigNeg_neg, (threeDiag.inertia_of_check hcheck).1, hpos]

/-! ### Linear equivalence -/

/-- `diag(1, -1)` with `C = 1`. -/
def twoDiag : IntCongruence 2 := ⟨splitMatrix, 1⟩

theorem twoDiag_data : twoDiag.check = true ∧ twoDiag.negCount = 1 := by
  decide +kernel

/-- The embedding `x ↦ (x₀, 0)`, not an equivalence. -/
def firstAxis : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ).mulVecLin

/-- The coordinates must be a linear equivalence. `check` accepts `diag(1, -1)` with `C = 1` and
one negative diagonal entry; for `QB` the form of `S` through `x ↦ (x₀, 0)`, `QR = 0` and `c = 0`,
the hypothesis of `modeCount_eq_of_check` holds with `q = 1` for this linear map, and the mode
count is `0`. -/
theorem equivalence_control :
    twoDiag.check = true ∧ twoDiag.negCount = 1 ∧
      (∀ x, twoDiag.realS.toQuadraticForm'.comp firstAxis x -
        0 * (0 : QuadraticForm ℝ (Fin 1 → ℝ)) x =
          (1 : ℝ)⁻¹ * (firstAxis x ⬝ᵥ twoDiag.realS *ᵥ firstAxis x)) ∧
      modeCount (twoDiag.realS.toQuadraticForm'.comp firstAxis) 0 0 = 0 := by
  obtain ⟨hcheck, hneg⟩ := twoDiag_data
  refine ⟨hcheck, hneg, fun x => by simp [matrixForm_apply], ?_⟩
  refine modeCount_eq_zero_of_le fun x => ?_
  simp only [zero_mul, QuadraticMap.comp_apply, matrixForm_apply]
  simp [firstAxis, twoDiag, IntCongruence.realS, splitMatrix, dotProduct, mulVec,
    Fin.sum_univ_two, mul_self_nonneg]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceControls
