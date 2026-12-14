import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mhd.Pressure.PressureCoarseImage

/-!
# Minimum rank under a positive pressure-correction cap

Write `D = S₁ - η P` for the shifted local pressure operator and `C` for the
available positive semidefinite correction, in compatible pressure coordinates.
When `D + C` is positive definite, a change of coordinates makes it the identity
and diagonalizes `C`. Choosing correction directions in these coordinates gives
sharp rank bounds at both inclusive and strict lower targets. Lifting the
selected covectors through the original coarse solve realizes the strict
optimum by a Galerkin restriction of the same dimension.
-/

namespace Mhd.PressureCappedCorrection

open Matrix
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Pull a real quadratic form back along the given invertible matrix. -/
def pull (F : (Matrix n n ℝ)ˣ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  star (F : Matrix n n ℝ) * A * F

private theorem pull_comp (F G : (Matrix n n ℝ)ˣ) (A : Matrix n n ℝ) :
    pull F (pull G A) = pull (G * F) A := by
  simp only [pull, Units.val_mul, star_mul, mul_assoc]

private theorem pull_one_left (A : Matrix n n ℝ) :
    pull (1 : (Matrix n n ℝ)ˣ) A = A := by simp [pull]

private theorem pull_diag_add (F : (Matrix n n ℝ)ˣ) (a b : n → ℝ) :
    pull F (diagonal a) + pull F (diagonal b) = pull F (diagonal (a + b)) := by
  change _ = pull F (diagonal fun i ↦ a i + b i)
  rw [← diagonal_add]
  simp only [pull, mul_add, add_mul]

private theorem pull_diag_sub (F : (Matrix n n ℝ)ˣ) (a b : n → ℝ) :
    pull F (diagonal a) - pull F (diagonal b) = pull F (diagonal (a - b)) := by
  change _ = pull F (diagonal fun i ↦ a i - b i)
  rw [← diagonal_sub]
  simp only [pull, mul_sub, sub_mul]

private theorem pull_posSemidef (F : (Matrix n n ℝ)ˣ) {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : (pull F A).PosSemidef := by
  exact hA.conjTranspose_mul_mul_same (F : Matrix n n ℝ)

private theorem pull_posDef (F : (Matrix n n ℝ)ˣ) {A : Matrix n n ℝ}
    (hA : A.PosDef) : (pull F A).PosDef := by
  exact hA.conjTranspose_mul_mul_same (B := (F : Matrix n n ℝ))
    (mulVec_injective_iff_isUnit.mpr F.isUnit)

/-- Simultaneous diagonalization by congruence, normalized by the completed
operator. The weights of the cap are nonnegative and those of the deficit are
their complements to one. -/
theorem exists_diagonal_cap {D C : Matrix n n ℝ} (hC : C.PosSemidef)
    (hfull : (D + C).PosDef) :
    ∃ (G : (Matrix n n ℝ)ˣ) (c : n → ℝ), (∀ i, 0 ≤ c i) ∧
      C = pull G (diagonal c) ∧ D = pull G (diagonal (1 - c)) := by
  classical
  obtain ⟨B, hB, hH⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hfull.isStrictlyPositive
  obtain ⟨F, rfl⟩ := hB
  let W := pull F⁻¹ C
  have hw : W.PosSemidef := pull_posSemidef _ hC
  let U := hw.isHermitian.eigenvectorUnitary
  let E := Unitary.toUnits (star U)
  let c := hw.isHermitian.eigenvalues
  have hW : W = pull E (diagonal c) := by
    simpa only [E, U, c, pull, Unitary.val_toUnits_apply, Unitary.coe_star, star_star,
      Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hw.isHermitian.spectral_theorem
  have hE : pull E (1 : Matrix n n ℝ) = 1 := by
    simpa only [E, pull, Unitary.val_toUnits_apply, Unitary.coe_star, star_star, mul_one] using
      Unitary.coe_mul_star_self U
  have full : D + C = pull (E * F) (diagonal (1 : n → ℝ)) := by
    rw [diagonal_one', ← pull_comp, hE]
    simpa only [pull, mul_one] using hH
  have cap : C = pull (E * F) (diagonal c) := by
    rw [← pull_comp, ← hW]
    simp only [W, pull_comp, inv_mul_cancel, pull_one_left]
  refine ⟨E * F, c, hw.eigenvalues_nonneg, cap, ?_⟩
  calc D = (D + C) - C := (add_sub_cancel_right _ _).symm
       _ = pull (E * F) (diagonal (1 : n → ℝ)) - pull (E * F) (diagonal c) :=
         congrArg₂ (· - ·) full cap
       _ = _ := pull_diag_sub _ _ _

private theorem form_apply (D : Matrix n n ℝ) (x : n → ℝ) :
    D.toQuadraticForm' x = x ⬝ᵥ (D *ᵥ x) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- The kernel of any passing correction is nonnegative for the uncorrected
form. Its codimension therefore bounds the strict negative index. -/
theorem rank_lower_of_posSemidef {D R : Matrix n n ℝ} (h : (D + R).PosSemidef) :
    sigNeg D.toQuadraticForm' ≤ R.rank := by
  have nonpos (x : n → ℝ) (hx : x ∈ R.mulVecLin.ker) : (-D.toQuadraticForm') x ≤ 0 := by
    have hz : R *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    change -D.toQuadraticForm' x ≤ 0
    rw [neg_nonpos, form_apply]
    simpa only [star_trivial, add_mulVec, hz, add_zero] using h.dotProduct_mulVec_nonneg x
  have bound := QuadraticForm.sigPos_add_finrank_le_of_nonpos nonpos
  have dimension := R.mulVecLin.finrank_range_add_finrank_ker
  change sigPos (-D.toQuadraticForm') ≤ Module.finrank ℝ R.mulVecLin.range
  omega

/-- Under a strict target, the entire kernel of a passing correction is a
positive definite subspace for the original shifted form. -/
theorem rank_lower_of_posDef {D R : Matrix n n ℝ} (h : (D + R).PosDef) :
    Fintype.card n - sigPos D.toQuadraticForm' ≤ R.rank := by
  have positive : (D.toQuadraticForm'.restrict R.mulVecLin.ker).PosDef := by
    intro x hx
    have hz : R *ᵥ (x : n → ℝ) = 0 := LinearMap.mem_ker.mp x.property
    have hne : (x : n → ℝ) ≠ 0 := fun hx' ↦ hx (Subtype.ext hx')
    change 0 < D.toQuadraticForm' (x : n → ℝ)
    rw [form_apply]
    simpa only [star_trivial, add_mulVec, hz, add_zero] using h.dotProduct_mulVec_pos hne
  have bound := le_sigPos_of_posDef D.toQuadraticForm' positive
  have dimension := R.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at dimension
  change _ ≤ Module.finrank ℝ R.mulVecLin.range
  omega

private theorem equiv_diagonal (F : (Matrix n n ℝ)ˣ) (w : n → ℝ) :
    QuadraticMap.Equivalent (pull F (diagonal w)).toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ w) := by
  let f := LinearEquiv.ofBijective (F : Matrix n n ℝ).mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr F.isUnit, mulVec_surjective_iff_isUnit.mpr F.isUnit⟩
  refine ⟨{ toLinearEquiv := f, map_app' := ?_ }⟩
  intro x
  rw [QuadraticMap.weightedSumSquares_apply, form_apply]
  change (∑ i, w i • (((F : Matrix n n ℝ) *ᵥ x) i * (((F : Matrix n n ℝ) *ᵥ x) i))) = _
  rw [pull, ← mulVec_mulVec, ← mulVec_mulVec, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The positive and negative counts may be supplied by any exact congruence,
including one obtained independently of the cap. -/
theorem inertia_of_diagonal (F : (Matrix n n ℝ)ˣ) (w : n → ℝ) :
    sigNeg (pull F (diagonal w)).toQuadraticForm' = {i | w i < 0}.ncard ∧
    sigPos (pull F (diagonal w)).toQuadraticForm' = {i | 0 < w i}.ncard :=
  ⟨QuadraticForm.sigNeg_of_equiv_weightedSumSquares (equiv_diagonal F w),
   QuadraticForm.sigPos_of_equiv_weightedSumSquares (equiv_diagonal F w)⟩

private theorem rank_pull (F : (Matrix n n ℝ)ˣ) (A : Matrix n n ℝ) :
    (pull F A).rank = A.rank := by
  have hd := ((F : Matrix n n ℝ).isUnit_iff_isUnit_det).mp F.isUnit
  rw [pull, rank_mul_eq_left_of_isUnit_det _ _ hd, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, rank_mul_eq_right_of_isUnit_det _ _ (by simpa using hd)]

private theorem selector_bounds (F : (Matrix n n ℝ)ˣ) (c : n → ℝ) (s : Set n)
    (hc : ∀ i, 0 ≤ c i) :
    0 ≤ pull F (diagonal (s.indicator c)) ∧
      pull F (diagonal (s.indicator c)) ≤ pull F (diagonal c) := by
  constructor
  · apply Matrix.PosSemidef.nonneg
    apply pull_posSemidef
    apply posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : i ∈ s <;> simp [Set.indicator, hi, hc]
  · apply Matrix.le_iff.mpr
    rw [pull_diag_sub]
    apply pull_posSemidef
    apply posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : i ∈ s <;> simp [Set.indicator, hi, hc]

private theorem selector_rank (F : (Matrix n n ℝ)ˣ) (c : n → ℝ) (s : Set n)
    (hs : ∀ i ∈ s, 0 < c i) :
    (pull F (diagonal (s.indicator c))).rank = s.ncard := by
  classical
  rw [rank_pull, rank_diagonal, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro i
  by_cases hi : i ∈ s
  · simp [hi, (hs i hi).ne']
  · simp [hi]

/-- Every selection of positive diagonal weights is realized by a Galerkin
solve on exactly that many pressure covectors, including the empty selection. -/
theorem selector_covectors (F : (Matrix n n ℝ)ˣ) (c : n → ℝ) (s : Set n)
    (hs : ∀ i ∈ s, 0 < c i) :
    let C := pull F (diagonal c)
    ∃ V : Matrix n (Fin s.ncard) ℝ, (Vᵀ * C * V).PosDef ∧
      PressureCoarseImage.correction (C * V) (Vᵀ * C * V) =
        pull F (diagonal (s.indicator c)) := by
  classical
  let e : Fin s.ncard ≃ s :=
    (Fintype.equivFinOfCardEq (α := s) (by exact Nat.card_eq_fintype_card.symm)).symm
  let j : Fin s.ncard → n := fun a ↦ (e a).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  let J := (1 : Matrix n n ℝ).submatrix (Equiv.refl n) j
  let A := diagonal (c ∘ j)
  have hA : A.PosDef := posDef_diagonal_iff.mpr fun a ↦ hs _ (e a).property
  have hJ : Jᵀ = (1 : Matrix n n ℝ).submatrix j (Equiv.refl n) := by
    simp only [J, transpose_submatrix, transpose_one]
  have hId : Jᵀ * J = 1 := by
    rw [hJ, one_submatrix_mul]
    simpa only [J, submatrix_submatrix, Equiv.refl_symm, Equiv.coe_refl,
      Function.id_comp, Function.comp_id] using (submatrix_one j hj)
  have intertwine : diagonal c * J = J * A := by
    ext i a
    by_cases hi : i = j a <;> simp [J, A, diagonal_mul, mul_diagonal, one_apply, hi]
  have hproject : J * A * Jᵀ = diagonal (s.indicator c) := by
    ext i t
    rw [mul_apply]
    simp only [A, mul_diagonal, transpose_apply, Function.comp_apply]
    by_cases hi : i ∈ s
    · let a := e.symm ⟨i, hi⟩
      have ha : j a = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      rw [Finset.sum_eq_single a]
      · by_cases hit : i = t
        · subst t
          simp [J, one_apply, diagonal, ha, hi]
        · simp [J, one_apply, diagonal, hit, Ne.symm hit, ha]
      · intro b _ hba
        have hbi : i ≠ j b := fun h ↦ hba (hj (h.symm.trans ha.symm))
        simp [J, one_apply, hbi]
      · simp
    · have hbi (b : Fin s.ncard) : i ≠ j b := fun h ↦ hi (h ▸ (e b).property)
      simp [J, one_apply, diagonal, hbi, hi]
  let V := ((F⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) * J
  let C := pull F (diagonal c)
  have hFV : (F : Matrix n n ℝ) * V = J := by
    simp only [V, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hCV : C * V = (F : Matrix n n ℝ)ᵀ * J * A := by
    simp only [C, pull, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc, hFV, intertwine]
  have hGram : Vᵀ * C * V = A := by
    have hVT : Vᵀ * (F : Matrix n n ℝ)ᵀ = Jᵀ := by
      simpa only [transpose_mul] using congrArg Matrix.transpose hFV
    calc Vᵀ * C * V = (Vᵀ * (F : Matrix n n ℝ)ᵀ) * J * A := by
           rw [Matrix.mul_assoc, hCV]
           simp only [Matrix.mul_assoc]
         _ = A := by rw [hVT, hId, Matrix.one_mul]
  refine ⟨V, hGram ▸ hA, ?_⟩
  change PressureCoarseImage.correction (C * V) (Vᵀ * C * V) = _
  rw [PressureCoarseImage.correction, hGram, hCV,
    mul_nonsing_inv_cancel_right _ _ (A.isUnit_iff_isUnit_det.mp hA.isUnit)]
  calc
    _ = (F : Matrix n n ℝ)ᵀ * (J * A * Jᵀ) * (F : Matrix n n ℝ) := by
      simp only [transpose_mul, transpose_transpose, A, diagonal_transpose, Matrix.mul_assoc]
    _ = _ := by rw [hproject]; rfl

/-- At an inclusive lower target, one can compress an already available
positive correction to exactly the negative index of the shifted local form.
Only the cap components with normalized weight strictly above one are kept. -/
theorem exists_minimal_capped_repair {D C : Matrix n n ℝ} (hC : C.PosSemidef)
    (hfull : (D + C).PosDef) :
    ∃ R : Matrix n n ℝ, 0 ≤ R ∧ R ≤ C ∧ (D + R).PosSemidef ∧
      R.rank = sigNeg D.toQuadraticForm' := by
  classical
  obtain ⟨F, c, hc, cap, shifted⟩ := exists_diagonal_cap hC hfull
  let s : Set n := {i | 1 < c i}
  let R := pull F (diagonal (s.indicator c))
  obtain ⟨hR, hRC⟩ := selector_bounds F c s hc
  refine ⟨R, hR, cap ▸ hRC, ?_, ?_⟩
  · rw [shifted, show R = _ from rfl, pull_diag_add]
    apply pull_posSemidef
    apply posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : i ∈ s
    · simp [hi]
    · have hn : c i ≤ 1 := le_of_not_gt hi
      simp [hi, hn]
  · rw [shifted, (inertia_of_diagonal F (1 - c)).1]
    change (pull F (diagonal (s.indicator c))).rank = _
    rw [selector_rank F c s (fun _ hi ↦ zero_lt_one.trans hi)]
    congr 1
    ext i
    simp [s]

/-- Pressure covectors attaining the minimum strict rank. Their compressed
energy is positive definite and their exact Galerkin correction retains each
normalized cap weight at least one. -/
theorem exists_minimal_strict_covectors {D C : Matrix n n ℝ} (hC : C.PosSemidef)
    (hfull : (D + C).PosDef) :
    ∃ (k : ℕ) (V : Matrix n (Fin k) ℝ), (Vᵀ * C * V).PosDef ∧
      let R := PressureCoarseImage.correction (C * V) (Vᵀ * C * V)
      0 ≤ R ∧ R ≤ C ∧ (D + R).PosDef ∧ R.rank = k ∧
      k = Fintype.card n - sigPos D.toQuadraticForm' := by
  classical
  obtain ⟨F, c, hc, cap, shifted⟩ := exists_diagonal_cap hC hfull
  let s : Set n := {i | 1 ≤ c i}
  let R := pull F (diagonal (s.indicator c))
  have positive (i : n) (hi : i ∈ s) : 0 < c i := zero_lt_one.trans_le hi
  obtain ⟨V, hGram, hrep⟩ := selector_covectors F c s positive
  obtain ⟨hR, hRC⟩ := selector_bounds F c s hc
  refine ⟨s.ncard, V, cap ▸ hGram, ?_⟩
  dsimp only
  have represented : PressureCoarseImage.correction (C * V) (Vᵀ * C * V) = R := cap ▸ hrep
  rw [represented]
  refine ⟨hR, cap ▸ hRC, ?_, selector_rank F c s positive, ?_⟩
  · rw [shifted, show R = _ from rfl, pull_diag_add]
    apply pull_posDef
    apply posDef_diagonal_iff.mpr
    intro i
    by_cases hi : i ∈ s
    · simp [hi]
    · have hn : c i < 1 := lt_of_not_ge hi
      simp [hi, hn]
  · rw [shifted, (inertia_of_diagonal F (1 - c)).2]
    have hset : {i | 0 < (1 - c) i} = sᶜ := by ext i; simp [s]
    rw [hset, ← Nat.card_eq_fintype_card]
    have := Set.ncard_add_ncard_compl s
    omega

/-- At a strict lower target every nonpositive direction must be repaired.
The cap supplies this rank by retaining its normalized weights at least one. -/
theorem exists_minimal_strict_capped_repair {D C : Matrix n n ℝ} (hC : C.PosSemidef)
    (hfull : (D + C).PosDef) :
    ∃ R : Matrix n n ℝ, 0 ≤ R ∧ R ≤ C ∧ (D + R).PosDef ∧
      R.rank = Fintype.card n - sigPos D.toQuadraticForm' := by
  obtain ⟨k, V, _, hR, hRC, hpass, hr, hk⟩ := exists_minimal_strict_covectors hC hfull
  exact ⟨_, hR, hRC, hpass, hr.trans hk⟩

/-- The strict rank budget adds precisely the nullity of the shifted form
to the inclusive budget. -/
theorem strict_rank_eq_negative_add_nullity (D : Matrix n n ℝ) :
    Fintype.card n - sigPos D.toQuadraticForm' =
      sigNeg D.toQuadraticForm' + Module.finrank ℝ D.toQuadraticForm'.radical := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := D.toQuadraticForm')
  rw [Module.finrank_pi] at h
  omega

/-- In the original pressure metric, the covectors satisfy the strict lower
bound and inclusive upper bound with minimum rank and exactly that many columns. -/
theorem pressure_covector_interval {S C P : Matrix n n ℝ} (η β : ℝ) (hC : C.PosSemidef)
    (lower : (S + C - η • P).PosDef) (upper : S + C ≤ β • P) :
    ∃ (k : ℕ) (V : Matrix n (Fin k) ℝ), (Vᵀ * C * V).PosDef ∧
      let R := PressureCoarseImage.correction (C * V) (Vᵀ * C * V)
      0 ≤ R ∧ R ≤ C ∧ (S + R - η • P).PosDef ∧ S + R ≤ β • P ∧ R.rank = k ∧
      k = Fintype.card n - sigPos (S - η • P).toQuadraticForm' ∧
      ∀ Q : Matrix n n ℝ, (S + Q - η • P).PosDef → k ≤ Q.rank := by
  have shift (Q : Matrix n n ℝ) : S + Q - η • P = (S - η • P) + Q := by abel
  obtain ⟨k, V, hGram, hR, hRC, hpass, hr, hk⟩ :=
    exists_minimal_strict_covectors hC (shift C ▸ lower)
  refine ⟨k, V, hGram, hR, hRC, (shift _).symm ▸ hpass, (add_le_add_right hRC S).trans upper,
    hr, hk, fun Q hQ ↦ ?_⟩
  rw [hk]
  exact rank_lower_of_posDef (shift Q ▸ hQ)

/-- The compressed operator satisfies both pressure bounds. Every correction
meeting the strict lower bound has rank at least the exhibited rank. -/
theorem pressure_interval {S C P : Matrix n n ℝ} (η β : ℝ) (hC : C.PosSemidef)
    (lower : (S + C - η • P).PosDef) (upper : S + C ≤ β • P) :
    ∃ R : Matrix n n ℝ, 0 ≤ R ∧ R ≤ C ∧ (S + R - η • P).PosDef ∧ S + R ≤ β • P ∧
      R.rank = Fintype.card n - sigPos (S - η • P).toQuadraticForm' ∧
      ∀ Q : Matrix n n ℝ, (S + Q - η • P).PosDef → R.rank ≤ Q.rank := by
  obtain ⟨k, V, _, hR, hRC, hlo, hhi, hr, hk, hmin⟩ :=
    pressure_covector_interval η β hC lower upper
  exact ⟨_, hR, hRC, hlo, hhi, hr.trans hk, fun Q hQ ↦ hr.trans_le (hmin Q hQ)⟩

/-- Lifting the optimal pressure covectors restricts the original Galerkin
solve and satisfies the strict lower bound and inclusive upper bound at minimum rank. -/
theorem restricted_galerkin_interval {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix n m ℝ) {E : Matrix m m ℝ} (hE : E.PosDef) {S P : Matrix n n ℝ} (η β : ℝ)
    (lower : (S + PressureCoarseImage.correction U E - η • P).PosDef)
    (upper : S + PressureCoarseImage.correction U E ≤ β • P) :
    let C := PressureCoarseImage.correction U E
    ∃ (k : ℕ) (V : Matrix n (Fin k) ℝ),
      let W := E⁻¹ * Uᵀ * V
      let R := PressureCoarseImage.correction (U * W) (Wᵀ * E * W)
      (Vᵀ * C * V).PosDef ∧ (Wᵀ * E * W).PosDef ∧
      R = PressureCoarseImage.correction (C * V) (Vᵀ * C * V) ∧
      0 ≤ R ∧ R ≤ C ∧ (S + R - η • P).PosDef ∧ S + R ≤ β • P ∧ R.rank = k ∧
      k = Fintype.card n - sigPos (S - η • P).toQuadraticForm' ∧
      ∀ Q : Matrix n n ℝ, (S + Q - η • P).PosDef → k ≤ Q.rank := by
  let C := PressureCoarseImage.correction U E
  have hC : C.PosSemidef := by
    simpa only [C, PressureCoarseImage.correction, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose] using hE.inv.posSemidef.conjTranspose_mul_mul_same Uᵀ
  obtain ⟨k, V, hGram, hpass⟩ := pressure_covector_interval η β hC lower upper
  obtain ⟨hEnergy, hRep, _, _, _⟩ := PressureCoarseImage.covector_correction hE U V hGram
  refine ⟨k, V, hGram, hEnergy.symm ▸ hGram, hRep, ?_⟩
  rw [hRep]
  exact hpass

/-- A threshold tie costs no rank at the inclusive target. With a completely
tied local operator, every strict repair has full rank, even under the identity cap. -/
theorem all_ties (n : Type*) [Fintype n] [DecidableEq n] :
    (0 : Matrix n n ℝ).PosSemidef ∧ (0 : Matrix n n ℝ).rank = 0 ∧
    (1 : Matrix n n ℝ).PosDef ∧
    ∀ R : Matrix n n ℝ, ((0 : Matrix n n ℝ) + R).PosDef → R.rank = Fintype.card n := by
  refine ⟨.zero, rank_zero, .one, fun R h ↦ rank_of_isUnit R ?_⟩
  exact (zero_add R ▸ h).isUnit

namespace NoncommutingExample

/-- A shifted local form with one positive and one negative direction. -/
def deficit : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The two original cap eigendirections are exactly the coordinate axes. -/
def cap : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]

/-- The correction on the direction `(1,-1)`. -/
def repair : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, -1] ![1, -1]

/-- The cap admits a rank-one correction that reaches the identity exactly. -/
theorem rank_one_repair : cap.PosSemidef ∧ 0 ≤ repair ∧ repair ≤ cap ∧
    deficit + repair = 1 ∧ repair.rank = 1 := by
  have hp : repair.PosSemidef := by
    simpa only [repair, star_trivial] using posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ)
  have hrem : cap - repair = vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1] + diagonal ![2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cap, repair, vecMulVec, diagonal]
  have hp' : (vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)
  have two : (diagonal (![2, 0] : Fin 2 → ℝ)).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  refine ⟨?_, hp.nonneg, Matrix.le_iff.mpr (hrem ▸ hp'.add two), ?_, ?_⟩
  · apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [deficit, repair, vecMulVec, one_apply]
  · have upper : repair.rank ≤ 1 := rank_vecMulVec_le _ _
    apply le_antisymm upper
    let z : Fin 1 → Fin 2 := fun _ ↦ 0
    have hone : repair.submatrix z z = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [repair, z, vecMulVec, submatrix, one_apply]
    simpa only [hone, rank_one, Fintype.card_fin] using rank_submatrix_le repair z z

/-- Even an uncapped correction that commutes with this cap needs both
directions to reach the inclusive target. Each one-direction truncation in
the cap's own eigenbasis therefore fails. -/
theorem commuting_repair_full_rank (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hcomm : R * cap = cap * R) (hpass : (deficit + R).PosSemidef) : R.rank = 2 := by
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) hcomm
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) hcomm
  norm_num [cap, mul_diagonal, diagonal_mul] at h01 h10
  have hz01 : R 0 1 = 0 := by linarith
  have hz10 : R 1 0 = 0 := by linarith
  have hn (i : Fin 2) : R i i ≠ 0 := by
    intro hz
    let x : Fin 2 → ℝ := Pi.single i 1
    have hq : star x ⬝ᵥ ((deficit + R) *ᵥ x) = 0 := by
      fin_cases i <;> simpa [x, mulVec_single, deficit, dotProduct, Fin.sum_univ_two] using hz
    have hv := (hpass.dotProduct_mulVec_zero_iff x).mp hq
    fin_cases i
    · have := congrFun hv 1
      norm_num [x, mulVec_single, deficit, hz10] at this
    · have := congrFun hv 0
      norm_num [x, mulVec_single, deficit, hz01] at this
  have hd : R.det ≠ 0 := by simp [det_fin_two, hz01, hz10, hn]
  exact rank_of_isUnit R (R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))

end NoncommutingExample

/-- info: 'Mhd.PressureCappedCorrection.exists_minimal_capped_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_minimal_capped_repair

/-- info: 'Mhd.PressureCappedCorrection.pressure_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressure_interval

/-- info: 'Mhd.PressureCappedCorrection.restricted_galerkin_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restricted_galerkin_interval

/-- info: 'Mhd.PressureCappedCorrection.NoncommutingExample.commuting_repair_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NoncommutingExample.commuting_repair_full_rank

end Mhd.PressureCappedCorrection
