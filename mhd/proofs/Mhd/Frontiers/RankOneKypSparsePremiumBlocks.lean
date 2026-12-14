import Mhd.Frontiers.RankOneKypSparsePremium
import Mhd.Frontiers.RankOneKypSparsePremiumGap

/-! Transport between the two-by-two completion and the original block space.
Here the two index maps keep all four-by-four matrices in their physical order. -/

namespace Mhd.RankOneKypSparsePremium

open RankOneKypStrictTangent (multiplier multiplier_pos)

open Matrix RankOneKypCollisionBase RankOneKypGrowthData RankOneKypJointDual
open RankOneKypRecoveryBounds
open scoped MatrixOrder

noncomputable section

def left : Fin 2 → Fin 4 := ![0,3]
def right : Fin 2 → Fin 4 := ![1,2]

def off (X : Mat4) : Mat2 := X.submatrix left right

def diagBlocks (A B : Mat2) : Mat4 :=
  !![A 0 0, 0, 0, A 0 1; 0, B 0 0, B 0 1, 0;
     0, B 1 0, B 1 1, 0; A 1 0, 0, 0, A 1 1]

theorem off_add (X Y : Mat4) : off (X+Y) = off X + off Y := rfl
theorem off_sub (X Y : Mat4) : off (X-Y) = off X - off Y := rfl
theorem off_smul (a : ℝ) (X : Mat4) : off (a • X) = a • off X := rfl
theorem off_one : off 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem range_iff (X : Mat4) :
    X ∈ Set.range blockWeight ↔ X.IsSymm ∧ off X = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  rintro ⟨hs,h⟩
  have h₁ : X 0 1 = 0 := congrFun (congrFun h 0) 0
  have h₂ : X 0 2 = 0 := congrFun (congrFun h 0) 1
  have h₃ : X 3 1 = 0 := congrFun (congrFun h 1) 0
  have h₄ : X 3 2 = 0 := congrFun (congrFun h 1) 1
  let a : Fin 6 → ℝ := ![X 0 0,X 1 1,X 2 2,X 3 3,2*X 0 3,2*X 1 2]
  have ha : a 4 / 2 = X 0 3 := by change 2*X 0 3/2 = _; ring
  have hb : a 5 / 2 = X 1 2 := by change 2*X 1 2/2 = _; ring
  refine ⟨a,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact h₁.symm
  · exact h₂.symm
  · exact ha
  · exact h₁.symm.trans (hs.apply 0 1).symm
  · rfl
  · exact hb
  · exact h₃.symm.trans (hs.apply 3 1).symm
  · exact h₂.symm.trans (hs.apply 0 2).symm
  · exact hb.trans (hs.apply 1 2).symm
  · rfl
  · exact h₄.symm.trans (hs.apply 3 2).symm
  · exact ha.trans (hs.apply 0 3).symm
  · exact h₃.symm
  · exact h₄.symm
  · rfl

theorem diagBlocks_mul (A B C D : Mat2) :
    diagBlocks A B * diagBlocks C D = diagBlocks (A*C) (B*D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, diagBlocks] <;>
    norm_num [cons_val_two, cons_val_three]

theorem diagBlocks_transpose (A B : Mat2) :
    (diagBlocks A B)ᵀ = diagBlocks Aᵀ Bᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem diagBlocks_one : diagBlocks 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem off_congruence (A B : Mat2) (X : Mat4) :
    off ((diagBlocks A B)ᵀ * X * diagBlocks A B) = Aᵀ * off X * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [off, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      transpose_apply] <;>
    norm_num [diagBlocks, left, right, cons_val_two, cons_val_three]

private theorem gram_factor {L : Mat2} (hL : L.PosDef) :
    ∃ A : Mat2, L = A * Aᵀ ∧ IsUnit A.det := by
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hL.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hT
  refine ⟨Tᵀ, by rw [transpose_transpose, ← hT], ?_⟩
  have h := hL.det_pos
  rw [hT, det_mul, det_transpose] at h
  rw [det_transpose, isUnit_iff_ne_zero]
  exact (mul_ne_zero_iff.mp h.ne').1

theorem multiplier_factors (r : Root) :
    ∃ A B : Mat2, (multiplier r).submatrix left left = A*Aᵀ ∧
      (multiplier r).submatrix right right = B*Bᵀ ∧ IsUnit A.det ∧ IsUnit B.det ∧
      multiplier r = diagBlocks A B * (diagBlocks A B)ᵀ := by
  have hl : Function.Injective left := by decide
  have hr : Function.Injective right := by decide
  obtain ⟨A,hA,h₁⟩ := gram_factor ((multiplier_pos r).submatrix hl)
  obtain ⟨B,hB,h₂⟩ := gram_factor ((multiplier_pos r).submatrix hr)
  refine ⟨A,B,hA,hB,h₁,h₂,?_⟩
  rw [diagBlocks_transpose, diagBlocks_mul, ← hA, ← hB]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The polynomial test on four real coordinates is exactly positive semidefiniteness
of a symmetric completion. In particular, it includes both singular faces. -/
theorem completion_iff (C : Mat2) (e z : ℝ) :
    z ∈ completionCosts C e ↔
      ∃ Y : Mat4, Y.PosSemidef ∧ off Y = -(e • C) ∧ trace Y = z := by
  constructor
  · rintro ⟨a,b,c,d,f,g,rfl,h⟩
    let Y : Mat4 := !![a, -(e*C 0 0), -(e*C 0 1), b;
      -(e*C 0 0), d, f, -(e*C 1 0);
      -(e*C 0 1), f, g, -(e*C 1 1);
      b, -(e*C 1 0), -(e*C 1 1), c]
    refine ⟨Y, ?_, ?_, ?_⟩
    · apply PosSemidef.of_dotProduct_mulVec_nonneg
      · apply isHermitian_iff_isSymm.mpr
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      intro w
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_four]
      simp [Y, cons_val_two, cons_val_three]
      linear_combination h (w 0) (w 3) (w 1) (w 2)
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · simp [trace, Y, Fin.sum_univ_four, cons_val_two, cons_val_three]
      ring
  rintro ⟨Y,hY,h,rfl⟩
  have hs := isHermitian_iff_isSymm.mp hY.isHermitian
  have h₁ : Y 0 1 = -(e*C 0 0) := congrFun (congrFun h 0) 0
  have h₂ : Y 0 2 = -(e*C 0 1) := congrFun (congrFun h 0) 1
  have h₃ : Y 3 1 = -(e*C 1 0) := congrFun (congrFun h 1) 0
  have h₄ : Y 3 2 = -(e*C 1 1) := congrFun (congrFun h 1) 1
  refine ⟨Y 0 0,Y 0 3,Y 3 3,Y 1 1,Y 1 2,Y 2 2,?_,?_⟩
  · simp [trace, Fin.sum_univ_four]
    ring
  intro x y u v
  have hq := hY.dotProduct_mulVec_nonneg ![x,u,v,y]
  simp [star_trivial, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three,
    hs.apply 0 1, hs.apply 0 2, hs.apply 0 3, hs.apply 3 1, hs.apply 3 2, hs.apply 1 2,
    h₁,h₂,h₃,h₄] at hq
  linear_combination hq

end
end Mhd.RankOneKypSparsePremium
