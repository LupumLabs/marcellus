import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # An effective finite test for approximate equations

Given an injective matrix A and comparison matrix H, an observed
vector can satisfy |Av| ≤ ε |Hv| coordinatewise only if the Gram
determinant is at most ε times an explicit row sum. All costs are
homogeneous under simultaneous rescaling of A and H. This lemma
does not invoke compactness or an unknown continuity modulus.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryGram

open Matrix Finset Module

set_option autoImplicit false
noncomputable section

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {A H : Matrix α ι ℝ} {a c : α → ℝ} {ε : ℝ}

def G (A : Matrix α ι ℝ) := Aᵀ * A

def bill (A H : Matrix α ι ℝ) := H * (G A).adjugate * Aᵀ

def total (A H : Matrix α ι ℝ) (i : α) := ∑ j, |bill A H i j|

theorem live (ok : ∀ v, A *ᵥ v = 0 → v = 0) : (G A).det ≠ 0 := by
  intro bad
  obtain ⟨x,nz,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have h : x ∈ (Aᵀ * A).mulVecLin.ker := LinearMap.mem_ker.mpr zero
  rw [ker_mulVecLin_transpose_mul_self,LinearMap.mem_ker,mulVecLin_apply] at h
  exact nz (ok x h)

theorem scale (A H : Matrix α ι ℝ) :
    bill A H * A = (G A).det • H := by
  rw [bill,Matrix.mul_assoc,Matrix.mul_assoc]
  change H * ((G A).adjugate * G A) = _
  rw [adjugate_mul,Matrix.mul_smul,Matrix.mul_one]

theorem estimate (A H : Matrix α ι ℝ) (v : ι → ℝ) (i : α)
    (top : ∀ j, |(A *ᵥ v) j| ≤ |(A *ᵥ v) i|) :
    |(G A).det| * |(H *ᵥ v) i| ≤ total A H i * |(A *ᵥ v) i| := by
  have e : (bill A H *ᵥ (A *ᵥ v)) i = (G A).det * (H *ᵥ v) i := by
    rw [mulVec_mulVec,scale,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  rw [← abs_mul,← e,total,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (top j) (abs_nonneg _)

theorem required (v : ι → ℝ) (nz : A *ᵥ v ≠ 0) (ep : 0 ≤ ε)
    (fit : ∀ i, |(A *ᵥ v) i| ≤ ε * |(H *ᵥ v) i|) :
    ∃ i, |(G A).det| ≤ ε * total A H i := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp nz
  obtain ⟨i,_,top⟩ := exists_max_image univ (fun j => |(A *ᵥ v) j|) ⟨y,mem_univ _⟩
  have bound j := top j (mem_univ _)
  have pos := (abs_pos.mpr hy).trans_le (bound y)
  refine ⟨i,le_of_mul_le_mul_right ?_ pos⟩
  calc
    _ ≤ |(G A).det| * (ε * |(H *ᵥ v) i|) :=
      mul_le_mul_of_nonneg_left (fit i) (abs_nonneg _)
    _ = ε * (|(G A).det| * |(H *ᵥ v) i|) := mul_left_comm ..
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (estimate A H v i bound) ep

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryGram
