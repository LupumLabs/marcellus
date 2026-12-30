import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram.Capacity
import Mathlib.LinearAlgebra.CrossProduct

/-! # Reconstruction from two projections and a norm

The only ambiguity is reflection across the span of the two directions.
Taking a square root recovers the missing normal component.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram

open Set

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace

variable {K : IntermediateField ℚ ℝ}

def areaSq (a b : Space) : ℝ := ‖a‖^2 * ‖b‖^2 - ⟪a,b⟫^2

private def normal (a b : Space) : Space := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

private def coefficient (a b z : Space) : ℝ := ‖b‖^2 * ⟪a,z⟫ - ⟪a,b⟫ * ⟪b,z⟫

private theorem expand (a b z : Space) :
    areaSq a b • z = coefficient a b z • a + coefficient b a z • b +
      ⟪normal a b,z⟫ • normal a b := by
  ext i
  fin_cases i <;>
    simp [areaSq,coefficient,normal,cross_apply,EuclideanSpace.real_norm_sq_eq,
      PiLp.inner_apply,Fin.sum_univ_three] <;> ring

private theorem square (a b z : Space) : ⟪normal a b,z⟫^2 =
    areaSq a b * ‖z‖^2 - coefficient a b z * ⟪a,z⟫ - coefficient b a z * ⟪b,z⟫ := by
  have eq := congrArg (fun y : Space => ⟪y,z⟫) (expand a b z)
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at eq
  linear_combination -eq

def Known (K : IntermediateField ℚ ℝ) (a : Space) : Prop := ∀ i, a i ∈ K

variable {a b z : Space}

theorem Known.dot (ha : Known K a) (hb : Known K b) : ⟪a,b⟫ ∈ K := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  exact K.sum_mem (fun i _ => K.mul_mem (ha i) (hb i))

theorem Known.norm_sq (ha : Known K a) : ‖a‖ ^ 2 ∈ K :=
  real_inner_self_eq_norm_sq a ▸ ha.dot ha

private theorem Known.normal_mem (ha : Known K a) (hb : Known K b) :
    Known K (normal a b) := by
  intro i
  fin_cases i <;> simp [normal,cross_apply] <;>
    exact K.sub_mem (K.mul_mem (ha _) (hb _)) (K.mul_mem (ha _) (hb _))

private theorem Known.coef (ha : Known K a) (hb : Known K b)
    (za : ⟪a,z⟫ ∈ K) (zb : ⟪b,z⟫ ∈ K) : coefficient a b z ∈ K :=
  K.sub_mem (K.mul_mem hb.norm_sq za) (K.mul_mem (ha.dot hb) zb)

theorem root_mem (closed : ∀ a : ℝ, IsAlgebraic K a → a ∈ K) {r : ℝ} (h : r^2 ∈ K) :
    r ∈ K :=
  closed r (IsAlgebraic.of_pow (by decide : 0 < 2)
    (show IsAlgebraic K (r^2) from isAlgebraic_algebraMap (⟨_,h⟩ : K)))

theorem reconstruct (closed : ∀ a : ℝ, IsAlgebraic K a → a ∈ K)
    (ha : Known K a) (hb : Known K b) (nonzero : areaSq a b ≠ 0)
    (za : ⟪a,z⟫ ∈ K) (zb : ⟪b,z⟫ ∈ K) (zz : ‖z‖ ^ 2 ∈ K) :
    Known K z := by
  have D : areaSq a b ∈ K :=
    K.sub_mem (K.mul_mem ha.norm_sq hb.norm_sq) (K.pow_mem (ha.dot hb) 2)
  have ca := ha.coef hb za zb
  have cb := hb.coef ha zb za
  have proj : ⟪normal a b,z⟫ ∈ K := by
    apply root_mem closed
    rw [square]
    exact K.sub_mem (K.sub_mem (K.mul_mem D zz) (K.mul_mem ca za)) (K.mul_mem cb zb)
  intro i
  have eq := congrArg (fun y : Space => y i) (expand a b z)
  simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] at eq
  rw [← mul_div_cancel_left₀ (z i) nonzero,eq]
  exact K.div_mem (K.add_mem (K.add_mem (K.mul_mem ca (ha i)) (K.mul_mem cb (hb i)))
    (K.mul_mem proj (ha.normal_mem hb i))) D

theorem parallel (one : ‖a‖ ^ 2 = 1) (h : areaSq a b = 0) :
    b = ⟪a,b⟫ • a := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,← sq_eq_zero_iff,← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a b]
  simp only [real_inner_self_eq_norm_sq,one]
  rw [areaSq,one] at h
  linear_combination h

theorem Known.smul (known : Known K a) (t : ℝ) (ht : t ∈ K) :
    Known K (t • a) := by
  intro i
  exact K.mul_mem ht (known i)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram
