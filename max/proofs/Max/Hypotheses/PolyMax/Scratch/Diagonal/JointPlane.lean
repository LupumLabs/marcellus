import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSheet

/-! # No four transverse selections in one affine plane

This bounds the number of bias directions with any selected placement
in the plane. Its normal, offset and selected row in each direction
can vary after all physical placements are fixed. Directions sharing
the same start are included.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPlane

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology
open JointRuling JointTraces
open JointSection JointCover

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

variable {A : Space →ₗ[ℝ] ℝ} {b : ℝ}

def equation (A : Space →ₗ[ℝ] ℝ) (b : ℝ) : Poly :=
  (∑ i : Fin 3, C (A (EuclideanSpace.single i 1)) * X i) - C b

theorem degree (A : Space →ₗ[ℝ] ℝ) (b : ℝ) : (equation A b).totalDegree ≤ 1 := by
  apply (totalDegree_sub_C_le ..).trans
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simp)

theorem eval_eq (x : Space) (A : Space →ₗ[ℝ] ℝ) (b : ℝ) :
    eval (vec.symm x) (equation A b) = A x - b := by
  have h : ∑ i : Fin 3, x i • EuclideanSpace.single i (1:ℝ) = x := by
    ext k
    simp [Pi.single_apply]
  have eq := congrArg A h
  rw [map_sum] at eq
  simp only [map_smul,smul_eq_mul] at eq
  simp only [equation,map_sub,map_sum,map_mul,eval_C,eval_X]
  congr 1
  rw [← eq]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem live (nz : A ≠ 0) (b : ℝ) : equation A b ≠ 0 := by
  intro zero
  have all (x : Space) : A x = b := sub_eq_zero.mp (by rw [← eval_eq,zero,map_zero])
  apply nz
  ext x
  exact (all x).trans ((all 0).symm.trans (map_zero _))

theorem shift (A : Space →ₗ[ℝ] ℝ) : ∃ u ≠ 0, A u = 0 := by
  have bad : ¬Function.Injective A := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp [Space] at le
  obtain ⟨x,y,h,ne⟩ := Function.not_injective_iff.mp bad
  exact ⟨x-y,sub_ne_zero.mpr ne,by rw [map_sub,h,sub_self]⟩

theorem absent (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (nz : A ≠ 0) (b : ℝ) :
    Absent p q (sheet (equation A b)) := by
  obtain ⟨u,ne,kill⟩ := shift A
  apply JointCylinder.absent hp hq net (live nz b) ne
  intro x hx t
  simp only [sheet,mem_setOf_eq,eval_eq] at hx ⊢
  rw [map_add,map_smul,kill,smul_zero,add_zero,hx]

theorem three (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (h : Charged p q tests B I U g) (nz : A ≠ 0) (b : ℝ) :
    (hits U g I {x | A x = b}).card ≤ 3 := by
  have eq : {x | A x = b} = sheet (equation A b) := by
    ext x
    simp [sheet,eval_eq,sub_eq_zero]
  rw [eq]
  have le := JointSheet.budget h (live nz b) (degree ..) (absent hp hq net nz b)
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPlane
