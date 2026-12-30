import Max.Hypotheses.PolyMax.Offplane.Hessian

/-! # The determinant of the derivative of the field on the plane of coplanar charges

Sites of space lie in a plane ⟪v, x⟫ = b, with v a unit vector, and x is a point of the
plane that is not a site. Write W for the sum of the weights at x.

The derivative of the field at x maps v to W v and the plane orthogonal to v into itself. In
an orthonormal frame of the plane it acts by a symmetric matrix of order two whose determinant
is the fold at x, by the identity of Lagrange as in `Offplane.crest_iff`. Hence the
determinant of the derivative is W times the fold (`Offplane.det_field`).
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- The identity of Lagrange for weighted sums of squares. -/
private theorem binet (k A B : Fin n → ℝ) :
    (∑ j, k j * A j ^ 2) * (∑ j, k j * B j ^ 2) - (∑ j, k j * (A j * B j)) ^ 2 =
      1 / 2 * ∑ i, ∑ j, k i * k j * (A i * B j - A j * B i) ^ 2 := by
  have swap : ∑ i, ∑ j, k i * k j * (A j ^ 2 * B i ^ 2) =
      ∑ i, ∑ j, k i * k j * (A i ^ 2 * B j ^ 2) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have expand : ∑ i, ∑ j, k i * k j * (A i * B j - A j * B i) ^ 2 =
      ∑ i, ∑ j, k i * k j * (A i ^ 2 * B j ^ 2) +
        ∑ i, ∑ j, k i * k j * (A j ^ 2 * B i ^ 2) -
          2 * ∑ i, ∑ j, k i * k j * (A i * B i * (A j * B j)) := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have first : (∑ j, k j * A j ^ 2) * (∑ j, k j * B j ^ 2) =
      ∑ i, ∑ j, k i * k j * (A i ^ 2 * B j ^ 2) := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have second : (∑ j, k j * (A j * B j)) ^ 2 =
      ∑ i, ∑ j, k i * k j * (A i * B i * (A j * B j)) := by
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [first,second,expand,swap]
  ring

/-- The inner product with a combination of two vectors. -/
private theorem pair {e₁ e₂ y z : Space} {α β : ℝ} (hy : y = α • e₁ + β • e₂) :
    ⟪y, z⟫ = α * ⟪z, e₁⟫ + β * ⟪z, e₂⟫ := by
  rw [hy,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm z e₁,
    real_inner_comm z e₂]

/-- At a point x of a plane through all the sites that is not a site, the determinant of the
derivative of the field is the sum of the weights at x times the fold at x. -/
theorem det_field (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (on : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) :
    (fderiv ℝ (field p q) x).det = (∑ j, weight p q x j) * fold p q x := by
  obtain ⟨e₁,e₂,n₁,n₂,orth,v₁,v₂,span⟩ := frame hv
  have r (j : Fin n) : 0 < dist x (p j) := dist_pos.mpr (away j)
  have flat (j : Fin n) : ⟪v, x - p j⟫ = 0 := by rw [inner_sub_right,on,level,sub_self]
  obtain ⟨A,hA⟩ : ∃ A : Fin n → ℝ, ∀ j, A j = ⟪x - p j, e₁⟫ := ⟨_,fun _ => rfl⟩
  obtain ⟨B,hB⟩ : ∃ B : Fin n → ℝ, ∀ j, B j = ⟪x - p j, e₂⟫ := ⟨_,fun _ => rfl⟩
  obtain ⟨k,hk⟩ : ∃ k : Fin n → ℝ, ∀ j, k j = q j / dist x (p j) ^ 5 := ⟨_,fun _ => rfl⟩
  obtain ⟨W,hW⟩ : ∃ W : ℝ, W = ∑ j, weight p q x j := ⟨_,rfl⟩
  obtain ⟨P,hP⟩ : ∃ P : ℝ, P = ∑ j, k j * A j ^ 2 := ⟨_,rfl⟩
  obtain ⟨R,hR⟩ : ∃ R : ℝ, R = ∑ j, k j * (A j * B j) := ⟨_,rfl⟩
  obtain ⟨T,hT⟩ : ∃ T : ℝ, T = ∑ j, k j * B j ^ 2 := ⟨_,rfl⟩
  have split (j : Fin n) : x - p j = A j • e₁ + B j • e₂ := by
    rw [hA,hB]
    exact span _ (flat j)
  have rad (j : Fin n) : dist x (p j) ^ 2 = A j ^ 2 + B j ^ 2 := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,pair (split j),hA,hB]
    ring
  have cross (i j : Fin n) : ⟪x - p i, x - p j⟫ = A i * A j + B i * B j := by
    rw [pair (split i),hA,hA,hB,hB]
  have wk (j : Fin n) : weight p q x j = k j * (A j ^ 2 + B j ^ 2) := by
    have := (r j).ne'
    rw [hk,← rad,weight]
    field_simp
  have mass : W = P + T := by
    rw [hW,hP,hT,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [wk j]; ring
  have term (i j : Fin n) : weight p q x i * weight p q x j *
      (1 - ⟪x - p i, x - p j⟫ ^ 2 / (dist x (p i) ^ 2 * dist x (p j) ^ 2)) =
        k i * k j * (A i * B j - A j * B i) ^ 2 := by
    have hi : A i ^ 2 + B i ^ 2 ≠ 0 := by
      rw [← rad]
      exact (pow_pos (r i) 2).ne'
    have hj : A j ^ 2 + B j ^ 2 ≠ 0 := by
      rw [← rad]
      exact (pow_pos (r j) 2).ne'
    rw [cross,rad,rad,wk,wk]
    field_simp
    ring
  have det : (3 * P - W) * (3 * T - W) - (3 * R) ^ 2 = fold p q x := by
    have lag := binet k A B
    have all : ∑ i, ∑ j, weight p q x i * weight p q x j *
        (1 - ⟪x - p i, x - p j⟫ ^ 2 / (dist x (p i) ^ 2 * dist x (p j) ^ 2)) =
          ∑ i, ∑ j, k i * k j * (A i * B j - A j * B i) ^ 2 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => term i j
    rw [← hP,← hR,← hT] at lag
    rw [fold,all,← hW,mass]
    linear_combination 9 * lag
  have expand (c : Fin n → ℝ) : ∑ j, c j • (x - p j) =
      (∑ j, c j * A j) • e₁ + (∑ j, c j * B j) • e₂ := by
    rw [sum_smul,sum_smul,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [split j,smul_add,smul_smul,smul_smul]
  have image (a : Space) : fderiv ℝ (field p q) x a = W • a -
      (3 * (P * ⟪a, e₁⟫ + R * ⟪a, e₂⟫)) • e₁ - (3 * (R * ⟪a, e₁⟫ + T * ⟪a, e₂⟫)) • e₂ := by
    have s₁ : ∑ j, 3 * q j / dist x (p j) ^ 5 * ⟪x - p j, a⟫ * A j =
        3 * (P * ⟪a, e₁⟫ + R * ⟪a, e₂⟫) := by
      rw [hP,hR,sum_mul,sum_mul,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun j _ => by rw [pair (split j),hk]; ring
    have s₂ : ∑ j, 3 * q j / dist x (p j) ^ 5 * ⟪x - p j, a⟫ * B j =
        3 * (R * ⟪a, e₁⟫ + T * ⟪a, e₂⟫) := by
      rw [hR,hT,sum_mul,sum_mul,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun j _ => by rw [pair (split j),hk]; ring
    rw [fderiv_field away,jacobian_apply,sum_sub_distrib,← sum_smul,expand,sub_sub,s₁,s₂,hW]
    rfl
  have hon : Orthonormal ℝ ![e₁, e₂, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [n₁,n₂,hv,orth,v₁,v₂,real_inner_comm e₁ e₂,
        real_inner_comm v e₁,real_inner_comm v e₂]
  let bs := basisOfOrthonormalOfCardEqFinrank hon
    (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have eq : (fderiv ℝ (field p q) x : Space →ₗ[ℝ] Space) = Matrix.toLin bs bs
      !![W - 3 * P, -(3 * R), 0; -(3 * R), W - 3 * T, 0; 0, 0, W] := by
    refine bs.ext fun j => ?_
    rw [Matrix.toLin_self,Fin.sum_univ_three]
    fin_cases j <;> simp [bs,image,n₁,n₂,orth,real_inner_comm e₁ e₂,v₁,v₂] <;> module
  rw [← hW,ContinuousLinearMap.det,eq,LinearMap.det_toLin,Matrix.det_fin_three]
  simp only [Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Matrix.cons_val_fin_one]
  linear_combination W * det

end
end Max.Hypotheses.PolyMax.Offplane
