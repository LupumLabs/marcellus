import Max.Hypotheses.PolyMax.Offplane.Lone.Form

/-! # The Hessian on the plane of coplanar charges

Sites of space lie in a plane ⟪v, x⟫ = b, with v a unit vector, and x
is a point of the plane that is not a site. Write wⱼ for the weights at
x, W for their sum and γᵢⱼ for the angle at x between sites i and j.

`Offplane.fold` is 9 Σ wᵢ wⱼ sin² γᵢⱼ over the pairs i < j, minus 2 W².
It is written as a sum over all ordered pairs with the factor 9/2.

The second derivative of the potential at x is negative on every nonzero
direction of the plane exactly when W < 0 and the fold is positive
(`Offplane.crest_iff`). The point need not be an equilibrium. In an
orthonormal frame of the plane the second derivative is a quadratic
form in two variables, of trace W and determinant the fold; the
determinant is computed by the identity of Lagrange for two sums of
squares.

`Offplane.frame` gives the frame: two orthonormal vectors orthogonal to
v in which every vector orthogonal to v is expanded.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- Nine times the sum over the pairs of sites of the product of the two weights at x and
the squared sine of the angle at x between the two sites, minus twice the square of the sum
of the weights. The sum runs over ordered pairs, with the factor 9/2. -/
def fold (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  9 / 2 * ∑ i, ∑ j, weight p q x i * weight p q x j *
    (1 - ⟪x - p i, x - p j⟫ ^ 2 / (dist x (p i) ^ 2 * dist x (p j) ^ 2)) -
      2 * (∑ j, weight p q x j) ^ 2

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

/-- A quadratic form in two variables is negative off zero exactly when its trace is
negative and its determinant positive. -/
private theorem definite {P R T : ℝ} :
    (∀ a c : ℝ, a ≠ 0 ∨ c ≠ 0 → P * a ^ 2 + 2 * R * (a * c) + T * c ^ 2 < 0) ↔
      P + T < 0 ∧ 0 < P * T - R ^ 2 := by
  constructor
  · intro h
    have hP : P < 0 := by simpa using h 1 0 (Or.inl one_ne_zero)
    have hT : T < 0 := by simpa using h 0 1 (Or.inr one_ne_zero)
    have hd := h (-R) P (Or.inr hP.ne)
    have e : P * (-R) ^ 2 + 2 * R * (-R * P) + T * P ^ 2 = P * (P * T - R ^ 2) := by ring
    rw [e] at hd
    exact ⟨by linarith,pos_of_mul_neg_right hd hP.le⟩
  · rintro ⟨tr,det⟩ a c ne
    have hP : P < 0 := by
      by_contra h
      rw [not_lt] at h
      have hT : T ≤ 0 := by linarith
      nlinarith [sq_nonneg R,mul_nonpos_of_nonneg_of_nonpos h hT]
    have key : P * (P * a ^ 2 + 2 * R * (a * c) + T * c ^ 2) =
        (P * a + R * c) ^ 2 + (P * T - R ^ 2) * c ^ 2 := by ring
    have pos : 0 < (P * a + R * c) ^ 2 + (P * T - R ^ 2) * c ^ 2 := by
      by_cases hc : c = 0
      · have ha : a ≠ 0 := ne.resolve_right (not_not.mpr hc)
        have e : (P * a + R * c) ^ 2 + (P * T - R ^ 2) * c ^ 2 = (P * a) ^ 2 := by
          rw [hc]
          ring
        rw [e]
        exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (mul_ne_zero hP.ne ha)).symm
      · have second : 0 < (P * T - R ^ 2) * c ^ 2 :=
          mul_pos det (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hc).symm)
        linarith [sq_nonneg (P * a + R * c)]
    rw [← key] at pos
    exact neg_of_mul_pos_right pos hP.le

/-- The inner product with a combination of two vectors. -/
private theorem pair {e₁ e₂ y z : Space} {α β : ℝ} (hy : y = α • e₁ + β • e₂) :
    ⟪y, z⟫ = α * ⟪z, e₁⟫ + β * ⟪z, e₂⟫ := by
  rw [hy,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm z e₁,
    real_inner_comm z e₂]

/-- A unit vector v of space has two orthonormal vectors orthogonal to it in which every
vector orthogonal to v is expanded. -/
theorem frame (hv : ‖v‖ = 1) : ∃ e₁ e₂ : Space, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
    ⟪v, e₁⟫ = 0 ∧ ⟪v, e₂⟫ = 0 ∧
      ∀ z : Space, ⟪v, z⟫ = 0 → z = ⟪z, e₁⟫ • e₁ + ⟪z, e₂⟫ • e₂ := by
  have v0 : v ≠ 0 := fun h => by
    rw [h,norm_zero] at hv
    exact zero_ne_one hv
  haveI : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 v0
  have perp (i : Fin 2) : ⟪v, (B i : Space)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B i).2
  refine ⟨B 0,B 1,?_,?_,?_,perp 0,perp 1,fun z hz => ?_⟩
  · exact (Submodule.coe_norm (B 0)).symm.trans (B.orthonormal.1 0)
  · exact (Submodule.coe_norm (B 1)).symm.trans (B.orthonormal.1 1)
  · exact (Submodule.coe_inner _ (B 0) (B 1)).symm.trans
      (B.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide))
  · have mem : z ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz
    have sum := congrArg Subtype.val (B.sum_repr' ⟨z,mem⟩)
    rw [Fin.sum_univ_two] at sum
    simp only [Submodule.coe_add,Submodule.coe_smul,Submodule.coe_inner] at sum
    rw [real_inner_comm (B 0 : Space) z,real_inner_comm (B 1 : Space) z]
    exact sum.symm

/-- At a point x of a plane through all the sites that is not a site, the second derivative
of the potential is negative on every nonzero direction of the plane exactly when the
weights at x have negative sum and the fold at x is positive. -/
theorem crest_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (on : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) :
    (∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0) ↔
        ∑ j, weight p q x j < 0 ∧ 0 < fold p q x := by
  obtain ⟨e₁,e₂,n₁,n₂,orth,v₁,v₂,span⟩ := frame hv
  have r (j : Fin n) : 0 < dist x (p j) := dist_pos.mpr (away j)
  have flat (j : Fin n) : ⟪v, x - p j⟫ = 0 := by rw [inner_sub_right,on,level,sub_self]
  obtain ⟨A,hA⟩ : ∃ A : Fin n → ℝ, ∀ j, A j = ⟪x - p j, e₁⟫ := ⟨_,fun _ => rfl⟩
  obtain ⟨B,hB⟩ : ∃ B : Fin n → ℝ, ∀ j, B j = ⟪x - p j, e₂⟫ := ⟨_,fun _ => rfl⟩
  obtain ⟨k,hk⟩ : ∃ k : Fin n → ℝ, ∀ j, k j = q j / dist x (p j) ^ 5 := ⟨_,fun _ => rfl⟩
  have sq (j : Fin n) : dist x (p j) ^ 2 = A j ^ 2 + B j ^ 2 := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,pair (span _ (flat j)),hA,hB]
    ring
  have cross (i j : Fin n) : ⟪x - p i, x - p j⟫ = A i * A j + B i * B j := by
    rw [pair (span _ (flat i)),hA,hA,hB,hB]
  have wk (j : Fin n) : weight p q x j = k j * (A j ^ 2 + B j ^ 2) := by
    have := (r j).ne'
    rw [hk,← sq,weight]
    field_simp
  have mass : ∑ j, weight p q x j = ∑ j, k j * A j ^ 2 + ∑ j, k j * B j ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [wk j]; ring
  have form (u : Space) (hu : ⟪v, u⟫ = 0) :
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] =
        (3 * ∑ j, k j * A j ^ 2 - ∑ j, weight p q x j) * ⟪u, e₁⟫ ^ 2 +
          2 * (3 * ∑ j, k j * (A j * B j)) * (⟪u, e₁⟫ * ⟪u, e₂⟫) +
            (3 * ∑ j, k j * B j ^ 2 - ∑ j, weight p q x j) * ⟪u, e₂⟫ ^ 2 := by
    have nu : ‖u‖ ^ 2 = ⟪u, e₁⟫ ^ 2 + ⟪u, e₂⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,pair (span u hu)]
      ring
    have each (j : Fin n) (_ : j ∈ univ) : q j / dist x (p j) ^ 5 * ⟪x - p j, u⟫ ^ 2 =
        ⟪u, e₁⟫ ^ 2 * (k j * A j ^ 2) + 2 * (⟪u, e₁⟫ * ⟪u, e₂⟫) * (k j * (A j * B j)) +
          ⟪u, e₂⟫ ^ 2 * (k j * B j ^ 2) := by
      rw [pair (span _ (flat j)),hk,hA,hB]
      ring
    rw [hessian_self away,sum_congr rfl each,sum_add_distrib,sum_add_distrib,← mul_sum,
      ← mul_sum,← mul_sum,nu]
    ring
  have tr : 3 * ∑ j, k j * A j ^ 2 - ∑ j, weight p q x j +
      (3 * ∑ j, k j * B j ^ 2 - ∑ j, weight p q x j) = ∑ j, weight p q x j := by
    rw [mass]
    ring
  have term (i j : Fin n) : weight p q x i * weight p q x j *
      (1 - ⟪x - p i, x - p j⟫ ^ 2 / (dist x (p i) ^ 2 * dist x (p j) ^ 2)) =
        k i * k j * (A i * B j - A j * B i) ^ 2 := by
    have hi : A i ^ 2 + B i ^ 2 ≠ 0 := by
      rw [← sq]
      exact (pow_pos (r i) 2).ne'
    have hj : A j ^ 2 + B j ^ 2 ≠ 0 := by
      rw [← sq]
      exact (pow_pos (r j) 2).ne'
    rw [cross,sq,sq,wk,wk]
    field_simp
    ring
  have det : (3 * ∑ j, k j * A j ^ 2 - ∑ j, weight p q x j) *
      (3 * ∑ j, k j * B j ^ 2 - ∑ j, weight p q x j) -
        (3 * ∑ j, k j * (A j * B j)) ^ 2 = fold p q x := by
    have lag := binet k A B
    have all : ∑ i, ∑ j, weight p q x i * weight p q x j *
        (1 - ⟪x - p i, x - p j⟫ ^ 2 / (dist x (p i) ^ 2 * dist x (p j) ^ 2)) =
          ∑ i, ∑ j, k i * k j * (A i * B j - A j * B i) ^ 2 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => term i j
    rw [fold,all,mass]
    linear_combination 9 * lag
  constructor
  · intro h
    have neg := definite.mp fun a c ne => by
      have ua : ⟪a • e₁ + c • e₂, e₁⟫ = a := by
        rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
          real_inner_self_eq_norm_sq,n₁,real_inner_comm e₁ e₂,orth]
        ring
      have uc : ⟪a • e₁ + c • e₂, e₂⟫ = c := by
        rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
          real_inner_self_eq_norm_sq,n₂,orth]
        ring
      have perp : ⟪v, a • e₁ + c • e₂⟫ = 0 := by
        rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,v₁,v₂]
        ring
      have ne0 : a • e₁ + c • e₂ ≠ 0 := fun zero => by
        rw [zero,inner_zero_left] at ua uc
        rcases ne with h | h
        · exact h ua.symm
        · exact h uc.symm
      have value := h _ perp ne0
      rwa [form _ perp,ua,uc] at value
    rwa [tr,det] at neg
  · rintro ⟨m,f⟩ u hu ne
    rw [form u hu]
    refine definite.mpr ⟨by rw [tr]; exact m,by rw [det]; exact f⟩ _ _ ?_
    by_contra both
    rw [not_or,not_not,not_not] at both
    refine ne ?_
    rw [span u hu,both.1,both.2,zero_smul,zero_smul,add_zero]

end
end Max.Hypotheses.PolyMax.Offplane
