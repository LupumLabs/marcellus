import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormComplex

/-! # Reducing a repeated complex factor to homogeneous real factors

Complexification preserves squarefreeness. A real form with a repeated
complex factor therefore has a repeated real factor. Taking highest
components gives a real homogeneous repeated factor and a homogeneous
quotient of the required degrees.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormTop

open MvPolynomial BranchFormGaussian BranchFormComplex Finset

set_option autoImplicit false
noncomputable section

variable {σ : Type} {d : ℕ} {P : Poly σ}

def top (P : Poly σ) := homogeneousComponent P.totalDegree P

theorem degree (P : Poly σ) : (top P).IsHomogeneous P.totalDegree :=
  homogeneousComponent_isHomogeneous _ _

theorem self (h : P.IsHomogeneous d) (nz : P ≠ 0) : top P = P := by
  rw [top,h.totalDegree nz,homogeneousComponent_of_mem h,if_pos rfl]

private theorem piece (P Q : Poly σ) (i j : ℕ) :
    homogeneousComponent (P.totalDegree + Q.totalDegree)
      (homogeneousComponent i P * homogeneousComponent j Q) =
      if P.totalDegree + Q.totalDegree = i+j
      then homogeneousComponent i P * homogeneousComponent j Q else 0 :=
  homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul
    (homogeneousComponent_isHomogeneous _ _))

theorem mul {P Q : Poly σ} (p : P ≠ 0) (q : Q ≠ 0) : top (P*Q) = top P * top Q := by
  let d := P.totalDegree
  let e := Q.totalDegree
  have pd : P = ∑ i ∈ range (d+1), homogeneousComponent i P :=
    (sum_homogeneousComponent P).symm
  have qe : Q = ∑ j ∈ range (e+1), homogeneousComponent j Q :=
    (sum_homogeneousComponent Q).symm
  rw [top,totalDegree_mul_of_isDomain p q]
  conv_lhs =>
    arg 2
    rw [pd,qe,sum_mul_sum]
  simp only [map_sum,piece]
  have a : d ∈ range (d+1) := mem_range.mpr (by omega)
  have b : e ∈ range (e+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem _ a,sum_eq_single_of_mem _ b]
  · exact if_pos rfl
  · intro j hj ne
    have := mem_range.mp hj
    exact if_neg (show d+e ≠ d+j by omega)
  intro i hi ne
  refine sum_eq_zero fun j hj => ?_
  have := mem_range.mp hj
  have := mem_range.mp hi
  exact if_neg (show d+e ≠ i+j by omega)

variable [Fintype σ]

theorem repeated (h : P.IsHomogeneous d) (nz : P ≠ 0) (bad : ¬ Squarefree (widen P)) :
    ∃ (R Q : Poly σ) (r s : ℕ), R.IsHomogeneous r ∧ Q.IsHomogeneous s ∧
      0 < r ∧ 2*r+s = d ∧ R^2*Q = P := by
  have no : ¬ Squarefree P := fun u => bad (extension u)
  unfold Squarefree at no
  push Not at no
  obtain ⟨R,⟨Q,eq⟩,nonunit⟩ := no
  have r : R ≠ 0 := fun z => nz (by rw [eq,z,zero_mul,zero_mul])
  have q : Q ≠ 0 := fun z => nz (by rw [eq,z,mul_zero])
  have deg := h.totalDegree nz
  rw [eq,totalDegree_mul_of_isDomain (mul_ne_zero r r) q,
    totalDegree_mul_of_isDomain r r] at deg
  refine ⟨top R,top Q,_,_,degree R,degree Q,?_,by omega,?_⟩
  · by_contra! tiny
    have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero tiny)
    have ne : coeff 0 R ≠ 0 := fun e => r (c.trans (by rw [e,map_zero]))
    exact nonunit (c.symm ▸ (isUnit_iff_ne_zero.mpr ne).map C)
  rw [sq,← mul r r,← mul (mul_ne_zero r r) q,← eq,self h nz]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormTop
