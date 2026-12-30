import Max.Hypotheses.PolyMax.Projective.Level.Basic

/-! # The missing row as a common value at the roots -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q : ℝ[X]}

/-- The Cauchy sum with frozen weights at a root is the combination of the
moments by the coefficients of the quotient by that root. -/
theorem frozen (monic : Q.Monic) (pos : ∀ j, 0 < Q.eval (t j)) {u : ℂ}
    (root : (Q.map Complex.ofRealHom).eval u = 0) :
    ∑ j, (↑(c j / (Q.eval (t j)) ^ α) : ℂ) * (↑(Q.eval (t j)) : ℂ) / ((t j : ℂ) - u) =
      ∑ m ∈ range Q.natDegree,
        (Q.map Complex.ofRealHom /ₘ (X - C u)).coeff m * (↑(moment t c α Q m) : ℂ) := by
  let S := Q.map Complex.ofRealHom
  let A := S /ₘ (X - C u)
  have fac : (X - C u) * A = S := mul_divByMonic_eq_iff_isRoot.mpr root
  have one : 1 ≤ Q.natDegree := by
    by_contra lt
    have eq : Q = 1 := monic.natDegree_eq_zero.mp (by omega)
    simp [eq] at root
  have dA : A.natDegree < Q.natDegree := by
    change (S /ₘ (X - C u)).natDegree < _
    rw [natDegree_divByMonic _ (monic_X_sub_C u),natDegree_X_sub_C,natDegree_map]
    omega
  have ev (j) : S.eval (t j : ℂ) = (↑(Q.eval (t j)) : ℂ) :=
    eval_map_apply (p := Q) Complex.ofRealHom (t j)
  have ne (j) : (t j : ℂ) - u ≠ 0 := by
    intro eq
    have bad : S.eval (t j : ℂ) = 0 := by rw [sub_eq_zero.mp eq]; exact root
    rw [ev] at bad
    exact (pos j).ne' (Complex.ofReal_eq_zero.mp bad)
  have value (j) : A.eval (t j : ℂ) = (↑(Q.eval (t j)) : ℂ) / ((t j : ℂ) - u) := by
    have := congrArg (eval (t j : ℂ)) fac
    rw [eval_mul,eval_sub,eval_X,eval_C,ev] at this
    rw [eq_div_iff (ne j),mul_comm]
    exact this
  calc
    _ = ∑ j, (↑(c j / (Q.eval (t j)) ^ α) : ℂ) * A.eval (t j : ℂ) :=
      sum_congr rfl fun j _ => by rw [value,mul_div_assoc]
    _ = ∑ m ∈ range Q.natDegree, A.coeff m * (↑(moment t c α Q m) : ℂ) := by
      simp_rw [eval_eq_sum_range' dA,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [moment,Complex.ofReal_sum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring

private theorem quotient {u : ℂ} (monic : Q.Monic) (size : Q.natDegree = 2*a+2)
    (root : (Q.map Complex.ofRealHom).eval u = 0) :
    (Q.map Complex.ofRealHom /ₘ (X - C u)).coeff (2*a+1) = 1 ∧
    (Q.map Complex.ofRealHom /ₘ (X - C u)).coeff (2*a) = u + (↑(Q.coeff (2*a+1)) : ℂ) := by
  let S := Q.map Complex.ofRealHom
  let A := S /ₘ (X - C u)
  have mS : S.Monic := monic.map _
  have fac : A * (X - C u) = S := by
    rw [mul_comm]
    exact mul_divByMonic_eq_iff_isRoot.mpr root
  have mA : A.Monic := (monic_X_sub_C u).of_mul_monic_right (fac ▸ mS)
  have dA : A.natDegree = 2*a+1 := by
    change (S /ₘ (X - C u)).natDegree = _
    rw [natDegree_divByMonic _ (monic_X_sub_C u),natDegree_X_sub_C,natDegree_map,size]
    rfl
  have lead : A.coeff (2*a+1) = 1 := by rw [← dA]; exact mA.coeff_natDegree
  refine ⟨lead,?_⟩
  have next := congrArg (fun p => p.coeff (2*a+1)) fac
  simp only [coeff_mul_X_sub_C] at next
  change A.coeff (2*a) - A.coeff (2*a+1) * u = (Q.map Complex.ofRealHom).coeff (2*a+1) at next
  rw [lead,one_mul,coeff_map] at next
  change A.coeff (2*a) = _
  rw [← sub_eq_iff_eq_add']
  exact next

/-- With one row short the frozen Cauchy sum takes the value of the
missing row at every complex root. -/
theorem resonance (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) {u : ℂ}
    (root : (Q.map Complex.ofRealHom).eval u = 0) :
    ∑ j, (↑(c j / (Q.eval (t j)) ^ α) : ℂ) * (↑(Q.eval (t j)) : ℂ) / ((t j : ℂ) - u) =
      (↑(top t c α a Q) : ℂ) := by
  obtain ⟨monic,size,pos,rows⟩ := h
  have size' : Q.natDegree = 2*a+2 := by omega
  rw [frozen monic (fun j => pos (t j)) root,size',sum_range_succ,
    (quotient monic size' root).1,one_mul,top_eq]
  refine add_eq_right.mpr (sum_eq_zero fun m hm => ?_)
  rw [moment,rows m (mem_range.mp hm),Complex.ofReal_zero,mul_zero]

/-- With two rows short it is affine in the root, with slope the first
missing row. -/
theorem resonance_affine (h : Q ∈ Phase.rows t c α (a+1) (2*a)) {u : ℂ}
    (root : (Q.map Complex.ofRealHom).eval u = 0) :
    ∑ j, (↑(c j / (Q.eval (t j)) ^ α) : ℂ) * (↑(Q.eval (t j)) : ℂ) / ((t j : ℂ) - u) =
      (↑(moment t c α Q (2*a+1)) : ℂ) +
        (u + (↑(Q.coeff (2*a+1)) : ℂ)) * (↑(moment t c α Q (2*a)) : ℂ) := by
  obtain ⟨monic,size,pos,rows⟩ := h
  have size' : Q.natDegree = 2*a+2 := by omega
  rw [frozen monic (fun j => pos (t j)) root,size',sum_range_succ,sum_range_succ,
    (quotient monic size' root).1,(quotient monic size' root).2,one_mul,add_assoc]
  refine (add_eq_right.mpr (sum_eq_zero fun m hm => ?_)).trans (add_comm _ _)
  rw [moment,rows m (mem_range.mp hm),Complex.ofReal_zero,mul_zero]

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
