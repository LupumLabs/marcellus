import Max.Hypotheses.PolyMax.Projective.Moments.Coordinates

/-! # Real double factors of nonnegative monic polynomials -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Boundary

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {a : ℕ} {Q : ℝ[X]} {x u : ℝ}

private theorem first (h : ∀ t, 0 ≤ Q.eval t) (hit : Q.eval u = 0) :
    ∃ R : ℝ[X], Q = (X - C u)^2 * R := by
  obtain ⟨P,hp⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot u from hit)
  have sign (v : ℝ) : 0 ≤ (v-u) * P.eval v := by simpa [hp] using h v
  have left : P.eval u ≤ 0 := by
    apply le_of_tendsto (P.continuousWithinAt (s := Iio u) (a := u)).tendsto
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact nonpos_of_mul_nonneg_right (sign v) (sub_neg.mpr hv)
  have right : 0 ≤ P.eval u := by
    apply ge_of_tendsto (P.continuousWithinAt (s := Ioi u) (a := u)).tendsto
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact nonneg_of_mul_nonneg_right (sign v) (sub_pos.mpr hv)
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (show P.IsRoot u from le_antisymm left right)
  exact ⟨R,by rw [hp,hR,sq,mul_assoc]⟩

theorem remove (monic : Q.Monic) (deg : Q.natDegree = 2*(a+1))
    (h : ∀ t, 0 ≤ Q.eval t) (hit : Q.eval u = 0) :
    ∃ R : ℝ[X], Q = (X - C u)^2 * R ∧ R.Monic ∧ R.natDegree = 2*a ∧
      ∀ t, 0 ≤ R.eval t := by
  obtain ⟨R,eq⟩ := first h hit
  have m := (monic_X_sub_C u).pow 2
  have mr : R.Monic := m.of_mul_monic_left (eq ▸ monic)
  refine ⟨R,eq,mr,?_,?_⟩
  · rw [eq,natDegree_mul m.ne_zero mr.ne_zero,natDegree_pow,natDegree_X_sub_C] at deg
    omega
  have good (v : ℝ) (ne : v ≠ u) : 0 ≤ R.eval v := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    simpa [eq] using h v
  intro v
  by_cases ne : v = u
  · subst v
    apply ge_of_tendsto (R.continuousWithinAt (s := Ioi u) (a := u)).tendsto
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact good _ (ne_of_gt hv)
  exact good v ne

private theorem attach {R : ℝ[X]} {y : Fin a → ℂ}
    (eq : Q = (X-C u)^2 * R)
    (fac : R.map Complex.ofRealHom = reconstruct x y) :
    Q.map Complex.ofRealHom = reconstruct x (Fin.cons (↑((x-u)⁻¹) : ℂ) y) := by
  have vr : root x (↑((x-u)⁻¹) : ℂ) = (u : ℂ) := by
    simp [root]
  rw [eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,fac]
  unfold reconstruct
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,vr,Complex.conj_ofReal,sq]
  rfl

/-- Pair real roots too, with half their multiplicity in the slot list. -/
theorem coordinates_closed (monic : Q.Monic) (deg : Q.natDegree = 2*a)
    (h : ∀ t, 0 ≤ Q.eval t) (pos : 0 < Q.eval x) :
    ∃ y : Fin a → ℂ, Q.map Complex.ofRealHom = reconstruct x y := by
  induction a generalizing Q with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 from deg)
    have one := monic.coeff_natDegree
    rw [deg,Nat.mul_zero] at one
    exact ⟨Fin.elim0,by rw [eq,one,map_one]; simp [reconstruct]⟩
  | succ a ih =>
    by_cases hp : ∀ t, 0 < Q.eval t
    · obtain ⟨y,_,fac,_⟩ := coordinates x monic deg hp
      exact ⟨y,fac⟩
    push Not at hp
    obtain ⟨v,hv⟩ := hp
    have hit := le_antisymm hv (h v)
    obtain ⟨R,eq,mr,size,good⟩ := remove monic deg h hit
    rw [eq,eval_mul] at pos
    obtain ⟨y,fac⟩ := ih mr size good (lt_of_le_of_ne (good x) (fun e => by
      rw [← e,mul_zero] at pos; exact lt_irrefl _ pos))
    exact ⟨_,attach eq fac⟩

theorem coordinates_marked (monic : Q.Monic) (deg : Q.natDegree = 2*(a+1))
    (h : ∀ t, 0 ≤ Q.eval t) (pos : 0 < Q.eval x) (hit : Q.eval u = 0) :
    ∃ y : Fin (a+1) → ℂ, Q.map Complex.ofRealHom = reconstruct x y ∧
      conj (y 0) = y 0 ∧ root x (y 0) = (u : ℂ) := by
  obtain ⟨R,eq,mr,size,good⟩ := remove monic deg h hit
  rw [eq,eval_mul] at pos
  obtain ⟨y,fac⟩ := coordinates_closed mr size good (lt_of_le_of_ne (good x) (fun e => by
    rw [← e,mul_zero] at pos; exact lt_irrefl _ pos))
  exact ⟨_,attach eq fac,by simp,by simp [root]⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments.Boundary
