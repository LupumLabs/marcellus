import Navier.Semantics.PlaneElimination.Degree

/-! # Weighted degrees of Sylvester cofactors

Deleting row zero and a column from the Sylvester matrix leaves the degree budget for the
corresponding coefficient of the adjugate cofactor. Mathlib orders the columns for the
multiplier of `q` first and those for the multiplier of `p` second.
-/

open Polynomial Finset
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

variable {R : Type*} [CommRing R]

/-- A nonzero entry of the adjugate satisfies the determinant bound with the deleted row and
column weights omitted. -/
theorem natDegree_adjugate_add_le {k : ℕ} (M : Matrix (Fin k) (Fin k) R[X])
    (r c : Fin k → ℕ) (h : ∀ i j, M i j ≠ 0 → (M i j).natDegree + r i ≤ c j)
    (i j : Fin k) (hne : M.adjugate i j ≠ 0) :
    (M.adjugate i j).natDegree + (∑ l, r l) + c i ≤ (∑ l, c l) + r j := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at hne ⊢
    have hdet : (M.submatrix j.succAbove i.succAbove).det ≠ 0 := fun h0 =>
      hne (by rw [h0, mul_zero])
    have hminor := natDegree_det_add_le (M.submatrix j.succAbove i.succAbove)
      (fun a => r (j.succAbove a)) (fun b => c (i.succAbove b))
      (fun a b => h (j.succAbove a) (i.succAbove b)) hdet
    rw [Fin.sum_univ_succAbove r j, Fin.sum_univ_succAbove c i]
    rcases neg_one_pow_eq_or R[X] ((j : ℕ) + i) with hs | hs <;>
      simp only [hs, one_mul, neg_one_mul, natDegree_neg] <;> omega

/-- The total-degree bound of the input polynomial in a Sylvester column, plus its shift. -/
def sylvesterColumnWeight (m n d e : ℕ) (j : Fin (m + n)) : ℕ :=
  j.addCases (fun i => e + (i : ℕ)) (fun i => d + (i : ℕ))

/-- The first adjugate column gives the minors with row zero removed. Its nonzero entries
have the resultant degree budget reduced by the weight of the removed Sylvester column. -/
theorem natDegree_sylvester_adjugate_add_le {p q : R[X][Y]} {d e m n : ℕ}
    (hp : TotalDegLE p d) (hq : TotalDegLE q e) (hpos : 0 < m + n) (j : Fin (m + n))
    (hne : (sylvester p q m n).adjugate j ⟨0, hpos⟩ ≠ 0) :
    ((sylvester p q m n).adjugate j ⟨0, hpos⟩).natDegree + sylvesterColumnWeight m n d e j
      + m * n ≤ m * e + n * d := by
  have h := natDegree_adjugate_add_le (sylvester p q m n) (fun i => (i : ℕ))
    (sylvesterColumnWeight m n d e) ?_ j ⟨0, hpos⟩ hne
  · have hc : ∑ j, sylvesterColumnWeight m n d e j =
        m * e + ∑ i ∈ range m, i + (n * d + ∑ i ∈ range n, i) := by
      rw [Fin.sum_univ_add]
      simp only [sylvesterColumnWeight, Fin.addCases_left, Fin.addCases_right, sum_add_distrib,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_fin_val]
    rw [hc, sum_fin_val, sum_range_add_id] at h
    simp only [add_zero] at h
    omega
  · intro i j
    induction j using Fin.addCases with
    | left t =>
      simp only [sylvester, Matrix.of_apply, sylvesterColumnWeight, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hi
      · intro ht
        have := hq _ ht
        omega
      · exact fun ht => (ht rfl).elim
    | right t =>
      simp only [sylvester, Matrix.of_apply, sylvesterColumnWeight, Fin.addCases_right, Set.mem_Icc]
      split_ifs with hi
      · intro ht
        have := hp _ ht
        omega
      · exact fun ht => (ht rfl).elim

/-- The two multiplier polynomials in the first adjugate column, ordered as in
`p * a + q * b`. The input basis vector at zero represents the constant polynomial one. -/
noncomputable def sylvesterCofactors (p q : R[X][Y]) (m n : ℕ) (hpos : 0 < m + n) :
    R[X][Y] × R[X][Y] :=
  let v := adjSylvester p q (degreeLT.basis R[X] (m + n) ⟨0, hpos⟩)
  (v.2.1, v.1.1)

private theorem repr_adjSylvester_basis (p q : R[X][Y]) {m n : ℕ} (z j : Fin (m + n)) :
    (degreeLT.basisProd R[X] m n).repr (adjSylvester p q (degreeLT.basis R[X] (m + n) z)) j =
      (sylvester p q m n).adjugate j z := by
  have hm : (adjSylvester p q).toMatrix (degreeLT.basis R[X] (m + n))
      (degreeLT.basisProd R[X] m n) = (sylvester p q m n).adjugate :=
    LinearMap.toMatrix_toLin _ _ _
  rw [← LinearMap.toMatrix_apply, hm]

/-- The multiplier of `p` occupies the last `n` entries of the first adjugate column. -/
theorem sylvesterCofactors_fst_coeff (p q : R[X][Y]) {m n : ℕ} (hpos : 0 < m + n) (i : Fin n) :
    (sylvesterCofactors p q m n hpos).1.coeff i =
      (sylvester p q m n).adjugate (i.natAdd m) ⟨0, hpos⟩ := by
  simpa only [sylvesterCofactors, degreeLT.basisProd, Module.Basis.repr_reindex_apply,
    finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_repr_inr, degreeLT.basis_repr] using
    repr_adjSylvester_basis p q ⟨0, hpos⟩ (i.natAdd m)

/-- The multiplier of `q` occupies the first `m` entries of the first adjugate column. -/
theorem sylvesterCofactors_snd_coeff (p q : R[X][Y]) {m n : ℕ} (hpos : 0 < m + n) (i : Fin m) :
    (sylvesterCofactors p q m n hpos).2.coeff i =
      (sylvester p q m n).adjugate (i.castAdd n) ⟨0, hpos⟩ := by
  simpa only [sylvesterCofactors, degreeLT.basisProd, Module.Basis.repr_reindex_apply,
    finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_repr_inl, degreeLT.basis_repr] using
    repr_adjSylvester_basis p q ⟨0, hpos⟩ (i.castAdd n)

/-- These cofactors give the polynomial identity even when the resultant vanishes.
The strict outer degree bounds allow either formal degree to be zero. The inequalities
retain the column weights on the left so that a negative residual degree budget forces
the coefficient to vanish. -/
theorem sylvesterCofactors_spec {p q : R[X][Y]} {d e m n : ℕ}
    (hp : TotalDegLE p d) (hq : TotalDegLE q e) (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hpos : 0 < m + n) :
    let (a, b) := sylvesterCofactors p q m n hpos
    p * a + q * b = C (resultant p q m n) ∧ a.degree < (n : WithBot ℕ) ∧
      b.degree < (m : WithBot ℕ) ∧
      (∀ i, a.coeff i ≠ 0 → (a.coeff i).natDegree + (d + i) + m * n ≤ m * e + n * d) ∧
      (∀ j, b.coeff j ≠ 0 → (b.coeff j).natDegree + (e + j) + m * n ≤ m * e + n * d) := by
  let z : Fin (m + n) := ⟨0, hpos⟩
  let u := degreeLT.basis R[X] (m + n) z
  let v := adjSylvester p q u
  have ha : v.2.1.degree < (n : WithBot ℕ) := mem_degreeLT.mp v.2.property
  have hb : v.1.1.degree < (m : WithBot ℕ) := mem_degreeLT.mp v.1.property
  refine ⟨?_, ha, hb, ?_, ?_⟩
  · have h := congrArg Subtype.val (LinearMap.congr_fun
      (sylveserMap_comp_adjSylvester p q hm hn) u)
    simpa [sylvesterCofactors, u, z, Algebra.smul_def] using h
  · intro i hi
    let t : Fin n := ⟨i, Nat.cast_lt.mp ((le_degree_of_ne_zero hi).trans_lt ha)⟩
    have hcoeff : v.2.1.coeff i = (sylvester p q m n).adjugate (t.natAdd m) z :=
      sylvesterCofactors_fst_coeff p q hpos t
    change v.2.1.coeff i ≠ 0 at hi
    have h := natDegree_sylvester_adjugate_add_le hp hq hpos (t.natAdd m) (hcoeff ▸ hi)
    change (v.2.1.coeff i).natDegree + (d + i) + m * n ≤ _
    rw [hcoeff]
    simpa only [sylvesterColumnWeight, Fin.addCases_right] using h
  · intro i hi
    let t : Fin m := ⟨i, Nat.cast_lt.mp ((le_degree_of_ne_zero hi).trans_lt hb)⟩
    have hcoeff : v.1.1.coeff i = (sylvester p q m n).adjugate (t.castAdd n) z :=
      sylvesterCofactors_snd_coeff p q hpos t
    change v.1.1.coeff i ≠ 0 at hi
    have h := natDegree_sylvester_adjugate_add_le hp hq hpos (t.castAdd n) (hcoeff ▸ hi)
    change (v.1.1.coeff i).natDegree + (e + i) + m * n ≤ _
    rw [hcoeff]
    simpa only [sylvesterColumnWeight, Fin.addCases_left] using h

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.natDegree_adjugate_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.natDegree_adjugate_add_le

/-- info: 'Navier.Semantics.PlaneElimination.sylvesterCofactors_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.sylvesterCofactors_spec
