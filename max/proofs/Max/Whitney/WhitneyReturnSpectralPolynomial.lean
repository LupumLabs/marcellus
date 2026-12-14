import Max.Whitney.WhitneyReturnSpectralTail
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith

/-! # Spectral projectors from an annihilating excursion polynomial

Evaluating the scalar Lagrange basis at an excursion constructs the projectors
in its own algebra. The polynomial only has to annihilate the excursion, so the
construction allows eigenspaces of any multiplicity, including zero.
-/

namespace Max.WhitneyReturnSpectralPolynomial

open Polynomial
open WhitneyReturnSpectralTail (excursion)

set_option autoImplicit false
noncomputable section

section Interpolation

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Fintype I]

/-- The projector for node `v i` is the polynomial
`∏ j ≠ i, (X - v j) / (v i - v j)` evaluated at `U`. -/
def lagrangeProjector [DecidableEq I] (U : A) (v : I → K) (i : I) : A :=
  aeval U (Lagrange.basis Finset.univ v i)

/-- An ordered product in the original algebra computes the projector
directly. Each factor uses only the excursion, a scalar, and the identity. -/
theorem lagrangeProjector_eq_product {n : ℕ} (U : A) (v : Fin n → K) (i : Fin n) :
    lagrangeProjector U v i =
      (List.ofFn fun j : Fin n => if j = i then 1 else (v i - v j)⁻¹ • (U - v j • 1)).prod := by
  let f : Fin n → K[X] := fun j => if j = i then 1 else Lagrange.basisDivisor (v i) (v j)
  have prodF : (List.ofFn f).prod = Lagrange.basis Finset.univ v i := by
    rw [Fin.prod_ofFn]
    simpa [f, Lagrange.basis, ite_not] using
      (Finset.prod_ite_mem_eq (Finset.univ.erase i) (fun j => Lagrange.basisDivisor (v i) (v j)))
  unfold lagrangeProjector
  rw [← prodF, map_list_prod, List.map_ofFn]
  congr 2
  funext j
  by_cases hj : j = i
  · simp [f, hj]
  · simp [f, hj, Lagrange.basisDivisor, Algebra.smul_def]

private theorem basis_at [DecidableEq I] {v : I → K} (hv : Function.Injective v) (i k : I) :
    (Lagrange.basis Finset.univ v i).eval (v k) = if i = k then 1 else 0 := by
  split_ifs with h
  · subst k
    exact Lagrange.eval_basis_self hv.injOn (Finset.mem_univ i)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ k)

/-- Agreement on the nodes gives agreement at `U` because each distinct linear
factor divides the difference and their product annihilates `U`. -/
private theorem aeval_congr_nodes {U : A} {v : I → K} (hv : Function.Injective v)
    (ann : aeval U (∏ i, (X - C (v i))) = 0) {p q : K[X]}
    (agree : ∀ i, p.eval (v i) = q.eval (v i)) : aeval U p = aeval U q := by
  have hd : (∏ i, (X - C (v i))) ∣ p - q := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hv hij
    · intro i _
      exact dvd_iff_isRoot.mpr (by simp [IsRoot, agree i])
  obtain ⟨d, hd⟩ := hd
  apply sub_eq_zero.mp
  rw [← map_sub, hd, map_mul, ann, zero_mul]

/-- Lagrange projectors are complete and pairwise orthogonal, and the sum
weighted by the nodes recovers the original element of the algebra. -/
theorem lagrange_decomposition [DecidableEq I] (U : A) (v : I → K) (hv : Function.Injective v)
    (ann : aeval U (∏ i, (X - C (v i))) = 0) :
    CompleteOrthogonalIdempotents (lagrangeProjector U v) ∧
      U = ∑ i, v i • lagrangeProjector U v i := by
  have ortho : OrthogonalIdempotents (lagrangeProjector U v) := by
    apply OrthogonalIdempotents.iff_mul_eq.mpr
    intro i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      unfold lagrangeProjector
      rw [← map_mul]
      apply aeval_congr_nodes hv ann
      intro k
      simp only [eval_mul, basis_at hv]
      split <;> simp
    · rw [if_neg h]
      unfold lagrangeProjector
      rw [← map_mul, ← (aeval U (R := K)).map_zero]
      apply aeval_congr_nodes hv ann
      intro k
      simp only [eval_mul, basis_at hv, eval_zero]
      split_ifs <;> simp_all
  have sumOne : ∑ i, lagrangeProjector U v i = 1 := by
    unfold lagrangeProjector
    rw [← map_sum, ← (aeval U (R := K)).map_one]
    apply aeval_congr_nodes hv ann
    intro k
    simp [eval_finsetSum, basis_at hv]
  refine ⟨⟨ortho, sumOne⟩, ?_⟩
  have linear := aeval_congr_nodes (U := U) hv ann (p := X)
    (q := ∑ i, C (v i) * Lagrange.basis Finset.univ v i) (fun k => by
      simp [eval_finsetSum, basis_at hv])
  simpa [lagrangeProjector, Algebra.smul_def] using linear

end Interpolation

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Nodes are indexed in the same order as the four spectral-tail projectors. -/
def nodes (a b c : ℝ) : Fin 4 → ℝ := ![1, a, b, c]

def projector (U : A) (a b c : ℝ) : Fin 4 → A :=
  lagrangeProjector U (nodes a b c)

/-- A four-factor annihilator certifies all spectral identities needed by the
Whitney power cover. The written factor order also applies in matrix algebras. -/
theorem spectral_decomposition (U : A) {a b c : ℝ} (hab : a < b) (hbc : b < c) (hc : c < 1)
    (ann : (U - 1) * (U - a • 1) * (U - b • 1) * (U - c • 1) = 0) :
    let e := projector U a b c
    OrthogonalIdempotents ![e 0, e 1, e 2, e 3] ∧
      e 0 + e 1 + e 2 + e 3 = 1 ∧ U = excursion (e 0) (e 1) (e 2) (e 3) a b c := by
  let e := projector U a b c
  have hv : Function.Injective (nodes a b c) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [nodes] <;> linarith
  have nodal : aeval U (∏ i, (X - C (nodes a b c i))) = 0 := by
    simpa [nodes, Fin.prod_univ_four, Algebra.algebraMap_eq_smul_one, mul_assoc] using ann
  obtain ⟨complete, linear⟩ := lagrange_decomposition U (nodes a b c) hv nodal
  have he : ![e 0, e 1, e 2, e 3] = e := by
    funext i
    fin_cases i <;> rfl
  change OrthogonalIdempotents ![e 0, e 1, e 2, e 3] ∧ _
  rw [he]
  refine ⟨complete.toOrthogonalIdempotents, ?_, ?_⟩
  · simpa [e, projector, Fin.sum_univ_four, add_assoc] using complete.complete
  · simpa [e, projector, nodes, excursion, Fin.sum_univ_four, add_assoc] using linear

end
end Max.WhitneyReturnSpectralPolynomial

/-- info: 'Max.WhitneyReturnSpectralPolynomial.lagrange_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyReturnSpectralPolynomial.lagrange_decomposition

/-- info: 'Max.WhitneyReturnSpectralPolynomial.spectral_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyReturnSpectralPolynomial.spectral_decomposition
