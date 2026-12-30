import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Edges
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Residue

/-! # Contact phase cancellation for trees with unbounded branching -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Angular.Residue

variable {n : ℕ} {ι : Type*} {a b : ι → Fin n} {s t : Finset ι}
  {I : Finset (Fin n)} {j : Fin n} {u v : Fin n → ℕ}

/-- The cube congruences pay for leaves even when higher multiplicities
make the termwise order deficit negative. -/
private theorem vertices_le (idx : Index I j (multiplicity a b t) u v) (hj : j ∈ I) :
    (vertices a b t).card ≤ t.card := by
  let V := vertices a b t
  let m := multiplicity a b t
  let w (i : Fin n) := if i ∈ V then 6 else 0
  have inner : ∑ i ∈ I, w i ≤ ∑ i ∈ I, (2*u i + 2*m i) := by
    refine sum_le_sum fun i hi => ?_
    have con : 2*u i % 3 = m i % 3 := by
      by_cases ij : i = j
      · subst i; exact idx.pivot hj
      exact idx.cube _ hi ij
    by_cases hv : i ∈ V
    · have pos : 0 < m i := (incident _ _ _ _).mp hv
      simp only [w,if_pos hv]
      omega
    simp [w,hv]
  have outer : ∑ i ∈ Iᶜ, w i ≤ ∑ i ∈ Iᶜ, (3*v i + 3*m i) := by
    refine sum_le_sum fun i hi => ?_
    have con : v i % 2 = m i % 2 := idx.sign _ hi
    by_cases hv : i ∈ V
    · have pos : 0 < m i := (incident _ _ _ _).mp hv
      simp only [w,if_pos hv]
      omega
    simp [w,hv]
  have both := Nat.add_le_add inner outer
  have total : (∑ i, w i) = V.card * 6 := by simp [w]
  have ord : (∑ i ∈ I, 2*u i) + (∑ i ∈ Iᶜ, 3*v i) = ∑ i ∈ I, m i := idx.order
  have sum : ∑ i ∈ I, m i + ∑ i ∈ Iᶜ, m i = 2*t.card := by
    rw [sum_add_sum_compl]
    exact total_multiplicity _ _ _
  rw [sum_add_sum_compl,total,sum_add_distrib,sum_add_distrib,← mul_sum I m 2,
    ← mul_sum Iᶜ m 3] at both
  change V.card ≤ t.card
  omega

/-- As in the path case the constant term is supplied by the analytic
factor. Every other term of radial order zero cancels in the phase sum. -/
theorem no_residue {ω c : ℂ} (hw : IsPrimitiveRoot ω 3)
    (hj : j ∈ I) (forest : Acyclic a b s) (sub : t ⊆ s)
    (ord : (∑ i ∈ I, 2*u i) + (∑ i ∈ Iᶜ, 3*v i) = ∑ i ∈ I, multiplicity a b t i)
    (zero : t = ∅ → (∀ i ∈ I, u i = 0) → (∀ i ∈ Iᶜ, v i = 0) → c = 0) :
    c * phases I j ω (multiplicity a b t) u v = 0 := by
  by_cases ne : phases I j ω (multiplicity a b t) u v = 0
  · exact mul_eq_zero_of_right _ ne
  have idx := index_of_ne hw ord ne
  have ht : t = ∅ := by
    by_contra nt
    exact (forest _ sub (nonempty_iff_ne_empty.mpr nt)).not_ge (vertices_le idx hj)
  have small (i) : multiplicity a b t i ≤ 2 := by simp [ht,multiplicity]
  obtain ⟨hu,hv,_⟩ := idx.rigid hj small
  refine mul_eq_zero_of_left (zero ht (fun i hi => ?_) hv) _
  simpa [ht,multiplicity] using hu i hi

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
