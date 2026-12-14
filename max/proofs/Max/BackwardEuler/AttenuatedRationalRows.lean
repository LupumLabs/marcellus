import Max.BackwardEuler.AttenuatedRationalMarginGrid
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Sparse rational rows in the physical plane -/

namespace Max.AttenuatedRationalRows

set_option autoImplicit false

open AttenuatedPolygonCertificate (ExactRow Vertex)
open scoped BigOperators

open AttenuatedRationalMargin (complexOfVertex)

/-- Every rational point in the real hull has an exact rational affine row of
size at most three. The support references the supplied vertex indices. -/
theorem exists_sparse_row {ι : Type*} (vertices : ι → Vertex) (target : Vertex)
    (inside : complexOfVertex target ∈ convexHull ℝ (Set.range (complexOfVertex ∘ vertices))) :
    ∃ (k : ℕ) (index : Fin k → ι) (weight : Fin k → ℚ),
      0 < k ∧ k ≤ 3 ∧ (∀ i, 0 < weight i) ∧ ∑ i, weight i = 1 ∧
      ∑ i, weight i * (vertices (index i)).1 = target.1 ∧
      ∑ i, weight i * (vertices (index i)).2 = target.2 := by
  classical
  obtain ⟨J, inst, points, w, listed, independent, positive, unitSum, combined⟩ :=
    eq_pos_convex_span_of_mem_convexHull inside
  letI := inst
  choose index coordinate using fun j => listed (Set.mem_range_self j)
  change ∀ j, complexOfVertex (vertices (index j)) = points j at coordinate
  let embed := Algebra.linearMap ℚ ℝ
  have injective : Function.Injective embed := Rat.cast_injective
  obtain ⟨retract, leftInverse⟩ :=
    embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  have fixed (q : ℚ) : retract (q : ℝ) = q := LinearMap.congr_fun leftInverse q
  let weight (j : J) := retract (w j)
  have rationalSum : ∑ j, weight j = 1 := by
    simpa only [weight, ← map_sum, unitSum, Rat.cast_one] using fixed 1
  have scaledCoordinate (a : Vertex → ℚ) (axis : ℂ →ₗ[ℝ] ℝ)
      (agrees : ∀ v, axis (complexOfVertex v) = (a v : ℝ)) :
      ∑ j, weight j * a (vertices (index j)) = a target := by
    have axisEq := congrArg axis combined
    simp only [map_sum, map_smul, smul_eq_mul, ← coordinate, agrees] at axisEq
    rw [← fixed (a target), ← axisEq, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change retract (w j) * _ = _
    rw [mul_comm (w j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have realSum : ∑ j, (weight j : ℝ) = 1 := by exact_mod_cast rationalSum
  have sameCombination (a : Vertex → ℚ) (axis : ℂ →ₗ[ℝ] ℝ)
      (agrees : ∀ v, axis (complexOfVertex v) = (a v : ℝ)) :
      axis (∑ j, (weight j : ℝ) • points j) = axis (complexOfVertex target) := by
    simp only [map_sum, map_smul, smul_eq_mul, ← coordinate, agrees]
    exact_mod_cast scaledCoordinate a axis agrees
  have realCombined : ∑ j, (weight j : ℝ) • points j = complexOfVertex target :=
    Complex.ext (sameCombination Prod.fst Complex.reLm (fun _ => rfl))
      (sameCombination Prod.snd Complex.imLm (fun _ => rfl))
  have same (j : J) : (weight j : ℝ) = w j :=
    independent.eq_of_sum_eq_sum (s := Finset.univ) (realSum.trans unitSum.symm)
      (realCombined.trans combined.symm) j (Finset.mem_univ _)
  have positiveRat (j : J) : 0 < weight j := by
    exact_mod_cast (by rw [same j]; exact positive j : (0 : ℝ) < weight j)
  have nonempty : 0 < Fintype.card J := Fintype.card_pos_iff.mpr (by
    by_contra! empty
    letI := empty
    simp at unitSum)
  have size : Fintype.card J ≤ 3 := by
    have ambient := Submodule.finrank_le (vectorSpan ℝ (Set.range points))
    rw [Complex.finrank_real_complex] at ambient
    have bound := independent.card_le_finrank_succ
    omega
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, index ∘ e, weight ∘ e, nonempty, size, fun i => positiveRat (e i),
    (e.sum_comp weight).trans rationalSum, ?_, ?_⟩
  · exact (e.sum_comp (fun j => weight j * (vertices (index j)).1)).trans
      (scaledCoordinate Prod.fst Complex.reLm fun _ => rfl)
  · exact (e.sum_comp (fun j => weight j * (vertices (index j)).2)).trans
      (scaledCoordinate Prod.snd Complex.imLm fun _ => rfl)

/-- The rational support fits the replay row without introducing new coordinates. -/
theorem exists_exact_row {m : ℕ} (vertices : Fin m → Vertex) (target : Vertex)
    (inside : complexOfVertex target ∈ convexHull ℝ (Set.range (complexOfVertex ∘ vertices))) :
    ∃ terms : List (ℚ × Vertex), 0 < terms.length ∧ terms.length ≤ 3 ∧
      ExactRow (Array.ofFn vertices) target terms := by
  obtain ⟨k, index, weight, nonempty, size, positive, unitSum, x, y⟩ :=
    exists_sparse_row vertices target inside
  let terms := List.ofFn fun i => (weight i, vertices (index i))
  refine ⟨terms, by simpa [terms], by simpa [terms], ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact Array.mem_ofFn.mpr ⟨index i, rfl⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (positive i).le
  · simpa only [terms, List.map_ofFn, Function.comp_apply, List.sum_ofFn] using unitSum
  · simpa only [terms, List.map_ofFn, Function.comp_apply, List.sum_ofFn] using x
  · simpa only [terms, List.map_ofFn, Function.comp_apply, List.sum_ofFn] using y

end Max.AttenuatedRationalRows

/-- info: 'Max.AttenuatedRationalRows.exists_sparse_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalRows.exists_sparse_row

/-- info: 'Max.AttenuatedRationalRows.exists_exact_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalRows.exists_exact_row
