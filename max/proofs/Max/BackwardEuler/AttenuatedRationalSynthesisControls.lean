import Max.BackwardEuler.AttenuatedRationalSynthesis
import Max.BackwardEuler.AttenuatedRationalMarginTriangle

/-! # Exact sparse synthesis controls -/

namespace Max.AttenuatedRationalSynthesisControls

noncomputable section
set_option autoImplicit false

open AttenuatedPolygonCertificate (ExactReplay ExactRow Vertex damping transform)
open AttenuatedRationalMargin (roundedVertex)
open AttenuatedRationalMarginTriangle (cloud)
open scoped BigOperators

private def controlVertices (i : Fin 3) : Vertex :=
  (if i = 1 then 1 / 4 else 0, if i = 2 then 1 / 4 else 0)

/-- The interior point is attained by using all three vertices. -/
theorem triangle_control :
    ∑ i : Fin 3, (1 / 3 : ℚ) * (controlVertices i).1 = 1 / 12 ∧
      ∑ i : Fin 3, (1 / 3 : ℚ) * (controlVertices i).2 = 1 / 12 := by
  norm_num [Fin.sum_univ_three, controlVertices]

/-- Three terms can be necessary even for rational points in the physical disk. -/
theorem interior_triangle_needs_three {k : ℕ} (index : Fin k → Fin 3) (weight : Fin k → ℚ)
    (unitSum : ∑ i, weight i = 1)
    (x : ∑ i, weight i * (controlVertices (index i)).1 = 1 / 12)
    (y : ∑ i, weight i * (controlVertices (index i)).2 = 1 / 12) : 3 ≤ k := by
  by_contra! small
  have missing : ¬ Function.Surjective index := fun hits => by
    have size := Fintype.card_le_of_surjective index hits
    simpa using Nat.not_le_of_lt small (by simpa using size)
  simp only [Function.Surjective, not_forall, not_exists] at missing
  obtain ⟨j, hj⟩ := missing
  fin_cases j
  · have relation (i : Fin k) :
        (controlVertices (index i)).1 + (controlVertices (index i)).2 = 1 / 4 := by
      have missingZero : index i ≠ 0 := hj i
      have other : index i = 1 ∨ index i = 2 := by omega
      rcases other with h | h <;> norm_num [controlVertices, h] <;> decide
    have sum : ∑ i, weight i * ((controlVertices (index i)).1 + (controlVertices (index i)).2)
        = 1 / 4 := by
      simp_rw [relation, ← Finset.sum_mul, unitSum, one_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, x, y] at sum
    norm_num at sum
  · have firstAxis (i : Fin k) : (controlVertices (index i)).1 = 0 :=
      if_neg (hj i)
    simp_rw [firstAxis, mul_zero, Finset.sum_const_zero] at x
    norm_num at x
  · have secondAxis (i : Fin k) : (controlVertices (index i)).2 = 0 :=
      if_neg (hj i)
    simp_rw [secondAxis, mul_zero, Finset.sum_const_zero] at y
    norm_num at y

/-- The strict triangle supplies exact replay on three stored vertices. -/
theorem precision_one_replay :
    ∃ N : ℕ, 0 < N ∧ N ≤ 60241 ∧
      let y (i : Fin 3) := roundedVertex N (cloud i)
      let vertices := Array.ofFn y
      ExactReplay vertices 1 ∧ ∀ i, ∃ terms : List (ℚ × Vertex),
        0 < terms.length ∧ terms.length ≤ 3 ∧ ExactRow vertices (transform (damping 1) (y i)) terms := by
  open AttenuatedRationalMarginTriangle in
  obtain ⟨N, positive, size, _, replay, rows⟩ :=
    AttenuatedRationalSynthesis.exists_sparse_replay_of_larger_radius (by decide) cloud 0
      strict_at_one disk anchored stable
  refine ⟨N, positive, ?_, replay, rows⟩
  norm_num [damping] at size
  exact size

end
end Max.AttenuatedRationalSynthesisControls

/-- info: 'Max.AttenuatedRationalSynthesisControls.interior_triangle_needs_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalSynthesisControls.interior_triangle_needs_three

/-- info: 'Max.AttenuatedRationalSynthesisControls.precision_one_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalSynthesisControls.precision_one_replay
