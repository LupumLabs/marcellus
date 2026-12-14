import Max.BackwardEuler.AttenuatedRationalMarginGrid

/-! # A positive radial control at precision one

Three rational vertices close under the original transpose rotation at radius `251 / 500`.
Each row lists the weights of the anchor, the upper vertex, and the lower vertex in order.
-/

namespace Max.AttenuatedRationalMarginTriangle

set_option autoImplicit false

open Set
open AttenuatedPolygonCertificate (Vertex InDisk ExactRow anchor damping transform)
open AttenuatedRationalMargin (complexOfVertex complexOfVertex_transform)
open AttenuatedRotationReset (rowAdvance)

def vertices : Fin 3 → Vertex := ![anchor, (-1 / 8, 433 / 2000), (-1 / 8, -433 / 2000)]

def weights : Fin 3 → Fin 3 → ℚ := ![
  ![2003 / 3750, 3451 / 3247500, 1509451 / 3247500],
  ![145247 / 312500, 72275837 / 135312500, 36178 / 33828125],
  ![1009 / 937500, 94339307 / 202968750, 216821989 / 405937500]]

def row (i : Fin 3) : List (ℚ × Vertex) := List.ofFn fun j => (weights i j, vertices j)

theorem weights_positive (i j : Fin 3) : 0 < weights i j := by
  fin_cases i <;> fin_cases j <;> norm_num [weights]

private theorem row_equations (i : Fin 3) :
    (∑ j, weights i j) = 1 ∧
    (∑ j, weights i j * (vertices j).1) = (transform (251 / 500) (vertices i)).1 ∧
    (∑ j, weights i j * (vertices j).2) = (transform (251 / 500) (vertices i)).2 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three, weights, vertices, anchor, transform, Matrix.cons_val_two]

/-- Every transformed vertex at the larger radius has an exact row in the polygon format. -/
theorem exactRow (i : Fin 3) :
    ExactRow (Array.ofFn vertices) (transform (251 / 500) (vertices i)) (row i) := by
  obtain ⟨hu, hx, hy⟩ := row_equations i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact Array.mem_ofFn.mpr ⟨j, rfl⟩
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (weights_positive i j).le
  · simpa only [row, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hu
  · simpa only [row, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hx
  · simpa only [row, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hy

theorem rationalDisk (i : Fin 3) : InDisk (vertices i) := by
  fin_cases i <;> norm_num [vertices, anchor, InDisk]

noncomputable def cloud : Fin 3 → ℂ := complexOfVertex ∘ vertices

theorem anchored : cloud 0 = 1 / 4 := by
  apply Complex.ext <;> norm_num [cloud, vertices, anchor, complexOfVertex]

theorem disk (i : Fin 3) : ‖cloud i‖ ≤ 1 / 4 := by
  have hsq : ‖cloud i‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change ((vertices i).1 : ℝ) * ((vertices i).1 : ℝ) +
      ((vertices i).2 : ℝ) * ((vertices i).2 : ℝ) ≤ _
    have h := (Rat.cast_le (K := ℝ)).2 (show _ ≤ _ from rationalDisk i)
    push_cast at h
    simpa only [pow_two] using h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hsq

theorem strict_at_one : (damping 1 : ℝ) < 251 / 500 := by norm_num [damping]

private theorem advance_vertex_mem (i : Fin 3) :
    rowAdvance (251 / 500) (cloud i) ∈ convexHull ℝ (range cloud) := by
  obtain ⟨hu, hx, hy⟩ := row_equations i
  have sum : ∑ j, (weights i j : ℝ) = 1 := by exact_mod_cast hu
  have inside := (convex_convexHull ℝ (range cloud)).sum_mem
    (t := (Finset.univ : Finset (Fin 3))) (w := fun j => (weights i j : ℝ))
    (z := cloud) (fun j _ => by exact_mod_cast (weights_positive i j).le) sum
    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
  have combined : (∑ j, (weights i j : ℝ) • cloud j) =
      complexOfVertex (transform (251 / 500) (vertices i)) := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.smul_re, smul_eq_mul, cloud, Function.comp_apply,
        complexOfVertex]
      exact_mod_cast hx
    · simp only [Complex.im_sum, Complex.smul_im, smul_eq_mul, cloud, Function.comp_apply,
        complexOfVertex]
      exact_mod_cast hy
  rw [combined, complexOfVertex_transform] at inside
  simpa [cloud] using inside

theorem stable : MapsTo (rowAdvance (251 / 500))
    (convexHull ℝ (range cloud)) (convexHull ℝ (range cloud)) := by
  let advance : ℂ →ₗ[ℝ] ℂ := (LinearMap.mul ℂ ℂ
    (((251 / 500 : ℝ) : ℂ) * star (NeutralQuadraticEnvelope.generator : ℂ))).restrictScalars ℝ
  change convexHull ℝ (range cloud) ⊆ advance ⁻¹' convexHull ℝ (range cloud)
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage advance)
  rintro _ ⟨i, rfl⟩
  exact advance_vertex_mem i

end Max.AttenuatedRationalMarginTriangle

/-- info: 'Max.AttenuatedRationalMarginTriangle.exactRow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalMarginTriangle.exactRow

/-- info: 'Max.AttenuatedRationalMarginTriangle.stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalMarginTriangle.stable
