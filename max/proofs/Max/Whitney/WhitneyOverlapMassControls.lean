import Max.Whitney.WhitneyOverlapMass

/-!
# Controls for the Whitney overlap mass

The fixture is the unit square split along each diagonal: `rising` has the faces `012`, `023` and
`falling` the faces `013`, `123`. The four triangles `star k` from the edges of the square to the
center `(1/2, 1/2)` form a certificate (`certificate`, checked by the kernel), and
`star_physical` gives the Lebesgue integrals of `dot (field rising i) (field falling j)` as the
literal table `starGram`.

`wrong_cells_fail`: with the faces of `rising` as children, each assigned to the face of
`falling` with the same index, the column containment checks fail. `wrong_cells_integral`: the
overlap mass of those children differs from the integral at the entry `(0, 0)`, `1 / 6` against
`1 / 8`, so the conclusion of `integral_field_dot` fails for these children.

`cubic_control`: for the field `(x², 0)` against `(x, 0)` on the unit right triangle, the rule of
`affineMass` with vertex samples gives `1 / 12`, while the integral of `x³` there is `1 / 20`.
-/

namespace Max.WhitneyOverlapMassControls

open MeasureTheory Set Matrix
open RemeshingWhitneyControls (Mat)
open RemeshingWhitneyNoDwellGeometry (Point PointQ dot point)
open WhitneyWriteHaloControlsGeometry (Mesh facePoints triangleDet affineMass chart chart_apply
  integral_chart)
open AffineTriangleOverlap PlanarMeshAssembly WhitneyOverlapMass

set_option autoImplicit false

/-- The corners of the unit square. -/
def corners : Fin 4 → PointQ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The unit square split along the diagonal `02`. -/
def rising : Mesh 4 5 2 :=
  ⟨corners, ![(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)], ![![0, 1, 2], ![0, 2, 3]], fun _ => 1⟩

/-- The unit square split along the diagonal `13`. -/
def falling : Mesh 4 5 2 :=
  ⟨corners, ![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)], ![![0, 1, 3], ![1, 2, 3]], fun _ => 1⟩

theorem rising_det : ∀ k, triangleDet (facePoints rising k) ≠ 0 := by decide +kernel

theorem falling_det : ∀ k, triangleDet (facePoints falling k) ≠ 0 := by decide +kernel

/-- The vertices of the four triangles from the edges of the square to its center. -/
def starVertex : Fin 4 → Fin 3 → PointQ :=
  ![![(0, 0), (1, 0), (1 / 2, 1 / 2)], ![(1, 0), (1, 1), (1 / 2, 1 / 2)],
    ![(1, 1), (0, 1), (1 / 2, 1 / 2)], ![(0, 1), (0, 0), (1 / 2, 1 / 2)]]

/-- The four triangles from the edges of the square to its center. -/
def star (k : Fin 4) : Tri := ⟨starVertex k, by fin_cases k <;> decide +kernel⟩

/-- The face of `rising` that contains each star triangle. -/
def starRow : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The face of `falling` that contains each star triangle. -/
def starCol : Fin 4 → Fin 2 := ![0, 1, 1, 0]

theorem certificate :
    Certificate (faces rising rising_det) (faces falling falling_det) star starRow starCol :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The cross Gram table, rows the edges of `rising`, columns the edges of `falling`. -/
def starGram : Mat 5 5 :=
  !![1 / 8, -1 / 24, 1 / 24, -1 / 6, -1 / 24;
    1 / 6, 1 / 6, 1 / 6, 0, -1 / 6;
    -1 / 24, 1 / 8, 1 / 24, 1 / 6, -1 / 24;
    1 / 24, 1 / 24, 1 / 8, 1 / 6, 1 / 24;
    -1 / 24, -1 / 24, 1 / 24, 1 / 6, 1 / 8]

theorem star_mass :
    overlapMass rising falling (fun k => (star k).vertex) starRow starCol = starGram := by
  decide +kernel

theorem star_physical (i j : Fin 5) :
    (∫ x in domain (fun k => carrier (faces rising rising_det k)),
      dot (field rising i x) (field falling j x)) = (starGram i j : ℝ) := by
  rw [integral_field_dot certificate, star_mass]

/-- The faces of `rising`, assigned to the faces of `falling` with the same index, fail the column
containment checks. -/
theorem wrong_cells_fail :
    ¬ ∀ k i j, 0 ≤ (edgeLine (faces falling falling_det (id k)) i).atQ
      ((faces rising rising_det k).vertex j) := by
  decide +kernel

theorem wrong_cells_value :
    overlapMass rising falling (fun k => (faces rising rising_det k).vertex) id id 0 0 = 1 / 6 := by
  decide +kernel

/-- Without a certificate the overlap mass need not be the integral. -/
theorem wrong_cells_integral :
    (∫ x in domain (fun k => carrier (faces rising rising_det k)),
      dot (field rising 0 x) (field falling 0 x)) ≠
      (overlapMass rising falling (fun k => (faces rising rising_det k).vertex) id id 0 0 : ℝ) := by
  rw [star_physical, wrong_cells_value]
  norm_num [starGram]

/-- The unit right triangle. -/
def unitTri : Fin 3 → PointQ := ![(0, 0), (1, 0), (0, 1)]

theorem cubic_integral :
    (∫ x in WhitneyWriteHaloControlsGeometry.carrier unitTri,
      dot ((x.1 ^ 2, 0) : Point) (x.1, 0)) = 1 / 20 := by
  have hd : triangleDet unitTri ≠ 0 := by decide +kernel
  have one : (triangleDet unitTri : ℝ) = 1 := by
    rw [show triangleDet unitTri = 1 by decide +kernel, Rat.cast_one]
  have hc : ∀ x, chart unitTri x = x := by
    intro x
    rw [chart_apply]
    ext <;> simp [unitTri, point, Matrix.cons_val]
  rw [integral_chart unitTri hd, one, abs_one, one_mul]
  simp only [hc]
  rw [TetrahedronMoments.integral_triangle 1 zero_le_one (by unfold dot; fun_prop)]
  simp only [dot, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have e : ∀ y : ℝ, (1 - y) * (y ^ 2 * y) = y ^ 3 - y ^ 4 := fun y => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub ((continuous_pow 3).intervalIntegrable _ _)
    ((continuous_pow 4).intervalIntegrable _ _), integral_pow, integral_pow]
  norm_num

theorem cubic_samples :
    affineMass unitTri (fun l => ((unitTri l).1 ^ 2, 0)) (fun l => ((unitTri l).1, 0)) =
      1 / 12 := by
  decide +kernel

/-- The rule of `affineMass` with vertex samples is not the integral for `(x², 0)`. -/
theorem cubic_control :
    (∫ x in WhitneyWriteHaloControlsGeometry.carrier unitTri,
      dot ((x.1 ^ 2, 0) : Point) (x.1, 0)) ≠
      (affineMass unitTri (fun l => ((unitTri l).1 ^ 2, 0)) (fun l => ((unitTri l).1, 0)) : ℝ) := by
  rw [cubic_integral, cubic_samples]
  norm_num

end Max.WhitneyOverlapMassControls

/-- info: 'Max.WhitneyOverlapMassControls.star_physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyOverlapMassControls.star_physical

/-- info: 'Max.WhitneyOverlapMassControls.wrong_cells_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyOverlapMassControls.wrong_cells_integral

/-- info: 'Max.WhitneyOverlapMassControls.cubic_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyOverlapMassControls.cubic_control
