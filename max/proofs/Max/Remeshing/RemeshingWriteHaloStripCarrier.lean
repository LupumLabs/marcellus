import Max.Remeshing.RemeshingWhitneyWriteHaloStripGeometry
import Max.Whitney.WhitneyWriteHaloControlsGeometry

/-! # The single boundary split has the same physical carrier -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Set
open RemeshingWhitneyNoDwellGeometry (Point)
open WhitneyWriteHaloControlsGeometry (carrier chart chart_apply)

set_option autoImplicit false

private theorem source_chart (z : Point) :
    chart (corners .source) z = (-(z.1 + z.2), (z.1 - z.2) / 2) := by
  rw [chart_apply]
  ext <;> norm_num [corners, RemeshingWhitneyNoDwellGeometry.point, Matrix.cons_val_two] <;> ring

private theorem top_chart (z : Point) :
    chart (corners .childTop) z = (-(z.1 + z.2), z.1 / 2) := by
  rw [chart_apply]
  ext <;> norm_num [corners, RemeshingWhitneyNoDwellGeometry.point, Matrix.cons_val_two] <;> ring

private theorem bottom_chart (z : Point) :
    chart (corners .childBottom) z = (-(z.1 + z.2), -z.2 / 2) := by
  rw [chart_apply]
  ext <;> norm_num [corners, RemeshingWhitneyNoDwellGeometry.point, Matrix.cons_val_two] <;> ring

theorem split_carrier : carrier (corners .source) =
    carrier (corners .childTop) ∪ carrier (corners .childBottom) := by
  ext x
  simp only [carrier, mem_image, mem_union, TetrahedronMoments.triangle, mem_setOf_eq, source_chart,
    top_chart, bottom_chart]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv, hsum⟩, rfl⟩
    by_cases h : v ≤ u
    · left
      refine ⟨(u - v, 2 * v), ⟨sub_nonneg.mpr h, by positivity, ?_⟩, ?_⟩
      · change u - v + 2 * v ≤ 1
        linarith
      · ext
        · dsimp
          ring
        · rfl
    · right
      refine ⟨(2 * u, v - u), ⟨by positivity, sub_nonneg.mpr (le_of_not_ge h), ?_⟩, ?_⟩
      · change 2 * u + (v - u) ≤ 1
        linarith
      · ext <;> (dsimp; ring)
  · rintro (⟨⟨u, v⟩, ⟨hu, hv, hsum⟩, rfl⟩ | ⟨⟨u, v⟩, ⟨hu, hv, hsum⟩, rfl⟩)
    · refine ⟨(u + v / 2, v / 2), ⟨by positivity, by positivity, ?_⟩, ?_⟩
      · change u + v / 2 + v / 2 ≤ 1
        linarith
      · ext <;> (dsimp; ring)
    · refine ⟨(u / 2, u / 2 + v), ⟨by positivity, by positivity, ?_⟩, ?_⟩
      · change u / 2 + (u / 2 + v) ≤ 1
        linarith
      · ext <;> (dsimp; ring)

private theorem source_corners (n : ℕ) :
    (fun j => point (coarseVertices (none : Cell n) j)) = corners .source := by
  funext j
  rw [coarse_corners]
  exact zero_add _

private theorem child_corners (n : ℕ) (top : Bool) :
    (fun j => point (fineVertices (.inr top : FineCell n) j)) =
      corners (if top then .childTop else .childBottom) := by
  funext j
  rw [fine_corners]
  exact zero_add _

/-- The physical domain of each coarse mesh agrees with that of its refinement. -/
theorem carriers_equal (n : ℕ) :
    (⋃ c : Cell n, carrier (fun j => point (coarseVertices c j))) =
      ⋃ c : FineCell n, carrier (fun j => point (fineVertices c j)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨c, hx⟩
    cases c with
    | some c => exact ⟨.inl c, hx⟩
    | none =>
      rw [source_corners, split_carrier, mem_union] at hx
      rcases hx with upper | lower
      · exact ⟨.inr true, by simpa [child_corners] using upper⟩
      · exact ⟨.inr false, by simpa [child_corners] using lower⟩
  · rintro ⟨c, hx⟩
    cases c with
    | inl c => exact ⟨some c, hx⟩
    | inr top =>
      refine ⟨none, ?_⟩
      rw [source_corners, split_carrier, mem_union]
      rw [child_corners] at hx
      cases top
      · exact Or.inr hx
      · exact Or.inl hx

end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.carriers_equal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.carriers_equal
