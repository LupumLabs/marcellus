import Navier.HangingFaceFlux.Quadtree.Counterexamples

/-! Local-to-global bounds in the rational chart model. The model carries
no inner product space structure: fields are all functions `Cell → Side → ℚ`, and `inner L` is a
symmetric bilinear form, positive semidefinite (`inner_self_nonneg`), whose value depends on its
first field only through the cells of `L` (`inner_congr_left`). Two facts are proved in the
model's own terms.

* Overlap: with every level at most `D` and `Separated D L`, the chart mismatches sum to at most
  four times the mismatch over `L` (`chartEnergySum_le_four`); the factor four is attained on a
  balanced tiling.
* Invisibility: the target of `chartwise_optimal_not_global` is orthogonal in `inner` to every
  strong frozen chart competitor of the zero field and has `inner L q q = 8/3`, so it agrees on
  the leaves with no finite sum of such competitors.

On every leaf of that mesh, all of level at most the resolution `2`, the target is also the
corner-difference field of the tensor hat of half-width `1/2` at the centre vertex, and the two
circulations are those of a quarter of the tensor hats of half-width `1/4` at the centres of the
refined quadruples. -/

namespace Navier.HangingFaceFlux.Quadtree.LocalGlobal

open RepairContract.OldOptimum (Side)

/-! ## Overlap -/

/-- Overlap side, `chartEnergySum_le_four` unfolded. With every level at most `D` and
`Separated D L`, the chart mismatches, each over its own five cells, sum to at most four times
the mismatch over `L`; `energy L` counts a repeated cell as often as it occurs. -/
theorem chart_mismatches_le_four {D : ℕ} {L : List Cell} (hlev : ∀ c ∈ L, c.l ≤ D)
    (hsep : Separated D L) (u q : Field) :
    ((charts L).map fun p => energy (chartCells p.1 p.2) u q).sum ≤ 4 * energy L u q :=
  chartEnergySum_le_four hlev hsep u q

/-- A unit east normal on the cell `(3,2,2)`, zero elsewhere. -/
def cornerFlow : Field := table [((⟨3, 2, 2⟩, .east), 1)]

/-- The factor four is attained. `isolatedMesh` is a balanced tiling, the mismatch of
`cornerFlow` against zero is `1/192`, and its chart sum is four times that. -/
theorem chart_mismatches_four_attained :
    Tiles 3 isolatedMesh ∧ Balanced 3 isolatedMesh ∧
      energy isolatedMesh cornerFlow zeroField = 1 / 192 ∧
      chartEnergySum isolatedMesh cornerFlow zeroField =
        4 * energy isolatedMesh cornerFlow zeroField := by
  exact ⟨chart_multiplicity_four_attained.1, chart_multiplicity_four_attained.2.1,
    by decide +kernel, by decide +kernel⟩

/-! ## Invisibility -/

/-- `inner L f g` depends on `f` only through its values on the cells of `L`. -/
theorem inner_congr_left {L : List Cell} {f f' : Field} (h : ∀ K ∈ L, f K = f' K) (g : Field) :
    inner L f g = inner L f' g := by
  unfold inner
  congr 1
  exact List.map_congr_left fun K hK => by rw [h K hK]

theorem inner_zero_right (L : List Cell) (f : Field) : inner L f 0 = 0 := by
  have := inner_smul_left L 0 0 f
  rw [zero_smul, zero_mul] at this
  rw [inner_comm, this]

/-- `inner L f` is additive over a finite list of fields. -/
theorem inner_list_sum (L : List Cell) (f : Field) (parts : List Field) :
    inner L f parts.sum = (parts.map (inner L f)).sum := by
  induction parts with
  | nil => exact inner_zero_right L f
  | cons v parts ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih, inner_comm, inner_add_left,
      inner_comm L v, inner_comm L parts.sum]

/-- The three-line argument in the model. If `f` agrees on the cells of `L` with a finite sum of
fields, each orthogonal to `f`, then `inner L f f = 0`. -/
theorem inner_self_eq_zero_of_decomposition {L : List Cell} {f : Field} {parts : List Field}
    (horth : ∀ v ∈ parts, inner L f v = 0) (hsum : ∀ K ∈ L, f K = parts.sum K) :
    inner L f f = 0 := by
  rw [inner_comm, inner_congr_left hsum, inner_comm, inner_list_sum]
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact horth v hv

theorem centreTarget_inner_circ :
    inner diagonalMesh centreTarget (circ ⟨1, 1, 1⟩) = 0 ∧
      inner diagonalMesh centreTarget (circ ⟨1, 0, 0⟩) = 0 ∧
      inner diagonalMesh centreTarget centreTarget = 8 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Every strong frozen chart competitor of the zero field in `diagonalMesh` is orthogonal to the
target in `inner`. -/
theorem centreTarget_orthogonal {p : Cell × Side} (hp : p ∈ charts diagonalMesh) {B : Cell}
    (hB : p.1.across p.2 = some B) {v : Field} (hc : Competitor p.1 p.2 B zeroField v)
    (hv : StrongTied p.1 p.2 B v) : inner diagonalMesh centreTarget v = 0 := by
  obtain ⟨t, rfl⟩ := strong_competitor_eq hB (zero_strongTied _ _ _) hc hv
  obtain ⟨i1, i2, -⟩ := centreTarget_inner_circ
  have hz : zeroField = 0 := rfl
  rw [hz, zero_add, inner_comm, inner_smul_left, inner_comm]
  rw [diagonal_facts.2.2.2.2.2.1] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    · simp only [Cell.across] at hB
      norm_num at hB
      subst hB
      first | rw [i1, mul_zero] | rw [i2, mul_zero]

/-- Invisibility side. On the balanced tiling `diagonalMesh` the target is strongly tied, has zero
`net` on every leaf and zero normals on every side meeting no leaf, has
`inner L q q = 8/3`, and is orthogonal in `inner` to every strong frozen chart competitor of the
zero field. -/
theorem centreTarget_invisible :
    Tiles 2 diagonalMesh ∧ Balanced 2 diagonalMesh ∧ Strong 2 diagonalMesh centreTarget ∧
      (∀ K ∈ diagonalMesh, net centreTarget K = 0) ∧
      (∀ K ∈ diagonalMesh, ∀ s, Boundary 2 diagonalMesh K s → centreTarget K s = 0) ∧
      inner diagonalMesh centreTarget centreTarget = 8 / 3 ∧
      ∀ p ∈ charts diagonalMesh, ∀ B, p.1.across p.2 = some B → ∀ v,
        Competitor p.1 p.2 B zeroField v → StrongTied p.1 p.2 B v →
          inner diagonalMesh centreTarget v = 0 := by
  obtain ⟨h1, h2, -, h4, ⟨hn, hb⟩, -⟩ := diagonal_facts
  refine ⟨h1, h2, h4, fun K hK => by rw [← hn K hK]; simp [net, zeroField],
    fun K hK s hs => (hb K hK s hs).symm,
    centreTarget_inner_circ.2.2, fun p hp B hB v hc hv => centreTarget_orthogonal hp hB hc hv⟩

/-- No decomposition, the shadow of `eq_zero_of_decomposition_of_projections_zero`. The target
agrees on the leaves of `diagonalMesh` with no finite sum of strong frozen chart competitors of
the zero field. -/
theorem centreTarget_no_chart_decomposition (parts : List Field)
    (hparts : ∀ v ∈ parts, ∃ p ∈ charts diagonalMesh, ∃ B, p.1.across p.2 = some B ∧
      Competitor p.1 p.2 B zeroField v ∧ StrongTied p.1 p.2 B v) :
    ¬ ∀ K ∈ diagonalMesh, centreTarget K = parts.sum K := by
  intro hsum
  have h := inner_self_eq_zero_of_decomposition (fun v hv => by
    obtain ⟨p, hp, B, hB, hc, hs⟩ := hparts v hv
    exact centreTarget_orthogonal hp hB hc hs) hsum
  rw [centreTarget_inner_circ.2.2] at h
  norm_num at h

/-- In circulation coordinates: no rational combination of the circulations of `(1,1,1)` and
`(1,0,0)` agrees with the target on the leaves. -/
theorem centreTarget_ne_circ_combination (a b : ℚ) :
    ¬ ∀ K ∈ diagonalMesh, centreTarget K = (a • circ ⟨1, 1, 1⟩ + b • circ ⟨1, 0, 0⟩) K := by
  intro hsum
  obtain ⟨i1, i2, i3⟩ := centreTarget_inner_circ
  have h := inner_self_eq_zero_of_decomposition (L := diagonalMesh) (f := centreTarget)
    (parts := [a • circ ⟨1, 1, 1⟩, b • circ ⟨1, 0, 0⟩])
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;>
        rw [inner_comm, inner_smul_left, inner_comm] <;> simp [i1, i2])
    (fun K hK => by rw [hsum K hK]; simp)
  rw [i3] at h
  norm_num at h

/-! ## The target as a rotated hat -/

/-- Tensor hat at the grid point `(cx, cy)` with positive half-width `r` grid units. -/
def hat (cx cy : ℕ) (r : ℕ+) (x y : ℕ) : ℚ :=
  max 0 (1 - |(x : ℚ) - cx| / ((r : ℕ) : ℚ)) * max 0 (1 - |(y : ℚ) - cy| / ((r : ℕ) : ℚ))

/-- Differences of a grid function `ψ` at resolution `D` between the sampled corners
`(K.x0 D, K.y0 D)` and `(K.x0 D + K.w D, K.y0 D + K.w D)`, over the side length, in the
orientation of `rot ψ = (∂_y ψ, -∂_x ψ)`. The sampled points are the grid corners of `K` when
`K.l ≤ D`; for `K.l > D` the width `K.w D` truncates to `1` and the values carry no meaning.
Every statement here that uses it proves `K.l ≤ D` for its cells. -/
def rotNodal (D : ℕ) (ψ : ℕ → ℕ → ℚ) : Field := fun K s =>
  match s with
  | .west => (ψ (K.x0 D) (K.y0 D + K.w D) - ψ (K.x0 D) (K.y0 D)) / side K
  | .east => (ψ (K.x0 D + K.w D) (K.y0 D + K.w D) - ψ (K.x0 D + K.w D) (K.y0 D)) / side K
  | .south => -(ψ (K.x0 D + K.w D) (K.y0 D) - ψ (K.x0 D) (K.y0 D)) / side K
  | .north => -(ψ (K.x0 D + K.w D) (K.y0 D + K.w D) - ψ (K.x0 D) (K.y0 D + K.w D)) / side K

/-- On the witness table, every leaf of `diagonalMesh` has level at most
the resolution `2`, and on every leaf the target is the corner-difference field of the hat at
the grid point `(2,2)` of half-width `2`, the physical centre `(1/2, 1/2)`; the circulations of
`(1,1,1)` and `(1,0,0)` are those of a quarter of the half-width-one hats at `(3,3)` and
`(1,1)`. -/
theorem centreTarget_eq_rotNodal_hat :
    (∀ K ∈ diagonalMesh, K.l ≤ 2) ∧
      (∀ K ∈ diagonalMesh, ∀ s ∈ allSides, centreTarget K s = rotNodal 2 (hat 2 2 2) K s) ∧
      (∀ K ∈ diagonalMesh, ∀ s ∈ allSides,
        circ ⟨1, 1, 1⟩ K s = rotNodal 2 (fun x y => 1 / 4 * hat 3 3 1 x y) K s) ∧
      (∀ K ∈ diagonalMesh, ∀ s ∈ allSides,
        circ ⟨1, 0, 0⟩ K s = rotNodal 2 (fun x y => 1 / 4 * hat 1 1 1 x y) K s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Navier.HangingFaceFlux.Quadtree.LocalGlobal
