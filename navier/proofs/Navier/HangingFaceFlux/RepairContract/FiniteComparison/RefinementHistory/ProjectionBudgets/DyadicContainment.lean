import Navier.HangingFaceFlux.Quadtree.Charts

/-! Dyadic interior overlap and exact coarse ancestry in finest-grid coordinates.
The cell indices are unrestricted. The same arithmetic applies across any fixed
collection of grid-aligned roots. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.DyadicContainment

open Navier.HangingFaceFlux.Quadtree
open Cell

/-- The closed-open unit squares of the common integer grid detect every interior
overlap. The larger lower coordinate in each axis provides a shared grid point. -/
theorem overlap_iff_shared_point {D : ℕ} {K M : Cell} :
    Overlap D K M ↔ ∃ x y, Contains D K x y ∧ Contains D M x y := by
  have hK := K.w_pos D
  have hM := M.w_pos D
  constructor
  · intro h
    unfold Overlap at h
    refine ⟨max (K.x0 D) (M.x0 D), max (K.y0 D) (M.y0 D), ?_, ?_⟩ <;>
      unfold Contains <;> omega
  · rintro ⟨x, y, a, b⟩
    unfold Contains at a b
    unfold Overlap
    omega

/-- Equal opposing endpoints on either axis give disjoint interiors, including a
shared face segment or corner. -/
theorem not_overlap_of_touching {D : ℕ} {K M : Cell}
    (touch : K.x0 D + K.w D = M.x0 D ∨ M.x0 D + M.w D = K.x0 D ∨
      K.y0 D + K.w D = M.y0 D ∨ M.y0 D + M.w D = K.y0 D) : ¬ Overlap D K M := by
  unfold Overlap
  omega

/-- The cell obtained by floor-dividing both indices to the specified coarser level. -/
def ancestorAt (M : Cell) (level : ℕ) (_coarser : level ≤ M.l) : Cell :=
  ⟨level, M.i / 2 ^ (M.l - level), M.j / 2 ^ (M.l - level)⟩

/-- Every finest-grid point of a fine cell has the same coarse ancestor. -/
theorem ancestorAt_contains {D level x y : ℕ} {M : Cell} (coarser : level ≤ M.l)
    (depth : M.l ≤ D) (h : Contains D M x y) : Contains D (ancestorAt M level coarser) x y := by
  obtain ⟨hx, hy⟩ := contains_div h
  exact contains_of_div (div_coarser coarser depth hx) (div_coarser coarser depth hy)

private theorem contains_origin (D : ℕ) (M : Cell) : Contains D M (M.x0 D) (M.y0 D) := by
  have hw := M.w_pos D
  unfold Contains
  omega

/-- At a prescribed coarser level an overlapping cell is exactly the arithmetic
ancestor, and that ancestor always meets the fine cell in its interior. -/
theorem overlap_iff_eq_ancestorAt {D : ℕ} {K M : Cell} (levels : K.l ≤ M.l) (depth : M.l ≤ D) :
    Overlap D K M ↔ K = ancestorAt M K.l levels := by
  constructor
  · intro overlap
    obtain ⟨x, y, hK, hM⟩ := overlap_iff_shared_point.mp overlap
    obtain ⟨kx, ky⟩ := contains_div hK
    obtain ⟨mx, my⟩ := contains_div hM
    exact Cell.ext rfl (kx.symm.trans (div_coarser levels depth mx))
      (ky.symm.trans (div_coarser levels depth my))
  · intro same
    have origin := contains_origin D M
    have hK := ancestorAt_contains levels depth origin
    exact overlap_iff_shared_point.mpr ⟨_, _, same.symm ▸ hK, origin⟩

/-- An overlapping coarser cell contains every finest-grid point of its finer cell. -/
theorem contains_of_overlap {D : ℕ} {K M : Cell} (levels : K.l ≤ M.l) (depth : M.l ≤ D)
    (overlap : Overlap D K M) {x y : ℕ} (point : Contains D M x y) : Contains D K x y :=
  (overlap_iff_eq_ancestorAt levels depth).mp overlap ▸ ancestorAt_contains levels depth point

/-- The coarse ancestor is the unique cell at that level containing every point
of the finer cell. -/
theorem existsUnique_containing {D level : ℕ} (M : Cell) (coarser : level ≤ M.l) (depth : M.l ≤ D) :
    ∃! K : Cell, K.l = level ∧ ∀ x y, Contains D M x y → Contains D K x y := by
  refine ⟨ancestorAt M level coarser, ⟨rfl, fun _ _ => ancestorAt_contains coarser depth⟩, ?_⟩
  rintro K ⟨hlevel, contained⟩
  have origin := contains_origin D M
  have overlap := overlap_iff_shared_point.mpr ⟨_, _, contained _ _ origin, origin⟩
  have same := (overlap_iff_eq_ancestorAt (hlevel ▸ coarser) depth).mp overlap
  simpa only [ancestorAt, hlevel] using same

/-- Two equal-level cells with overlapping interiors coincide. -/
theorem eq_of_equal_level_overlap {D : ℕ} {K M : Cell} (levels : K.l = M.l) (depth : M.l ≤ D)
    (overlap : Overlap D K M) : K = M := by
  simpa [ancestorAt, levels] using (overlap_iff_eq_ancestorAt levels.le depth).mp overlap

/-- Overlapping cells must belong to the same root at every common coarser
level, regardless of either cell's integer indices. -/
theorem same_root_of_overlap {D rootLevel : ℕ} {K M : Cell} (kRoot : rootLevel ≤ K.l)
    (mRoot : rootLevel ≤ M.l) (kDepth : K.l ≤ D) (mDepth : M.l ≤ D) (overlap : Overlap D K M) :
    ancestorAt K rootLevel kRoot = ancestorAt M rootLevel mRoot := by
  obtain ⟨x, y, hk, hm⟩ := overlap_iff_shared_point.mp overlap
  exact eq_of_equal_level_overlap rfl (mRoot.trans mDepth) (overlap_iff_shared_point.mpr
    ⟨x, y, ancestorAt_contains kRoot kDepth hk, ancestorAt_contains mRoot mDepth hm⟩)

/-- If an overlapping target extends beyond a starting cell, it is the exact
strict ancestor of that starting cell. -/
theorem strict_ancestor_of_not_contained {D : ℕ} {target start : Cell} (ht : target.l ≤ D)
    (hs : start.l ≤ D) (overlap : Overlap D target start)
    (outside : ¬ ∀ x y, Contains D target x y → Contains D start x y) :
    ∃ h : target.l < start.l, target = ancestorAt start target.l h.le := by
  have strict : target.l < start.l := by
    by_contra! h
    exact outside (fun _ _ => contains_of_overlap h ht (overlap_symm.mp overlap))
  exact ⟨strict, (overlap_iff_eq_ancestorAt strict.le hs).mp overlap⟩

/-- Enumerate the strict ancestors of the starting leaves down to and including
the fixed root level. Shared ancestors occur once. -/
def strictAncestors (rootLevel : ℕ) (leaves : Finset Cell) : Finset Cell :=
  leaves.biUnion fun M => (Finset.Ico rootLevel M.l).attach.image fun level =>
    ancestorAt M level.val (Finset.mem_Ico.mp level.property).2.le

theorem mem_strictAncestors_iff {rootLevel : ℕ} {leaves : Finset Cell} {K : Cell} :
    K ∈ strictAncestors rootLevel leaves ↔ rootLevel ≤ K.l ∧
      ∃ M ∈ leaves, ∃ h : K.l < M.l, K = ancestorAt M K.l h.le := by
  constructor
  · intro hk
    obtain ⟨M, hm, hk⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨⟨level, hl⟩, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨root, strict⟩ := Finset.mem_Ico.mp hl
    exact ⟨root, M, hm, strict, rfl⟩
  · rintro ⟨root, M, hm, strict, eq⟩
    refine Finset.mem_biUnion.mpr ⟨M, hm, Finset.mem_image.mpr ?_⟩
    exact ⟨⟨K.l, Finset.mem_Ico.mpr ⟨root, strict⟩⟩, Finset.mem_attach _ _, eq.symm⟩

/-- For two actual tilings, a target leaf at or below the chosen root lies in
a starting leaf or belongs to the finite strict-ancestor set of the starting mesh. -/
theorem classify_target_leaf {D rootLevel : ℕ} {start target : List Cell} (hs : Tiles D start)
    (ht : Tiles D target) {K : Cell} (hk : K ∈ target) (root : rootLevel ≤ K.l) :
    (∃ M ∈ start, ∀ x y, Contains D K x y → Contains D M x y) ∨
      K ∈ strictAncestors rootLevel start.toFinset := by
  obtain ⟨level, hi, hj⟩ := ht.1 K hk
  have bx := x0_add_w_le level hi
  have by' := y0_add_w_le level hj
  have positive := K.w_pos D
  obtain ⟨M, hm, point⟩ := tiles_cover hs (x := K.x0 D) (y := K.y0 D) (by omega) (by omega)
  have overlap := overlap_iff_shared_point.mpr ⟨_, _, contains_origin D K, point⟩
  by_cases levels : M.l ≤ K.l
  · exact Or.inl ⟨M, hm, fun _ _ => contains_of_overlap levels level (overlap_symm.mp overlap)⟩
  · have strict := Nat.lt_of_not_ge levels
    exact Or.inr (mem_strictAncestors_iff.mpr ⟨root, M, List.mem_toFinset.mpr hm, strict,
      (overlap_iff_eq_ancestorAt strict.le (hs.1 M hm).1).mp overlap⟩)

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.DyadicContainment
