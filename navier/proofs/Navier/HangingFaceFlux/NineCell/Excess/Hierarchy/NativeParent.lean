import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.Coarsening

/-! Binding the split-parent calculation to the octree's actual child list,
strong face ties, rational face normals and physical energy. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

open Octree

noncomputable section

/-- Child on half `b` of axis `t`. The two transverse bits of `j` run over
the other axes in increasing order. -/
def columnChild (K : Cube) (t : Fin 3) (j : Fin 4) (b : Fin 2) : Cube :=
  let r : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
  let s : Fin 2 := ⟨j.val / 2, by have := j.isLt; omega⟩
  match t with
  | 0 => K.child b r s
  | 1 => K.child r b s
  | 2 => K.child r s b

private theorem columnChild_mem (K : Cube) (t : Fin 3) (j : Fin 4) (b : Fin 2) :
    columnChild K t j b ∈ K.children := by
  fin_cases t <;> fin_cases j <;> fin_cases b <;> simp [columnChild, Cube.children]

private theorem columnChild_onFace (K : Cube) (t : Fin 3) (j : Fin 4) :
    OnFace (K.l + 1) (columnChild K t j 0) t 1 (columnChild K t j 1) := by
  fin_cases t <;> fin_cases j <;>
    simp [columnChild, OnFace, AxisOpen, IvOpen, Cube.pos, Cube.idx, Cube.w, Cube.child]

/-- The middle value comes from the upper face of the lower child. Its
equality to the facing lower trace is provided by native strong matching. -/
def nativeColumn (K : Cube) (u : Flux) (t : Fin 3) (j : Fin 4) : Column :=
  ![(u (columnChild K t j 0) (faceIx t 0) : ℝ), (u (columnChild K t j 0) (faceIx t 1) : ℝ),
    (u (columnChild K t j 1) (faceIx t 1) : ℝ)]

private def nativeSegment (u : Flux) (c : Cube) (t : Fin 3) : ℝ :=
  segmentMass (u c (faceIx t 0)) (u c (faceIx t 1))

private theorem column_mass_eq (K : Cube) {L : List Cube} {u : Flux}
    (hm : ∀ c ∈ K.children, c ∈ L) (hs : Strong (K.l+1) L u) (t : Fin 3) (j : Fin 4) :
    columnMass (nativeColumn K u t j) =
      (nativeSegment u (columnChild K t j 0) t + nativeSegment u (columnChild K t j 1) t) / 2 := by
  have he := hs _ (hm _ (columnChild_mem K t j 0)) _ (hm _ (columnChild_mem K t j 1))
    t 1 (columnChild_onFace K t j)
  change u (columnChild K t j 0) (faceIx t 1) = u (columnChild K t j 1) (faceIx t 0) at he
  simp [columnMass, nativeColumn, nativeSegment, he]

private theorem children_sum_by_column (K : Cube) (g : Cube → Fin 3 → ℝ) :
    (K.children.map (fun c => ∑ t, g c t)).sum =
      ∑ t, ∑ j : Fin 4, (g (columnChild K t j 0) t + g (columnChild K t j 1) t) := by
  simp [Cube.children, Fin.sum_univ_three, Fin.sum_univ_four, columnChild, Cube.child]
  ring

private theorem native_energy_eq (L : List Cube) (u : Flux) :
    (energy L u 0 : ℝ) =
      (L.map (fun c => (side c : ℝ) ^ 3 * ∑ t, nativeSegment u c t)).sum := by
  induction L with
  | nil => simp [energy]
  | cons c L ih =>
    change (((_ + energy L u 0 : ℚ) : ℝ)) = _
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, List.map_cons, List.sum_cons, ih]
    simp [cast_cellSq, nativeSegment]

/-- The sum of the column masses with the correct volume is exactly the
existing rational octree energy on the eight children. -/
theorem native_parent_energy (K : Cube) {L : List Cube} {u : Flux}
    (hm : ∀ c ∈ K.children, c ∈ L) (hs : Strong (K.l+1) L u) :
    (energy K.children u 0 : ℝ) = (side K : ℝ) ^ 3 * ∑ t, parentMass (nativeColumn K u t) := by
  have hchild (c : Cube) (hc : c ∈ K.children) : (side c : ℝ) = (side K : ℝ) / 2 := by
    have hl := mem_children_level hc
    exact_mod_cast (show side c = side K / 2 by unfold side; rw [hl, pow_succ, div_div])
  rw [native_energy_eq]
  have hmap : K.children.map (fun c => (side c : ℝ) ^ 3 * ∑ t, nativeSegment u c t) =
      K.children.map (fun c => ((side K : ℝ) / 2) ^ 3 * ∑ t, nativeSegment u c t) := by
    exact List.map_congr_left fun c hc => by rw [hchild c hc]
  rw [hmap, List.sum_map_mul_left, children_sum_by_column]
  simp only [parentMass, column_mass_eq K hm hs, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- The separate coarse and complementary costs on an arbitrary split node
are bounded by four times the physical energy of its eight native children. -/
theorem native_parent_bounds (K : Cube) {L : List Cube} {u : Flux}
    (hm : ∀ c ∈ K.children, c ∈ L) (hs : Strong (K.l+1) L u) :
    let a := nativeColumn K u
    (side K : ℝ) ^ 3 * (∑ t, columnMass (interpolate (meanColumn (a t)))) ≤
        4 * (energy K.children u 0 : ℝ) ∧
      (side K : ℝ) ^ 3 * (∑ t, parentMass (fun j => a t j - interpolate (meanColumn (a t)))) ≤
        4 * (energy K.children u 0 : ℝ) := by
  dsimp only
  rw [native_parent_energy K hm hs]
  exact parent_cube_bounds (by unfold side; positivity) _

/-- Internal strong ties cancel in the sum of the eight child divergences.
The four-quarter averages used for the coarse parent are conservative. -/
theorem native_parent_conservation (K : Cube) {L : List Cube} {u : Flux}
    (hm : ∀ c ∈ K.children, c ∈ L) (hs : Strong (K.l+1) L u) (hd : Sourceless L u) :
    ∑ t, (meanColumn (nativeColumn K u t) 2 - meanColumn (nativeColumn K u t) 0) = 0 := by
  let g (c : Cube) (t : Fin 3) : ℝ := (u c (faceIx t 1) : ℝ) - (u c (faceIx t 0) : ℝ)
  have hdiv (c : Cube) (hc : c ∈ K.children) : ∑ t, g c t = 0 := by
    dsimp only [g]
    exact_mod_cast hd c (hm c hc)
  have hsum : (K.children.map (fun c => ∑ t, g c t)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hdiv c hc
  have pair (t : Fin 3) (j : Fin 4) :
      g (columnChild K t j 0) t + g (columnChild K t j 1) t =
        nativeColumn K u t j 2 - nativeColumn K u t j 0 := by
    have he := hs _ (hm _ (columnChild_mem K t j 0)) _ (hm _ (columnChild_mem K t j 1))
      t 1 (columnChild_onFace K t j)
    change u (columnChild K t j 0) (faceIx t 1) = u (columnChild K t j 1) (faceIx t 0) at he
    simp [g, nativeColumn, he]
  rw [children_sum_by_column] at hsum
  simp_rw [pair] at hsum
  have rescale (t : Fin 3) :
      meanColumn (nativeColumn K u t) 2 - meanColumn (nativeColumn K u t) 0 =
        (∑ j, (nativeColumn K u t j 2 - nativeColumn K u t j 0)) / 4 := by
    simp only [meanColumn, Fin.sum_univ_four]
    ring
  simp_rw [rescale]
  rw [← Finset.sum_div, hsum, zero_div]

/-- Exact rational endpoint average on a parent face, in positive-coordinate
orientation. -/
def faceAverage (K : Cube) (u : Flux) (t : Fin 3) (e : Fin 2) : ℚ :=
  (∑ j : Fin 4, u (columnChild K t j e) (faceIx t e)) / 4

/-- The six coefficients a checker can construct by rational arithmetic. -/
def averagedFaces (K : Cube) (u : Flux) : Fin 6 → ℚ :=
  ![faceAverage K u 0 0, faceAverage K u 0 1, faceAverage K u 1 0,
    faceAverage K u 1 1, faceAverage K u 2 0, faceAverage K u 2 1]

theorem averagedFaces_faceIx (K : Cube) (u : Flux) (t : Fin 3) (e : Fin 2) :
    averagedFaces K u (faceIx t e) = faceAverage K u t e := by
  fin_cases t <;> fin_cases e <;> rfl

private theorem cast_faceAverage (K : Cube) (u : Flux) (t : Fin 3) :
    (faceAverage K u t 0 : ℝ) = meanColumn (nativeColumn K u t) 0 ∧
      (faceAverage K u t 1 : ℝ) = meanColumn (nativeColumn K u t) 2 := by
  simp [faceAverage, meanColumn, nativeColumn, Fin.sum_univ_four]

/-- Coarsening and conservation for the six source-format rational
coefficients, using the original physical mass routine on both sides. -/
theorem averagedFaces_mass_and_conservation (K : Cube) {L : List Cube} {u : Flux}
    (hm : ∀ c ∈ K.children, c ∈ L) (hs : Strong (K.l+1) L u) (hd : Sourceless L u) :
    side K ^ 3 * cellSq (averagedFaces K u) ≤ 4 * energy K.children u 0 ∧
      ∑ t : Fin 3, (averagedFaces K u (faceIx t 1) - averagedFaces K u (faceIx t 0)) = 0 := by
  have hmass := (native_parent_bounds K hm hs).1
  have hcons := native_parent_conservation K hm hs hd
  simp only [interpolate_mass, ← (cast_faceAverage K u _).1, ← (cast_faceAverage K u _).2,
    ← averagedFaces_faceIx] at hmass hcons
  rw [← cast_cellSq] at hmass
  exact ⟨by exact_mod_cast hmass, by exact_mod_cast hcons⟩

/-- Native restriction of six parent coefficients to the faces of a child.
Only values on the eight children of `K` are used. -/
def restrictFaces (K : Cube) (f : Fin 6 → ℚ) : Flux := fun c =>
  let v (t : Fin 3) (e : Fin 2) :=
    if bitOf K c t = (e : ℕ) then f (faceIx t e)
    else (f (faceIx t 0) + f (faceIx t 1)) / 2
  ![v 0 0, v 0 1, v 1 0, v 1 1, v 2 0, v 2 1]

private theorem restrictFaces_faceIx (K c : Cube) (f : Fin 6 → ℚ) (t : Fin 3) (e : Fin 2) :
    restrictFaces K f c (faceIx t e) =
      if bitOf K c t = (e : ℕ) then f (faceIx t e)
      else (f (faceIx t 0) + f (faceIx t 1)) / 2 := by
  fin_cases t <;> fin_cases e <;> rfl

/-- Polynomial restriction to all eight children is isometric in the
original rational octree mass. -/
theorem restrictFaces_energy (K : Cube) (f : Fin 6 → ℚ) :
    energy K.children (restrictFaces K f) 0 = side K ^ 3 * cellSq f := by
  have hside (a b c : Fin 2) : side (K.child a b c) = side K / 2 := by
    change 1 / (2 : ℚ) ^ (K.l+1) = (1 / (2 : ℚ) ^ K.l) / 2
    rw [pow_succ, div_div]
  simp [energy, Cube.children, hside, cellSq, Fin.sum_univ_three, restrictFaces_faceIx,
    (bitOf_child ..).1, (bitOf_child ..).2.1, (bitOf_child ..).2.2]
  ring

/-- Face averaging is a left inverse of native polynomial restriction on
each parent, in the source face coordinates. -/
theorem averagedFaces_restrictFaces (K : Cube) (f : Fin 6 → ℚ) :
    averagedFaces K (restrictFaces K f) = f := by
  have avg (t : Fin 3) (e : Fin 2) : faceAverage K (restrictFaces K f) t e = f (faceIx t e) := by
    have sideBit (j : Fin 4) : bitOf K (columnChild K t j e) t = (e : ℕ) := by
      fin_cases t <;> simp [columnChild, bitOf, Cube.child]
    simp [faceAverage, restrictFaces_faceIx, sideBit]
  have fixed (t : Fin 3) (e : Fin 2) :
      averagedFaces K (restrictFaces K f) (faceIx t e) = f (faceIx t e) :=
    (averagedFaces_faceIx ..).trans (avg t e)
  funext i
  fin_cases i
  · exact fixed 0 0
  · exact fixed 0 1
  · exact fixed 1 0
  · exact fixed 1 1
  · exact fixed 2 0
  · exact fixed 2 1

/-- On the singleton root mesh the zero-boundary condition sets every normal
coordinate to zero and forces its physical energy to vanish. -/
theorem root_energy_zero {u : Flux} (boundary : BoundaryZero 0 [⟨0, 0, 0, 0⟩] u) :
    energy [⟨0, 0, 0, 0⟩] u 0 = 0 := by
  let K : Cube := ⟨0, 0, 0, 0⟩
  have hz (t : Fin 3) (e : Fin 2) : u K (faceIx t e) = 0 := by
    apply boundary K (by simp [K]) t e
    intro M hM
    have h : M = K := List.mem_singleton.mp hM
    subst M
    fin_cases t <;> fin_cases e <;> decide +kernel
  change energy [K] u 0 = 0
  simp [energy, cellSq, hz]

end
end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy
