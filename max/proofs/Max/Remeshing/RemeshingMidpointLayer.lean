import Max.Remeshing.RemeshingWhitneyScalarCR

/-!
# Zero transmission through a homogeneous midpoint layer

A Crouzeix–Raviart layer with zero wall values has free interior and section
midpoint values. Its homogeneous stiffness rows extend the section data into
the interior. If the extended cell means detect every section value, imposing
zero means kills the entire layer. The four-cell control below assembles those
rows from its rational vertices, including a cell failing the clipping test.
-/

namespace Max.RemeshingMidpointLayer

open Matrix

set_option autoImplicit false

/-- A checked extension gives the unique interior values for given section data. -/
theorem interior_eq_extension {K I Γ : Type*} [Field K] [Fintype I] [Fintype Γ]
    (A : Matrix I I K) (B Y : Matrix I Γ K) (hY : A * Y + B = 0)
    (hA : Function.Injective A.mulVec)
    (u : I → K) (v : Γ → K) (stiff : A *ᵥ u + B *ᵥ v = 0) : u = Y *ᵥ v := by
  have trial := congrArg (fun V : Matrix I Γ K => V *ᵥ v) hY
  simp only [add_mulVec, ← mulVec_mulVec, zero_mulVec] at trial
  exact hA (add_right_cancel (stiff.trans trial.symm))

/-- Uniqueness of the interior solve, followed by injectivity of the section-to-means map. -/
theorem layer_zero_of_extension {K I Γ T : Type*} [Field K] [Fintype I] [Fintype Γ]
    (A : Matrix I I K) (B : Matrix I Γ K) (C : Matrix T I K) (D : Matrix T Γ K)
    (Y : Matrix I Γ K) (hY : A * Y + B = 0)
    (hA : Function.Injective A.mulVec) (hM : Function.Injective (D + C * Y).mulVec)
    (u : I → K) (v : Γ → K) (stiff : A *ᵥ u + B *ᵥ v = 0)
    (means : C *ᵥ u + D *ᵥ v = 0) : u = 0 ∧ v = 0 := by
  have hu := interior_eq_extension A B Y hY hA u v stiff
  have hm : (D + C * Y) *ᵥ v = 0 := by
    rw [add_mulVec, ← mulVec_mulVec, ← hu, add_comm]
    exact means
  have hv : v = 0 := hM (by simpa only [mulVec_zero] using hm)
  exact ⟨by simp [hu, hv], hv⟩

/-- For square blocks, two nonzero determinants suffice. -/
theorem layer_zero_of_det {K I Γ : Type*} [Field K] [Fintype I] [DecidableEq I]
    [Fintype Γ] [DecidableEq Γ]
    (A : Matrix I I K) (B : Matrix I Γ K) (C : Matrix Γ I K) (D : Matrix Γ Γ K)
    (Y : Matrix I Γ K) (hY : A * Y + B = 0) (hA : A.det ≠ 0) (hM : (D + C * Y).det ≠ 0)
    (u : I → K) (v : Γ → K) (stiff : A *ᵥ u + B *ᵥ v = 0)
    (means : C *ᵥ u + D *ᵥ v = 0) : u = 0 ∧ v = 0 :=
  layer_zero_of_extension A B C D Y hY
    (mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)))
    (mulVec_injective_iff_isUnit.mpr
      ((D + C * Y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hM)))
    u v stiff means

open RemeshingWhitneyControls (Mat realMat realMat_mul realMat_mulVec realVec)
open RemeshingWhitneyNoDwellGeometry (PointQ dot)
open WhitneyWriteHaloControlsGeometry (area gradient triangleDet)

/-- The inner section consists of consecutive vertices 0, 1, 2.
The outer section has their doubles 3, 4, 5. -/
def vertex : Fin 6 → PointQ := ![(3, 0), (1, 1), (-3, 0), (6, 0), (2, 2), (-6, 0)]

/-- The high bit selects the first sector diagonal. A zero bit joins the
inner endpoint of its sector to the next outer endpoint. -/
def face (d : Fin 4) : Fin 4 → Fin 3 → Fin 6 :=
  ![if d < 2 then ![0, 3, 4] else ![0, 3, 1],
    if d < 2 then ![0, 4, 1] else ![1, 3, 4],
    if d.val % 2 = 0 then ![1, 4, 5] else ![1, 4, 2],
    if d.val % 2 = 0 then ![1, 5, 2] else ![2, 4, 5]]

abbrev Edge := Fin 6 × Fin 6

def interiorEdge (d : Fin 4) : Fin 3 → Edge :=
  ![if d < 2 then (0, 4) else (1, 3), (1, 4),
    if d.val % 2 = 0 then (1, 5) else (2, 4)]

/-- Section values are ordered inner first. Wall edges 03 and 25 have value zero. -/
def sectionEdge : Fin 4 → Edge := ![(0, 1), (1, 2), (3, 4), (4, 5)]

def wallEdge : Fin 2 → Edge := ![(0, 3), (2, 5)]

private def opposite (t : Fin 3 → Fin 6) : Fin 3 → Edge :=
  ![(t 1, t 2), (t 2, t 0), (t 0, t 1)]

private def uses (t : Fin 3 → Fin 6) (e : Edge) (i : Fin 3) : Bool :=
  let pair := opposite t i
  decide (e = pair ∨ e = pair.swap)

private def basisGradient (points : Fin 6 → PointQ) (t : Fin 3 → Fin 6) (e : Edge) : PointQ :=
  ∑ i, if uses t e i then (-2 : ℚ) • gradient (points ∘ t) i else 0

/-- The three internal rows include every shared side. Each section and wall
side occurs once, and the three directories partition each face's midpoints. -/
theorem edge_directory (d : Fin 4) :
    let count (e : Edge) := ∑ f : Fin 4, ∑ i : Fin 3, if uses (face d f) e i then 1 else 0
    (∀ j, count (interiorEdge d j) = (2 : ℕ)) ∧
    (∀ j, count (sectionEdge j) = 1) ∧ (∀ j, count (wallEdge j) = 1) ∧
    (∀ f i, (∑ j, if uses (face d f) (interiorEdge d j) i then 1 else 0) +
      (∑ j, if uses (face d f) (sectionEdge j) i then 1 else 0) +
      (∑ j, if uses (face d f) (wallEdge j) i then 1 else 0) = (1 : ℕ)) := by
  fin_cases d <;> decide +kernel

/-- Unit scalar CR stiffness, from the area and Cartesian gradients of the
opposite-vertex basis functions 1 − 2λᵢ. -/
def stiffnessBlockAt {m n : ℕ} (points : Fin 6 → PointQ) (d : Fin 4)
    (rows : Fin m → Edge) (cols : Fin n → Edge) : Mat m n :=
  of fun i j => ∑ f : Fin 4, let t := face d f
    area (points ∘ t) * dot (basisGradient points t (rows i)) (basisGradient points t (cols j))

def stiffnessBlock {m n : ℕ} (d : Fin 4) (rows : Fin m → Edge) (cols : Fin n → Edge) : Mat m n :=
  stiffnessBlockAt vertex d rows cols

/-- Each of a triangle's three midpoint coordinates contributes one third of
the affine cell mean. -/
def meansBlock {n : ℕ} (d : Fin 4) (cols : Fin n → Edge) : Mat 4 n :=
  of fun f j => ∑ i : Fin 3, if uses (face d f) (cols j) i then 1 / 3 else 0

def interior (d : Fin 4) : Mat 3 3 := stiffnessBlock d (interiorEdge d) (interiorEdge d)
def coupling (d : Fin 4) : Mat 3 4 := stiffnessBlock d (interiorEdge d) sectionEdge
def interiorMeans (d : Fin 4) : Mat 4 3 := meansBlock d (interiorEdge d)
def sectionMeans (d : Fin 4) : Mat 4 4 := meansBlock d sectionEdge

/-- Rational extension candidates; the assembled equations below verify all columns. -/
def extension (d : Fin 4) : Mat 3 4 :=
  ![!![1822/2985, -232/2985, 1672/2985, 518/2985;
       115/199, -116/199, 40/199, 259/199;
       -92/2985, 1247/2985, -32/2985, 947/2985],
    !![1087/1788, -127/1788, 250/447, 77/447;
       667/1192, -635/1192, 29/149, 385/298;
       161/1788, 751/1788, 14/447, 319/447],
    !![737/2463, -116/2463, 662/2463, 259/2463;
       275/821, -754/821, -425/1642, 3367/1642;
       -44/2463, 1073/2463, 34/2463, 683/2463],
    !![1793/6009, -254/6009, 1619/6009, 616/6009;
       638/2003, -1651/2003, -493/2003, 4004/2003;
       308/6009, 2242/6009, -238/6009, 4972/6009]] d

def extendedMeans (d : Fin 4) : Mat 4 4 := sectionMeans d + interiorMeans d * extension d

theorem positive_faces (d f : Fin 4) : 0 < triangleDet (vertex ∘ face d f) := by
  fin_cases d <;> fin_cases f <;> decide +kernel

theorem extension_columns (d : Fin 4) : interior d * extension d + coupling d = 0 := by
  fin_cases d <;> decide +kernel

theorem interior_determinants (d : Fin 4) :
    (interior d).det = ![3980/9, 2384/9, 13136/9, 8012/9] d := by
  rw [det_fin_three]
  fin_cases d <;> decide +kernel

theorem section_determinants (d : Fin 4) :
    (extendedMeans d).det = ![-620/5373, 155/4023, 5692/66501, 1780/162243] d := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  fin_cases d <;> decide +kernel

/-- A face in the 00 motif fails the strict local clipping condition.
The test vector (0,−1,1) and its positive part use opposite-vertex order. -/
theorem clipping_counterexample :
    let p := vertex ∘ face 0 2
    let K : Mat 3 3 := of fun i j => 4 * area p * dot (gradient p i) (gradient p j)
    let x : Fin 3 → ℚ := ![0, -1, 1]
    (∑ i, x i) = 0 ∧ (fun i => max (x i) 0) ⬝ᵥ (K *ᵥ x) = -2 := by decide +kernel

private theorem realMat_add {m n : ℕ} (A B : Mat m n) :
    realMat (A + B) = realMat A + realMat B := by
  ext i j
  exact map_add (Rat.castHom ℝ) (A i j) (B i j)

private theorem realMat_det {n : ℕ} (A : Mat n n) :
    (realMat A).det = (A.det : ℝ) := ((Rat.castHom ℝ).map_det A).symm

/-- All real-valued interior and section coordinates vanish, for each diagonal choice. -/
theorem four_cell_layer_zero (d : Fin 4) (u : Fin 3 → ℝ) (v : Fin 4 → ℝ)
    (stiff : realMat (interior d) *ᵥ u + realMat (coupling d) *ᵥ v = 0)
    (means : realMat (interiorMeans d) *ᵥ u + realMat (sectionMeans d) *ᵥ v = 0) :
    u = 0 ∧ v = 0 := by
  apply layer_zero_of_det _ _ _ _ (realMat (extension d)) _ _ _ u v stiff means
  · rw [← realMat_mul, ← realMat_add, extension_columns]
    ext i j
    exact map_zero (Rat.castHom ℝ)
  · rw [realMat_det]
    have h : (interior d).det ≠ 0 := by
      rw [interior_determinants]
      fin_cases d <;> decide +kernel
    exact_mod_cast h
  · rw [← realMat_mul, ← realMat_add]
    change (realMat (extendedMeans d)).det ≠ 0
    rw [realMat_det]
    have h : (extendedMeans d).det ≠ 0 := by
      rw [section_determinants]
      fin_cases d <;> decide +kernel
    exact_mod_cast h

/-- A common nonzero material factor on every stiffness row leaves the same conclusion. -/
theorem four_cell_layer_zero_scaled (a : ℝ) (ha : a ≠ 0)
    (d : Fin 4) (u : Fin 3 → ℝ) (v : Fin 4 → ℝ)
    (stiff : a • (realMat (interior d) *ᵥ u + realMat (coupling d) *ᵥ v) = 0)
    (means : realMat (interiorMeans d) *ᵥ u + realMat (sectionMeans d) *ᵥ v = 0) :
    u = 0 ∧ v = 0 :=
  four_cell_layer_zero d u v ((smul_eq_zero.mp stiff).resolve_left ha) means

/-- To use the layer as a separating section, the source-free exterior must have
an injective Dirichlet stiffness and homogeneous equations coupled to this
section. Any linear observation of its solution, including a hole period once
identified with such an observation, then vanishes. -/
theorem exterior_observation_zero {ι : Type*} [Fintype ι]
    (d : Fin 4) (u : Fin 3 → ℝ) (v : Fin 4 → ℝ)
    (stiff : realMat (interior d) *ᵥ u + realMat (coupling d) *ᵥ v = 0)
    (means : realMat (interiorMeans d) *ᵥ u + realMat (sectionMeans d) *ᵥ v = 0)
    (K : Matrix ι ι ℝ) (B : Matrix ι (Fin 4) ℝ) (unique : Function.Injective K.mulVec)
    (w : ι → ℝ) (exterior : K *ᵥ w + B *ᵥ v = 0) (observe : (ι → ℝ) →ₗ[ℝ] ℝ) :
    observe w = 0 := by
  have hv := (four_cell_layer_zero d u v stiff means).2
  have hw : w = 0 := unique (by simpa [hv] using exterior)
  simp [hw]

namespace OffsetLayer

/-- The outer section is twice the inner one. Both diagonals go from an
inner wall vertex to the outer middle vertex. -/
def points : Fin 6 → PointQ := ![(343, 0), (245, 35), (-150, 0), (686, 0), (490, 70), (-300, 0)]

def interiorStiffness : Mat 3 3 := stiffnessBlockAt points 1 (interiorEdge 1) (interiorEdge 1)
def sectionStiffness : Mat 3 4 := stiffnessBlockAt points 1 (interiorEdge 1) sectionEdge

/-- The two diagonal values and the shared radial value, in the order
right diagonal, radial, left diagonal. -/
def modeInterior : Fin 3 → ℚ := ![2058 / 647, 1, -384 / 4529]

private def sectionFromInterior : Mat 4 3 := !![-1, -1, 0; 0, -1, -1; -1, 0, 0; 0, 0, -1]

def modeSection : Fin 4 → ℚ := sectionFromInterior *ᵥ modeInterior

theorem positive_faces (f : Fin 4) : 0 < triangleDet (points ∘ face 1 f) := by
  fin_cases f <;> decide +kernel

/-- With the two wall midpoint values zero, the exact mode has zero mean
in each cell and zero residual on every internal stiffness row. -/
theorem mode_matches :
    interiorStiffness *ᵥ modeInterior + sectionStiffness *ᵥ modeSection = 0 ∧
    interiorMeans 1 *ᵥ modeInterior + sectionMeans 1 *ᵥ modeSection = 0 ∧
    modeInterior 1 = 1 := by decide +kernel

private theorem section_means_det : (sectionMeans 1).det ≠ 0 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  decide +kernel

private theorem section_extension :
    sectionMeans 1 * sectionFromInterior + interiorMeans 1 = 0 := by decide +kernel

private def reducedRows : Mat 3 3 := !![647/245, -42/5, 0; -128/49, 0, -98; 0, 256/7, 1294/3]

private theorem reduced_stiffness :
    interiorStiffness + sectionStiffness * sectionFromInterior = reducedRows := by decide +kernel

/-- The shared radial value determines the entire real homogeneous mode. -/
theorem mode_of_matching_rows (u : Fin 3 → ℝ) (v : Fin 4 → ℝ)
    (stiff : realMat interiorStiffness *ᵥ u + realMat sectionStiffness *ᵥ v = 0)
    (means : realMat (interiorMeans 1) *ᵥ u + realMat (sectionMeans 1) *ᵥ v = 0) :
    u = u 1 • (fun i => (modeInterior i : ℝ)) ∧
    v = u 1 • (fun i => (modeSection i : ℝ)) := by
  have trace : v = realMat sectionFromInterior *ᵥ u := by
    refine interior_eq_extension (realMat (sectionMeans 1)) (realMat (interiorMeans 1))
      (realMat sectionFromInterior) ?_ ?_ v u ?_
    · rw [← realMat_mul, ← realMat_add, section_extension]
      ext i j
      exact map_zero (Rat.castHom ℝ)
    · have detNonzero : (realMat (sectionMeans 1)).det ≠ 0 := by
        rw [realMat_det]
        exact_mod_cast section_means_det
      exact mulVec_injective_iff_isUnit.mpr
        ((realMat (sectionMeans 1)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr detNonzero))
    · simpa only [add_comm] using means
  have reduced : realMat reducedRows *ᵥ u = 0 := by
    rw [← reduced_stiffness, realMat_add, realMat_mul, add_mulVec, ← mulVec_mulVec, ← trace]
    exact stiff
  have right := congrFun reduced 0
  have left := congrFun reduced 2
  simp only [realMat, Matrix.map_apply, mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    at right left
  rw [show reducedRows 0 0 = 647/245 by decide +kernel,
    show reducedRows 0 1 = -42/5 by decide +kernel,
    show reducedRows 0 2 = 0 by decide +kernel] at right
  rw [show reducedRows 2 0 = 0 by decide +kernel,
    show reducedRows 2 1 = 256/7 by decide +kernel,
    show reducedRows 2 2 = 1294/3 by decide +kernel] at left
  norm_num at right left
  have internalMode : u = u 1 • (fun i => (modeInterior i : ℝ)) := by
    funext i
    fin_cases i
    · change u 0 = u 1 * (modeInterior 0 : ℝ)
      norm_num [modeInterior]
      linarith only [right]
    · simp [modeInterior, Pi.smul_apply, smul_eq_mul]
    · change u 2 = u 1 * (modeInterior 2 : ℝ)
      rw [show modeInterior 2 = -384/4529 by decide +kernel]
      norm_num
      linarith only [left]
  refine ⟨internalMode, ?_⟩
  calc
    v = realMat sectionFromInterior *ᵥ u := trace
    _ = realMat sectionFromInterior *ᵥ (u 1 • realVec modeInterior) :=
      congrArg (realMat sectionFromInterior).mulVec internalMode
    _ = u 1 • realVec modeSection := by rw [mulVec_smul, realMat_mulVec, modeSection]

/-- Adjacent copies with these same rows cannot match a nonzero section.
The obstruction already follows from midpoint continuity at their join. -/
theorem two_layers_zero {u₁ u₂ : Fin 3 → ℝ} {v₁ v₂ : Fin 4 → ℝ}
    (stiff₁ : realMat interiorStiffness *ᵥ u₁ + realMat sectionStiffness *ᵥ v₁ = 0)
    (stiff₂ : realMat interiorStiffness *ᵥ u₂ + realMat sectionStiffness *ᵥ v₂ = 0)
    (means₁ : realMat (interiorMeans 1) *ᵥ u₁ + realMat (sectionMeans 1) *ᵥ v₁ = 0)
    (means₂ : realMat (interiorMeans 1) *ᵥ u₂ + realMat (sectionMeans 1) *ᵥ v₂ = 0)
    (right : v₁ 2 = v₂ 0) (left : v₁ 3 = v₂ 1) :
    u₁ = 0 ∧ v₁ = 0 ∧ u₂ = 0 ∧ v₂ = 0 := by
  obtain ⟨iu₁, iv₁⟩ := mode_of_matching_rows u₁ v₁ stiff₁ means₁
  obtain ⟨iu₂, iv₂⟩ := mode_of_matching_rows u₂ v₂ stiff₂ means₂
  rw [iv₁, iv₂] at right left
  change u₁ 1 * (modeSection 2 : ℝ) = u₂ 1 * (modeSection 0 : ℝ) at right
  change u₁ 1 * (modeSection 3 : ℝ) = u₂ 1 * (modeSection 1 : ℝ) at left
  rw [show modeSection 2 = -2058/647 by decide +kernel,
    show modeSection 0 = -2705/647 by decide +kernel] at right
  rw [show modeSection 3 = 384/4529 by decide +kernel,
    show modeSection 1 = -4145/4529 by decide +kernel] at left
  norm_num at right left
  have radial₁ : u₁ 1 = 0 := by linarith only [right, left]
  have radial₂ : u₂ 1 = 0 := by linarith only [right, left]
  simp only [radial₁, radial₂, zero_smul] at iu₁ iv₁ iu₂ iv₂
  exact ⟨iu₁, iv₁, iu₂, iv₂⟩

private def outerIndex : Fin 2 → Fin 4 := ![2, 3]

private def outerInterior : Mat 2 3 :=
  stiffnessBlockAt points 1 (sectionEdge ∘ outerIndex) (interiorEdge 1)

private def outerSection : Mat 2 4 :=
  stiffnessBlockAt points 1 (sectionEdge ∘ outerIndex) sectionEdge

/-- Pair the outer section values with their outward stiffness residuals. -/
noncomputable def outerWork (u : Fin 3 → ℝ) (v : Fin 4 → ℝ) : ℝ :=
  (fun i => v (outerIndex i)) ⬝ᵥ
    (realMat outerInterior *ᵥ u + realMat outerSection *ᵥ v)

theorem mode_outer_work :
    outerWork (realVec modeInterior) (realVec modeSection) = 12860603088 / 717914435 := by
  let values := fun i => modeSection (outerIndex i)
  let residual := outerInterior *ᵥ modeInterior + outerSection *ᵥ modeSection
  have value : values ⬝ᵥ residual = 12860603088 / 717914435 := by decide +kernel
  unfold outerWork
  rw [realMat_mulVec, realMat_mulVec]
  have assembled : realVec (outerInterior *ᵥ modeInterior) + realVec (outerSection *ᵥ modeSection) =
      realVec residual := by
    funext i
    simp [realVec, residual]
  rw [assembled]
  calc
    realVec values ⬝ᵥ realVec residual = ((values ⬝ᵥ residual : ℚ) : ℝ) :=
      ((Rat.castHom ℝ).map_dotProduct values residual).symm
    _ = _ := by rw [value]; norm_num

private theorem outerWork_smul (t : ℝ) (u : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    outerWork (t • u) (t • v) = t^2 * outerWork u v := by
  simp only [outerWork, mulVec_smul, ← smul_add]
  change (t • (fun i => v (outerIndex i))) ⬝ᵥ
    (t • (realMat outerInterior *ᵥ u + realMat outerSection *ᵥ v)) = _
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- A matched exterior with nonnegative energy requires nonpositive layer
work at the joined section. This layer then has only the zero mode. -/
theorem mode_zero_of_passive_exterior {u : Fin 3 → ℝ} {v : Fin 4 → ℝ}
    (stiff : realMat interiorStiffness *ᵥ u + realMat sectionStiffness *ᵥ v = 0)
    (means : realMat (interiorMeans 1) *ᵥ u + realMat (sectionMeans 1) *ᵥ v = 0)
    (nonpositive : outerWork u v ≤ 0) : u = 0 ∧ v = 0 := by
  obtain ⟨iu, iv⟩ := mode_of_matching_rows u v stiff means
  have work : outerWork u v = (u 1)^2 * outerWork (realVec modeInterior) (realVec modeSection) :=
    (congrArg₂ outerWork iu iv).trans (outerWork_smul _ _ _)
  rw [work, mode_outer_work] at nonpositive
  have radial : u 1 = 0 := by
    by_contra nonzero
    nlinarith only [nonpositive, sq_pos_of_ne_zero nonzero]
  simp only [radial, zero_smul] at iu iv
  exact ⟨iu, iv⟩

end OffsetLayer
end Max.RemeshingMidpointLayer

/-- info: 'Max.RemeshingMidpointLayer.layer_zero_of_extension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointLayer.layer_zero_of_extension

/-- info: 'Max.RemeshingMidpointLayer.four_cell_layer_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointLayer.four_cell_layer_zero

/-- info: 'Max.RemeshingMidpointLayer.exterior_observation_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointLayer.exterior_observation_zero

/-- info: 'Max.RemeshingMidpointLayer.OffsetLayer.two_layers_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointLayer.OffsetLayer.two_layers_zero

/-- info: 'Max.RemeshingMidpointLayer.OffsetLayer.mode_zero_of_passive_exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointLayer.OffsetLayer.mode_zero_of_passive_exterior
