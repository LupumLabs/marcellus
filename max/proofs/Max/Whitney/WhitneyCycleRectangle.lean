import Max.Whitney.WhitneyWriteHaloControlsGeometry
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic

/-!
# Rectangular Whitney projection cycle

Both diagonal triangulations use the same Cartesian coordinates, unit material,
and every oriented edge degree of freedom. The common star is an integration
mesh. The two zero-mean constraints and the signed readout use the fixed test
fields `(1, 0)`, `(0, 1)`, and `(x, 0)` throughout.
-/

namespace Max.WhitneyCycleRectangle

open Matrix MeasureTheory
open RemeshingWhitneyControls (Mat realMat realMat_mul realMat_one squaredEnergy)
open RemeshingWhitneyNoDwellGeometry (Point PointQ affineInterpolation dot point referenceBarycentric)
open WhitneyWriteHaloControlsGeometry (Mesh carrier chart chart_apply curl electricInjection
  electricMass facePoints gradient triangleDet whitney whitney_interpolation whitneyQ)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def corners : Fin 4 → PointQ := ![(0, 0), (2, 0), (2, 1), (0, 1)]

def starVertices : Fin 5 → PointQ := ![(0, 0), (2, 0), (2, 1), (0, 1), (1, 1 / 2)]

def meshA : Mesh 4 5 2 :=
  ⟨corners, ![(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)], ![![0, 1, 2], ![0, 2, 3]], fun _ => 1⟩

def meshB : Mesh 4 5 2 :=
  ⟨corners, ![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)], ![![0, 1, 3], ![1, 2, 3]], fun _ => 1⟩

def meshS : Mesh 5 8 4 :=
  ⟨starVertices, ![(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4)],
    ![![0, 1, 4], ![1, 2, 4], ![2, 3, 4], ![3, 0, 4]], fun _ => 1⟩

theorem oriented_faces :
    (∀ i, triangleDet (facePoints meshA i) = 2) ∧
    (∀ i, triangleDet (facePoints meshB i) = 2) ∧
    (∀ i, triangleDet (facePoints meshS i) = 1) := by
  decide +kernel

theorem diagonal_intersection :
    starVertices 4 = (1 / 2 : ℚ) • (corners 0 + corners 2) ∧
    starVertices 4 = (1 / 2 : ℚ) • (corners 1 + corners 3) := by
  decide +kernel

def parentA : Fin 4 → Fin 2 := ![0, 0, 1, 1]
def parentB : Fin 4 → Fin 2 := ![0, 1, 1, 0]

section RectangleGeometry

def rectangle : Set Point := {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

private def risingSide (i : Fin 2) (p : Point) : Prop :=
  if i = 0 then 2 * p.2 ≤ p.1 else p.1 ≤ 2 * p.2

private def fallingSide (i : Fin 2) (p : Point) : Prop :=
  if i = 0 then p.1 + 2 * p.2 ≤ 2 else 2 ≤ p.1 + 2 * p.2

private noncomputable def chartCoordinates (p : Fin 3 → PointQ) (x : Point) : Point :=
  (dot (point (gradient p 1)) (x - point (p 0)),
    dot (point (gradient p 2)) (x - point (p 0)))

private theorem chart_coordinates (p : Fin 3 → PointQ) (hd : triangleDet p ≠ 0) :
    (∀ x, chartCoordinates p (chart p x) = x) ∧
    (∀ x, chart p (chartCoordinates p x) = x) := by
  have hn : (triangleDet p : ℝ) ≠ 0 := by exact_mod_cast hd
  constructor <;> intro x <;> rw [chart_apply] <;>
    ext <;> simp [chartCoordinates, gradient, dot, point, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  all_goals
    field_simp [hn]
    unfold triangleDet WhitneyWriteHaloControlsGeometry.det
    simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring

private theorem carrier_iff (p : Fin 3 → PointQ) (hd : triangleDet p ≠ 0) (x : Point) :
    x ∈ carrier p ↔ chartCoordinates p x ∈ TetrahedronMoments.triangle 1 := by
  obtain ⟨left, right⟩ := chart_coordinates p hd
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [left]
  · intro hx
    exact ⟨chartCoordinates p x, hx, right x⟩

private theorem carrier_A (i : Fin 2) (p : Point) :
    p ∈ carrier (facePoints meshA i) ↔ p ∈ rectangle ∧ risingSide i p := by
  have oriented : triangleDet (facePoints meshA i) ≠ 0 := by rw [oriented_faces.1 i]; norm_num
  rw [carrier_iff _ oriented]
  fin_cases i <;>
    norm_num [rectangle, risingSide, chartCoordinates, gradient, dot, point, facePoints, meshA,
      corners, triangleDet, WhitneyWriteHaloControlsGeometry.det, TetrahedronMoments.triangle,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  all_goals
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨by linarith, by linarith, by linarith⟩

private theorem carrier_B (i : Fin 2) (p : Point) :
    p ∈ carrier (facePoints meshB i) ↔ p ∈ rectangle ∧ fallingSide i p := by
  have oriented : triangleDet (facePoints meshB i) ≠ 0 := by rw [oriented_faces.2.1 i]; norm_num
  rw [carrier_iff _ oriented]
  fin_cases i <;>
    norm_num [rectangle, fallingSide, chartCoordinates, gradient, dot, point, facePoints, meshB,
      corners, triangleDet, WhitneyWriteHaloControlsGeometry.det, TetrahedronMoments.triangle,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  all_goals
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨by linarith, by linarith, by linarith⟩

private theorem carrier_S (i : Fin 4) (p : Point) :
    p ∈ carrier (facePoints meshS i) ↔
      p ∈ rectangle ∧ risingSide (parentA i) p ∧ fallingSide (parentB i) p := by
  have oriented : triangleDet (facePoints meshS i) ≠ 0 := by rw [oriented_faces.2.2 i]; norm_num
  rw [carrier_iff _ oriented]
  fin_cases i <;>
    norm_num [rectangle, risingSide, fallingSide, parentA, parentB, chartCoordinates, gradient,
      dot, point, facePoints, meshS, starVertices, triangleDet, WhitneyWriteHaloControlsGeometry.det,
      TetrahedronMoments.triangle, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  all_goals
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Each star triangle is the intersection of its two physical parent triangles. -/
theorem common_refinement (i : Fin 4) :
    carrier (facePoints meshS i) = carrier (facePoints meshA (parentA i)) ∩
      carrier (facePoints meshB (parentB i)) := by
  ext p
  rw [Set.mem_inter_iff, carrier_A, carrier_B, carrier_S]
  tauto

private theorem parents_cover : ∀ a b : Fin 2, ∃ i, parentA i = a ∧ parentB i = b := by
  decide +kernel

/-- Either diagonal and the common star cover the same physical rectangle. -/
theorem same_rectangle :
    (⋃ i, carrier (facePoints meshA i)) = rectangle ∧
    (⋃ i, carrier (facePoints meshB i)) = rectangle ∧
    (⋃ i, carrier (facePoints meshS i)) = rectangle := by
  have a : (⋃ i, carrier (facePoints meshA i)) = rectangle := by
    ext p
    simp only [Set.mem_iUnion, carrier_A]
    constructor
    · rintro ⟨_, hp, _⟩
      exact hp
    · intro hp
      rcases le_total (2 * p.2) p.1 with h | h
      · exact ⟨0, hp, by simpa [risingSide] using h⟩
      · exact ⟨1, hp, by simpa [risingSide] using h⟩
  have b : (⋃ i, carrier (facePoints meshB i)) = rectangle := by
    ext p
    simp only [Set.mem_iUnion, carrier_B]
    constructor
    · rintro ⟨_, hp, _⟩
      exact hp
    · intro hp
      rcases le_total (p.1 + 2 * p.2) 2 with h | h
      · exact ⟨0, hp, by simpa [fallingSide] using h⟩
      · exact ⟨1, hp, by simpa [fallingSide] using h⟩
  refine ⟨a, b, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact ((carrier_S i p).mp hi).1
  · intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (a ▸ hp)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (b ▸ hp)
    obtain ⟨k, hka, hkb⟩ := parents_cover i j
    apply Set.mem_iUnion.mpr
    exact ⟨k, by rw [common_refinement, hka, hkb]; exact ⟨hi, hj⟩⟩

private theorem diagonal_null (g : ℝ → ℝ) (hg : Continuous g) :
    volume {p : Point | p.2 = g p.1} = 0 := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = 0
  rw [Measure.prod_apply (measurableSet_graph hg.measurable)]
  have fiber (x : ℝ) : Prod.mk x ⁻¹' {p : Point | p.2 = g p.1} = {g x} := rfl
  simp_rw [fiber, measure_singleton, lintegral_zero]

private theorem rising_on_diagonal {i j : Fin 2} {p : Point} (h : i ≠ j)
    (hi : risingSide i p) (hj : risingSide j p) : p.2 = p.1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [risingSide]
  all_goals linarith

private theorem falling_on_diagonal {i j : Fin 2} {p : Point} (h : i ≠ j)
    (hi : fallingSide i p) (hj : fallingSide j p) : p.2 = 1 - p.1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [fallingSide]
  all_goals linarith

private theorem parents_distinguish :
    ∀ i j : Fin 4, parentA i = parentA j → parentB i = parentB j → i = j := by
  decide +kernel

/-- Distinct cells of each triangulation overlap only on sets of zero area. -/
theorem mesh_overlaps_null :
    Pairwise (fun i j => volume (carrier (facePoints meshA i) ∩ carrier (facePoints meshA j)) = 0) ∧
    Pairwise (fun i j => volume (carrier (facePoints meshB i) ∩ carrier (facePoints meshB j)) = 0) ∧
    Pairwise (fun i j => volume (carrier (facePoints meshS i) ∩ carrier (facePoints meshS j)) = 0) := by
  have a : Pairwise (fun i j =>
      volume (carrier (facePoints meshA i) ∩ carrier (facePoints meshA j)) = 0) := by
    intro i j h
    refine measure_mono_null ?_ (diagonal_null (fun x => x / 2) (by fun_prop))
    rintro p ⟨hi, hj⟩
    exact rising_on_diagonal h ((carrier_A i p).mp hi).2 ((carrier_A j p).mp hj).2
  have b : Pairwise (fun i j =>
      volume (carrier (facePoints meshB i) ∩ carrier (facePoints meshB j)) = 0) := by
    intro i j h
    refine measure_mono_null ?_ (diagonal_null (fun x => 1 - x / 2) (by fun_prop))
    rintro p ⟨hi, hj⟩
    exact falling_on_diagonal h ((carrier_B i p).mp hi).2 ((carrier_B j p).mp hj).2
  refine ⟨a, b, ?_⟩
  intro i j h
  rw [common_refinement i, common_refinement j]
  by_cases ha : parentA i = parentA j
  · have hb : parentB i ≠ parentB j := fun hb => h (parents_distinguish i j ha hb)
    refine measure_mono_null ?_ (b hb)
    rintro p ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
    exact ⟨hi, hj⟩
  · refine measure_mono_null ?_ (a ha)
    rintro p ⟨⟨hi, _⟩, ⟨hj, _⟩⟩
    exact ⟨hi, hj⟩

end RectangleGeometry

private def edgeOwnerA : Fin 8 → Fin 2 := ![0, 1, 0, 0, 0, 1, 0, 1]
private def edgeOwnerB : Fin 8 → Fin 2 := ![0, 0, 0, 1, 0, 1, 1, 0]

def M_A : Mat 5 5 := electricMass meshA
def M_B : Mat 5 5 := electricMass meshB
def M_S : Mat 8 8 := electricMass meshS

def I_A : Mat 8 5 := electricInjection meshA meshS edgeOwnerA
def I_B : Mat 8 5 := electricInjection meshB meshS edgeOwnerB

theorem mass_A_entries : M_A =
    !![7 / 24, -1 / 8, 0, -5 / 24, 0;
       -1 / 8, 5 / 12, 1 / 8, 1 / 8, 1 / 8;
       0, 1 / 8, 13 / 24, 0, 5 / 24;
       -5 / 24, 1 / 8, 0, 13 / 24, 0;
       0, 1 / 8, 5 / 24, 0, 7 / 24] := by
  decide +kernel

private theorem mass_B_entries : M_B =
    !![7 / 24, 5 / 24, 0, 1 / 8, 0;
       5 / 24, 13 / 24, 0, 1 / 8, 0;
       0, 0, 13 / 24, 1 / 8, -5 / 24;
       1 / 8, 1 / 8, 1 / 8, 5 / 12, -1 / 8;
       0, 0, -5 / 24, -1 / 8, 7 / 24] := by
  decide +kernel

private theorem mass_S_entries : M_S =
    !![7 / 48, 0, -1 / 16, 0, 1 / 16, 0, 0, 0;
       0, 13 / 48, 1 / 16, 0, 0, 0, 0, -1 / 16;
       -1 / 16, 1 / 16, 5 / 6, 0, 19 / 48, 0, 0, 1 / 48;
       0, 0, 0, 13 / 48, 1 / 16, 0, -1 / 16, 0;
       1 / 16, 0, 19 / 48, 1 / 16, 5 / 6, 0, 1 / 48, 0;
       0, 0, 0, 0, 0, 7 / 48, -1 / 16, 1 / 16;
       0, 0, 0, -1 / 16, 1 / 48, -1 / 16, 5 / 6, 19 / 48;
       0, -1 / 16, 1 / 48, 0, 0, 1 / 16, 19 / 48, 5 / 6] := by
  decide +kernel

private theorem inclusion_A_entries : I_A =
    !![1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1 / 2, 0, 0, 0; 0, 0, 0, 1, 0;
       -1 / 2, 0, 0, 1 / 2, 0; 0, 0, 0, 0, 1; 0, -1 / 2, 0, 0, 0; 0, 0, -1 / 2, 0, -1 / 2] := by
  decide +kernel

private theorem inclusion_B_entries : I_B =
    !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 1 / 2, 1 / 2, 0, 0, 0; 0, 0, 1, 0, 0;
       0, 0, 0, 1 / 2, 0; 0, 0, 0, 0, 1; 0, 0, -1 / 2, 0, 1 / 2; 0, 0, 0, -1 / 2, 0] := by
  decide +kernel

/-- Target B rows against source A columns in the common physical metric. -/
def cross_BA : Mat 5 5 := I_Bᵀ * M_S * I_A

theorem inherited_mass : I_Aᵀ * M_S * I_A = M_A ∧ I_Bᵀ * M_S * I_B = M_B := by
  rw [inclusion_A_entries, inclusion_B_entries, mass_S_entries, mass_A_entries, mass_B_entries]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

def T_BA : Mat 5 5 :=
  !![467 / 1320, 23 / 60, -853 / 1320, 347 / 1320, -347 / 1320;
     -337 / 1320, 17 / 60, 983 / 1320, -37 / 1320, 37 / 1320;
     -37 / 1320, 17 / 60, -37 / 1320, 983 / 1320, 337 / 1320;
     -21 / 40, 1 / 20, 19 / 40, 19 / 40, 21 / 40;
     -347 / 1320, -23 / 60, -347 / 1320, 853 / 1320, 467 / 1320]

def T_AB : Mat 5 5 :=
  !![467 / 1320, -347 / 1320, 853 / 1320, -23 / 60, -347 / 1320;
     21 / 40, 19 / 40, 19 / 40, 1 / 20, -21 / 40;
     37 / 1320, 983 / 1320, -37 / 1320, 17 / 60, -337 / 1320;
     337 / 1320, -37 / 1320, 983 / 1320, 17 / 60, -37 / 1320;
     -347 / 1320, -853 / 1320, 347 / 1320, 23 / 60, 467 / 1320]

theorem normal_equations : M_B * T_BA = cross_BA ∧ M_A * T_AB = cross_BAᵀ := by
  unfold cross_BA
  rw [mass_A_entries, mass_B_entries, mass_S_entries, inclusion_A_entries, inclusion_B_entries]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

/-- Cartesian cell moments against the affine interpolation of the test's vertex values. -/
def testRow {v e f : ℕ} (mesh : Mesh v e f) (test : PointQ → PointQ) : Fin e → ℚ :=
  fun j => ∑ k, WhitneyWriteHaloControlsGeometry.affineMass (facePoints mesh k)
    (fun i => whitneyQ mesh.vertex (mesh.face k) (mesh.edge j) (facePoints mesh k i))
    (fun i => test (facePoints mesh k i))

def signedTest (p : PointQ) : PointQ := (p.1, 0)

def R_A : Fin 5 → ℚ := testRow meshA signedTest
def R_B : Fin 5 → ℚ := testRow meshB signedTest
def R_S : Fin 8 → ℚ := testRow meshS signedTest

theorem readout_entries :
    R_A = ![5 / 12, 1 / 3, -1 / 12, -1 / 4, -1 / 4] ∧
    R_B = ![1 / 4, 1 / 12, 1 / 4, -1 / 3, -5 / 12] ∧
    R_S = ![1 / 6, 0, 1 / 6, 0, -1 / 2, -1 / 6, -1 / 2, 1 / 6] := by
  decide +kernel

theorem fixed_readout_pullback : R_S ᵥ* I_A = R_A ∧ R_S ᵥ* I_B = R_B := by
  rw [readout_entries.1, readout_entries.2.1, readout_entries.2.2,
    inclusion_A_entries, inclusion_B_entries]
  simp_rw [← Matrix.vecMulᵣ_eq]
  decide +kernel

def meanTest (i : Fin 2) : PointQ := ![(1, 0), (0, 1)] i

def meanRows {v e f : ℕ} (mesh : Mesh v e f) : Mat 2 e :=
  Matrix.of fun i => testRow mesh (fun _ => meanTest i)

def G_A : Mat 2 5 := meanRows meshA
def G_B : Mat 2 5 := meanRows meshB

private theorem mean_entries :
    G_A = !![1 / 3, 1 / 3, -1 / 6, -1 / 6, -1 / 3; -1 / 3, 2 / 3, 2 / 3, 2 / 3, 1 / 3] ∧
    G_B = !![1 / 3, 1 / 6, 1 / 6, -1 / 3, -1 / 3; 1 / 3, 2 / 3, 2 / 3, 2 / 3, -1 / 3] := by
  decide +kernel

theorem mean_intertwining : G_B * T_BA = G_A ∧ G_A * T_AB = G_B := by
  rw [mean_entries.1, mean_entries.2]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

def x0 : Fin 5 → ℚ := ![2 / 3, -1 / 6, 1 / 6, 1 / 6, 1 / 3]
def x1 : Fin 5 → ℚ := ![9 / 440, -39 / 440, 61 / 440, -1 / 40, 31 / 440]
def x2 : Fin 5 → ℚ := ![10763 / 96800, -3 / 800, -9137 / 96800, 9863 / 96800, 10037 / 96800]

theorem cycle_states : T_BA *ᵥ x0 = x1 ∧ T_AB *ᵥ x1 = x2 := by
  simp_rw [← Matrix.mulVecᵣ_eq]
  decide +kernel

theorem cycle_means : G_A *ᵥ x0 = 0 ∧ G_B *ᵥ x1 = 0 ∧ G_A *ᵥ x2 = 0 := by
  rw [mean_entries.1, mean_entries.2]
  simp_rw [← Matrix.mulVecᵣ_eq]
  decide +kernel

theorem cycle_reads :
    R_A ⬝ᵥ x0 = 1 / 12 ∧ R_B ⬝ᵥ x1 = 1 / 88 ∧ R_A ⬝ᵥ x2 = 3 / 1936 := by
  rw [readout_entries.1, readout_entries.2.1]
  simp_rw [← Matrix.dotProductᵣ_eq]
  decide +kernel

theorem signed_return_error : R_A ⬝ᵥ x2 - R_A ⬝ᵥ x0 = -475 / 5808 := by
  rw [cycle_reads.1, cycle_reads.2.2]
  norm_num

theorem signed_return_ne : R_A ⬝ᵥ x2 ≠ R_A ⬝ᵥ x0 := by
  rw [← sub_ne_zero, signed_return_error]
  norm_num

/-- Energy on this fixed-material star is one half of its squared physical norm. -/
def energy {n : ℕ} (M : Mat n n) (x : Fin n → ℚ) : ℚ := squaredEnergy M x / 2

theorem cycle_energy :
    energy M_A x0 = 13 / 144 ∧ energy M_B x1 = 493 / 84480 ∧
      energy M_A x2 = 17169937 / 4088832000 := by
  rw [mass_A_entries, mass_B_entries]
  simp only [energy, squaredEnergy, ← Matrix.mulVecᵣ_eq, ← Matrix.dotProductᵣ_eq]
  decide +kernel

/-- The loss budget `D` is twice the sum of the two half-energy drops. -/
def D : ℚ := squaredEnergy M_A x0 - squaredEnergy M_A x2

theorem cycle_loss :
    energy M_A x0 - energy M_B x1 = 21401 / 253440 ∧
    energy M_B x1 - energy M_A x2 = 2230421 / 1362944000 ∧
    D = 2 * 1055882189 / 12266496000 := by
  have h : D = (2 : ℚ) * (energy M_A x0 - energy M_A x2) := by
    unfold D energy
    ring
  rw [h, cycle_energy.1, cycle_energy.2.1, cycle_energy.2.2]
  norm_num

theorem cycle_residual_norms :
    squaredEnergy M_S (I_A *ᵥ x0 - I_B *ᵥ x1) = 2 * (21401 / 253440) ∧
    squaredEnergy M_S (I_B *ᵥ x1 - I_A *ᵥ x2) = 2 * (2230421 / 1362944000) := by
  rw [mass_S_entries, inclusion_A_entries, inclusion_B_entries]
  simp only [squaredEnergy, ← Matrix.mulVecᵣ_eq, ← Matrix.dotProductᵣ_eq]
  decide +kernel

def N_A : Mat 5 3 := !![1, 1, 1; -1 / 2, -1 / 2, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]
def N_B : Mat 5 3 := !![0, 2, 1; -1, -2, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]

def U_BA : Mat 3 3 :=
  !![-87 / 440, 23 / 40, 5 / 22; -3 / 40, -3 / 40, 0; -147 / 440, 23 / 40, 1 / 11]

def U_AB : Mat 3 3 :=
  !![-17 / 22, -23 / 20, -5 / 22; 17 / 22, 17 / 20, 5 / 22; 10 / 11, 23 / 20, 1 / 11]

theorem fiber_transfers : T_BA * N_A = N_B * U_BA ∧ T_AB * N_B = N_A * U_AB := by
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

/-- The last three edge coordinates give coordinates on either mean-zero space. -/
def freeCoordinates : Mat 3 5 := !![0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

private def liftMeanA : Mat 5 2 := !![2, -1; 1, 1; 0, 0; 0, 0; 0, 0]
private def liftMeanB : Mat 5 2 := !![4, -1; -2, 2; 0, 0; 0, 0; 0, 0]

private theorem mean_coordinates :
    freeCoordinates * N_A = 1 ∧ freeCoordinates * N_B = 1 ∧
      G_A * N_A = 0 ∧ G_B * N_B = 0 ∧
      N_A * freeCoordinates + liftMeanA * G_A = 1 ∧
      N_B * freeCoordinates + liftMeanB * G_B = 1 := by
  rw [mean_entries.1, mean_entries.2]
  simp only [freeCoordinates, N_A, N_B, liftMeanA, liftMeanB, ← Matrix.mulᵣ_eq]
  decide +kernel

theorem mean_fibers :
    (∀ x : Fin 5 → ℚ, G_A *ᵥ x = 0 ↔ ∃ y, N_A *ᵥ y = x) ∧
    (∀ x : Fin 5 → ℚ, G_B *ᵥ x = 0 ↔ ∃ y, N_B *ᵥ y = x) := by
  have kernel_eq {G : Mat 2 5} {N : Mat 5 3} {L : Mat 5 2}
      (ker : G * N = 0) (split : N * freeCoordinates + L * G = 1) (x : Fin 5 → ℚ) :
      G *ᵥ x = 0 ↔ ∃ y, N *ᵥ y = x := by
    constructor
    · intro hx
      refine ⟨freeCoordinates *ᵥ x, ?_⟩
      have h := congrArg (fun F : Mat 5 5 => F *ᵥ x) split
      simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, one_mulVec] using h
    · rintro ⟨y, rfl⟩
      rw [mulVec_mulVec, ker, zero_mulVec]
  exact ⟨kernel_eq mean_coordinates.2.2.1 mean_coordinates.2.2.2.2.1,
    kernel_eq mean_coordinates.2.2.2.1 mean_coordinates.2.2.2.2.2⟩

private def cellRestriction (mesh : Mesh 4 5 2) (I : Mat 8 5) (parent : Fin 4 → Fin 2) : Prop :=
  ∀ f j v, whitneyQ mesh.vertex (mesh.face (parent f)) (mesh.edge j) (facePoints meshS f v) =
    ∑ k, I k j • whitneyQ meshS.vertex (meshS.face f) (meshS.edge k) (facePoints meshS f v)

private theorem restriction_samples : cellRestriction meshA I_A parentA ∧
    cellRestriction meshB I_B parentB := by
  rw [inclusion_A_entries, inclusion_B_entries]
  unfold cellRestriction
  decide +kernel

private theorem restriction_on_chart {mesh : Mesh 4 5 2} {I : Mat 8 5} {parent : Fin 4 → Fin 2}
    (h : cellRestriction mesh I parent) (f : Fin 4) (j : Fin 5) (x : Point) :
    whitney mesh.vertex (mesh.face (parent f)) (mesh.edge j) (chart (facePoints meshS f) x) =
      ∑ k, (I k j : ℝ) •
        whitney meshS.vertex (meshS.face f) (meshS.edge k) (chart (facePoints meshS f) x) := by
  have sample (v : Fin 3) :
      point (whitneyQ mesh.vertex (mesh.face (parent f)) (mesh.edge j) (facePoints meshS f v)) =
        ∑ k, (I k j : ℝ) •
          point (whitneyQ meshS.vertex (meshS.face f) (meshS.edge k) (facePoints meshS f v)) := by
    rw [h f j v]
    ext <;> simp [point, Prod.fst_sum, Prod.snd_sum]
  simp only [whitney_interpolation, affineInterpolation, sample, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- On each common-refinement cell the injected columns represent the actual parent fields. -/
theorem inclusion_represents_fields (f : Fin 4) (j : Fin 5) {x : Point}
    (hx : x ∈ carrier (facePoints meshS f)) :
    (whitney meshA.vertex (meshA.face (parentA f)) (meshA.edge j) x =
      ∑ k, (I_A k j : ℝ) • whitney meshS.vertex (meshS.face f) (meshS.edge k) x) ∧
    (whitney meshB.vertex (meshB.face (parentB f)) (meshB.edge j) x =
      ∑ k, (I_B k j : ℝ) • whitney meshS.vertex (meshS.face f) (meshS.edge k) x) := by
  obtain ⟨p, _, rfl⟩ := hx
  exact ⟨restriction_on_chart restriction_samples.1 f j p,
    restriction_on_chart restriction_samples.2 f j p⟩

section PhysicalIntegration

open WhitneyWriteHaloControlsGeometry (affineMass applyTensor integral_affineMass integral_cellMass)

private theorem unit_mass_integrals {v e f : ℕ} (mesh : Mesh v e f)
    (oriented : ∀ k, triangleDet (facePoints mesh k) ≠ 0) (unit : ∀ k, mesh.tensor k = 1)
    (i j : Fin e) :
    (electricMass mesh i j : ℝ) = ∑ k, ∫ x in carrier (facePoints mesh k),
      dot (whitney mesh.vertex (mesh.face k) (mesh.edge i) x)
        (whitney mesh.vertex (mesh.face k) (mesh.edge j) x) := by
  simp only [electricMass, of_apply, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [unit k]
  simpa [applyTensor, facePoints, realMat_one] using
    (integral_cellMass mesh.vertex (mesh.face k) 1 (mesh.edge i) (mesh.edge j) (oriented k)).symm

/-- Each mass entry is the sum of its unit-material Cartesian cell integrals. -/
theorem mass_cell_integrals :
    (∀ i j, (M_A i j : ℝ) = ∑ k, ∫ x in carrier (facePoints meshA k),
      dot (whitney meshA.vertex (meshA.face k) (meshA.edge i) x)
        (whitney meshA.vertex (meshA.face k) (meshA.edge j) x)) ∧
    (∀ i j, (M_B i j : ℝ) = ∑ k, ∫ x in carrier (facePoints meshB k),
      dot (whitney meshB.vertex (meshB.face k) (meshB.edge i) x)
        (whitney meshB.vertex (meshB.face k) (meshB.edge j) x)) ∧
    (∀ i j, (M_S i j : ℝ) = ∑ k, ∫ x in carrier (facePoints meshS k),
      dot (whitney meshS.vertex (meshS.face k) (meshS.edge i) x)
        (whitney meshS.vertex (meshS.face k) (meshS.edge j) x)) :=
  ⟨unit_mass_integrals meshA (fun i => by rw [oriented_faces.1 i]; norm_num) (fun _ => rfl),
    unit_mass_integrals meshB (fun i => by rw [oriented_faces.2.1 i]; norm_num) (fun _ => rfl),
    unit_mass_integrals meshS (fun i => by rw [oriented_faces.2.2 i]; norm_num) (fun _ => rfl)⟩

private def mixedMoments : Mat 5 5 := Matrix.of fun i j => ∑ f,
  affineMass (facePoints meshS f)
    (fun k => whitneyQ meshB.vertex (meshB.face (parentB f)) (meshB.edge i) (facePoints meshS f k))
    (fun k => whitneyQ meshA.vertex (meshA.face (parentA f)) (meshA.edge j) (facePoints meshS f k))

private theorem cross_mass_moments : cross_BA = mixedMoments := by
  unfold cross_BA
  rw [mass_S_entries, inclusion_A_entries, inclusion_B_entries]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

/-- Direct mixed integration over the physical intersections agrees with the embedded Gram. -/
theorem cross_mass_cell_integrals (i j : Fin 5) :
    (cross_BA i j : ℝ) = ∑ f, ∫ p in
        carrier (facePoints meshA (parentA f)) ∩ carrier (facePoints meshB (parentB f)),
      dot (whitney meshB.vertex (meshB.face (parentB f)) (meshB.edge i) p)
        (whitney meshA.vertex (meshA.face (parentA f)) (meshA.edge j) p) := by
  rw [cross_mass_moments]
  simp only [mixedMoments, of_apply, Rat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← common_refinement f]
  have oriented : triangleDet (facePoints meshS f) ≠ 0 := by rw [oriented_faces.2.2 f]; norm_num
  symm
  exact integral_affineMass _ _ _ oriented _ _
    (whitney_interpolation meshB.vertex (meshB.face (parentB f)) (meshB.edge i) _)
    (whitney_interpolation meshA.vertex (meshA.face (parentA f)) (meshA.edge j) _)

private theorem test_row_integrals {v e f : ℕ} (mesh : Mesh v e f)
    (oriented : ∀ k, triangleDet (facePoints mesh k) ≠ 0) (testQ : PointQ → PointQ)
    (test : Point → Point)
    (affine : ∀ p x, test (chart p x) = affineInterpolation (fun i => testQ (p i)) x)
    (j : Fin e) :
    (testRow mesh testQ j : ℝ) = ∑ k, ∫ x in carrier (facePoints mesh k),
      dot (whitney mesh.vertex (mesh.face k) (mesh.edge j) x) (test x) := by
  simp only [testRow, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  exact integral_affineMass _ _ _ (oriented k) _ _
    (whitney_interpolation mesh.vertex (mesh.face k) (mesh.edge j) _) (affine _)

private theorem signed_test_interpolation (p : Fin 3 → PointQ) (x : Point) :
    ((chart p x).1, (0 : ℝ)) = affineInterpolation (fun i => signedTest (p i)) x := by
  rw [chart_apply]
  ext <;> simp [affineInterpolation, referenceBarycentric, Fin.sum_univ_three,
    signedTest, point, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

private theorem constant_test_interpolation (t : PointQ) (x : Point) :
    point t = affineInterpolation (fun _ => t) x := by
  ext <;> simp [affineInterpolation, referenceBarycentric, Fin.sum_univ_three,
    point, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

/-- The signed row integrates `x E_x` in the original Cartesian axes. -/
theorem signed_read_cell_integrals {v e f : ℕ} (mesh : Mesh v e f)
    (oriented : ∀ k, triangleDet (facePoints mesh k) ≠ 0) (j : Fin e) :
    (testRow mesh signedTest j : ℝ) = ∑ k, ∫ x in carrier (facePoints mesh k),
      dot (whitney mesh.vertex (mesh.face k) (mesh.edge j) x) (x.1, 0) :=
  test_row_integrals mesh oriented signedTest (fun x => (x.1, 0)) signed_test_interpolation j

/-- The two Gauss rows integrate the components tested against `∇x` and `∇y`. -/
theorem mean_cell_integrals {v e f : ℕ} (mesh : Mesh v e f)
    (oriented : ∀ k, triangleDet (facePoints mesh k) ≠ 0) (i : Fin 2) (j : Fin e) :
    (meanRows mesh i j : ℝ) = ∑ k, ∫ x in carrier (facePoints mesh k),
      dot (whitney mesh.vertex (mesh.face k) (mesh.edge j) x) (point (meanTest i)) :=
  test_row_integrals mesh oriented (fun _ => meanTest i) (fun _ => point (meanTest i))
    (fun _ x => constant_test_interpolation (meanTest i) x) j

end PhysicalIntegration

section PositiveMass

private def sampleIndex : Fin 24 ≃ Fin 4 × Fin 3 × Fin 2 :=
  (finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm)

private def samplePoint (f : Fin 4) (i : Fin 3) : PointQ :=
  ∑ k, (if k = i then (2 / 3 : ℚ) else 1 / 6) • facePoints meshS f k

private def quadratureSample : Mat 24 8 := Matrix.of fun i j =>
  let (f, n, component) := sampleIndex i
  let w := whitneyQ meshS.vertex (meshS.face f) (meshS.edge j) (samplePoint f n)
  if component = 0 then w.1 else w.2

/-- The three degree-two quadrature nodes per star face give the same consistent mass. -/
private theorem quadrature_mass : M_S = (1 / 6 : ℚ) • (quadratureSampleᵀ * quadratureSample) := by
  rw [mass_S_entries]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

private theorem mass_S_det_ne_zero : M_S.det ≠ 0 := by
  have exactRows : ∀ i : Fin 8,
      (FinVec.sum fun j => if j = i then 0 else |M_S i j|) < |M_S i i| := by
    rw [mass_S_entries]
    decide +kernel
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have row := exactRows i
  rw [FinVec.sum_eq] at row
  simp only [← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs, ← Rat.cast_sum, Rat.cast_lt]
  rw [← Finset.filter_ne', Finset.sum_filter]
  simpa only [ite_not] using row

private theorem posDef_of_sample_gram {K : Type*} [Field K] [LinearOrder K] [StarRing K]
    [TrivialStar K] [StarOrderedRing K] {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {Q : Matrix (Fin m) (Fin n) K} {c : K}
    (hc : 0 < c) (gram : M = c • (Qᵀ * Q)) (nonsingular : M.det ≠ 0) : M.PosDef := by
  have hM : Function.Injective M.mulVec :=
    mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr nonsingular))
  have hQ : Function.Injective Q.mulVec := by
    intro x y h
    apply hM
    simp only [gram, smul_mulVec, ← mulVec_mulVec, h]
  rw [gram, ← conjTranspose_eq_transpose_of_trivial]
  have positive : (diagonal fun _ : Fin m => c).PosDef := PosDef.diagonal (fun _ => hc)
  simpa only [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using
    positive.conjTranspose_mul_mul_same hQ

private theorem cast_transpose {m n : ℕ} (M : Mat m n) : realMat Mᵀ = (realMat M)ᵀ := rfl

private theorem cast_smul {m n : ℕ} (a : ℚ) (M : Mat m n) :
    realMat (a • M) = (a : ℝ) • realMat M := by
  ext i j
  exact Rat.cast_mul _ _

theorem mass_S_posDef : M_S.PosDef :=
  posDef_of_sample_gram (by norm_num) quadrature_mass mass_S_det_ne_zero

theorem mass_S_real_posDef : (realMat M_S).PosDef := by
  apply posDef_of_sample_gram (Q := realMat quadratureSample) (c := ((1 / 6 : ℚ) : ℝ))
  · norm_num
  · simpa only [cast_smul, realMat_mul, cast_transpose] using congrArg realMat quadrature_mass
  · change (M_S.map (fun x => (x : ℝ))).det ≠ 0
    rw [← Rat.cast_det, Rat.cast_ne_zero]
    exact mass_S_det_ne_zero

private def recoverA : Mat 5 8 := Matrix.of fun i j =>
  if j = ![0, 2, 1, 3, 5] i then ![1, 2, 1, 1, 1] i else 0

private def recoverB : Mat 5 8 := Matrix.of fun i j =>
  if j = ![0, 1, 3, 4, 5] i then ![1, 1, 1, 2, 1] i else 0

private theorem recovery : recoverA * I_A = 1 ∧ recoverB * I_B = 1 := by
  rw [inclusion_A_entries, inclusion_B_entries]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

private theorem left_inverse_injective {K : Type*} [Semiring K] {m n : ℕ}
    {I : Matrix (Fin m) (Fin n) K} {U : Matrix (Fin n) (Fin m) K} (h : U * I = 1) :
    Function.Injective I.mulVec := by
  intro x y eq
  simpa only [mulVec_mulVec, h, one_mulVec] using congrArg U.mulVec eq

theorem mass_A_posDef : M_A.PosDef := by
  rw [← inherited_mass.1, ← conjTranspose_eq_transpose_of_trivial]
  exact mass_S_posDef.conjTranspose_mul_mul_same (left_inverse_injective recovery.1)

theorem mass_B_posDef : M_B.PosDef := by
  rw [← inherited_mass.2, ← conjTranspose_eq_transpose_of_trivial]
  exact mass_S_posDef.conjTranspose_mul_mul_same (left_inverse_injective recovery.2)

theorem mass_A_real_posDef : (realMat M_A).PosDef := by
  rw [← inherited_mass.1, realMat_mul, realMat_mul, cast_transpose,
    ← conjTranspose_eq_transpose_of_trivial]
  have inv : realMat recoverA * realMat I_A = 1 := by rw [← realMat_mul, recovery.1, realMat_one]
  exact mass_S_real_posDef.conjTranspose_mul_mul_same (left_inverse_injective inv)

theorem mass_B_real_posDef : (realMat M_B).PosDef := by
  rw [← inherited_mass.2, realMat_mul, realMat_mul, cast_transpose,
    ← conjTranspose_eq_transpose_of_trivial]
  have inv : realMat recoverB * realMat I_B = 1 := by rw [← realMat_mul, recovery.2, realMat_one]
  exact mass_S_real_posDef.conjTranspose_mul_mul_same (left_inverse_injective inv)

end PositiveMass

private theorem cross_BA_reverse : cross_BAᵀ = I_Aᵀ * M_S * I_B := by
  have symmetric := mass_S_posDef.1
  change M_Sᴴ = M_S at symmetric
  rw [conjTranspose_eq_transpose_of_trivial] at symmetric
  simp only [cross_BA, Matrix.transpose_mul, Matrix.transpose_transpose, symmetric, Matrix.mul_assoc]

theorem normal_residual :
    I_Bᵀ * M_S * (I_A - I_B * T_BA) = 0 ∧ I_Aᵀ * M_S * (I_B - I_A * T_AB) = 0 := by
  constructor
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc (I_Bᵀ * M_S), inherited_mass.2, normal_equations.1]
    exact sub_self cross_BA
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc (I_Aᵀ * M_S), inherited_mass.1, normal_equations.2,
      cross_BA_reverse, sub_self]

private theorem mean_preserving_projection {J I : Mat 8 5} {T : Mat 5 5} {G H : Mat 2 5}
    (means : H * T = G) (residual : Iᵀ * M_S * (J - I * T) = 0)
    (x : Fin 5 → ℚ) (hx : G *ᵥ x = 0) :
    H *ᵥ (T *ᵥ x) = 0 ∧
      ∀ y : Fin 5 → ℚ, (I *ᵥ y) ⬝ᵥ (M_S *ᵥ (J *ᵥ x - I *ᵥ (T *ᵥ x))) = 0 := by
  refine ⟨by rw [mulVec_mulVec, means, hx], fun y => ?_⟩
  have h := congrArg (fun F : Mat 5 5 => F *ᵥ x) residual
  simp only [← mulVec_mulVec, sub_mulVec, zero_mulVec] at h
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]

/-- On each admitted source fiber, the result lies in the target fiber and its
residual is orthogonal to every target field in the common physical metric. -/
theorem admitted_projection :
    (∀ x : Fin 5 → ℚ, G_A *ᵥ x = 0 → G_B *ᵥ (T_BA *ᵥ x) = 0 ∧
      ∀ y : Fin 5 → ℚ, (I_B *ᵥ y) ⬝ᵥ (M_S *ᵥ (I_A *ᵥ x - I_B *ᵥ (T_BA *ᵥ x))) = 0) ∧
    (∀ x : Fin 5 → ℚ, G_B *ᵥ x = 0 → G_A *ᵥ (T_AB *ᵥ x) = 0 ∧
      ∀ y : Fin 5 → ℚ, (I_A *ᵥ y) ⬝ᵥ (M_S *ᵥ (I_B *ᵥ x - I_A *ᵥ (T_AB *ᵥ x))) = 0) :=
  ⟨mean_preserving_projection mean_intertwining.1 normal_residual.1,
    mean_preserving_projection mean_intertwining.2 normal_residual.2⟩

section Closedness

def nodalDifference {v e f : ℕ} (mesh : Mesh v e f) : Mat e v := Matrix.of fun i j =>
  (if (mesh.edge i).2 = j then 1 else 0) - (if (mesh.edge i).1 = j then 1 else 0)

def C_A : Mat 2 5 := curl meshA
def C_B : Mat 2 5 := curl meshB

theorem oriented_incidence :
    C_A * nodalDifference meshA = 0 ∧ C_B * nodalDifference meshB = 0 ∧
      curl meshS * nodalDifference meshS = 0 := by
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

private def coordinateValues : Mat 4 2 := Matrix.of fun i d =>
  if d = 0 then (corners i).1 else (corners i).2

/-- The same affine nodal coordinates generate both mean tests. -/
theorem mean_rows_are_gauss :
    (nodalDifference meshA * coordinateValues)ᵀ * M_A = G_A ∧
    (nodalDifference meshB * coordinateValues)ᵀ * M_B = G_B := by
  rw [mass_A_entries, mass_B_entries, mean_entries.1, mean_entries.2]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

def closedSource : Fin 5 → ℚ := ![-1 / 2, 0, -1 / 2, 1 / 2, -1 / 2]

/-- The same zero-mean projection acquires nonzero curl on both target faces. -/
theorem projection_changes_closedness :
    G_A *ᵥ closedSource = 0 ∧ G_B *ᵥ (T_BA *ᵥ closedSource) = 0 ∧
    C_A *ᵥ closedSource = 0 ∧ C_B *ᵥ (T_BA *ᵥ closedSource) = ![15 / 22, 15 / 22] := by
  rw [mean_entries.1, mean_entries.2]
  simp_rw [← Matrix.mulVecᵣ_eq]
  decide +kernel

private def cornerCoefficients : Fin 5 → ℚ := (nodalDifference meshA)ᵀ 0

private theorem corner_gradient_samples : ∀ f k,
    (∑ i, cornerCoefficients i • whitneyQ meshA.vertex (meshA.face f) (meshA.edge i)
      (facePoints meshA f k)) = gradient (facePoints meshA f) 0 := by
  decide +kernel

/-- The fixed test field is the gradient of A's corner-0 nodal hat on each A cell. -/
theorem fixed_corner_gradient (f : Fin 2) {p : Point} (hp : p ∈ carrier (facePoints meshA f)) :
    (∑ i, (cornerCoefficients i : ℝ) • whitney meshA.vertex (meshA.face f) (meshA.edge i) p) =
      point (gradient (facePoints meshA f) 0) := by
  obtain ⟨x, _, rfl⟩ := hp
  have sample (k : Fin 3) : point (gradient (facePoints meshA f) 0) =
      ∑ i, (cornerCoefficients i : ℝ) • point
        (whitneyQ meshA.vertex (meshA.face f) (meshA.edge i) (facePoints meshA f k)) := by
    rw [← corner_gradient_samples f k]
    ext <;> simp [point, Prod.fst_sum, Prod.snd_sum]
  rw [constant_test_interpolation (gradient (facePoints meshA f) 0) x]
  simp only [whitney_interpolation, affineInterpolation, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sample k, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

def cornerGaussA : Fin 5 → ℚ := cornerCoefficients ᵥ* M_A
def cornerGaussB : Fin 5 → ℚ := cornerCoefficients ᵥ* cross_BAᵀ

private theorem corner_gauss_entries :
    cornerGaussA = ![-1 / 6, -5 / 12, -2 / 3, 1 / 12, -1 / 3] ∧
    cornerGaussB = ![-3 / 16, -7 / 16, -5 / 16, -1 / 4, 5 / 16] := by
  unfold cornerGaussA cornerGaussB cross_BA
  rw [mass_A_entries, mass_S_entries, inclusion_A_entries, inclusion_B_entries]
  simp_rw [← Matrix.mulᵣ_eq, ← Matrix.vecMulᵣ_eq]
  decide +kernel

theorem fixed_corner_gauss_defect : cornerGaussB ᵥ* T_BA - cornerGaussA =
    (95 / 352 : ℚ) • (![1, 0, 1, -1, 1] : Fin 5 → ℚ) := by
  rw [corner_gauss_entries.1, corner_gauss_entries.2]
  simp_rw [← Matrix.vecMulᵣ_eq]
  decide +kernel

theorem fixed_corner_gauss_reads : cornerGaussA ⬝ᵥ x0 = -1 / 4 ∧
    cornerGaussB ⬝ᵥ x1 = 7 / 352 ∧ cornerGaussA ⬝ᵥ x2 = 7 / 352 := by
  rw [corner_gauss_entries.1, corner_gauss_entries.2]
  simp_rw [← Matrix.dotProductᵣ_eq]
  decide +kernel

end Closedness

end Max.WhitneyCycleRectangle
