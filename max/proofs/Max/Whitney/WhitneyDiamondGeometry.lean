import Max.Whitney.WhitneyDiamondGeometryData
import Max.Whitney.WhitneyOverlapMass
import Max.Geometry.PlanarL2
import Max.Whitney.WhitneyDiamondLedger

/-!
# Diamond ledger tables from the Whitney fields

`mesh k` and the overlay children are those of `Max.WhitneyDiamondGeometryData`. `field (mesh k) i`
is the Whitney field of edge `i` of mesh `k` (`Max.WhitneyOverlapMass`), and `diamond` is the union
of the faces of mesh `0`. The certificates `step_certificate k` (rows mesh `k + 1` modulo four,
columns mesh `k`), `start_certificate` (rows mesh `0`, columns mesh `2`) and `mesh_certificate k`
come from `Certificate.ofEdgeChecks` and `Certificate.ofMesh`, whose premises are kernel-checked
for these `Fin`-indexed meshes. The kernel also evaluates the rational overlap masses and the load
to the literal tables of `Max.WhitneyDiamondLedgerData` (`step_table`, `start_table`,
`mass_table`, `load_table`). Hence the Lebesgue integrals over `diamond` of the dot products of
the fields are those tables: `mass_physical`, `step_physical`, `start_physical`, and
`load_physical` for the read `readQ.eval x = (x.1, 0)`.

`φ k i` and `g` are the classes of these fields and of the read in `Plane diamond`, two copies of
`L²` on `diamond`. `tables : WhitneyDiamondLedger.Tables φ g`, so `whitney_closed_read_le` is
`WhitneyDiamondLedger.closed_read_le` for the Whitney fields: for every `v` in the span of the
fields of mesh `0`, the absolute read by `g` of the change of `v` under the word of projections
onto the spans of meshes `1, 2, 3, 0` is at most `2 * (1247 / 10000)` times the root of twice the
loss. Controls: by `perturbed_refuted`, the integral of entry `(0, 0)` of `step0` is not that entry
raised by `1 / 10 ^ 6`; by `wrong_children`, the faces of mesh `1` do not all lie in the faces of
mesh `0` with the same index, so they are not children of a certificate with those rows.

Lean does not check that these meshes, this read and this word are the ones relevant to remeshing,
the tie of the diamond strip model of `Max.DiamondStripModel` to these fields, or anything about the
square fan.
-/

namespace Max.WhitneyDiamondGeometry

open MeasureTheory Set Matrix
open RemeshingProjectionCycle (wordMap loss)
open RemeshingWhitneyControls (realMat)
open RemeshingWhitneyNoDwellGeometry (Point dot point)
open WhitneyWriteHaloControlsGeometry (facePoints triangleDet applyTensor)
open AffineTriangleOverlap PlanarMeshAssembly PlanarL2 WhitneyOverlapMass
  WhitneyDiamondGeometryData
open WhitneyDiamondLedger (Tables masses crosses)
open WhitneyDiamondLedgerData (startSecond load step0)
open scoped InnerProductSpace

set_option autoImplicit false

theorem mesh_det : ∀ k f, triangleDet (facePoints (mesh k) f) ≠ 0 := by decide +kernel

/-- The faces of mesh `k` as rational triangles. -/
abbrev face (k : Fin 4) : Fin 4 → Tri := faces (mesh k) (mesh_det k)

theorem stepChild_det : ∀ k c, triangleDet (stepChild k c) ≠ 0 := by decide +kernel

theorem startChild_det : ∀ c, triangleDet (startChild c) ≠ 0 := by decide +kernel

/-- The children of step `k` as rational triangles. -/
def stepTri (k : Fin 4) (c : Fin 6) : Tri := ⟨stepChild k c, stepChild_det k c⟩

/-- The children of the start overlay as rational triangles. -/
def startTri (c : Fin 6) : Tri := ⟨startChild c, startChild_det c⟩

theorem step_certificate (k : Fin 4) :
    Certificate (face (k + 1)) (face k) (stepTri k) (stepRow k) (stepCol k) :=
  Certificate.ofEdgeChecks (by revert k; decide +kernel) (by revert k; decide +kernel)
    (by revert k; decide +kernel) (by revert k; decide +kernel) (by revert k; decide +kernel)

theorem start_certificate : Certificate (face 0) (face 2) startTri startRow startCol :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mesh_certificate (k : Fin 4) : Certificate (face k) (face k) (face k) id id :=
  Certificate.ofMesh _ (by revert k; decide +kernel)

theorem step_table (k : Fin 4) :
    overlapMass (mesh (k + 1)) (mesh k) (fun c => (stepTri k c).vertex) (stepRow k) (stepCol k) =
      crosses k := by
  revert k
  decide +kernel

theorem start_table :
    overlapMass (mesh 0) (mesh 2) (fun c => (startTri c).vertex) startRow startCol =
      startSecond := by
  decide +kernel

theorem mass_table (k : Fin 4) :
    overlapMass (mesh k) (mesh k) (fun f => (face k f).vertex) id id = masses k := by
  revert k
  decide +kernel

/-- The read `(x, 0)`. -/
def readQ : AffineQ := ⟨(0, 0), !![1, 0; 0, 0]⟩

theorem readQ_eval (x : Point) : readQ.eval x = (x.1, 0) := by
  simp [AffineQ.eval, readQ, applyTensor, realMat, point]

theorem load_table (i : Fin 8) :
    overlapLoad readQ (mesh 0) (fun f => (face 0 f).vertex) id i = load i := by
  revert i
  decide +kernel

noncomputable section

/-- The union of the faces of mesh `0`. -/
def diamond : Set Point := domain fun f => carrier (face 0 f)

/-- The union of the faces of every mesh is almost everywhere `diamond`. -/
theorem domain_eq (k : Fin 4) : domain (fun f => carrier (face k f)) =ᵐ[volume] diamond := by
  fin_cases k
  · exact Filter.EventuallyEq.rfl
  · exact (domain_ae_eq_left (step_certificate 0)).trans
      (domain_ae_eq_right (step_certificate 0)).symm
  · exact (domain_ae_eq_right start_certificate).trans
      (domain_ae_eq_left start_certificate).symm
  · exact (domain_ae_eq_right (step_certificate 3)).trans
      (domain_ae_eq_left (step_certificate 3)).symm

theorem mass_physical (k : Fin 4) (i j : Fin 8) :
    (∫ x in diamond, dot (field (mesh k) i x) (field (mesh k) j x)) = (masses k i j : ℝ) := by
  rw [← setIntegral_congr_set (domain_eq k), integral_field_dot (mesh_certificate k),
    mass_table]

theorem step_physical (k : Fin 4) (i j : Fin 8) :
    (∫ x in diamond, dot (field (mesh (k + 1)) i x) (field (mesh k) j x)) =
      (crosses k i j : ℝ) := by
  rw [← setIntegral_congr_set (domain_eq (k + 1)), integral_field_dot (step_certificate k),
    step_table]

theorem start_physical (i j : Fin 8) :
    (∫ x in diamond, dot (field (mesh 0) i x) (field (mesh 2) j x)) = (startSecond i j : ℝ) := by
  rw [← setIntegral_congr_set (domain_eq 0), integral_field_dot start_certificate, start_table]

theorem load_physical (i : Fin 8) :
    (∫ x in diamond, dot (readQ.eval x) (field (mesh 0) i x)) = (load i : ℝ) := by
  rw [← setIntegral_congr_set (domain_eq 0), integral_affine_field (mesh_certificate 0),
    load_table]

theorem compact_diamond : IsCompact diamond :=
  isCompact_iUnion fun f => compact_carrier (face 0 f)

theorem field_square (k : Fin 4) (i : Fin 8) : Square diamond (field (mesh k) i) := by
  have memLp (π : Point → ℝ) (hπ : Continuous π) :=
    memLp_assemble (fun f => carrier (face k f)) (fun f => compact_carrier (face k f))
      (mesh_certificate k).leftDisjoint
      (fun f => WhitneyWriteHaloControlsGeometry.whitney (mesh k).vertex ((mesh k).face f)
        ((mesh k).edge i)) (fun _ => continuous_whitney _ _ _) π hπ
  exact Square.congr_set ⟨memLp Prod.fst continuous_fst, memLp Prod.snd continuous_snd⟩
    (domain_eq k)

theorem read_square : Square diamond readQ.eval :=
  Square.of_continuous compact_diamond readQ.continuous

/-- The class of the Whitney field of edge `i` of mesh `k`. -/
def φ (k : Fin 4) (i : Fin 8) : Plane diamond := toPlane (field_square k i)

/-- The class of the read `(x, 0)`. -/
def g : Plane diamond := toPlane read_square

/-- The classes of the Whitney fields and of the read realize the diamond ledger tables. -/
theorem tables : Tables φ g where
  gram k i j := by rw [φ, φ, inner_toPlane, mass_physical]
  cross k i j := by rw [φ, φ, inner_toPlane, step_physical]
  start_second i j := by rw [φ, φ, inner_toPlane, start_physical]
  reads i := by rw [g, φ, inner_toPlane, load_physical]

/-- `WhitneyDiamondLedger.closed_read_le` for the Whitney fields of the four diamond meshes. -/
theorem whitney_closed_read_le {v : Plane diamond}
    (start : v ∈ WhitneyDiamondLedger.span (φ 0)) :
    |⟪g, wordMap (WhitneyDiamondLedger.word φ) v - v⟫_ℝ| ≤
      2 * (1247 / 10000) * Real.sqrt (2 * loss (WhitneyDiamondLedger.word φ) v) :=
  WhitneyDiamondLedger.closed_read_le tables start

end

/-- The integral of entry `(0, 0)` of `step0` is not that entry raised by `1 / 10 ^ 6`. -/
theorem perturbed_refuted :
    (∫ x in diamond, dot (field (mesh 1) 0 x) (field (mesh 0) 0 x)) ≠
      ((step0 0 0 + 1 / 10 ^ 6 : ℚ) : ℝ) := by
  have h := step_physical 0 0 0
  rw [zero_add, show crosses 0 0 0 = step0 0 0 from rfl] at h
  rw [h]
  push_cast
  intro e
  linarith

/-- The faces of mesh `1`, each assigned to the face of mesh `0` with the same index, fail the
column containment checks. -/
theorem wrong_children :
    ¬ ∀ c i j, 0 ≤ (edgeLine (face 0 c) i).atQ ((face 1 c).vertex j) := by
  decide +kernel

end Max.WhitneyDiamondGeometry

/-- info: 'Max.WhitneyDiamondGeometry.tables' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondGeometry.tables

/-- info: 'Max.WhitneyDiamondGeometry.whitney_closed_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondGeometry.whitney_closed_read_le

/-- info: 'Max.WhitneyDiamondGeometry.step_physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondGeometry.step_physical
