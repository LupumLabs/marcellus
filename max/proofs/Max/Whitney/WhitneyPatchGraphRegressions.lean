import Max.Whitney.WhitneyPatchGraphSoundness

/-! The three-wedge Whitney ball with one global Whitney test field `f = M⁻¹ A e_(c₀ c₁)`, whose
coefficients have common denominator 33. Each patch owns one tetrahedron and reads the signed
work `(Rᵢ f)ᵀ Mᵢ`. A balanced adjoint on the three face seams proves the conforming minimum
`E(1) = 3/4`. Checking only the two arcs of the unfilled path `0 - 1 - 2` admits a broken product
field of zero curl energy. Vertices, tetrahedra and the oriented edge frame are declared here;
the kernel checks the edge incidence, volumes, curl vectors and every curl and mass entry against
the Whitney moment definitions, and the work rows against the frame's physical work entries.
The verdicts are algebraic over `ℚ`; `curl_physical` and `work_physical` identify their entries
with the real patch forms. -/

namespace Max.WhitneyPatchGraphRegressions

open LinearMap (BilinForm)
open AffineTetrahedralOverlap WhitneyTetrahedralMoments WhitneyPatchFrame WhitneyPatchPhysicalWork
open PatchCurlChartSoundness WorkCurlCondensation
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainForm_apply chainWork
  chainWork_apply)
open WhitneyPatchGraphTopology (Glued glued_of_scan scan)
open WhitneyPatchGraphSoundness

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Ball

/-! Geometry. -/

/-- The vertices `a, b, c₀, c₁, c₂`. -/
def point : Fin 5 → VecQ := ![![0, 0, -1], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0]]

/-- The wedges `a b c₀ c₁`, `a b c₁ c₂` and `a b c₀ c₂`, each in ascending vertex order. -/
def corners : Fin 3 → Fin 4 → Fin 5 := ![![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 2, 4]]

def cell (c : Fin 3) : Tet := ⟨fun i => point (corners c i),
  (by decide +kernel : ∀ c, signedDetQ (fun i => point (corners c i)) ≠ 0) c⟩

/-- Global edges `ab, ac₀, ac₁, ac₂, bc₀, bc₁, bc₂, c₀c₁, c₀c₂, c₁c₂`, each directed from the
lower vertex index to the higher. -/
def ends : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private def cornerPairs : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).map (a, ·)

/-- The local vertex pair of a cell carrying a global edge in its direction, by search. -/
def incidence (c : Fin 3) (e : Fin 10) : Option (Fin 4 × Fin 4) :=
  cornerPairs.find? fun p => corners c p.1 == (ends e).1 && corners c p.2 == (ends e).2

def frame : Frame cell (Fin 10) :=
  ⟨fun e => (point (ends e).1, point (ends e).2), by decide +kernel, by decide +kernel,
    incidence, by decide +kernel⟩

/-- Patch `i` owns wedge `i`. -/
def owner : Fin 3 → Fin 3 := id

/-- The edge supports of the physical layer. -/
abbrev active (i : Fin 3) := WhitneyPatchChainSoundness.Physical.active frame owner i

instance (i : Fin 3) (e : Fin 10) : Decidable (e ∈ active i) := by
  change Decidable (∃ c ∈ WhitneyPatchChainSoundness.Physical.ownedCells owner i,
    (frame.incident c e).isSome = true)
  infer_instance

/-- The ascending local edge order of a wedge, as vertex pairs. -/
def localPair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Global edge of each local edge. -/
def edge : Fin 3 → Fin 6 → Fin 10 :=
  ![![0, 1, 2, 4, 5, 7], ![0, 2, 3, 5, 6, 9], ![0, 1, 3, 4, 6, 8]]

/-- The table is the frame's incidence: local edge `k` carries `edge i k` in its direction. -/
theorem edge_incident : ∀ i k, frame.incident i (edge i k) = some (localPair k) := by
  decide +kernel

theorem edge_mem : ∀ i k, edge i k ∈ active i := by decide +kernel

/-- The table lists the whole support of each patch, once. -/
theorem edge_support : (∀ i e, e ∈ active i → ∃ k, edge i k = e) ∧
    ∀ i k l, edge i k = edge i l → k = l := by
  decide +kernel

/-- Local coefficients in the local edge order. -/
def coords (i : Fin 3) : Local active ℚ i →ₗ[ℚ] (Fin 6 → ℚ) :=
  LinearMap.funLeft ℚ ℚ fun k => ⟨edge i k, edge_mem i k⟩

/-! Tables, each kernel-checked against the geometry below. -/

/-- The constant curl `2 ∇λₐ × ∇λ_b` of each local Whitney basis field. -/
def curlVector : Fin 3 → Fin 6 → Fin 3 → ℚ :=
  ![![![-1, 1, 0], ![0, -1, 1], ![1, 0, -1], ![0, 1, 1], ![-1, 0, -1], ![0, 0, 2]],
    ![![-1, -2, 0], ![1, 1, 1], ![0, 1, -1], ![-1, -1, 1], ![0, -1, -1], ![0, 0, 2]],
    ![![2, 1, 0], ![-1, -1, -1], ![-1, 0, 1], ![1, 1, -1], ![1, 0, 1], ![0, 0, -2]]]

/-- Each tetrahedron has volume `1/3`. -/
def volume : ℚ := 1 / 3

/-- The local curl matrices in the report's edge orders. -/
def curlMatrix : Fin 3 → Fin 6 → Fin 6 → ℚ :=
  ![![![2/3, -1/3, -1/3, 1/3, 1/3, 0], ![-1/3, 2/3, -1/3, 0, -1/3, 2/3],
      ![-1/3, -1/3, 2/3, -1/3, 0, -2/3], ![1/3, 0, -1/3, 2/3, -1/3, 2/3],
      ![1/3, -1/3, 0, -1/3, 2/3, -2/3], ![0, 2/3, -2/3, 2/3, -2/3, 4/3]],
    ![![5/3, -1, -2/3, 1, 2/3, 0], ![-1, 1, 0, -1/3, -2/3, 2/3],
      ![-2/3, 0, 2/3, -2/3, 0, -2/3], ![1, -1/3, -2/3, 1, 0, 2/3],
      ![2/3, -2/3, 0, 0, 2/3, -2/3], ![0, 2/3, -2/3, 2/3, -2/3, 4/3]],
    ![![5/3, -1, -2/3, 1, 2/3, 0], ![-1, 1, 0, -1/3, -2/3, 2/3],
      ![-2/3, 0, 2/3, -2/3, 0, -2/3], ![1, -1/3, -2/3, 1, 0, 2/3],
      ![2/3, -2/3, 0, 0, 2/3, -2/3], ![0, 2/3, -2/3, 2/3, -2/3, 4/3]]]

/-- The local Whitney mass matrices. -/
def mass : Fin 3 → Fin 6 → Fin 6 → ℚ :=
  ![![![1/24, 0, 0, 0, 0, 0], ![0, 3/40, 7/240, 1/24, 1/48, -1/120],
      ![0, 7/240, 3/40, 1/48, 1/24, 1/120], ![0, 1/24, 1/48, 3/40, 7/240, -1/120],
      ![0, 1/48, 1/24, 7/240, 3/40, 1/120], ![0, -1/120, 1/120, -1/120, 1/120, 1/15]],
    ![![1/15, -1/60, -1/120, 1/60, 1/120, 0], ![-1/60, 1/6, 1/10, 7/60, 3/40, -1/120],
      ![-1/120, 1/10, 7/60, 3/40, 1/12, -1/30], ![1/60, 7/60, 3/40, 1/6, 1/10, -1/120],
      ![1/120, 3/40, 1/12, 1/10, 7/60, -1/30], ![0, -1/120, -1/30, -1/120, -1/30, 1/15]],
    ![![1/15, -1/60, -1/120, 1/60, 1/120, 0], ![-1/60, 1/6, 1/10, 7/60, 3/40, -1/120],
      ![-1/120, 1/10, 7/60, 3/40, 1/12, -1/30], ![1/60, 7/60, 3/40, 1/6, 1/10, -1/120],
      ![1/120, 3/40, 1/12, 1/10, 7/60, -1/30], ![0, -1/120, -1/30, -1/120, -1/30, 1/15]]]

/-- The single global test field, in the global edge order. -/
def field : Fin 10 → ℚ := ![0, 80/33, -80/33, 0, 80/33, -80/33, 0, 700/33, 20/33, -20/33]

/-- The patch work rows `(Rᵢ f)ᵀ Mᵢ`. -/
def workRow : Fin 3 → Fin 6 → ℚ :=
  ![![0, -1/66, 1/66, -1/66, 1/66, 4/3], ![0, -15/22, -40/99, -15/22, -40/99, 0],
    ![0, 15/22, 40/99, 15/22, 40/99, 0]]

theorem volume_eq : ∀ i, volumeQ (cell i) = volume := by decide +kernel

/-- Every curl vector is the frame's curl column of its edge. -/
theorem curlVector_eq :
    ∀ i k, curlVector i k = curlColumnQ (cell i) (frame.incident i (edge i k)) := by
  decide +kernel

/-- Every curl entry is the volume-weighted dot product of the frame's curl columns. -/
theorem curlMatrix_eq : ∀ i k l, curlMatrix i k l = volumeQ (cell i) *
    (curlColumnQ (cell i) (frame.incident i (edge i k)) ⬝ᵥ
      curlColumnQ (cell i) (frame.incident i (edge i l))) := by
  decide +kernel

/-- Every mass entry is the exact Whitney moment of the two edges on the cell. -/
theorem mass_eq : ∀ i k l, mass i k l = cellWorkQ frame i (edge i k) (edge i l) := by
  decide +kernel

/-- Every work row is the frame's work entry of the global test field, summed over all edges. -/
theorem workRow_eq : ∀ i l, workRow i l = ∑ e, field e * cellWorkQ frame i e (edge i l) := by
  decide +kernel

/-- `M f = A e_(c₀ c₁)`: the assembled work row is the curl column of edge `c₀ c₁`. -/
theorem assembled_work (e : Fin 10) :
    ∑ i, ∑ k, (if edge i k = e then workRow i k else 0) =
      ∑ i, ∑ k, ∑ l, if edge i k = e ∧ edge i l = 7 then curlMatrix i k l else 0 := by
  revert e
  decide +kernel

private theorem owned_single (i : Fin 3) :
    WhitneyPatchChainSoundness.Physical.ownedCells owner i = {i} := by
  revert i
  decide

/-- The curl table is the physical patch curl form in metres, entry by entry. -/
theorem curl_physical (i : Fin 3) (k l : Fin 6) :
    patchCurlForm cell frame.incident (WhitneyPatchChainSoundness.Physical.ownedCells owner i) 1
      (Pi.single (edge i k) 1) (Pi.single (edge i l) 1) = (curlMatrix i k l : ℝ) := by
  rw [patchCurlForm_entry, owned_single, Finset.sum_singleton, curlMatrix_eq]
  push_cast
  ring

/-- The physical tests of the single global field. -/
noncomputable def tests (_ : Unit) (e : Fin 10) : ℝ := (field e : ℝ)

/-- The work table is the physical patch work of the global test field, entry by entry. -/
theorem work_physical (i : Fin 3) (l : Fin 6) :
    targetWork frame tests (WhitneyPatchChainSoundness.Physical.ownedCells owner i) 1
      (Pi.single (edge i l) 1) () = (workRow i l : ℝ) := by
  rw [targetWork_apply, owned_single, Finset.sum_singleton, workRow_eq]
  simp [tests, Pi.single_apply]

private def square {V : Type*} [AddCommGroup V] [Module ℚ V] (ℓ : V →ₗ[ℚ] ℚ) : BilinForm ℚ V :=
  (LinearMap.mul ℚ ℚ).compl₁₂ ℓ ℓ

private theorem square_posSemidef {V : Type*} [AddCommGroup V] [Module ℚ V] (ℓ : V →ₗ[ℚ] ℚ) :
    (square ℓ).IsPosSemidef :=
  ⟨⟨fun x y => by simp [square, mul_comm]⟩,
    ⟨fun x => by simpa [square] using mul_self_nonneg (ℓ x)⟩⟩

def curlComponent (i : Fin 3) (d : Fin 3) : Local active ℚ i →ₗ[ℚ] ℚ :=
  (∑ k, curlVector i k d • LinearMap.proj k).comp (coords i)

/-- Patch curl energy: volume times the squared constant curl. -/
def curl (i : Fin 3) : BilinForm ℚ (Local active ℚ i) :=
  volume • (square (curlComponent i 0) + square (curlComponent i 1) + square (curlComponent i 2))

theorem curl_posSemidef (i : Fin 3) : (curl i).IsPosSemidef :=
  LinearMap.BilinForm.IsPosSemidef.smul
    (((square_posSemidef _).add (square_posSemidef _)).add (square_posSemidef _))
    (by norm_num [volume])

/-- Signed work of the single test field on one patch. -/
def work (i : Fin 3) : Local active ℚ i →ₗ[ℚ] ℚ :=
  (∑ k, workRow i k • LinearMap.proj k).comp (coords i)

/-- The three face seams `01, 02, 12`. -/
def faceLeft : Fin 3 → Fin 3 := ![0, 0, 1]
def faceRight : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The edges of each face seam: `ab, ac₁, bc₁`, `ab, ac₀, bc₀` and `ab, ac₂, bc₂`. -/
def faceEdge : Fin 3 → Fin 3 → Fin 10 := ![![0, 2, 5], ![0, 1, 4], ![0, 3, 6]]

theorem faceEdge_mem (s m : Fin 3) : faceEdge s m ∈ seam active faceLeft faceRight s := by
  change faceEdge s m ∈ active (faceLeft s) ∧ faceEdge s m ∈ active (faceRight s)
  revert s m
  decide

/-- The occurrence words of the ten edges. -/
def words (e : Fin 10) (i : Fin 3) : Bool := decide (e ∈ active i)

/-- The face seams glue every edge, by the stateless scan. -/
theorem face_glued : Glued faceLeft faceRight active :=
  glued_of_scan faceLeft faceRight active words (fun _ _ => decide_eq_true_iff) (by decide +kernel)

/-- On the path `0 - 1 - 2` the copies of `ac₀` on patches `0` and `2` are never compared. -/
theorem tree_scan_rejects : scan (Fin.castSucc : Fin 2 → Fin 3) Fin.succ (words 1) = false := by
  decide +kernel

/-- Identity charts: every coordinate is retained. -/
def chart {σ : Type*} (left right : σ → Fin 3) (i : Fin 3) :
    Chart (curl i) (trace (F := ℚ) active left right i) (work i) LinearMap.id where
  lift := LinearMap.id
  project _ := rfl
  traceFactor _ := rfl
  workFactor _ := rfl
  energyFactor _ _ := rfl

/-! The false admission on the unfilled path. -/

/-- The gradient of the potential that is one at `c₀`, scaled to unit work. -/
def gradient : Fin 10 → ℚ := ![0, -11/15, 0, 0, -11/15, 0, 0, 11/15, 0, 0]

/-- The gradient on `K₀` alone. -/
def brokenTable (i : Fin 3) (e : Fin 10) : ℚ := if i = 0 then gradient e else 0

def broken : Fields active ℚ := fun i a => brokenTable i a.val

/-- Both tree arcs compare equal coefficients. -/
theorem broken_tree_matched : Matched active (Fin.castSucc : Fin 2 → Fin 3) Fin.succ broken := by
  have agree : ∀ s : Fin 2, ∀ a : Fin 10, a ∈ active s.castSucc → a ∈ active s.succ →
      brokenTable s.castSucc a = brokenTable s.succ a := by decide +kernel
  intro s
  funext a
  exact agree s a.1 a.2.1 a.2.2

/-- The same field fails the omitted face seam on `ac₀`. -/
theorem broken_not_matched : ¬ Matched active faceLeft faceRight broken := by
  intro h
  have := congrFun (h 1) ⟨1, faceEdge_mem 1 1⟩
  change brokenTable 0 1 = brokenTable 2 1 at this
  exact absurd this (by decide +kernel)

theorem broken_work : chainWork active work broken = 1 := by
  decide +kernel

theorem broken_energy : chainForm active curl broken broken = 0 := by
  decide +kernel

/-- The unfilled tree admits unit work at budget zero. -/
theorem tree_admits_zero :
    ∃ s, Matched active (Fin.castSucc : Fin 2 → Fin 3) Fin.succ
        (lifted active Fin.castSucc Fin.succ (chart Fin.castSucc Fin.succ) s) ∧
      chainWork active work
        (lifted active Fin.castSucc Fin.succ (chart Fin.castSucc Fin.succ) s) = 1 ∧
      reducedEnergy active Fin.castSucc Fin.succ (chart Fin.castSucc Fin.succ) s ≤ 0 :=
  ⟨broken, broken_tree_matched, broken_work,
    ((energy_lifted active Fin.castSucc Fin.succ (chart Fin.castSucc Fin.succ) broken).symm.trans
      broken_energy).le⟩

/-! The conforming verdict on the full seam list. -/

/-- The adjoint field `R e_(c₀ c₁)`. -/
def dual : Fin 10 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

def faceReactionRow : Fin 3 → Fin 3 → ℚ :=
  ![![0, -15/22, -15/22], ![0, 15/22, 15/22], ![0, 40/99, 40/99]]

/-- One reaction per face seam, on its three edges. The axis carries none. -/
def faceReactions : Reactions (F := ℚ) active faceLeft faceRight :=
  fun s => ∑ m, faceReactionRow s m • LinearMap.proj ⟨faceEdge s m, faceEdge_mem s m⟩

instance (i : Fin 3) : Fintype (active i) := Subtype.fintype _

/-- Local balance on every patch, against the unit covector on the original work. The kernel
checks each of the eighteen coordinate rows in exact arithmetic. -/
theorem balanced : Balanced active faceLeft faceRight (chart faceLeft faceRight) faceReactions
    (restrict active dual) LinearMap.id := by
  refine Balanced.ofBasis active faceLeft faceRight (fun i => Pi.basisFun ℚ (active i))
    (fun i => (curl_posSemidef i).isSymm) ?_
  simp only [Pi.basisFun_apply]
  decide +kernel

theorem dual_energy :
    reducedEnergy active faceLeft faceRight (chart faceLeft faceRight) (restrict active dual) =
      4 / 3 := by
  decide +kernel

/-- Every budget below `3/4` is excluded for every global coefficient vector. -/
theorem excludes {budget : ℚ} (low : budget < 3 / 4) :
    ¬ ∃ g : Fin 10 → ℚ, let x := restrict active g
      chainWork active work x = 1 ∧ chainForm active curl x x ≤ budget :=
  balanced.excludes active faceLeft faceRight curl_posSemidef 1 budget
    (by rw [dual_energy]; norm_num; linarith)

/-- The conforming primal `(3/4) e_(c₀ c₁)`. -/
def conforming : Fin 10 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 3/4, 0, 0]

theorem conforming_work : chainWork active work (restrict active conforming) = 1 := by
  decide +kernel

theorem conforming_energy :
    chainForm active curl (restrict active conforming) (restrict active conforming) = 3 / 4 := by
  decide +kernel

/-- The conforming minimum at unit work is exactly `3/4`. -/
theorem minimum :
    IsLeast {e : ℚ | ∃ g : Fin 10 → ℚ, chainWork active work (restrict active g) = 1 ∧
      chainForm active curl (restrict active g) (restrict active g) = e} (3 / 4) := by
  have least := balanced.least_energy active faceLeft faceRight curl_posSemidef conforming_work
    (by rw [dual_energy]; norm_num) (by rw [dual_energy, conforming_energy]; norm_num)
  rwa [dual_energy, show ((LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1)^2 / (4 / 3) = 3 / 4 by norm_num] at least

/-- The tree's false admission: a product field passes both arc checks with unit work and zero
energy, while no global field reaches any budget below `3/4`. It has no global preimage. -/
theorem false_admission :
    (Matched active (Fin.castSucc : Fin 2 → Fin 3) Fin.succ broken ∧
      chainWork active work broken = 1 ∧ chainForm active curl broken broken = 0) ∧
    (¬ ∃ g : Fin 10 → ℚ, let x := restrict active g
      chainWork active work x = 1 ∧ chainForm active curl x x ≤ 0) ∧
    ¬ ∃ g, restrict active g = broken := by
  refine ⟨⟨broken_tree_matched, broken_work, broken_energy⟩, excludes (by norm_num), ?_⟩
  rintro ⟨g, hg⟩
  exact excludes (budget := 0) (by norm_num)
    ⟨g, by simpa only [hg] using broken_work, by simp only [hg, broken_energy, le_refl]⟩

/-- The unfilled path is not glued: gluing would make the broken field global. -/
theorem tree_not_glued : ¬ Glued (Fin.castSucc : Fin 2 → Fin 3) Fin.succ active := fun glued =>
  false_admission.2.2 ((matched_iff_restrict active _ _ glued broken).mp broken_tree_matched)

/-- The tree checker's own seams accept the broken field, and its topology test rejects the
path, as it must. -/
theorem tree_checker :
    WhitneyPatchTreeSoundness.Matched active Fin.castSucc broken ∧
      ¬ WhitneyPatchTreeTopology.Admitted active (Fin.castSucc : Fin 2 → Fin 3) :=
  ⟨(Tree.matched_iff active Fin.castSucc broken).mp broken_tree_matched,
    fun admitted => tree_not_glued (Tree.glued active Fin.castSucc admitted)⟩

/-- Balance needs no matching: the broken gradient added to the adjoint keeps balance and energy
`4/3`, but fails the face seam on `ac₀`. -/
theorem unmatched_balanced :
    Balanced active faceLeft faceRight (chart faceLeft faceRight) faceReactions
      (restrict active dual + broken) LinearMap.id ∧
    reducedEnergy active faceLeft faceRight (chart faceLeft faceRight)
      (restrict active dual + broken) = 4 / 3 ∧
    ¬ Matched active faceLeft faceRight (restrict active dual + broken) := by
  refine ⟨Balanced.ofBasis active faceLeft faceRight (fun i => Pi.basisFun ℚ (active i))
    (fun i => (curl_posSemidef i).isSymm) ?_, by decide +kernel, fun h => ?_⟩
  · simp only [Pi.basisFun_apply]
    decide +kernel
  · have := congrFun (h 1) ⟨1, faceEdge_mem 1 1⟩
    change dual 1 + brokenTable 0 1 = dual 1 + brokenTable 2 1 at this
    exact absurd this (by decide +kernel)

/-- Seam `01` with its reaction negated. -/
def flippedReactions : Reactions (F := ℚ) active faceLeft faceRight :=
  fun s => if s = 0 then -faceReactions s else faceReactions s

/-- Flipping the sign of one reaction breaks balance at patch `0` on edge `ac₁`. -/
theorem flipped_unbalanced : ¬ Balanced active faceLeft faceRight (chart faceLeft faceRight)
    flippedReactions (restrict active dual) LinearMap.id := by
  intro h
  have := h.station 0 (Pi.single ⟨2, edge_mem 0 2⟩ 1)
  revert this
  decide +kernel

end Ball
end Max.WhitneyPatchGraphRegressions

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.edge_incident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.edge_incident

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.edge_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.edge_support

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.volume_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.volume_eq

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.curlVector_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.curlVector_eq

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.mass_eq

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.curl_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.curl_physical

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.work_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.work_physical

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.curlMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.curlMatrix_eq

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.workRow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.workRow_eq

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.assembled_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.assembled_work

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.face_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.face_glued

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.tree_scan_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.tree_scan_rejects

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.broken_tree_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.broken_tree_matched

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.broken_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.broken_work

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.broken_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.broken_energy

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.balanced

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.excludes

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.minimum

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.false_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.false_admission

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.tree_not_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.tree_not_glued

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.tree_checker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.tree_checker

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.unmatched_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.unmatched_balanced

/-- info: 'Max.WhitneyPatchGraphRegressions.Ball.flipped_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphRegressions.Ball.flipped_unbalanced
