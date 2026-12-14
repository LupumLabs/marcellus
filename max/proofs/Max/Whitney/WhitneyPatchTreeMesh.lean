import Max.Whitney.WhitneyPatchTreeData
import Max.Whitney.WhitneyPatchConforming
import Max.Whitney.WhitneyPatchExterior
import Max.Whitney.WhitneyPatchLocalExterior
import Max.Whitney.WhitneyPatchPhysicalSoundness

/-! Physical overlap and the oriented target frame of the branching four-patch fixture. -/

namespace Max.WhitneyPatchTreeMesh

open MeasureTheory AffineTetrahedralOverlap TetrahedronMoments TetrahedronGreen
open WhitneyPatchTreeData (point sourceCorners targetCorners childCorners row col owner tick
  sourceEdges targetEdges sourceIncidence targetIncidence sourceCoefficients probe)
open WhitneyPatchFrame WhitneyPatchConforming WhitneyPatchExterior WhitneyPatchWeakCurl
open WhitneyPatchLocalExterior (LocallySupports)
open WhitneyPatchMeshAssembly WhitneyPatchPhysicalSoundness

set_option autoImplicit false
set_option maxRecDepth 32768

abbrev Cell := Fin 5
abbrev Piece := Fin 6
abbrev SourceEdge := Fin WhitneyPatchTreeData.sourceEdgeCount
abbrev TargetEdge := Fin WhitneyPatchTreeData.targetEdgeCount

private def vertices (v : Fin 4 → Fin 9) : Vertices := fun i => point (v i)

def source (c : Cell) : Tet := ⟨vertices (sourceCorners c),
  (by decide +kernel : ∀ i, signedDetQ (vertices (sourceCorners i)) ≠ 0) c⟩

def target (c : Cell) : Tet := ⟨vertices (targetCorners c),
  (by decide +kernel : ∀ i, signedDetQ (vertices (targetCorners i)) ≠ 0) c⟩

def child (c : Piece) : Tet := ⟨vertices (childCorners c),
  (by decide +kernel : ∀ i, signedDetQ (vertices (childCorners i)) ≠ 0) c⟩

/-- Both independent partitions are covered by exactly the supplied pieces. -/
theorem overlap : Certificate source target child row col :=
  Certificate.ofFacetChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def ends (edge : Fin 9 × Fin 9) : VecQ × VecQ :=
  (point edge.1, point edge.2)

private def incident (pair : Fin 4 × Fin 4) : Option (Fin 4 × Fin 4) :=
  if pair.1 = pair.2 then none else some pair

def sourceFrame : Frame source SourceEdge :=
  ⟨ends ∘ sourceEdges, by decide +kernel, by decide +kernel,
    fun c e => incident (sourceIncidence c e), by decide +kernel⟩

def targetFrame : Frame target TargetEdge :=
  ⟨ends ∘ targetEdges, by decide +kernel, by decide +kernel,
    fun c e => incident (targetIncidence c e), by decide +kernel⟩

def ownedCells (p : Fin 4) : Finset Cell := Finset.univ.filter fun c => owner c = p

abbrev active (p : Fin 4) := targetFrame.active (ownedCells p)

instance (p : Fin 4) (e : TargetEdge) : Decidable (e ∈ active p) := by
  change Decidable (∃ c ∈ ownedCells p, (targetFrame.incident c e).isSome = true)
  infer_instance

abbrev Face := Cell × Fin 4

private def faceCorners (f : Face) : List (Fin 9) :=
  (List.finRange 3).map fun j => targetCorners f.1 (f.2.succAbove j)

private def faces : List Face := (List.finRange 5).flatMap fun c =>
  (List.finRange 4).map (c, ·)

/-- Two cells may list a shared face in different orders, so faces are compared as sets. -/
private def mateOf (f : Face) : Face :=
  ((faces.filter fun g => g.1 != f.1).find? fun g =>
    (faceCorners f).all fun v => (faceCorners g).contains v).getD f

private theorem mate_involutive : Function.Involutive mateOf :=
  (by decide +kernel : ∀ f, mateOf (mateOf f) = f)

private def mate : Equiv.Perm Face := Function.Involutive.toPerm mateOf mate_involutive

private theorem mate_other : ∀ f, mate f ≠ f → (mate f).1 ≠ f.1 := by decide +kernel

/-- The three outer cells make the target mesh nonconvex. -/
theorem exterior_unsupported : ∃ f, mate f = f ∧ ¬ SupportsMesh target f := by decide +kernel

private theorem exterior_local : ∀ f, mate f = f → LocallySupports target f := by decide +kernel

/-- The position on the mate of each face corner. -/
private def align (f : Face) (j : Fin 3) : Fin 3 :=
  ((List.finRange 3).find? fun k =>
    targetCorners (mate f).1 ((mate f).2.succAbove k) == targetCorners f.1 (f.2.succAbove j)).getD j

private theorem align_bijective : ∀ f, Function.Bijective (align f) := by decide +kernel

private noncomputable def perm (f : Face) : Equiv.Perm (Fin 3) := Equiv.ofBijective (align f) (align_bijective f)

private theorem corner_vertices : ∀ f, mate f ≠ f → ∀ j : Fin 3,
    (target (mate f).1).vertex ((mate f).2.succAbove (perm f j)) =
      (target f.1).vertex (f.2.succAbove j) := by
  decide +kernel

private theorem corner_flux : ∀ f, mate f ≠ f → ∀ e a b j,
    basisFluxQ targetFrame (mate f) e a b (perm f j) = -basisFluxQ targetFrame f e a b j := by
  decide +kernel

theorem tick_pos : 0 < (tick : ℝ) := by norm_num [tick]

private theorem target_face_to_face : ∀ a b, a ≠ b → FaceToFace (target a) (target b) := by
  decide +kernel

/-- Interior facet flux cancels in the registered direction of each edge. -/
noncomputable def targetMesh : CertifiedMesh targetFrame (tick : ℝ) :=
  ⟨FacetCertificate.ofRatCorners targetFrame tick tick_pos mate mate_involutive mate_other
      (fun f fixed _ inside => WhitneyPatchLocalExterior.face_not_mem_interior target tick tick_pos f
        (exterior_local f fixed) inside)
      perm corner_vertices corner_flux,
    fun _ _ ne => cellDomain_disjoint tick tick_pos (target_face_to_face _ _ ne).aeDisjoint⟩

def tests (_ : Unit) (e : TargetEdge) : ℝ := (probe e : ℝ)

/-- The stored RHS denotes work of the original source on the actual intersections. -/
noncomputable def sourceMoment : Unit → ℝ :=
  sourceIntegral sourceFrame targetFrame tests (fun e => (sourceCoefficients e : ℝ)) tick

end Max.WhitneyPatchTreeMesh
