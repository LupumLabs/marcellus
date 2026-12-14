import Max.Whitney.WhitneyPatchBipyramid
import Max.Whitney.WhitneyPatchConformingReplay
import Max.Whitney.WhitneyPatchExterior
import Max.Whitney.WhitneyPatchMeshAssembly

/-! Exact facet cancellation for the registered target mesh. -/

namespace Max.WhitneyPatchBipyramidMesh

open MeasureTheory AffineTetrahedralOverlap TetrahedronMoments TetrahedronGreen
open WhitneyPatchBipyramid (source target)
open WhitneyPatchBipyramidData (point sourceEdges targetEdges incidence tick)
open WhitneyPatchFrame WhitneyPatchExterior WhitneyPatchWeakCurl WhitneyPatchMeshAssembly

set_option autoImplicit false
set_option maxRecDepth 8192

private def endpoints (edges : Fin 5 → Fin 7 × Fin 7) (e : Fin 5) : VecQ × VecQ :=
  (point (edges e).1, point (edges e).2)

private def incidenceOption (c : Fin 6) (e : Fin 5) : Option (Fin 4 × Fin 4) :=
  let ends := incidence c e
  if ends.1 = ends.2 then none else some ends

def sourceFrame : Frame source (Fin 5) :=
  ⟨endpoints sourceEdges, by decide +kernel, by decide +kernel, incidenceOption, by decide +kernel⟩

def targetFrame : Frame target (Fin 5) :=
  ⟨endpoints targetEdges, by decide +kernel, by decide +kernel, incidenceOption, by decide +kernel⟩

private abbrev Face := Fin 6 × Fin 4

private def mateOf (f : Face) : Face :=
  (![![(3,1), (0,1), (1,3), (2,2)],
     ![(4,1), (1,1), (2,3), (0,2)],
     ![(5,1), (2,1), (0,3), (1,2)],
     ![(3,0), (0,0), (4,3), (5,2)],
     ![(4,0), (1,0), (5,3), (3,2)],
     ![(5,0), (2,0), (3,3), (4,2)]] : Fin 6 → Fin 4 → Face) f.1 f.2

private theorem mate_involutive : Function.Involutive mateOf := by
  change ∀ f, mateOf (mateOf f) = f
  decide +kernel

private def mate : Equiv.Perm Face := Function.Involutive.toPerm mateOf mate_involutive

private theorem interior_mate_other : ∀ f, mate f ≠ f → (mate f).1 ≠ f.1 := by decide +kernel

private theorem exterior_supported : ∀ f, mate f = f → SupportsMesh target f := by decide +kernel

private theorem corner_vertices : ∀ f, mate f ≠ f → ∀ j : Fin 3,
    (target (mate f).1).vertex ((mate f).2.succAbove j) = (target f.1).vertex (f.2.succAbove j) := by
  decide +kernel

private theorem tick_pos : 0 < (tick : ℝ) := by norm_num [tick, WhitneyPatchBipyramidData.tick]

private theorem exterior (f : Face) (fixed : mate f = f) (q : FacePoint) (_ : q ∈ faceReference) :
    facePoint (target f.1) tick f.2 q ∉ interior (meshDomain target tick) :=
  face_not_mem_interior target tick tick_pos f (exterior_supported f fixed) q

private theorem target_disjoint : Pairwise fun a b =>
    AEDisjoint volume (cellDomain (target a) tick) (cellDomain (target b) tick) :=
  fun _ _ ne => cellDomain_disjoint tick tick_pos (WhitneyPatchConformingReplay.axial_target_faceToFace _ _ ne).aeDisjoint

set_option maxHeartbeats 2500000 in
private theorem corner_flux : ∀ f, mate f ≠ f → ∀ e a b j,
    basisFluxQ targetFrame (mate f) e a b j = -basisFluxQ targetFrame f e a b j := by
  decide +kernel

/-- The registered target cells meet with matching signed tangential traces. -/
noncomputable def targetMesh : CertifiedMesh targetFrame (tick : ℝ) :=
  ⟨FacetCertificate.ofRatCorners targetFrame tick tick_pos mate mate_involutive interior_mate_other exterior
    (fun _ => Equiv.refl _) corner_vertices corner_flux,
    target_disjoint⟩

/-- The exact face checks give square-integrable weak curl for every real target coefficient vector. -/
theorem weak_curl (x : Fin 5 → ℝ) :
    HasWeakCurl (meshDomain target tick) (field targetFrame tick x) (fieldCurl targetFrame tick x) :=
  CertifiedMesh.hasWeakCurl targetFrame tick targetMesh x

end Max.WhitneyPatchBipyramidMesh

/-- info: 'Max.WhitneyPatchBipyramidMesh.weak_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidMesh.weak_curl
