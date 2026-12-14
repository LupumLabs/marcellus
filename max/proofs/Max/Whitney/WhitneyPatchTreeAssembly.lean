import Max.Whitney.WhitneyPatchTreeMesh
import Max.Whitney.WhitneyPatchGeometryWords

/-! Ordered geometry-to-table replay for the branching four-patch Whitney fixture. -/

namespace Max.WhitneyPatchTreeAssembly

open Matrix AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchTreeData (row col probe tick owner sourceGram patchWork patchEnergy localWidth localEdge)
open WhitneyPatchTreeMesh (Cell Piece SourceEdge TargetEdge source target child sourceFrame targetFrame)
open WhitneyPatchGeometryWords
open EllipsoidCurlReplay (ReplayMat ReplayVec)
open EllipsoidCurlVerifiedChecks (Exact)

set_option autoImplicit false
set_option maxRecDepth 32768

abbrev Column (p : Fin 4) := Fin (localWidth p)

def work (p : Fin 4) : Matrix (Fin 1) (Column p) ℚ :=
  fun _ j => patchWork p (localEdge p j)

def gram (p : Fin 4) : Matrix (Column p) (Column p) ℚ :=
  fun i j => patchEnergy p (localEdge p i) (localEdge p j)

private def ownedList (p : Fin 4) : List Cell := (List.finRange 5).filter fun c => owner c == p

private abbrev Owned (p : Fin 4) := Fin (ownedList p).length

private def ownedCell (p : Fin 4) (i : Owned p) : Cell := (ownedList p).get i

private def actualEdges (p : Fin 4) : List TargetEdge :=
  (List.finRange WhitneyPatchTreeData.targetEdgeCount).filter fun e =>
    (ownedList p).any fun c => (targetFrame.incident c e).isSome

theorem local_edge_order : ∀ p, actualEdges p = (List.finRange (localWidth p)).map (localEdge p) := by
  decide +kernel

private def mixedQ (e : TargetEdge) (f : SourceEdge) (i : Piece) : ℚ :=
  pieceEntryQ tick (child i) (target (col i)) (source (row i))
    (targetFrame.incident (col i) e) (sourceFrame.incident (row i) f)

private def mixedEntry (e : TargetEdge) (f : SourceEdge) : Option (Exact (∑ i, mixedQ e f i)) :=
  Exact.sum fun i => pieceWords tick (child i) (target (col i)) (source (row i))
    (targetFrame.incident (col i) e) (sourceFrame.incident (row i) f)

private def ownQ (p : Fin 4) (e : TargetEdge) (j : Column p) (i : Owned p) : ℚ :=
  let c := ownedCell p i
  pieceEntryQ tick (target c) (target c) (target c) (targetFrame.incident c e)
    (targetFrame.incident c (localEdge p j))

private def ownEntry (p : Fin 4) (e : TargetEdge) (j : Column p) :
    Option (Exact (∑ i, ownQ p e j i)) :=
  Exact.sum fun i =>
    let c := ownedCell p i
    pieceWords tick (target c) (target c) (target c) (targetFrame.incident c e)
      (targetFrame.incident c (localEdge p j))

/-- Compare every cross-Gram column in the original registered test. -/
def sourceWords : ReplayVec sourceGram :=
  fun f => identified (combineProbe probe fun e => mixedEntry e f) (sourceGram f)

def workWords (p : Fin 4) : ReplayMat (work p) :=
  fun _ j => identified (combineProbe probe fun e => ownEntry p e j) (work p 0 j)

private def curlSlot (p : Fin 4) (i : Fin ((ownedList p).length * 3)) : Cell × Fin 3 :=
  let ck := (finProdFinEquiv : Owned p × Fin 3 ≃ Fin ((ownedList p).length * 3)).symm i
  (ownedCell p ck.1, ck.2)

private def curlTermQ (p : Fin 4) (a b : Column p) (i : Fin ((ownedList p).length * 3)) : ℚ :=
  let c := (curlSlot p i).1
  let k := (curlSlot p i).2
  volumeQ (target c) / tick *
    curlColumnQ (target c) (targetFrame.incident c (localEdge p a)) k *
    curlColumnQ (target c) (targetFrame.incident c (localEdge p b)) k

private def upperEntry (p : Fin 4) (a b : Column p) : Option (Exact (∑ i, curlTermQ p a b i)) :=
  Exact.sum fun i => do
    let c := (curlSlot p i).1
    let k := (curlSlot p i).2
    let t := target c
    let w ← curlWeight tick t
    let x ← curlWords t (targetFrame.incident c (localEdge p a)) k
    let y ← curlWords t (targetFrame.incident c (localEdge p b)) k
    Exact.mul (← w.mul x) y

/-- Both triangles use the captured upper-entry order. -/
def gramWords (p : Fin 4) : ReplayMat (gram p) := fun i j =>
  if i ≤ j then identified (upperEntry p i j) (gram p i j)
  else identified (upperEntry p j i) (gram p i j)

set_option maxHeartbeats 10000000 in
/-- Check raw entries even when the signed probe skips them. -/
theorem raw_work_replays :
    (∀ e f, (mixedEntry e f).isSome) ∧ (∀ p e j, (ownEntry p e j).isSome) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem source_replays : ∀ f, (sourceWords f).isSome := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem work_replays : ∀ p j, (workWords p 0 j).isSome := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem gram_replays : ∀ p i j, (gramWords p i j).isSome := by decide +kernel

/-- Later checked table comparisons can reuse canonicalization without redoing geometry. -/
theorem sourceWords_eq (f : SourceEdge) : sourceWords f = word (sourceGram f) :=
  identified_eq_word _ (source_replays f)

theorem workWords_eq (p : Fin 4) (r : Fin 1) (i : Column p) :
    workWords p r i = word (work p r i) :=
  Fin.eq_zero r ▸ identified_eq_word _ (work_replays p i)

theorem gramWords_eq (p : Fin 4) (i j : Column p) : gramWords p i j = word (gram p i j) := by
  have success := gram_replays p i j
  by_cases h : i ≤ j
  · simp only [gramWords, if_pos h] at success ⊢
    exact identified_eq_word _ success
  · simp only [gramWords, if_neg h] at success ⊢
    exact identified_eq_word _ success

end Max.WhitneyPatchTreeAssembly
