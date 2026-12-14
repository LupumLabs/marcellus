import Max.Whitney.EllipsoidCurlReplay
import Max.Whitney.WhitneyPatchBipyramidMesh
import Max.Whitney.WhitneyPatchGeometryWords

/-! Bounded assembly from the ordered bipyramid cells, incidences, and refinement. -/

namespace Max.WhitneyPatchGeometryReplay

open Matrix AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchBipyramid (source target child)
open WhitneyPatchBipyramidData (row col probe tick owner sourceGram patchWork patchEnergy targetWork targetEnergy)
open WhitneyPatchBipyramidMesh (sourceFrame targetFrame)
open WhitneyPatchGeometryWords (identified identified_eq_word pieceEntryQ pieceWords curlWords curlWeight combineProbe)
open EllipsoidCurlVerifiedChecks (Exact)
open EllipsoidCurlReplay (ReplayMat ReplayVec)

set_option autoImplicit false
set_option maxRecDepth 32768

abbrev word := WhitneyPatchGeometryWords.word

/-- The local columns are the sorted global target edges that occur on owned cells. -/
def localEdge (p : Fin 2) : Fin 4 → Fin 5 := ![p.castLE (by decide), 2, 3, 4]

private def ownedCells (p : Fin 2) : List (Fin 6) :=
  (List.finRange 6).filter fun c => decide (owner c = p)

private theorem owned_count : ∀ p, (ownedCells p).length = 3 := by decide +kernel

private def ownedCell (p : Fin 2) (i : Fin 3) : Fin 6 :=
  (ownedCells p).get (i.cast (owned_count p).symm)

private def activeEdges (p : Fin 2) : List (Fin 5) :=
  (List.finRange 5).filter fun e =>
    (ownedCells p).any fun c => (targetFrame.incident c e).isSome

theorem local_edge_order : ∀ p, activeEdges p = (List.finRange 4).map (localEdge p) := by
  decide +kernel

private def mixedPieceQ (e f : Fin 5) (k : Fin 9) : ℚ :=
  pieceEntryQ tick (child k) (target (col k)) (source (row k))
    (targetFrame.incident (col k) e) (sourceFrame.incident (row k) f)

private def mixedEntry (e f : Fin 5) : Option (Exact (∑ k, mixedPieceQ e f k)) :=
  Exact.sum fun k => pieceWords tick (child k) (target (col k)) (source (row k))
    (targetFrame.incident (col k) e) (sourceFrame.incident (row k) f)

private def ownPieceQ (p : Fin 2) (e : Fin 5) (j : Fin 4) (i : Fin 3) : ℚ :=
  let c := ownedCell p i
  pieceEntryQ tick (target c) (target c) (target c) (targetFrame.incident c e)
    (targetFrame.incident c (localEdge p j))

private def ownEntry (p : Fin 2) (e : Fin 5) (j : Fin 4) :
    Option (Exact (∑ i, ownPieceQ p e j i)) :=
  Exact.sum fun i =>
    let c := ownedCell p i
    pieceWords tick (target c) (target c) (target c) (targetFrame.incident c e)
      (targetFrame.incident c (localEdge p j))

/-- Original cross Gram after applying the test row to the ordered overlap. -/
def sourceGramWords : ReplayVec sourceGram :=
  fun e => identified (combineProbe probe fun f => mixedEntry f e) (sourceGram e)

/-- Each work column was paired over the cells owned by that patch. -/
def patchWorkWords (p : Fin 2) : ReplayMat (fun (_ : Fin 1) j => patchWork p (localEdge p j)) :=
  fun _ j => identified (combineProbe probe fun e => ownEntry p e j) (patchWork p (localEdge p j))

private def curlSlot (p : Fin 2) (i : Fin 9) : Fin 6 × Fin 3 :=
  let ck := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm i
  (ownedCell p ck.1, ck.2)

private def weightedTermQ (p : Fin 2) (a b : Fin 4) (i : Fin 9) : ℚ :=
  let c := (curlSlot p i).1
  let k := (curlSlot p i).2
  volumeQ (target c) / tick *
    curlColumnQ (target c) (targetFrame.incident c (localEdge p a)) k *
    curlColumnQ (target c) (targetFrame.incident c (localEdge p b)) k

/-- Rows are visited in cell order, then Cartesian component order. The two products
follow the same association as the native weighted Gram. -/
private def upperEntry (p : Fin 2) (a b : Fin 4) :
    Option (Exact (∑ i, weightedTermQ p a b i)) :=
  Exact.sum fun i => do
    let c := (curlSlot p i).1
    let k := (curlSlot p i).2
    let t := target c
    let w ← curlWeight tick t
    let x ← curlWords t (targetFrame.incident c (localEdge p a)) k
    let y ← curlWords t (targetFrame.incident c (localEdge p b)) k
    Exact.mul (← w.mul x) y

/-- The lower triangle uses the same computed word as the transposed upper entry. -/
def patchGramWords (p : Fin 2) :
    ReplayMat (fun i j => patchEnergy p (localEdge p i) (localEdge p j)) := fun a b =>
  if a ≤ b then identified (upperEntry p a b) (patchEnergy p (localEdge p a) (localEdge p b))
  else identified (upperEntry p b a) (patchEnergy p (localEdge p a) (localEdge p b))

private def localIndex (p : Fin 2) (e : Fin 5) : Option (Fin 4) :=
  (List.finRange 4).find? fun i => decide (localEdge p i = e)

private def scatteredWork (p : Fin 2) :
    (j : Option (Fin 4)) → Option (Exact (j.elim 0 fun i => patchWork p (localEdge p i)))
  | none => some Exact.zero
  | some j => patchWorkWords p 0 j

private def scatteredGramQ (p : Fin 2) : Option (Fin 4) → Option (Fin 4) → ℚ
  | some a, some b => patchEnergy p (localEdge p a) (localEdge p b)
  | _, _ => 0

private def scatteredGram (p : Fin 2) :
    (a b : Option (Fin 4)) → Option (Exact (scatteredGramQ p a b))
  | some a, some b => patchGramWords p a b
  | none, _ => some Exact.zero
  | some _, none => some Exact.zero

/-- The global block scatters the replayed local entries in owner order. -/
def globalWorkWords : ReplayVec targetWork := fun e =>
  identified (Exact.sum fun p => scatteredWork p (localIndex p e)) (targetWork e)

def globalGramWords : ReplayMat targetEnergy := fun e f =>
  identified (Exact.sum fun p => scatteredGram p (localIndex p e) (localIndex p f)) (targetEnergy e f)

set_option maxHeartbeats 5000000 in
/-- All native raw work columns succeed, including the test edges whose
coefficient is zero in the final declared probe. -/
theorem raw_work_replays :
    (∀ e f, (mixedEntry e f).isSome) ∧ (∀ p e j, (ownEntry p e j).isSome) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem source_gram_replays : ∀ e, (sourceGramWords e).isSome := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem patch_work_replays : ∀ p j, (patchWorkWords p 0 j).isSome := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem patch_gram_replays : ∀ p i j, (patchGramWords p i j).isSome := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem global_work_replays : ∀ e, (globalWorkWords e).isSome := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem global_gram_replays : ∀ e f, (globalGramWords e f).isSome := by decide +kernel

/-- The checked tables have the same words as the canonical physical entries.
These equalities reuse the closed success proofs in later kernel conversions. -/
theorem sourceGramWords_eq (e : Fin 5) :
    sourceGramWords e = word (sourceGram e) :=
  identified_eq_word _ (source_gram_replays e)

theorem patchWorkWords_eq (p : Fin 2) (r : Fin 1) (j : Fin 4) :
    patchWorkWords p r j = word (patchWork p (localEdge p j)) :=
  identified_eq_word _ (patch_work_replays p j)

theorem patchGramWords_eq (p : Fin 2) (i j : Fin 4) :
    patchGramWords p i j = word (patchEnergy p (localEdge p i) (localEdge p j)) := by
  have success := patch_gram_replays p i j
  by_cases h : i ≤ j
  · simp only [patchGramWords, if_pos h] at success ⊢
    exact identified_eq_word _ success
  · simp only [patchGramWords, if_neg h] at success ⊢
    exact identified_eq_word _ success

theorem globalWorkWords_eq (e : Fin 5) :
    globalWorkWords e = word (targetWork e) :=
  identified_eq_word _ (global_work_replays e)

theorem globalGramWords_eq (e f : Fin 5) :
    globalGramWords e f = word (targetEnergy e f) :=
  identified_eq_word _ (global_gram_replays e f)

end Max.WhitneyPatchGeometryReplay
