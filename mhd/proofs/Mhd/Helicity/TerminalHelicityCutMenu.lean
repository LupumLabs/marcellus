import Mhd.Helicity.TerminalHelicityObservation

/-!
# Sharp number of translated face partitions on a periodic box

On the unit-spaced four-by-four-by-four torus, omitting any one of the
eight dyadic translations leaves an exact curl invisible with a nonzero
native paired component. Its edge potential has two nonzero entries.
-/

namespace Mhd.TerminalHelicityCutMenu

open Mhd.NativeHallGuide
open Mhd.HallAdjoint (Triple)
open Mhd.HallAdjoint.Periodic (Field)
open Mhd.TerminalHelicityObservation (Box boxGrid translatedCuts fineAnchor facePatches facePatches_apply faceMean)

abbrev Fine := Box 4 4 4
abbrev Origin := Box 2 2 2

def grid : Grid Fine := boxGrid 4 4 4 (1, 1, 1) (by norm_num)

private def wraps := HallAdjoint.Periodic.cartesian 4 4 4
private def embed (i : Fin 2) : Fin 4 := i.castLE (by decide)
private def baseZ (o : Origin) : Fin 4 := if o.2.2 = 1 then 0 else 1

/-- Axial edge potential, placed to distinguish one prescribed origin. -/
private def axial (o : Origin) (q : Fine) : ℤ :=
  if q.1 = embed o.1 ∧ q.2.1 = embed o.2.1 then
    if q.2.2 = baseZ o then 1 else if q.2.2 = finRotate 4 (baseZ o) then -1 else 0
  else 0

private noncomputable def potential (o : Origin) : Density Fine := fun q ↦ (0, 0, (axial o q : ℝ))

private abbrev Rows := Fine → ℤ × ℤ × ℤ
private def integerCurl (o : Origin) : Rows := fun q ↦
  (axial o (wraps.y q) - axial o q, axial o q - axial o (wraps.x q), 0)

private noncomputable def realize (r : Rows) : Density Fine := fun q ↦
  ((r q).1, (r q).2.1, (r q).2.2)

private theorem curl_potential (o : Origin) : curl grid (potential o) = realize (integerCurl o) := by
  funext q
  simp [curl, grid, boxGrid, Field.ofComponents, Field.x, Field.y, Field.z, potential, realize,
    integerCurl, wraps]

private def numerator (s t : Equiv.Perm Fine) (f : Fine → ℤ) (q : Fine) : ℤ :=
  f q + f (s q) + f (t q) + f (t (s q))

private def patch (r : Rows) (q : Fine) : ℤ × ℤ × ℤ :=
  (numerator wraps.y wraps.z (fun j ↦ (r j).1) q,
   numerator wraps.z wraps.x (fun j ↦ (r j).2.1) q,
   numerator wraps.x wraps.y (fun j ↦ (r j).2.2) q)

private theorem facePatches_realize (r : Rows) (q : Fine) :
    facePatches grid (realize r) q =
      (((patch r q).1 : ℝ) / 4, ((patch r q).2.1 : ℝ) / 4, ((patch r q).2.2 : ℝ) / 4) := by
  rw [facePatches_apply]
  simp [faceMean, patch, numerator, Field.x, Field.y, Field.z, realize, grid, boxGrid, wraps]

private def anchor (o c : Origin) : Fine :=
  (fineAnchor c.1 o.1, fineAnchor c.2.1 o.2.1, fineAnchor c.2.2 o.2.2)

private def testSite (o : Origin) : Fine := (embed o.1, finRotate 4 (embed o.2.1), baseZ o)

private def corner (q : Fine) := wraps.y.symm (wraps.z.symm q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem missing_patch : ∀ (o e c : Origin), e ≠ o → patch (integerCurl o) (anchor e c) = 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem surviving_component : ∀ o : Origin,
    (patch (integerCurl o) (corner (testSite o))).1 +
      (patch (integerCurl o) (corner (wraps.x (testSite o)))).1 = -1 := by
  decide +kernel

/-- Every translated dyadic face record except the supplied origin. -/
noncomputable def remainingCuts (o : Origin) :
    Density Fine →ₗ[ℝ] ({e : Origin // e ≠ o} → Origin → Triple) where
  toFun b e := translatedCuts grid b e.val
  map_add' b d := by funext e c; simp [translatedCuts]
  map_smul' r b := by funext e c; simp [translatedCuts]

private theorem invisible (o : Origin) : remainingCuts o (curl grid (potential o)) = 0 := by
  rw [curl_potential]
  funext e c
  change facePatches grid (realize (integerCurl o)) (anchor e.val c) = (0, 0, 0)
  rw [facePatches_realize, missing_patch o e.val c e.property]
  norm_num

private theorem paired_component (o : Origin) :
    (pairing grid (curl grid (potential o)) (testSite o)).1 = -1 / 8 := by
  rw [curl_potential, TerminalHelicityObservation.pairing_from_facePatches]
  change forwardAverage wraps.x (fun q ↦ (facePatches grid (realize (integerCurl o)) (corner q)).1)
    (testSite o) = _
  simp only [forwardAverage_apply, facePatches_realize]
  have h : ((patch (integerCurl o) (corner (testSite o))).1 : ℝ) +
      ((patch (integerCurl o) (corner (wraps.x (testSite o)))).1 : ℝ) = -1 := by
    exact_mod_cast surviving_component o
  linarith

/-- A native exact curl hidden at the seven observed origins has a paired
component of magnitude one eighth at a concrete fine site. -/
theorem missed_exact_mode (o : Origin) :
    ∃ (a : Density Fine) (q : Fine), remainingCuts o (curl grid a) = 0 ∧
      (pairing grid (curl grid a) q).1 = -1 / 8 :=
  ⟨potential o, testSite o, invisible o, paired_component o⟩

/-- No scalar decoder from seven prescribed translated partitions works for
all exact curls on this box. This holds for each choice of omitted origin. -/
theorem seven_cuts_insufficient (o : Origin) :
    ¬ HelicityRestriction.ConstantOnFibers ((remainingCuts o).comp (curl grid)) (helicity grid) := by
  intro descends
  have h := (TerminalHelicityObservation.linear_face_record_iff grid (remainingCuts o)).mp descends
    _ ⟨potential o, rfl⟩ (invisible o)
  have hz := congrArg (fun b : Density Fine ↦ (b (testSite o)).1) h
  change (pairing grid (curl grid (potential o)) (testSite o)).1 = 0 at hz
  rw [paired_component] at hz
  norm_num at hz

/-- info: 'Mhd.TerminalHelicityCutMenu.seven_cuts_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seven_cuts_insufficient

end Mhd.TerminalHelicityCutMenu
