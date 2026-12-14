import Max.Generated.WhitneyAnnulusSource
import Max.Remeshing.RemeshingWhitneyAnnulusUniqueness
import Max.Arithmetic.CheckedRefinementVerdictEncoding

/-!
# Registered data for the square-and-diamond annulus

These finite tables specify the registered object supplied to annulus admission.
Their local Whitney masses, signed incidence, transfer rows and input words are
checked against the assembled mesh in its original edge and face order.
-/

namespace Max.WhitneyAnnulusFixture

open Aeneas Aeneas.Std Matrix
open MaxWhitneyAnnulusSource.whitney_remesh
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open RemeshingWhitneyAnnulusPeriod RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyControls (Mat)
open WhitneyWriteHaloControlsGeometry (Mesh localBoundary edgeSign cellMass area facePoints)
open CheckedRefinementVerdict (indexWord indexWord_val pointerBound)

set_option autoImplicit false

abbrev PublicWord := MaxWhitneyAnnulusSource.ellipsoid_curl.RationalValue

/-- Bounds for the public signed numerator and nonzero unsigned denominator. -/
def WordFits (n : ℤ) (d : ℕ) : Prop :=
  (IScalar.cMin .I64 ≤ n ∧ n ≤ IScalar.cMax .I64) ∧ 0 < d ∧ d ≤ UScalar.cMax .U64

instance (n : ℤ) (d : ℕ) : Decidable (WordFits n d) := by unfold WordFits; infer_instance

def publicWord (n : ℤ) (d : ℕ) (fits : WordFits n d := by decide +kernel) : PublicWord :=
  let den := U64.ofNat d fits.2.2
  ⟨I64.ofInt n fits.1, den, by
    intro zero
    have val := congrArg (fun w : U64 => w.val) zero
    have : d = 0 := by simpa [den] using val
    exact fits.2.1.ne' this⟩

theorem publicWord_fields (n : ℤ) (d : ℕ) (fits : WordFits n d) :
    (publicWord n d fits).numerator.val = n ∧ (publicWord n d fits).denominator.val.val = d := by
  simp [publicWord]

def wordValue (w : PublicWord) : ℚ := (w.numerator.val : ℚ) / (w.denominator.val.val : ℚ)

@[simp] theorem publicWord_value (n : ℤ) (d : ℕ) (fits : WordFits n d) :
    wordValue (publicWord n d fits) = (n : ℚ) / (d : ℚ) := by simp [wordValue, publicWord]

theorem decode_public (w : PublicWord) : ∃ r, Rational.from_word w.numerator w.denominator.val = .ok r ∧
    EllipsoidCurlWordReplay.Valid r ∧ EllipsoidCurlWordReplay.value r = wordValue w := by
  have pos : 0 < w.denominator.val.val :=
    Nat.pos_of_ne_zero fun h => w.denominator.property (UScalar.eq_of_val_eq (by simpa using h))
  obtain ⟨r, run, normal, value, _⟩ := CheckedRefinementWords.from_word_spec (n := w.numerator) pos
  exact ⟨r, run, normal.valid, value⟩

private def Stores (q : ℚ) : Prop :=
  (IScalar.cMin .I128 ≤ q.num ∧ q.num ≤ IScalar.cMax .I128) ∧
    (IScalar.cMin .I128 ≤ (q.den : ℤ) ∧ (q.den : ℤ) ≤ IScalar.cMax .I128)

private instance (q : ℚ) : Decidable (Stores q) := by unfold Stores; infer_instance

private def stored (q : ℚ) (fits : Stores q := by decide +kernel) : Rational :=
  ⟨I128.ofInt q.num fits.1, I128.ofInt q.den fits.2⟩

private theorem stored_value (q : ℚ) (fits : Stores q) : EllipsoidCurlWordReplay.value (stored q fits) = q := by
  simpa [EllipsoidCurlWordReplay.value, stored] using Rat.num_div_den q

private theorem stored_valid (q : ℚ) (fits : Stores q) : EllipsoidCurlWordReplay.Valid (stored q fits) := by
  simpa [EllipsoidCurlWordReplay.Valid, stored] using q.den_pos

private def vecOf {α : Type} {n : ℕ} (f : Fin n → α) (h : n ≤ 48 := by decide) :
    alloc.vec.Vec α :=
  ⟨List.ofFn f, by rw [List.length_ofFn]; exact pointerBound n (h.trans (by decide))⟩

private def sliceOf {α : Type} {n : ℕ} (f : Fin n → α) (h : n ≤ 48 := by decide) : Slice α :=
  alloc.vec.Vec.deref (vecOf f h)

private def pair {α : Type} (x y : α) : Aeneas.Std.Array α 2#usize :=
  Aeneas.Std.Array.make 2#usize [x, y]

private def triple {α : Type} (f : Fin 3 → α) : Aeneas.Std.Array α 3#usize :=
  Aeneas.Std.Array.make 3#usize (List.ofFn f)

def read3 {α : Type} (a : Aeneas.Std.Array α 3#usize) (i : Fin 3) : α :=
  a.val[i.val]'(by rw [a.property]; simp)

private theorem read3_triple {α : Type} (f : Fin 3 → α) (i : Fin 3) : read3 (triple f) i = f i := by
  fin_cases i <;> rfl

def coarseLocal : Fin 8 → Fin 3 → Fin 16 :=
  ![![0, 5, 2], ![6, 12, 5], ![4, 8, 6], ![9, 14, 8], ![7, 10, 9], ![11, 15, 10],
    ![1, 3, 11], ![2, 13, 3]]

def fineLocal : Fin 9 → Fin 3 → Fin 18 :=
  ![![3, 15, 1], ![6, 13, 5], ![4, 9, 6], ![10, 16, 9], ![8, 11, 10], ![12, 17, 11],
    ![0, 2, 12], ![1, 14, 2], ![7, 5, 15]]

-- Upper triangle in the registered global orientations, in units of 1/48.
private def coarseMass48 : Fin 8 → Fin 6 → ℤ :=
  ![![11, 7, -7, 57, 39, 57], ![281, -29, 193, 41, 47, 263],
    ![76, 60, -84, 524, 364, 500], ![457, -61, 323, 67, 67, 451],
    ![68, 68, -60, 452, 324, 460], ![487, -79, 353, 73, 61, 505],
    ![92, -108, 68, 604, 444, 644], ![685, 121, 503, 103, -79, 727]]

private def fineMass48 : Fin 9 → Fin 6 → ℤ :=
  ![![22, 18, -14, 50, -14, 18], coarseMass48 1, coarseMass48 2, coarseMass48 3,
    coarseMass48 4, coarseMass48 5, coarseMass48 6, coarseMass48 7, ![22, -14, 18, 18, -14, 50]]

private def localGram (entries : Fin 6 → ℤ) (i j : Fin 3) : ℚ :=
  (entries ((![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]] : Fin 3 → Fin 3 → Fin 6) i j) : ℚ) / 48

private def coarseArea (f : Fin 8) : ℚ := if f.val % 2 = 0 then 2 else 3 / 2
private def fineArea (f : Fin 9) : ℚ := if parent f = 0 then 1 else coarseArea (parent f)

private def forward {v e f : ℕ} (mesh : Mesh v e f) (t : Fin f) (l : Fin 3) : Bool :=
  decide (mesh.face t (localBoundary l).1 < mesh.face t (localBoundary l).2)

private def orientation (forward : Bool) : I8 := if forward then 1#i8 else (-1)#i8

private def makeCell {e : ℕ} (edges : Fin 3 → Fin e) (signs : Fin 3 → Bool)
    (gram : Fin 3 → Fin 3 → ℚ) (cellArea : ℚ) (massFits : ∀ i j, Stores (gram i j))
    (areaFits : Stores cellArea) : geometry.Cell where
  edges := triple fun i => indexWord (edges i).val
  signs := triple fun i => orientation (signs i)
  mass := triple fun i => triple fun j => stored (gram i j) (massFits i j)
  magnetic_weight := stored 1
  area := stored cellArea areaFits

private theorem coarse_bounds : ∀ f i j, Stores (localGram (coarseMass48 f) i j) := by decide +kernel
private theorem fine_bounds : ∀ f i j, Stores (localGram (fineMass48 f) i j) := by decide +kernel
private theorem coarse_area_bounds : ∀ f, Stores (coarseArea f) := by decide +kernel
private theorem fine_area_bounds : ∀ f, Stores (fineArea f) := by decide +kernel

def coarseCell (f : Fin 8) : geometry.Cell :=
  makeCell (coarseLocal f) (forward coarse f) (localGram (coarseMass48 f)) (coarseArea f)
    (coarse_bounds f) (coarse_area_bounds f)

def fineCell (f : Fin 9) : geometry.Cell :=
  makeCell (fineLocal f) (forward fine f) (localGram (fineMass48 f)) (fineArea f)
    (fine_bounds f) (fine_area_bounds f)

def cellGramValue (c : geometry.Cell) (i j : Fin 3) : ℚ :=
  EllipsoidCurlWordReplay.value (read3 (read3 c.mass i) j)

private theorem makeCell_value {e : ℕ} (edges : Fin 3 → Fin e) (signs : Fin 3 → Bool)
    (gram : Fin 3 → Fin 3 → ℚ) (cellArea : ℚ) (gm ga) (i j : Fin 3) :
    cellGramValue (makeCell edges signs gram cellArea gm ga) i j = gram i j := by
  simp only [cellGramValue, makeCell, read3_triple, stored_value]

def SmallMassWord (r : Rational) : Prop :=
  EllipsoidCurlWordReplay.Valid r ∧ |r.numerator.val| ≤ 727 ∧ r.denominator.val ≤ 48

theorem local_word_bounds :
    (∀ f i j, SmallMassWord (read3 (read3 (coarseCell f).mass i) j)) ∧
      (∀ f i j, SmallMassWord (read3 (read3 (fineCell f).mass i) j)) := by
  simp only [coarseCell, fineCell, makeCell, read3_triple, SmallMassWord, stored_valid, true_and]
  decide +kernel

theorem coarse_local_mass (f : Fin 8) (i j : Fin 3) : cellGramValue (coarseCell f) i j =
    cellMass coarse.vertex (coarse.face f) (coarse.tensor f)
      (coarse.edge (coarseLocal f i)) (coarse.edge (coarseLocal f j)) := by
  rw [coarseCell, makeCell_value]
  suffices ∀ i j, localGram (coarseMass48 f) i j = cellMass coarse.vertex (coarse.face f)
      (coarse.tensor f) (coarse.edge (coarseLocal f i)) (coarse.edge (coarseLocal f j)) from this i j
  fin_cases f <;> decide +kernel

theorem fine_local_mass (f : Fin 9) (i j : Fin 3) : cellGramValue (fineCell f) i j =
    cellMass fine.vertex (fine.face f) (fine.tensor f)
      (fine.edge (fineLocal f i)) (fine.edge (fineLocal f j)) := by
  rw [fineCell, makeCell_value]
  suffices ∀ i j, localGram (fineMass48 f) i j = cellMass fine.vertex (fine.face f)
      (fine.tensor f) (fine.edge (fineLocal f i)) (fine.edge (fineLocal f j)) from this i j
  fin_cases f <;> decide +kernel

private theorem boundedIndex {n : ℕ} (i : Fin n) (h : n ≤ 48) :
    (indexWord i.val).val = i.val := indexWord_val ((Nat.le_of_lt i.isLt).trans (h.trans (by decide)))

theorem coarse_cell_edges (f : Fin 8) (l : Fin 3) :
    (read3 (coarseCell f).edges l).val = (coarseLocal f l).val := by
  simp only [coarseCell, makeCell, read3_triple, boundedIndex _ (by decide : 16 ≤ 48)]

theorem fine_cell_edges (f : Fin 9) (l : Fin 3) :
    (read3 (fineCell f).edges l).val = (fineLocal f l).val := by
  simp only [fineCell, makeCell, read3_triple, boundedIndex _ (by decide : 18 ≤ 48)]

def scatterMass {e f : ℕ} (edges : Fin f → Fin 3 → Fin e) (cells : Fin f → geometry.Cell) : Mat e e :=
  of fun i j => ∑ t, ∑ k, ∑ l, if edges t k = i ∧ edges t l = j then cellGramValue (cells t) k l else 0

def scatterCurl {e f : ℕ} (edges : Fin f → Fin 3 → Fin e) (cells : Fin f → geometry.Cell) : Mat f e :=
  of fun t e => ∑ k, if edges t k = e then ((read3 (cells t).signs k).val : ℚ) else 0

set_option maxHeartbeats 1500000 in
theorem coarse_scattered_mass : scatterMass coarseLocal coarseCell = coarseMass := by
  rw [coarse_mass_entries]
  ext i j
  simp only [scatterMass, of_apply, coarseCell, makeCell_value]
  revert j
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem fine_scattered_mass : scatterMass fineLocal fineCell = fineMass := by
  rw [fine_mass_entries]
  ext i j
  simp only [scatterMass, of_apply, fineCell, makeCell_value]
  revert j
  fin_cases i <;> decide +kernel

theorem registered_curls : scatterCurl coarseLocal coarseCell = coarseCurl ∧
    scatterCurl fineLocal fineCell = fineCurl := by
  constructor <;> ext t e <;> simp only [scatterCurl, of_apply, coarseCell, fineCell, makeCell, read3_triple]
  · revert e; fin_cases t <;> decide +kernel
  · revert e; fin_cases t <;> decide +kernel

theorem magnetic_cells :
    (∀ f, EllipsoidCurlWordReplay.value (coarseCell f).area = area (facePoints coarse f) ∧
      EllipsoidCurlWordReplay.value (coarseCell f).magnetic_weight = 1 ∧
      0 < EllipsoidCurlWordReplay.value (coarseCell f).area) ∧
    (∀ f, EllipsoidCurlWordReplay.value (fineCell f).area = area (facePoints fine f) ∧
      EllipsoidCurlWordReplay.value (fineCell f).magnetic_weight = 1 ∧
      0 < EllipsoidCurlWordReplay.value (fineCell f).area) := by
  simp only [coarseCell, fineCell, makeCell, stored_value]
  decide +kernel

def fluxMass {n : ℕ} (cells : Fin n → geometry.Cell) : Mat n n :=
  diagonal fun f => EllipsoidCurlWordReplay.value (cells f).magnetic_weight / EllipsoidCurlWordReplay.value (cells f).area

theorem registered_magnetic : fluxMass coarseCell = coarseMagnetic ∧ fluxMass fineCell = fineMagnetic := by
  constructor
  · change diagonal _ = diagonal _
    congr 1
    funext f
    rw [(magnetic_cells.1 f).1, (magnetic_cells.1 f).2.1]
  · change diagonal _ = diagonal _
    congr 1
    funext f
    rw [(magnetic_cells.2 f).1, (magnetic_cells.2 f).2.1]

private def directedPair (a b : Fin 9) : Aeneas.Std.Array Usize 2#usize := pair (indexWord a.val) (indexWord b.val)

private def copies : Fin 16 → Option (Fin 18) :=
  ![none, some 0, some 1, some 2, some 4, some 5, some 6, some 8,
    some 9, some 10, some 11, some 12, some 13, some 14, some 16, some 17]

def oldRow (i : Fin 16) : geometry.OldEdge :=
  match copies i with
  | some e => .Copy (indexWord e.val)
  | none => .Split 3#usize 7#usize

private abbrev Dyadic := Option (Fin 16 × I8)

private def entry (i : Fin 16) (n : I8) : Dyadic × Dyadic := (some (i, n), none)

private def injectionData : Fin 18 → Dyadic × Dyadic :=
  ![entry 1 2#i8, entry 2 2#i8, entry 3 2#i8, entry 0 1#i8, entry 4 2#i8,
    entry 5 2#i8, entry 6 2#i8, entry 0 (-1)#i8, entry 7 2#i8, entry 8 2#i8,
    entry 9 2#i8, entry 10 2#i8, entry 11 2#i8, entry 12 2#i8, entry 13 2#i8,
    (some (2, (-1)#i8), some (5, (-1)#i8)), entry 14 2#i8, entry 15 2#i8]

private def wireEntry (e : Dyadic) : Option (Usize × I8) := e.map (fun (i, n) => (indexWord i.val, n))

def injectionRow (i : Fin 18) : Aeneas.Std.Array (Option (Usize × I8)) 2#usize :=
  pair (wireEntry (injectionData i).1) (wireEntry (injectionData i).2)

def releaseLayer : Fin 16 → ℕ := ![0, 2, 1, 2, 2, 1, 2, 4, 3, 4, 4, 3, 1, 1, 3, 3]

def innerSign (i : ℕ) : I8 :=
  if i = 13 then (-1)#i8 else if i = 12 ∨ i = 14 ∨ i = 15 then 1#i8 else 0#i8

def registeredGeometry : geometry.Geometry where
  coarse_vertex_count := 8#usize
  coarse_edges := vecOf fun i => directedPair (coarse.edge i).1 (coarse.edge i).2
  fine_edges := vecOf fun i => directedPair (fine.edge i).1 (fine.edge i).2
  coarse := vecOf coarseCell
  fine := vecOf fineCell
  old := vecOf oldRow
  injection := vecOf injectionRow
  release := vecOf fun i => indexWord (releaseLayer i)
  split := ⟨0#usize, 3#usize, 7#usize, 15#usize⟩
  inner_cycle := some (Aeneas.Std.Array.make 48#usize (List.ofFn (fun i : Fin 48 => innerSign i.val)))

def remap : MaxWhitneyAnnulusSource.whitney_remesh.PlanarWhitneyRemap := ⟨registeredGeometry⟩

theorem cell_directories : registeredGeometry.coarse.val = List.ofFn coarseCell ∧
    registeredGeometry.fine.val = List.ofFn fineCell := ⟨rfl, rfl⟩

theorem registered_shapes :
    registeredGeometry.coarse_edges.val.length = 16 ∧ registeredGeometry.fine_edges.val.length = 18 ∧
    registeredGeometry.coarse.val.length = 8 ∧ registeredGeometry.fine.val.length = 9 ∧
    registeredGeometry.old.val.length = 16 ∧ registeredGeometry.injection.val.length = 18 ∧
    registeredGeometry.release.val.length = 16 := by
  simp [registeredGeometry, vecOf]

theorem transfer_directories : registeredGeometry.old.val = List.ofFn oldRow ∧
    registeredGeometry.injection.val = List.ofFn injectionRow ∧
    registeredGeometry.release.val = List.ofFn (fun i => indexWord (releaseLayer i)) ∧
    registeredGeometry.inner_cycle = some (Aeneas.Std.Array.make 48#usize (List.ofFn (fun i : Fin 48 => innerSign i.val))) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem registered_split : registeredGeometry.coarse_vertex_count.val = 8 ∧
    registeredGeometry.split.parent.val = 0 ∧ registeredGeometry.split.tail.val = 3 ∧
    registeredGeometry.split.head.val = 7 ∧ registeredGeometry.split.median.val = 15 ∧
    fine.edge 3 = (0, 8) ∧ fine.edge 7 = (1, 8) ∧ fine.edge 15 = (4, 8) := by
  refine ⟨by simp [registeredGeometry], by simp [registeredGeometry], by simp [registeredGeometry],
    by simp [registeredGeometry], by simp [registeredGeometry], ?_⟩
  decide +kernel

theorem edge_directories :
    registeredGeometry.coarse_edges.val = List.ofFn (fun i => directedPair (coarse.edge i).1 (coarse.edge i).2) ∧
    registeredGeometry.fine_edges.val = List.ofFn (fun i => directedPair (fine.edge i).1 (fine.edge i).2) :=
  ⟨rfl, rfl⟩

def oldCoefficient (row : geometry.OldEdge) (j : ℕ) : ℚ :=
  match row with
  | .Copy e => if e.val = j then 1 else 0
  | .Split a b => (if a.val = j then 1 else 0) - (if b.val = j then 1 else 0)

private def oldValue (i : Fin 16) (j : Fin 18) : ℚ :=
  match copies i with
  | some e => if e = j then 1 else 0
  | none => (if j = 3 then 1 else 0) - (if j = 7 then 1 else 0)

private theorem old_coefficient_eq (i : Fin 16) (j : Fin 18) : oldCoefficient (oldRow i) j.val = oldValue i j := by
  cases h : copies i with
  | some e => simp [oldCoefficient, oldRow, oldValue, h, boundedIndex e (by decide), Fin.ext_iff]
  | none => simp [oldCoefficient, oldRow, oldValue, h, Fin.ext_iff, eq_comm]

theorem old_assembly : (of (fun i j => oldCoefficient (oldRow i) j.val) : Mat 16 18) = agglomerate := by
  ext i j
  rw [of_apply, old_coefficient_eq]
  revert j
  fin_cases i <;> decide +kernel

private def dyadicValue (wire : Option (Usize × I8)) (j : ℕ) : ℚ :=
  match wire with
  | none => 0
  | some (e, n) => if e.val = j then (n.val : ℚ) / 2 else 0

def injectionCoefficient (row : Aeneas.Std.Array (Option (Usize × I8)) 2#usize) (j : ℕ) : ℚ :=
  dyadicValue row.val[0] j + dyadicValue row.val[1] j

private def entryValue (x : Dyadic) (j : Fin 16) : ℚ :=
  match x with
  | none => 0
  | some (e, n) => if e = j then (n.val : ℚ) / 2 else 0

private theorem wire_value (x : Dyadic) (j : Fin 16) : dyadicValue (wireEntry x) j.val = entryValue x j := by
  rcases x with _ | ⟨e, n⟩
  · rfl
  · simp [wireEntry, dyadicValue, entryValue, boundedIndex e (by decide), Fin.ext_iff]

theorem injection_assembly : (of (fun i j => injectionCoefficient (injectionRow i) j.val) : Mat 18 16) = inject := by
  ext i j
  change dyadicValue (wireEntry (injectionData i).1) j.val + dyadicValue (wireEntry (injectionData i).2) j.val = _
  rw [wire_value, wire_value]
  revert j
  fin_cases i <;> decide +kernel

private def singletonRow (e i : ℕ) : ℚ := if e = i then 1 else 0

def insertDetails : Mat 18 2 := of fun e k =>
  if k = 0 then singletonRow registeredGeometry.split.median.val e.val
  else singletonRow registeredGeometry.split.tail.val e.val + singletonRow registeredGeometry.split.head.val e.val

def extractDetails : Mat 2 18 := of fun k e =>
  if k = 0 then singletonRow registeredGeometry.split.median.val e.val -
    ∑ i : Fin 16, injectionCoefficient (injectionRow 15) i.val * oldCoefficient (oldRow i) e.val
  else (singletonRow registeredGeometry.split.tail.val e.val + singletonRow registeredGeometry.split.head.val e.val) / 2

theorem detail_assembly : insertDetails = detail ∧ extractDetails = extract := by
  constructor
  · ext e k
    simp only [insertDetails, of_apply, registered_split.2.2.1, registered_split.2.2.2.1, registered_split.2.2.2.2.1]
    revert k
    fin_cases e <;> decide +kernel
  · ext k e
    have median (i : Fin 16) : injectionCoefficient (injectionRow 15) i.val =
        entryValue (injectionData 15).1 i + entryValue (injectionData 15).2 i := by
      change dyadicValue (wireEntry (injectionData 15).1) i.val + dyadicValue (wireEntry (injectionData 15).2) i.val = _
      rw [wire_value, wire_value]
    simp only [extractDetails, of_apply, registered_split.2.2.1, registered_split.2.2.2.1,
      registered_split.2.2.2.2.1, old_coefficient_eq, median]
    revert e
    fin_cases k <;> decide +kernel

theorem loop_assembly : (of (fun _ (e : Fin 16) => ((innerSign e.val).val : ℚ)) : Mat 1 16) = period ∧
    finePeriod = period * (of (fun i j => oldCoefficient (oldRow i) j.val) : Mat 16 18) := by
  exact ⟨by decide +kernel, old_assembly ▸ period_nested⟩

def faceDistance (f : Fin 8) : ℕ := min f.val (8 - f.val)

def faceNeighbors (f g : Fin 8) : Prop :=
  f ≠ g ∧ ∃ e : Fin 16, coarseCurl f e ≠ 0 ∧ coarseCurl g e ≠ 0

instance (f g : Fin 8) : Decidable (faceNeighbors f g) := by unfold faceNeighbors; infer_instance

/-- Distance increases by at most one across a face-dual edge. Every positive
label has a predecessor one layer closer to the split parent. -/
theorem release_assembly : faceDistance 0 = 0 ∧ (∀ f, faceDistance f = 0 → f = 0) ∧
    (∀ f g, faceNeighbors f g → faceDistance g ≤ faceDistance f + 1) ∧
    (∀ f, f ≠ 0 → ∃ g, faceNeighbors f g ∧ faceDistance g + 1 = faceDistance f) ∧
    (∀ e, releaseLayer e = Finset.univ.sup (fun f => if coarseCurl f e ≠ 0 then faceDistance f else 0)) := by
  decide +kernel

/-- The public word on the specified grid has exactly the prescribed rational value.
The supplied denominator is retained even when the numerator admits cancellation. -/
def OnGrid (q : ℚ) (d : ℕ) : Prop :=
  WordFits (q * (d : ℚ)).num d ∧ (q * (d : ℚ)).den = 1

instance (q : ℚ) (d : ℕ) : Decidable (OnGrid q d) := by unfold OnGrid; infer_instance

def gridWord (q : ℚ) (d : ℕ) (fits : OnGrid q d) : PublicWord :=
  publicWord (q * (d : ℚ)).num d fits.1

@[simp] theorem gridWord_value (q : ℚ) (d : ℕ) (fits : OnGrid q d) : wordValue (gridWord q d fits) = q := by
  have scaled : ((q * d).num : ℚ) = q * d := by simpa [fits.2] using Rat.num_div_den (q * d)
  have nz : (d : ℚ) ≠ 0 := by exact_mod_cast fits.1.2.1.ne'
  rw [gridWord, publicWord_value, scaled, mul_div_cancel_right₀ _ nz]

theorem gridWord_fields (q : ℚ) (d : ℕ) (fits : OnGrid q d) :
    (gridWord q d fits).numerator.val = (q * d).num ∧ (gridWord q d fits).denominator.val.val = d :=
  publicWord_fields _ _ _

private def numericalInjection : Mat 18 16 :=
  of fun i j => entryValue (injectionData i).1 j + entryValue (injectionData i).2 j

private theorem numerical_injection : numericalInjection = inject := by
  rw [← injection_assembly]
  ext i j
  change _ = dyadicValue (wireEntry (injectionData i).1) j.val + dyadicValue (wireEntry (injectionData i).2) j.val
  rw [wire_value, wire_value]
  rfl

def coarseDen : ℕ := 64192966059
def fineDen : ℕ := 321825495363

private def projectionGrid (k : Fin 2) : ℕ := if k = 0 then 12 else 24
private def correctionGrid (_ : Fin 2) : ℕ := 120 * coarseDen

def submittedColumns (row : Mat 1 2) : Mat 16 2 := projected + coarseHarmonic * row

private def columnWords (Q : Mat 16 2) (grid : Fin 2 → ℕ) (fits : ∀ i k, OnGrid (Q i k) (grid k)) :
    Slice (Aeneas.Std.Array PublicWord 2#usize) :=
  sliceOf fun i => pair (gridWord (Q i 0) (grid 0) (fits i 0)) (gridWord (Q i 1) (grid 1) (fits i 1))

private theorem projection_fits : ∀ i k, OnGrid (projected i k) (projectionGrid k) := by decide +kernel
private theorem raw_fits : ∀ i k, OnGrid (submittedColumns rawDetailRow i k) (correctionGrid k) := by decide +kernel
private theorem amplitude_fits : ∀ i k, OnGrid (submittedColumns harmonicDetailRow i k) (correctionGrid k) := by
  decide +kernel

def projectedWords := columnWords projected projectionGrid projection_fits
def literalWrite : MaxWhitneyAnnulusSource.whitney_remesh.PlanarWriteWitness :=
  ⟨projectedWords, columnWords (submittedColumns rawDetailRow) correctionGrid raw_fits⟩
def amplitudeWrite : MaxWhitneyAnnulusSource.whitney_remesh.PlanarWriteWitness :=
  ⟨projectedWords, columnWords (submittedColumns harmonicDetailRow) correctionGrid amplitude_fits⟩

def read2 {α : Type} (a : Aeneas.Std.Array α 2#usize) (i : Fin 2) : α :=
  a.val[i.val]'(by rw [a.property]; simp; omega)

def ColumnBinding (words : Slice (Aeneas.Std.Array PublicWord 2#usize)) (Q : Mat 16 2) : Prop :=
  ∀ k : Fin 2, words.val.map (fun r => wordValue (read2 r k)) = List.ofFn (fun i => Q i k)

private theorem column_binding (Q : Mat 16 2) (grid : Fin 2 → ℕ) (fits) :
    ColumnBinding (columnWords Q grid fits) Q := by
  intro k
  change (List.ofFn (fun i => pair (gridWord (Q i 0) (grid 0) (fits i 0))
    (gridWord (Q i 1) (grid 1) (fits i 1)))).map (fun r => wordValue (read2 r k)) = _
  rw [List.map_ofFn]
  congr 1
  funext i
  fin_cases k <;> exact gridWord_value _ _ (fits i _)

theorem submitted_columns :
    ColumnBinding literalWrite.projected projected ∧ ColumnBinding amplitudeWrite.projected projected ∧
    ColumnBinding literalWrite.correction (submittedColumns rawDetailRow) ∧
    ColumnBinding amplitudeWrite.correction (submittedColumns harmonicDetailRow) :=
  ⟨column_binding _ _ projection_fits, column_binding _ _ projection_fits,
    column_binding _ _ raw_fits, column_binding _ _ amplitude_fits⟩

private def vectorWords {n : ℕ} (x : Fin n → ℚ) (d : ℕ) (fits : ∀ i, OnGrid (x i) d) (length : n ≤ 48) :
    Slice PublicWord := sliceOf (fun i => gridWord (x i) d (fits i)) length

private theorem vector_binding {n : ℕ} (x : Fin n → ℚ) (d : ℕ) (fits) (length : n ≤ 48) :
    (vectorWords x d fits length).val.map wordValue = List.ofFn x := by
  change (List.ofFn (fun i => gridWord (x i) d (fits i))).map wordValue = _
  rw [List.map_ofFn]
  congr 1
  funext i
  exact gridWord_value _ _ _

def representatives : MaxWhitneyAnnulusSource.whitney_remesh.annulus.PlanarHarmonicWitness where
  coarse := vectorWords (coarseHarmonic.col 0) coarseDen (by decide +kernel) (by decide)
  fine := vectorWords (fineHarmonic.col 0) fineDen (by decide +kernel) (by decide)

theorem submitted_representatives :
    representatives.coarse.val.map wordValue = List.ofFn (coarseHarmonic.col 0) ∧
      representatives.fine.val.map wordValue = List.ofFn (fineHarmonic.col 0) :=
  ⟨vector_binding _ _ _ _, vector_binding _ _ _ _⟩

def fullRadius : Usize := 4#usize
def literalBudget : PublicWord := publicWord 3155771916 1134075733709
def amplitudeBudget : PublicWord := publicWord 286888356 106988276765

theorem submitted_budgets : wordValue literalBudget = rawExcess ∧ wordValue amplitudeBudget = harmonicExcess := by
  simp only [literalBudget, amplitudeBudget, publicWord_value]
  decide +kernel

private def fastSeededBefore : State 18 9 :=
  ⟨numericalInjection *ᵥ coarseHarmonic.col 0, (143 / 53 : ℚ) • childPulse⟩

private def fastSeededAfter : State 18 9 :=
  ⟨fastSeededBefore.electric + (1 : ℚ) • fineWave, (-37 / 53 : ℚ) • childPulse⟩

private def fastSignedBefore : State 18 9 :=
  ⟨numericalInjection *ᵥ (fun e => if e = 2 then 2 else 0),
    (1 / 53 : ℚ) • ![360, 0, 0, 0, 0, 0, 0, 106, -466]⟩

private def fastSignedAfter : State 18 9 :=
  ⟨fastSignedBefore.electric + (2 : ℚ) • fineWave,
    (1 / 53 : ℚ) • ![-254, 0, 0, 0, 0, 0, 0, -106, 360]⟩

private theorem seeded_states : fastSeededBefore = seededBefore ∧ fastSeededAfter = seededAfter := by
  have before : fastSeededBefore = seededBefore := by rw [fastSeededBefore, numerical_injection]; rfl
  exact ⟨before, by rw [fastSeededAfter, before]; rfl⟩

private theorem signed_states : fastSignedBefore = signedBefore ∧ fastSignedAfter = signedAfter := by
  have before : fastSignedBefore = signedBefore := by rw [fastSignedBefore, numerical_injection]; rfl
  exact ⟨before, by rw [fastSignedAfter, before]; rfl⟩

private def fineField (s : State 18 9) (electricGrid : ℕ) (eFits : ∀ i, OnGrid (s.electric i) electricGrid)
    (bFits : ∀ i, OnGrid (s.magnetic i) 53) : annulus.PlanarFineField :=
  ⟨vectorWords s.electric electricGrid eFits (by decide), vectorWords s.magnetic 53 bFits (by decide)⟩

def FieldBinding (field : annulus.PlanarFineField) (s : State 18 9) : Prop :=
  field.electric.val.map wordValue = List.ofFn s.electric ∧ field.magnetic.val.map wordValue = List.ofFn s.magnetic

private theorem field_binding (s : State 18 9) (grid : ℕ) (eFits bFits) :
    FieldBinding (fineField s grid eFits bFits) s := ⟨vector_binding _ _ _ _, vector_binding _ _ _ _⟩

def seededStep : annulus.PlanarVacuumStep where
  duration := publicWord 1 1
  before := fineField fastSeededBefore (2 * coarseDen) (by decide +kernel) (by decide +kernel)
  after := fineField fastSeededAfter (53 * (2 * coarseDen)) (by decide +kernel) (by decide +kernel)

def signedStep : annulus.PlanarVacuumStep where
  duration := publicWord 2 1
  before := fineField fastSignedBefore 2 (by decide +kernel) (by decide +kernel)
  after := fineField fastSignedAfter (53 * 2) (by decide +kernel) (by decide +kernel)

theorem seeded_input : wordValue seededStep.duration = 1 ∧
    FieldBinding seededStep.before seededBefore ∧ FieldBinding seededStep.after seededAfter := by
  rw [← seeded_states.1, ← seeded_states.2]
  exact ⟨by norm_num [seededStep, publicWord_value], field_binding _ _ _ _, field_binding _ _ _ _⟩

theorem signed_input : wordValue signedStep.duration = 2 ∧
    FieldBinding signedStep.before signedBefore ∧ FieldBinding signedStep.after signedAfter := by
  rw [← signed_states.1, ← signed_states.2]
  exact ⟨by norm_num [signedStep, publicWord_value], field_binding _ _ _ _, field_binding _ _ _ _⟩

private def stepWords (s : annulus.PlanarVacuumStep) : List PublicWord :=
  s.duration :: (s.before.electric.val ++ s.before.magnetic.val ++ s.after.electric.val ++ s.after.magnetic.val)

def inputWords : List PublicWord :=
  [literalBudget, amplitudeBudget] ++ projectedWords.val.flatMap (·.val) ++
    literalWrite.correction.val.flatMap (·.val) ++ amplitudeWrite.correction.val.flatMap (·.val) ++
    representatives.coarse.val ++ representatives.fine.val ++ stepWords seededStep ++ stepWords signedStep

/-- All original public grids fit in 46 unsigned magnitude bits. -/
theorem input_word_bounds : ∀ w ∈ inputWords, |w.numerator.val| < 2 ^ 46 ∧ w.denominator.val.val < 2 ^ 46 := by
  decide +kernel

end Max.WhitneyAnnulusFixture

/-- info: 'Max.WhitneyAnnulusFixture.coarse_scattered_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.coarse_scattered_mass

/-- info: 'Max.WhitneyAnnulusFixture.fine_scattered_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.fine_scattered_mass

/-- info: 'Max.WhitneyAnnulusFixture.registered_curls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.registered_curls

/-- info: 'Max.WhitneyAnnulusFixture.registered_magnetic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.registered_magnetic

/-- info: 'Max.WhitneyAnnulusFixture.old_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.old_assembly

/-- info: 'Max.WhitneyAnnulusFixture.injection_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.injection_assembly

/-- info: 'Max.WhitneyAnnulusFixture.detail_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.detail_assembly

/-- info: 'Max.WhitneyAnnulusFixture.loop_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.loop_assembly

/-- info: 'Max.WhitneyAnnulusFixture.release_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.release_assembly

/-- info: 'Max.WhitneyAnnulusFixture.submitted_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.submitted_columns

/-- info: 'Max.WhitneyAnnulusFixture.submitted_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.submitted_representatives

/-- info: 'Max.WhitneyAnnulusFixture.seeded_input' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.seeded_input

/-- info: 'Max.WhitneyAnnulusFixture.signed_input' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.signed_input

/-- info: 'Max.WhitneyAnnulusFixture.input_word_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusFixture.input_word_bounds
