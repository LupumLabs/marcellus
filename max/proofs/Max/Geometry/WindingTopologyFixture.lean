import Max.Geometry.WindingTopology
import Max.Geometry.WindingClass

/-!
# The archived (3, 2, 2) relative product

The coordinates enumerate the vertices, edges, faces and cells
of the periodic fixture. The
periodic theta seam belongs to the interior. The relative sidewall removes
boundary vertices, tangential edges and normal faces. Edges and face normals
follow the positive coordinate directions. All coordinates are combinatorial.
-/

namespace Max.WindingTopology.Fixture

open Matrix

set_option autoImplicit false

abbrev Vertex := Fin 3
abbrev Edge := Fin 15
abbrev Face := Fin 24
abbrev Cell := Fin 12

inductive Axis
  | theta | y | z
  deriving DecidableEq

structure Coord where
  theta : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def vertexCoord (v : Vertex) : Coord := ⟨v.val, 1, 1⟩

def edgeCoord (e : Edge) : Axis × Coord :=
  if e.val < 3 then (.theta, ⟨e.val, 1, 1⟩)
  else if e.val < 9 then
    let i := e.val - 3
    (.y, ⟨i / 2, i % 2, 1⟩)
  else
    let i := e.val - 9
    (.z, ⟨i / 2, 1, i % 2⟩)

def faceCoord (f : Face) : Axis × Coord :=
  if f.val < 12 then (.theta, ⟨f.val / 4, f.val / 2 % 2, f.val % 2⟩)
  else if f.val < 18 then
    let i := f.val - 12
    (.y, ⟨i / 2, 1, i % 2⟩)
  else
    let i := f.val - 18
    (.z, ⟨i / 2, i % 2, 1⟩)

def cellCoord (c : Cell) : Coord := ⟨c.val / 4, c.val / 2 % 2, c.val % 2⟩

private def Coord.step (p : Coord) : Axis → Coord
  | .theta => {p with theta := (p.theta + 1) % 3}
  | .y => {p with y := p.y + 1}
  | .z => {p with z := p.z + 1}

/-- Ordered face tangents for positive coordinate normals. -/
private def Axis.tangents : Axis → Axis × Axis
  | .theta => (.y, .z)
  | .y => (.z, .theta)
  | .z => (.theta, .y)

private def hit {α : Type} [DecidableEq α] (admitted boundary : α) : ℚ :=
  if admitted = boundary then 1 else 0

/-- The positive endpoint minus the negative endpoint on each relative edge. -/
def gradient : Matrix Edge Vertex ℚ := fun e v =>
  let (axis, p) := edgeCoord e
  hit (vertexCoord v) (p.step axis) - hit (vertexCoord v) p

/-- The four signed boundary edges of a positively oriented face. -/
def curl : Matrix Face Edge ℚ := fun f e =>
  let (normal, p) := faceCoord f
  let (u, v) := normal.tangents
  let edge := edgeCoord e
  hit edge (u, p) + hit edge (v, p.step u) - hit edge (u, p.step v) - hit edge (v, p)

/-- The upper face minus the lower face in each coordinate direction. -/
def divergence : Matrix Cell Face ℚ := fun c f =>
  let p := cellCoord c
  let face := faceCoord f
  (hit face (.theta, p.step .theta) - hit face (.theta, p)) +
    (hit face (.y, p.step .y) - hit face (.y, p)) +
    (hit face (.z, p.step .z) - hit face (.z, p))

def cut (f : Face) : ℚ :=
  let (normal, p) := faceCoord f
  if normal = .theta ∧ p.theta = 0 then 1 else 0

def thin (f : Face) : ℚ :=
  let (normal, p) := faceCoord f
  if normal = .theta ∧ p.y = 1 ∧ p.z = 1 then 1 else 0

def broad (f : Face) : ℚ :=
  if (faceCoord f).1 = .theta then 1 / 4 else 0

/-- The submitted filling, repeated on the three angular slices. -/
def filling (e : Edge) : ℚ :=
  match edgeCoord e with
  | (.theta, _) => 0
  | (.y, p) => if p.y = 0 then -(1 / 4) else 3 / 4
  | (.z, p) => if p.z = 0 then -(1 / 2) else 0

def certificate : PairCertificate Face Edge Cell :=
  ⟨curl, divergence, cut, thin, broad, filling⟩

theorem curl_gradient_zero : curl * gradient = 0 := by
  decide +kernel

theorem check_passes : certificate.check = true := by
  decide +kernel

theorem admitted : certificate.Valid :=
  certificate.check_iff.mp check_passes

/-- Every closed correction that realizes the thin period also realizes it
against the archived broad current. -/
theorem broad_period_of_closed {field : Type*} [Fintype field]
    {correction : Matrix Face field ℚ} {defect : field → ℚ}
    (closed : curlᵀ * correction = 0)
    (realizes : ∀ e, thin ⬝ᵥ (correction *ᵥ e) = defect ⬝ᵥ e) (e : field → ℚ) :
    broad ⬝ᵥ (correction *ᵥ e) = defect ⬝ᵥ e :=
  Max.WindingClass.broad_period_of_closed admitted.fills closed realizes e

/-- A voltage supported on the selected thin face at the cut. -/
def thinFaceVoltage : Face → ℚ := fun f => if f = 3 then 1 else 0

/-- The thin port alone allows unit work with a different broad reading.
The submitted filling detects the missing closure by a residual of 3/4. -/
theorem thin_face_voltage_control :
    thin ⬝ᵥ thinFaceVoltage = 1 ∧
    broad ⬝ᵥ thinFaceVoltage = 1 / 4 ∧
    filling ⬝ᵥ (curlᵀ *ᵥ thinFaceVoltage) = 3 / 4 := by
  decide +kernel

def wrongFilling : PairCertificate Face Edge Cell :=
  { certificate with filling := -filling }

/-- Negating the filling preserves the other six equations. At the selected
cut face the two sides of the filling equation are 3/4 and -3/4. -/
theorem wrong_filling_rejected :
    wrongFilling.check = false ∧
    wrongFilling.divergence * wrongFilling.curl = 0 ∧
    wrongFilling.cut ᵥ* wrongFilling.curl = 0 ∧
    wrongFilling.divergence *ᵥ wrongFilling.thin = 0 ∧
    wrongFilling.divergence *ᵥ wrongFilling.broad = 0 ∧
    wrongFilling.cut ⬝ᵥ wrongFilling.thin = 1 ∧
    wrongFilling.cut ⬝ᵥ wrongFilling.broad = 1 ∧
    (wrongFilling.thin - wrongFilling.broad) 3 = 3 / 4 ∧
    (wrongFilling.curl *ᵥ wrongFilling.filling) 3 = -(3 / 4) := by
  have target : (wrongFilling.thin - wrongFilling.broad) 3 = 3 / 4 := by
    decide +kernel
  have image : (wrongFilling.curl *ᵥ wrongFilling.filling) 3 = -(3 / 4) := by
    decide +kernel
  refine ⟨?_, admitted.divCurl, admitted.cutCurl, admitted.divThin, admitted.divBroad,
    admitted.cutThin, admitted.cutBroad, target, image⟩
  apply wrongFilling.check_false_iff.mpr
  intro valid
  have h := congrFun valid.fills (3 : Face)
  rw [target, image] at h
  exact (by decide +kernel : (3 : ℚ) / 4 ≠ -(3 / 4)) h

def reversedCut : PairCertificate Face Edge Cell :=
  { certificate with cut := -cut }

theorem reversed_cut_rejected :
    reversedCut.check = false ∧
    reversedCut.cut ⬝ᵥ reversedCut.thin = -1 ∧
    reversedCut.cut ⬝ᵥ reversedCut.broad = -1 := by
  have thinSign : reversedCut.cut ⬝ᵥ reversedCut.thin = -1 := by decide +kernel
  refine ⟨?_, thinSign, by decide +kernel⟩
  apply reversedCut.check_false_iff.mpr
  intro valid
  have h := valid.cutThin
  rw [thinSign] at h
  exact (by decide : (-1 : ℚ) ≠ 1) h

/-- Flip the outgoing seam signs on the last angular layer while retaining
the incoming incidence on the first layer. -/
def reversedSeam : PairCertificate Face Edge Cell :=
  { certificate with divergence := fun c f =>
      let p := cellCoord c
      if p.theta = 2 ∧ faceCoord f = (.theta, p.step .theta) then
        -(divergence c f)
      else divergence c f }

/-- The two cut readings survive the bad seam. At the cell (2, 1, 1) the
computed divergences expose the error. -/
theorem reversed_seam_rejected :
    reversedSeam.check = false ∧
    reversedSeam.cut ⬝ᵥ reversedSeam.thin = 1 ∧
    reversedSeam.cut ⬝ᵥ reversedSeam.broad = 1 ∧
    (reversedSeam.divergence *ᵥ reversedSeam.thin) 11 = -2 ∧
    (reversedSeam.divergence *ᵥ reversedSeam.broad) 11 = -(1 / 2) := by
  have thinDiv : (reversedSeam.divergence *ᵥ reversedSeam.thin) 11 = -2 := by
    decide +kernel
  refine ⟨?_, admitted.cutThin, admitted.cutBroad, thinDiv, by decide +kernel⟩
  apply reversedSeam.check_false_iff.mpr
  intro valid
  have h := congrFun valid.divThin (11 : Cell)
  rw [thinDiv] at h
  exact (by decide : (-2 : ℚ) ≠ 0) h

end Max.WindingTopology.Fixture

/-- info: 'Max.WindingTopology.Fixture.check_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.Fixture.check_passes

/-- info: 'Max.WindingTopology.Fixture.curl_gradient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.Fixture.curl_gradient_zero

/-- info: 'Max.WindingTopology.Fixture.broad_period_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.Fixture.broad_period_of_closed

/-- info: 'Max.WindingTopology.Fixture.thin_face_voltage_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.Fixture.thin_face_voltage_control

/-- info: 'Max.WindingTopology.Fixture.wrong_filling_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.Fixture.wrong_filling_rejected

/-- info: 'Max.WindingTopology.Fixture.reversed_cut_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.Fixture.reversed_cut_rejected

/-- info: 'Max.WindingTopology.Fixture.reversed_seam_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingTopology.Fixture.reversed_seam_rejected
