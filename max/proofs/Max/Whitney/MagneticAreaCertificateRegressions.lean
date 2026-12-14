import Max.Whitney.MagneticAreaCertificate
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Registered magnetic-area controls

The two L-shaped circuits have identical electrical response and different
uniform-field torques. Two longer detours agree on doubled area and nodal
inflow while a quadratic magnetic field reads different resultants. All
currents are constitutive replays on the registered, positively oriented
faces, including the signed currents on the descending path segments.
-/

namespace Max.MagneticAreaCertificate.Controls

open Matrix CurrentCertificate
open MaxAxisCrossSource.circuit (Axis)

set_option autoImplicit false

private def chartVertex {V : Type*} {c e : ℕ} (cells : Fin c → V) (electrodes : Fin e → V) :
    Node c e → V
  | .cell i => cells i
  | .electrode i => electrodes i

/-- The middle cell is between two unit resistors with zero motional voltage. -/
def twoFaceSeries (u v : ℚ) : Circuit 1 2 2 where
  tail := ![.electrode 0, .cell 0]
  head := ![.cell 0, .electrode 1]
  conductance := fun _ => 1
  conductance_pos := fun _ => by decide
  electrodePotential := ![u,v]
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

theorem two_face_response (u v : ℚ) :
    (∀ i, (twoFaceSeries u v).replay (fun _ => (u+v)/2) i = (u-v)/2) ∧
    (twoFaceSeries u v).Steady (fun _ => (u+v)/2) := by
  have reads (i : Fin 2) : (twoFaceSeries u v).replay (fun _ => (u+v)/2) i = (u-v)/2 := by
    fin_cases i
    · change 1 * ((0-(u+v)/2) + (0+(u-0))) = (u-v)/2
      ring
    · change 1 * (((u+v)/2-0) + (0+(0-v))) = (u-v)/2
      ring
  refine ⟨reads, fun i => ?_⟩
  fin_cases i
  let p : Fin 1 → ℚ := fun _ => (u+v)/2
  change (0-1)*(twoFaceSeries u v).replay p 0 + ((1-0)*(twoFaceSeries u v).replay p 1 + 0) = 0
  rw [reads, reads]
  ring

def square : Fin 4 → Point := ![![0,0,0], ![1,0,0], ![0,1,0], ![1,1,0]]

private def lRoute (drive : ℚ) (middle : Fin 4) (axes : Fin 2 → Axis) : Registration (Fin 4) 1 2 2 where
  circuit := twoFaceSeries drive 0
  vertex := chartVertex ![middle] ![0,3]
  axis := axes
  distance := fun _ => 1

def xThenY := lRoute 2 1 ![.X,.Y]
def yThenX := lRoute 2 2 ![.Y,.X]

/-- A one-ampere path passes through either corner of the square. The
nodal inflows and resultant agree, and the x-first route gains one unit of
torque about the y-axis. -/
theorem l_routes :
    xThenY.checkReceipt square ![1] ![0,0,1] = true ∧
    yThenX.checkReceipt square ![1] ![0,0,-1] = true ∧
    (xThenY.flow ![1]).current = ![1,1] ∧ (yThenX.flow ![1]).current = ![1,1] ∧
    (xThenY.flow ![1]).boundary = ![-1,0,0,1] ∧ (yThenX.flow ![1]).boundary = ![-1,0,0,1] ∧
    (xThenY.flow ![1]).force square (fun _ => ![1,0,0]) = ![0,0,-1] ∧
    (yThenX.flow ![1]).force square (fun _ => ![1,0,0]) = ![0,0,-1] ∧
    (xThenY.flow ![1]).torque square ![1,0,0] - (yThenX.flow ![1]).torque square ![1,0,0] =
      ![0,1,0] ∧
    (xThenY.flow ![1]).force square (affineField 0 probeGradient) -
      (yThenX.flow ![1]).force square (affineField 0 probeGradient) = ![0,0,-2] := by decide +kernel

/-- A stale axis fails with the correct area. Collapsing every face to
zero length fails even when all displacement equations and the area agree.
Each separately altered area coordinate is also refused. -/
theorem registration_refusals :
    ({xThenY with axis := ![Axis.X, Axis.X]}).checkReceipt square ![1] ![0,0,1] = false ∧
    ({xThenY with distance := fun _ => 0}).checkReceipt (fun _ => 0) ![1] 0 = false ∧
    ∀ k : Fin 3, xThenY.checkReceipt square ![1]
      (fun j => (![0,0,1] : Point) j + if j = k then 1 else 0) = false := by decide +kernel

/-- At the wrong interior potential the claimed area is the true area of
the replay, and the original cell balance fails. With the drive doubled,
the new steady currents require a new area. -/
theorem replay_refusals :
    (xThenY.flow ![2]).current = ![0,2] ∧ (xThenY.flow ![2]).twiceArea square = ![0,0,2] ∧
    xThenY.checkReceipt square ![2] ![0,0,2] = false ∧
    let doubled := lRoute 4 1 ![.X,.Y]
    doubled.checkReceipt square ![2] ![0,0,1] = false ∧ doubled.checkReceipt square ![2] ![0,0,2] = true := by
  decide +kernel

def strip : Fin 6 → Point := ![![0,0,0], ![0,1,0], ![1,0,0], ![1,1,0], ![2,0,0], ![2,1,0]]

private def pathNodes : Fin 5 → Node 3 2 := ![.electrode 0, .cell 0, .cell 1, .cell 2, .electrode 1]

/-- The designated return leg has positive Cartesian orientation opposite
the direction along the four-resistor series path. -/
private def fourFaceSeries (returnLeg : Fin 4) : Circuit 3 2 4 where
  tail i := if i = returnLeg then pathNodes i.succ else pathNodes i.castSucc
  head i := if i = returnLeg then pathNodes i.castSucc else pathNodes i.succ
  conductance := fun _ => 1
  conductance_pos := fun _ => by decide
  electrodePotential := ![4,0]
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

private def detour (returnLeg : Fin 4) (cells : Fin 3 → Fin 6) (axes : Fin 4 → Axis) :
    Registration (Fin 6) 3 2 4 where
  circuit := fourFaceSeries returnLeg
  vertex := chartVertex cells ![0,4]
  axis := axes
  distance := fun _ => 1

def leftDetour := detour 2 ![1,3,2] ![.Y,.X,.Y,.X]
def rightDetour := detour 3 ![2,3,5] ![.X,.Y,.X,.Y]
def detourPotentials : Fin 3 → ℚ := ![3,2,1]

theorem detour_receipts :
    leftDetour.checkReceipt strip detourPotentials ![0,0,-2] = true ∧
    rightDetour.checkReceipt strip detourPotentials ![0,0,-2] = true ∧
    (leftDetour.flow detourPotentials).current = ![1,1,-1,1] ∧
    (rightDetour.flow detourPotentials).current = ![1,1,1,-1] ∧
    (leftDetour.flow detourPotentials).boundary = ![-1,0,0,0,1,0] ∧
    (rightDetour.flow detourPotentials).boundary = ![-1,0,0,0,1,0] := by decide +kernel

/-- The gradient of the harmonic cubic x²z-z³/3. -/
def quadraticField (p : Point) : Point := ![2*p 0*p 2,0,(p 0)^2-(p 2)^2]

open MvPolynomial in
theorem quadratic_harmonic_gradient :
    let cubic : MvPolynomial (Fin 3) ℚ := 3*(X 0)^2*X 2 - (X 2)^3
    (∀ (p : Point) k, eval p (pderiv k cubic) = 3*quadraticField p k) ∧
      (∑ k, pderiv k (pderiv k cubic)) = 0 := by
  dsimp only
  have derivTwo (k : Fin 3) : pderiv k (2 : MvPolynomial (Fin 3) ℚ) = 0 := (pderiv k).map_natCast 2
  have derivThree (k : Fin 3) : pderiv k (3 : MvPolynomial (Fin 3) ℚ) = 0 := (pderiv k).map_natCast 3
  constructor
  · intro p k
    fin_cases k <;>
      simp +decide [quadraticField, derivThree, Matrix.cons_val_two] <;> ring
  · simp +decide [Fin.sum_univ_three, Pi.single_apply, derivTwo, derivThree]
    ring

/-- The certified pair agrees on the entire declared family. In the
harmonic-gradient quadratic field the two midpoint resultants differ by
two units along x. -/
theorem quadratic_cutoff :
    (leftDetour.flow detourPotentials).Agrees (rightDetour.flow detourPotentials) strip ∧
    (leftDetour.flow detourPotentials).force strip quadraticField = ![-1,-5/2,0] ∧
    (rightDetour.flow detourPotentials).force strip quadraticField = ![-3,-5/2,0] := by
  obtain ⟨first, second, _, _, inflow, inflow'⟩ := detour_receipts
  exact ⟨(Registration.checked_pair first second (inflow.trans inflow'.symm)).1.mp rfl,
    by decide +kernel, by decide +kernel⟩

private def straight (drive : ℚ) : Registration (Fin 3) 1 2 2 where
  circuit := twoFaceSeries drive 0
  vertex := chartVertex ![1] ![0,2]
  axis := fun _ => .X
  distance := fun _ => 1

/-- The zero- and unit-current versions of one straight two-face path have equal
area and probe force. Their nodal inflows and their resultants for a
uniform y-field distinguish the two drives. -/
theorem distinct_boundaries :
    let line : Fin 3 → Point := ![![0,0,0], ![1,0,0], ![2,0,0]]
    let resting := (straight 0).flow ![0]
    let driven := (straight 2).flow ![1]
    (straight 0).checkReceipt line ![0] 0 = true ∧ (straight 2).checkReceipt line ![1] 0 = true ∧
    resting.force line (affineField 0 probeGradient) = driven.force line (affineField 0 probeGradient) ∧
    resting.boundary = 0 ∧ driven.boundary = ![-1,0,1] ∧
    resting.force line (fun _ => ![0,1,0]) = 0 ∧ driven.force line (fun _ => ![0,1,0]) = ![0,0,2] := by
  decide +kernel

end Max.MagneticAreaCertificate.Controls

/-- info: 'Max.MagneticAreaCertificate.Controls.two_face_response' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.two_face_response

/-- info: 'Max.MagneticAreaCertificate.Controls.l_routes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.l_routes

/-- info: 'Max.MagneticAreaCertificate.Controls.registration_refusals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.registration_refusals

/-- info: 'Max.MagneticAreaCertificate.Controls.replay_refusals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.replay_refusals

/-- info: 'Max.MagneticAreaCertificate.Controls.detour_receipts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.detour_receipts

/-- info: 'Max.MagneticAreaCertificate.Controls.quadratic_harmonic_gradient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.quadratic_harmonic_gradient

/-- info: 'Max.MagneticAreaCertificate.Controls.quadratic_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.quadratic_cutoff

/-- info: 'Max.MagneticAreaCertificate.Controls.distinct_boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Controls.distinct_boundaries
