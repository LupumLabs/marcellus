import Max.Geometry.AxisCross
import Max.Heat.CurrentCertificate
import Max.Whitney.TransferRigidMotion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Magnetic force and torque of a registered steady current

The geometry uses straight oriented segments in one Cartesian chart. Each
segment's integrated Lorentz force acts at its midpoint. All magnetic field
tests use the same face currents. For equal signed nodal inflows, the three
components of current-weighted doubled area determine every uniform-field
torque and every affine-field resultant. A single affine field detects equality
of these three components.
-/

namespace Max.MagneticAreaCertificate

open Matrix TransferRigidMotion CurrentCertificate
open scoped Matrix

set_option autoImplicit false

abbrev Point := Vec3 ℚ
abbrev Gradient := Matrix (Fin 3) (Fin 3) ℚ

variable {V E F : Type*}

/-- Signed face currents on an oriented graph. A circuit registration below
constructs this data from the original endpoints and constitutive replay. -/
structure Flow (V E : Type*) where
  tail : E → V
  head : E → V
  current : E → ℚ

def midpoint (p q : Point) : Point := (1/2 : ℚ) • (p+q)

def affineField (b : Point) (G : Gradient) (p : Point) : Point := b + G *ᵥ p

/-- The probe field sends `(x,y,z)` to `(x,y,-2z)`. -/
def probeGradient : Gradient := diagonal ![1,1,-2]

theorem probe_geometry : probeGradient.trace = 0 ∧ probeGradientᵀ = probeGradient := by decide +kernel

namespace Flow

variable [Fintype E] [Fintype F]

/-- Represented-face inflow at a chart vertex, positive at a head and
negative at a tail. The sum includes electrode nodes. -/
def boundary [DecidableEq V] (f : Flow V E) (v : V) : ℚ :=
  ∑ e, ((if f.head e = v then f.current e else 0) - (if f.tail e = v then f.current e else 0))

/-- The full vector resultant, using the supplied field at every segment midpoint. -/
def force (f : Flow V E) (position : V → Point) (field : Point → Point) : Point :=
  ∑ e, f.current e • ((position (f.head e) - position (f.tail e)) ⨯₃
    field (midpoint (position (f.tail e)) (position (f.head e))))

/-- Torque about the coordinate origin in a uniform magnetic field. -/
def torque (f : Flow V E) (position : V → Point) (b : Point) : Point :=
  ∑ e, f.current e • (midpoint (position (f.tail e)) (position (f.head e)) ⨯₃
    ((position (f.head e) - position (f.tail e)) ⨯₃ b))

/-- Twice the oriented vector area weighted by the signed face current. -/
def twiceArea (f : Flow V E) (position : V → Point) : Point :=
  ∑ e, f.current e • (position (f.tail e) ⨯₃ position (f.head e))

/-- Agreement of the midpoint torque for all uniform fields and of the
resultant for all affine fields, at these fixed currents. -/
def Agrees (f : Flow V E) (g : Flow V F) (position : V → Point) : Prop :=
  (∀ b, f.torque position b = g.torque position b) ∧
    ∀ b G, f.force position (affineField b G) = g.force position (affineField b G)

variable [Fintype V] [DecidableEq V]

private theorem boundary_pair (f : Flow V E) (g : V → Point) :
    (∑ v, f.boundary v • g v) = ∑ e, f.current e • (g (f.head e) - g (f.tail e)) := by
  calc
    _ = ∑ v, ∑ e, ((if f.head e = v then f.current e • g v else 0) -
                    (if f.tail e = v then f.current e • g v else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [boundary, Finset.sum_smul, sub_smul, ite_smul, zero_smul]
    _ = _ := by rw [Finset.sum_comm]; simp [Finset.sum_sub_distrib, smul_sub]

private theorem cross_sum (j : E → ℚ) (x : E → Point) (b : Point) :
    (∑ e, j e • x e) ⨯₃ b = ∑ e, j e • (x e ⨯₃ b) := by
  change (crossProduct.flip b) (∑ e, j e • x e) = _
  simp only [map_sum, map_smul]
  rfl

/-- A uniform-field resultant depends only on the signed currents at the vertices. -/
theorem uniform_force_boundary (f : Flow V E) (position : V → Point) (b : Point) :
    f.force position (fun _ => b) = (∑ v, f.boundary v • position v) ⨯₃ b := by
  rw [boundary_pair, cross_sum, force]

private theorem segment_torque (p q b : Point) :
    midpoint p q ⨯₃ ((q-p) ⨯₃ b) =
      (1/2 : ℚ) • ((q ⨯₃ (q ⨯₃ b) - p ⨯₃ (p ⨯₃ b)) + (p ⨯₃ q) ⨯₃ b) := by
  funext j
  fin_cases j <;> simp [midpoint, cross_apply, Matrix.cons_val_two] <;> ring

theorem torque_boundary_area (f : Flow V E) (r : V → Point) (b : Point) :
    f.torque r b = (1/2 : ℚ) • ((∑ v, f.boundary v • (r v ⨯₃ (r v ⨯₃ b))) + f.twiceArea r ⨯₃ b) := by
  rw [boundary_pair f (fun v => r v ⨯₃ (r v ⨯₃ b)), twiceArea, cross_sum,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [segment_torque, ← smul_add, smul_comm (f.current e) (1/2 : ℚ)]

/-- A single uniform field sees the component of the area difference
perpendicular to that field. -/
theorem torque_eq_iff (f : Flow V E) (g : Flow V F) (r : V → Point) (b : Point)
    (same : f.boundary = g.boundary) :
    f.torque r b = g.torque r b ↔ (f.twiceArea r - g.twiceArea r) ⨯₃ b = 0 := by
  have split : (f.twiceArea r - g.twiceArea r) ⨯₃ b =
      f.twiceArea r ⨯₃ b - g.twiceArea r ⨯₃ b := (crossProduct.flip b).map_sub _ _
  rw [torque_boundary_area, torque_boundary_area, same, smul_right_inj (by norm_num : (1/2 : ℚ) ≠ 0),
    add_right_inj, split, sub_eq_zero]

theorem all_torques_iff_twiceArea (f : Flow V E) (g : Flow V F) (r : V → Point)
    (same : f.boundary = g.boundary) :
    (∀ b, f.torque r b = g.torque r b) ↔ f.twiceArea r = g.twiceArea r := by
  simp only [torque_eq_iff f g r _ same]
  constructor
  · intro h
    let d := f.twiceArea r - g.twiceArea r
    have ex : d ⨯₃ ![1,0,0] = 0 := h _
    have ey : d ⨯₃ ![0,1,0] = 0 := h _
    apply sub_eq_zero.mp
    change d = 0
    funext j
    fin_cases j
    · simpa [cross_apply, Matrix.cons_val_two] using congrFun ey 2
    · simpa [cross_apply, Matrix.cons_val_two] using congrFun ex 2
    · simpa [cross_apply, Matrix.cons_val_two] using congrFun ex 1
  · rintro area b
    simp [area]

/-- The contribution of vector area to force for a magnetic field gradient. -/
def areaResponse (G : Gradient) : Point →ₗ[ℚ] Point :=
  Matrix.mulVecBilin ℚ ℚ Gᵀ - G.trace • LinearMap.id

private theorem segment_affine (p q b : Point) (G : Gradient) :
    (q-p) ⨯₃ affineField b G (midpoint p q) = (1/2 : ℚ) •
      ((q ⨯₃ ((2 : ℚ) • b + G *ᵥ q) - p ⨯₃ ((2 : ℚ) • b + G *ᵥ p)) + areaResponse G (p ⨯₃ q)) := by
  funext j
  fin_cases j <;>
    simp [midpoint, affineField, areaResponse, cross_apply, Matrix.cons_val_two, mulVec, vecMul,
      Matrix.vecHead, Matrix.vecTail, dotProduct, trace, Fin.sum_univ_three] <;> ring

theorem affine_force_boundary_area (f : Flow V E) (r : V → Point) (b : Point) (G : Gradient) :
    f.force r (affineField b G) = (1/2 : ℚ) •
      ((∑ v, f.boundary v • (r v ⨯₃ ((2 : ℚ) • b + G *ᵥ r v))) + areaResponse G (f.twiceArea r)) := by
  rw [boundary_pair f (fun v => r v ⨯₃ ((2 : ℚ) • b + G *ᵥ r v)), twiceArea, map_sum]
  simp only [map_smul]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [segment_affine, ← smul_add, smul_comm (f.current e) (1/2 : ℚ)]

/-- Shifting the origin subtracts its cross product with the first moment of
the nodal inflows. The correction is shared by flows with equal boundary. -/
theorem twiceArea_change_origin (f : Flow V E) (r : V → Point) (o : Point) :
    f.twiceArea (fun v => r v-o) = f.twiceArea r - o ⨯₃ (∑ v, f.boundary v • r v) := by
  have segment (p q : Point) : (p-o) ⨯₃ (q-o) = p ⨯₃ q - o ⨯₃ (q-p) := by
    funext j
    fin_cases j <;> simp [cross_apply, Matrix.cons_val_two] <;> ring
  rw [boundary_pair f r, map_sum]
  simp only [map_smul]
  unfold twiceArea
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← smul_sub, segment]

private theorem probe_injective : Function.Injective (areaResponse probeGradient) := by
  intro x y h
  funext j
  have entry := congrFun h j
  fin_cases j <;> norm_num [areaResponse, probeGradient, trace, Fin.sum_univ_three, diagonal_apply,
    vecMul, mulVec, dotProduct, Matrix.cons_val_two] at entry ⊢ <;> exact entry

/-- The single probe's force reads all three area components once the nodal
inflows agree. -/
theorem probe_iff_twiceArea (f : Flow V E) (g : Flow V F) (r : V → Point)
    (same : f.boundary = g.boundary) :
    f.force r (affineField 0 probeGradient) = g.force r (affineField 0 probeGradient) ↔
      f.twiceArea r = g.twiceArea r := by
  rw [affine_force_boundary_area, affine_force_boundary_area, same,
    smul_right_inj (by norm_num : (1/2 : ℚ) ≠ 0), add_right_inj]
  exact probe_injective.eq_iff

theorem twiceArea_iff_agrees (f : Flow V E) (g : Flow V F) (r : V → Point)
    (same : f.boundary = g.boundary) : f.twiceArea r = g.twiceArea r ↔ f.Agrees g r := by
  constructor
  · intro area
    refine ⟨(all_torques_iff_twiceArea f g r same).mpr area, fun b G => ?_⟩
    rw [affine_force_boundary_area, affine_force_boundary_area, same, area]
  · intro all
    exact (probe_iff_twiceArea f g r same).mp (all.2 0 probeGradient)

end Flow

/-- Bind the endpoints of each original circuit face to chart vertices.
Multiple nodes mapped to one vertex contribute to its combined signed inflow. -/
structure Registration (V : Type*) (cells electrodes faces : ℕ) where
  circuit : Circuit cells electrodes faces
  vertex : Node cells electrodes → V
  axis : Fin faces → MaxAxisCrossSource.circuit.Axis
  distance : Fin faces → ℚ

namespace Registration

variable {c e n c' e' n' : ℕ}

/-- All face currents come from this circuit replay at the given potentials. -/
def flow (a : Registration V c e n) (p : Fin c → ℚ) : Flow V (Fin n) where
  tail i := a.vertex (a.circuit.tail i)
  head i := a.vertex (a.circuit.head i)
  current := a.circuit.replay p

/-- Each positive-length displacement agrees with the registered native
coordinate axis in the common chart. -/
def GeometryFits (a : Registration V c e n) (r : V → Point) : Prop := ∀ i,
  0 < a.distance i ∧ r (a.vertex (a.circuit.head i)) - r (a.vertex (a.circuit.tail i)) =
    a.distance i • (fun k => (AxisCross.normal (a.axis i) k : ℚ))

/-- Replay exact steady balance on the original cell rows, bind the face
geometry, and check every component of the claimed doubled area. -/
def checkReceipt (a : Registration V c e n) (r : V → Point) (p : Fin c → ℚ) (claim : Point) : Bool :=
  a.circuit.checkFeasible (a.circuit.replay p) &&
    @decide (a.GeometryFits r) (by unfold GeometryFits; infer_instance) &&
    decide ((a.flow p).twiceArea r = claim)

theorem checkReceipt_iff (a : Registration V c e n) (r : V → Point) (p : Fin c → ℚ) (claim : Point) :
    a.checkReceipt r p claim = true ↔
      a.circuit.Steady p ∧ a.GeometryFits r ∧ (a.flow p).twiceArea r = claim := by
  simp only [checkReceipt, Bool.and_eq_true, decide_eq_true_eq, CurrentCertificate.Circuit.checkFeasible_iff,
    CurrentCertificate.Circuit.Steady, and_assoc]

/-- Independent successes identify the submitted area vectors. With equal
signed inflow at every chart vertex, equality of those vectors is equivalent
both to agreement of the full readout family and to equality of the single
probe's vector resultant. -/
theorem checked_pair [Fintype V] [DecidableEq V] {a : Registration V c e n} {a' : Registration V c' e' n'}
    {r : V → Point} {p : Fin c → ℚ} {p' : Fin c' → ℚ} {claim claim' : Point}
    (first : a.checkReceipt r p claim = true) (second : a'.checkReceipt r p' claim' = true)
    (same : (a.flow p).boundary = (a'.flow p').boundary) :
    (claim = claim' ↔ (a.flow p).Agrees (a'.flow p') r) ∧
    (claim = claim' ↔ (a.flow p).force r (affineField 0 probeGradient) =
      (a'.flow p').force r (affineField 0 probeGradient)) := by
  rw [← ((checkReceipt_iff _ _ _ _).mp first).2.2, ← ((checkReceipt_iff _ _ _ _).mp second).2.2]
  exact ⟨Flow.twiceArea_iff_agrees _ _ _ same, (Flow.probe_iff_twiceArea _ _ _ same).symm⟩

/-- On every accepted face, exact scaling of the extracted axis cross by
its replayed current and registered length gives the segment force. The
decoded field components use minimum-subnormal units. -/
theorem checked_axis_force {a : Registration V c e n} {r : V → Point} {p : Fin c → ℚ} {claim : Point}
    (accepted : a.checkReceipt r p claim = true) (i : Fin n) {x y z : Aeneas.Std.U64}
    (hx : CompactBinary64.FiniteWord x) (hy : CompactBinary64.FiniteWord y) (hz : CompactBinary64.FiniteWord z) :
    ∃ out, (a.axis i).cross (AxisCross.words x y z) = .ok out ∧
      a.circuit.replay p i • ((r (a.vertex (a.circuit.head i)) - r (a.vertex (a.circuit.tail i))) ⨯₃
        (fun k => (AxisCross.decode (AxisCross.words x y z) k : ℚ))) =
      (a.circuit.replay p i * a.distance i) • (fun k => (AxisCross.decode out k : ℚ)) := by
  have castCross (u v : Vec3 ℤ) :
      (fun k => ((u ⨯₃ v) k : ℚ)) = (fun k => (u k : ℚ)) ⨯₃ (fun k => (v k : ℚ)) := by
    funext j
    fin_cases j <;> simp [cross_apply, Matrix.cons_val_two]
  obtain ⟨out, run, _, decoded⟩ := AxisCross.decoded_execution (a.axis i) hx hy hz
  have geometry := ((checkReceipt_iff _ _ _ _).mp accepted).2.1 i
  refine ⟨out, run, ?_⟩
  rw [geometry.2, decoded, castCross]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]

end Registration

end Max.MagneticAreaCertificate

/-- info: 'Max.MagneticAreaCertificate.Flow.uniform_force_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Flow.uniform_force_boundary

/-- info: 'Max.MagneticAreaCertificate.Flow.torque_boundary_area' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Flow.torque_boundary_area

/-- info: 'Max.MagneticAreaCertificate.Flow.affine_force_boundary_area' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Flow.affine_force_boundary_area

/-- info: 'Max.MagneticAreaCertificate.Flow.twiceArea_change_origin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Flow.twiceArea_change_origin

/-- info: 'Max.MagneticAreaCertificate.Flow.probe_iff_twiceArea' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Flow.probe_iff_twiceArea

/-- info: 'Max.MagneticAreaCertificate.Flow.twiceArea_iff_agrees' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Flow.twiceArea_iff_agrees

/-- info: 'Max.MagneticAreaCertificate.Registration.checkReceipt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Registration.checkReceipt_iff

/-- info: 'Max.MagneticAreaCertificate.Registration.checked_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Registration.checked_pair

/-- info: 'Max.MagneticAreaCertificate.Registration.checked_axis_force' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MagneticAreaCertificate.Registration.checked_axis_force
