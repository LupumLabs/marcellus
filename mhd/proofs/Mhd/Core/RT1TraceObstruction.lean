import Mhd.Core.RT1Moments
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A periodic source invisible to affine normal traces

All cells are centered unit cubes and all coefficients and integrals are rational. The only
faces with a potential jump are the x faces. The RT1 volume identity below is checked in
coefficients. Its application to other current spaces takes their boundary identity as a
hypothesis.
-/

namespace Mhd.RT1TraceObstruction

open scoped BigOperators Matrix
open Mhd.RT1Moments

abbrev Cell := Fin 4 × Fin 2 × Fin 2

def nextX : Cell ≃ Cell := (Equiv.addRight (1 : Fin 4)).prodCongr (Equiv.refl _)

def nextY : Cell ≃ Cell :=
  (Equiv.refl _).prodCongr ((Equiv.addRight (1 : Fin 2)).prodCongr (Equiv.refl _))

def nextZ : Cell ≃ Cell :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.addRight (1 : Fin 2)))

private def xPhase : Fin 4 → ℚ := ![0, 1, 0, -1]

private def nyquist (i : Fin 2) : ℚ := if i = 0 then 1 else -1

def amplitude (c : Cell) : ℚ := xPhase c.1 * nyquist c.2.1 * nyquist c.2.2

private theorem nyquist_next (i : Fin 2) : nyquist (i + 1) = -nyquist i := by
  fin_cases i <;> decide

@[simp] theorem amplitude_next_y (c : Cell) : amplitude (nextY c) = -amplitude c := by
  change xPhase c.1 * nyquist (c.2.1 + 1) * nyquist c.2.2 = -amplitude c
  rw [nyquist_next, amplitude]
  ring

@[simp] theorem amplitude_next_z (c : Cell) : amplitude (nextZ c) = -amplitude c := by
  change xPhase c.1 * nyquist c.2.1 * nyquist (c.2.2 + 1) = -amplitude c
  rw [nyquist_next, amplitude]
  ring

def jump (c : Cell) : ℚ := amplitude c - amplitude (nextX c)

def potential (c : Cell) (y z : ℚ) : ℚ := amplitude c * y * z

def velocity (c : Cell) (_x y z : ℚ) : Fin 3 → ℚ := ![0, -amplitude c * y, amplitude c * z]

def source (c : Cell) (_x y z : ℚ) : Fin 3 → ℚ := ![0, amplitude c * z, amplitude c * y]

/-- The component formula for `U × e_x`. -/
theorem source_eq_motional (c : Cell) (x y z : ℚ) :
    source c x y z = ![0, velocity c x y z 2, -velocity c x y z 1] := by
  funext i
  fin_cases i <;> simp [source, velocity, Matrix.cons_val_two]

/-- The normal MAC values agree between the positive face and its neighbor's negative face. -/
theorem velocity_traces_match (c : Cell) (x y z : ℚ) :
    velocity c (1 / 2) y z 0 = velocity (nextX c) (-1 / 2) y z 0 ∧
    velocity c x (1 / 2) z 1 = velocity (nextY c) x (-1 / 2) z 1 ∧
    velocity c x y (1 / 2) 2 = velocity (nextZ c) x y (-1 / 2) 2 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [velocity, Matrix.cons_val_two] <;> ring

def macDivergence (c : Cell) : ℚ :=
  (velocity c (1 / 2) 0 0 0 - velocity c (-1 / 2) 0 0 0) +
  (velocity c 0 (1 / 2) 0 1 - velocity c 0 (-1 / 2) 0 1) +
  (velocity c 0 0 (1 / 2) 2 - velocity c 0 0 (-1 / 2) 2)

theorem mac_divergence_zero (c : Cell) : macDivergence c = 0 := by
  simp [macDivergence, velocity, Matrix.cons_val_two]

/-- The potential is affine in each coordinate separately. Its coordinate differences equal
the increment times the corresponding source component. -/
theorem potential_coordinate_differences (c : Cell) (x y z increment : ℚ) :
    ![0, potential c (y + increment) z - potential c y z,
      potential c y (z + increment) - potential c y z] =
      fun i => increment * source c x y z i := by
  funext i
  fin_cases i <;> simp [potential, source, Matrix.cons_val_two] <;> ring

theorem potential_face_jumps (c : Cell) (y z : ℚ) :
    potential c y z - potential (nextX c) y z = jump c * y * z ∧
    potential c (1 / 2) z = potential (nextY c) (-1 / 2) z ∧
    potential c y (1 / 2) = potential (nextZ c) y (-1 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [potential, jump] <;> ring

/-- One trace per shared face, oriented along the positive coordinate direction. The transverse
coordinates on x, y, and z faces are `(y,z)`, `(x,z)`, and `(x,y)` respectively. -/
structure FaceTraces where
  x : Cell → Bilinear
  y : Cell → Bilinear
  z : Cell → Bilinear

private def facePair (mode : Fin 4) (coefficient : ℚ) (trace : Bilinear) : ℚ :=
  coefficient * transverseMoments trace mode

private def axisBoundary (next : Cell ≃ Cell) (mode : Fin 4)
    (positive negative : Cell → ℚ) (traces : Cell → Bilinear) : ℚ :=
  ∑ c, (facePair mode (positive c) (traces c) - facePair mode (negative c) (traces (next.symm c)))

private theorem axis_boundary_eq_jump (next : Cell ≃ Cell) (mode : Fin 4)
    (positive negative : Cell → ℚ) (traces : Cell → Bilinear) :
    axisBoundary next mode positive negative traces =
      ∑ c, facePair mode (positive c - negative (next c)) (traces c) := by
  have shifted : (∑ c, facePair mode (negative (next c)) (traces c)) =
      ∑ c, facePair mode (negative c) (traces (next.symm c)) :=
    Fintype.sum_equiv next _ _ (by intro c; rw [Equiv.symm_apply_apply])
  rw [axisBoundary, Finset.sum_sub_distrib, ← shifted, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun c _ => (sub_mul _ _ _).symm)

/-- Sum the product of the scalar trace and the outward normal current on each cell face. -/
def boundaryPairing (traces : FaceTraces) : ℚ :=
  axisBoundary nextX 3 amplitude amplitude traces.x +
  axisBoundary nextY 2 (fun c => amplitude c / 2) (fun c => -amplitude c / 2) traces.y +
  axisBoundary nextZ 2 (fun c => amplitude c / 2) (fun c => -amplitude c / 2) traces.z

theorem boundary_eq_product_jumps (traces : FaceTraces) :
    boundaryPairing traces = ∑ c, jump c * traces.x c 3 / 144 := by
  simp only [boundaryPairing, axis_boundary_eq_jump, amplitude_next_y, amplitude_next_z,
    neg_neg, sub_self, facePair, zero_mul, Finset.sum_const_zero, add_zero, jump]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  norm_num [transverse_moments_apply, transverseWeights, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

theorem affine_boundary_pairing_zero (traces : FaceTraces)
    (affineX : ∀ c, traces.x c 3 = 0) : boundaryPairing traces = 0 := by
  simp [boundary_eq_product_jumps, affineX]

/-- The obstruction applies to other interiors when their charge-free volume pairing obeys
the boundary integration-by-parts identity with the assembled traces. -/
theorem affine_obstruction_of_boundary_identity (traces : FaceTraces) (work : ℚ)
    (affineX : ∀ c, traces.x c 3 = 0) (integrationByParts : work = boundaryPairing traces) :
    work = 0 := integrationByParts.trans (affine_boundary_pairing_zero traces affineX)

/-- Each current component uses the RT1 normal basis and its own transverse coordinates. -/
structure Current where
  x : Cell → Component
  y : Cell → Component
  z : Cell → Component

def Current.traces (j : Current) : FaceTraces :=
  ⟨fun c => j.x c 1, fun c => j.y c 1, fun c => j.z c 1⟩

def Current.Conforming (j : Current) : Prop :=
  ∀ c, j.x c 0 = j.x (nextX.symm c) 1 ∧
       j.y c 0 = j.y (nextY.symm c) 1 ∧
       j.z c 0 = j.z (nextZ.symm c) 1

private def transverseValue (p : Bilinear) (s t : ℚ) : ℚ :=
  p 0 + p 1 * s + p 2 * t + p 3 * s * t

def componentValue (p : Component) (u s t : ℚ) : ℚ :=
  transverseValue (normalTrace p u) s t

/-- The coefficient assembly also matches the pointwise normal traces. -/
theorem Current.normal_traces_match (j : Current) (conforming : j.Conforming)
    (c : Cell) (x y z : ℚ) :
    componentValue (j.x c) (1 / 2) y z = componentValue (j.x (nextX c)) (-1 / 2) y z ∧
    componentValue (j.y c) (1 / 2) x z = componentValue (j.y (nextY c)) (-1 / 2) x z ∧
    componentValue (j.z c) (1 / 2) x y = componentValue (j.z (nextZ c)) (-1 / 2) x y := by
  have leftX := (conforming (nextX c)).1
  have leftY := (conforming (nextY c)).2.1
  have leftZ := (conforming (nextZ c)).2.2
  simp only [Equiv.symm_apply_apply] at leftX leftY leftZ
  simp only [componentValue, normal_trace_left, normal_trace_right, leftX, leftY, leftZ,
    eq_self, and_self]

/-- Differentiate the normal basis `(1/2-u, 1/2+u, u²-1/4)` coefficient by coefficient. -/
def componentNormalDerivative (p : Component) (u s t : ℚ) : ℚ :=
  transverseValue (fun i => p 1 i - p 0 i + 2 * u * p 2 i) s t

theorem component_centered_difference (p : Component) (u s t increment : ℚ) :
    componentValue p (u + increment) s t - componentValue p (u - increment) s t =
      (2 * increment) * componentNormalDerivative p u s t := by
  simp [componentValue, transverseValue, normalTrace, normal_values, componentNormalDerivative,
    Fin.sum_univ_three, Matrix.cons_val_two]
  ring

def Current.divergence (j : Current) (c : Cell) (x y z : ℚ) : ℚ :=
  componentNormalDerivative (j.x c) x y z + componentNormalDerivative (j.y c) y x z +
  componentNormalDerivative (j.z c) z x y

def Current.ChargeFree (j : Current) : Prop :=
  ∀ c x y z, j.divergence c x y z = 0

def cellSourceWork (j : Current) (c : Cell) : ℚ :=
  volumePairing (j.y c) ![0, 0, amplitude c, 0] +
  volumePairing (j.z c) ![0, 0, amplitude c, 0]

def sourceWork (j : Current) : ℚ := ∑ c, cellSourceWork j c

private theorem linear_volume (p : Component) (a : ℚ) :
    volumePairing p ![0, 0, a, 0] = a * ((p 0 2 + p 1 2) / 24 - p 2 2 / 72) := by
  rw [linear_source_pairing]
  simp only [zero_mul, zero_add]
  change a * transverseMoments (normalMean p) 2 = _
  rw [transverse_moments_apply, normal_mean_apply, bubble_integral]
  change a * ((1 / 12) * ((p 0 2 + p 1 2) / 2 + (-1 / 6) * p 2 2)) = _
  ring

private def cellBoundary (j : Current) (c : Cell) : ℚ :=
  (facePair 3 (amplitude c) (j.x c 1) - facePair 3 (amplitude c) (j.x c 0)) +
  (facePair 2 (amplitude c / 2) (j.y c 1) - facePair 2 (-amplitude c / 2) (j.y c 0)) +
  (facePair 2 (amplitude c / 2) (j.z c 1) - facePair 2 (-amplitude c / 2) (j.z c 0))

/-- The signed corner difference extracts the `y*z` divergence coefficient at `x=0`. -/
private def mixedDivergence (j : Current) (c : Cell) : ℚ :=
  j.divergence c 0 (1 / 2) (1 / 2) - j.divergence c 0 (1 / 2) (-1 / 2) -
  j.divergence c 0 (-1 / 2) (1 / 2) + j.divergence c 0 (-1 / 2) (-1 / 2)

private theorem mixed_divergence_coeff (j : Current) (c : Cell) :
    mixedDivergence j c = j.x c 1 3 - j.x c 0 3 + 2 * j.y c 2 2 + 2 * j.z c 2 2 := by
  norm_num [mixedDivergence, Current.divergence, componentNormalDerivative, transverseValue]
  ring

/-- Exact integration by parts for the given potential and every RT1 cell current. -/
private theorem cell_integration_by_parts (j : Current) (c : Cell) :
    cellSourceWork j c + amplitude c * mixedDivergence j c / 144 = cellBoundary j c := by
  rw [mixed_divergence_coeff]
  norm_num [cellSourceWork, linear_volume, cellBoundary, facePair, transverse_moments_apply,
    transverseWeights, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

theorem source_work_eq_boundary (j : Current) (conforming : j.Conforming)
    (chargeFree : j.ChargeFree) : sourceWork j = boundaryPairing j.traces := by
  have leftX (c : Cell) := (conforming c).1
  have leftY (c : Cell) := (conforming c).2.1
  have leftZ (c : Cell) := (conforming c).2.2
  calc
    sourceWork j = ∑ c, cellBoundary j c := by
      exact Finset.sum_congr rfl (fun c _ => by
        have zeroDivergence := chargeFree c
        simpa [mixedDivergence, zeroDivergence] using cell_integration_by_parts j c)
    _ = boundaryPairing j.traces := by
      simp only [cellBoundary, boundaryPairing, axisBoundary, Current.traces,
        Finset.sum_add_distrib, leftX, leftY, leftZ]

theorem affine_rt1_source_work_zero (j : Current) (conforming : j.Conforming)
    (chargeFree : j.ChargeFree) (affineX : ∀ c, j.x c 1 3 = 0) : sourceWork j = 0 :=
  affine_obstruction_of_boundary_identity j.traces _ affineX
    (source_work_eq_boundary j conforming chargeFree)

private def productTrace (a : ℚ) : Bilinear := ![0, 0, 0, a]

def leftJump (c : Cell) : ℚ := jump (nextX.symm c)

/-- Lift the product jumps into the x component. The y bubble cancels their divergence. -/
def lift : Current where
  x c := ![productTrace (leftJump c), productTrace (jump c), 0]
  y c := ![0, 0, ![0, 0, -(jump c - leftJump c) / 2, 0]]
  z _ := 0

theorem lift_values (c : Cell) (x y z : ℚ) :
    componentValue (lift.x c) x y z = (leftJump c * (1 / 2 - x) + jump c * (1 / 2 + x)) * y * z ∧
    componentValue (lift.y c) y x z = -(jump c - leftJump c) * (y ^ 2 - 1 / 4) * z / 2 ∧
    componentValue (lift.z c) z x y = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [componentValue, transverseValue, normalTrace, normal_values, Fin.sum_univ_three,
      lift, productTrace, Matrix.cons_val_two, Matrix.cons_val_three, -mul_eq_mul_right_iff] <;>
    ring

theorem lift_conforming : lift.Conforming := by
  intro c
  simp [lift, leftJump]

theorem lift_charge_free : lift.ChargeFree := by
  intro c x y z
  norm_num [Current.divergence, componentNormalDerivative, transverseValue, lift, productTrace,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

theorem lift_cell_source_work (c : Cell) :
    cellSourceWork lift c = amplitude c * (jump c - leftJump c) / 144 := by
  norm_num [cellSourceWork, linear_volume, lift, Matrix.cons_val_two]
  ring

private theorem jump_sq (c : Cell) : jump c ^ 2 = 1 := by
  obtain ⟨x, y, z⟩ := c
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide +kernel

/-- Adding a constant in each cell cannot make the local potentials agree across x faces. -/
theorem no_matching_potential_shifts :
    ¬ ∃ offsets : Cell → ℚ, ∀ c y z,
      potential c y z + offsets c = potential (nextX c) y z + offsets (nextX c) := by
  rintro ⟨offsets, matching⟩
  let c : Cell := (0, 0, 0)
  have offsetsEqual : offsets c = offsets (nextX c) := by
    simpa [potential] using matching c 0 0
  have faceMatch := matching c (1 / 2) (1 / 2)
  rw [← offsetsEqual] at faceMatch
  have jumpAtCorner := (potential_face_jumps c (1 / 2) (1 / 2)).1
  rw [add_right_cancel faceMatch, sub_self] at jumpAtCorner
  have zeroJump : jump c = 0 := by
    have half_ne_zero : (1 / 2 : ℚ) ≠ 0 := by norm_num
    have firstProduct := (mul_eq_zero.mp jumpAtCorner.symm).resolve_right half_ne_zero
    exact (mul_eq_zero.mp firstProduct).resolve_right half_ne_zero
  simpa [zeroJump] using jump_sq c

theorem lift_boundary_pairing : boundaryPairing lift.traces = 1 / 9 := by
  rw [boundary_eq_product_jumps]
  have term (c : Cell) : jump c * lift.traces.x c 3 / 144 = 1 / 144 := by
    change jump c * jump c / 144 = _
    rw [← pow_two, jump_sq]
  norm_num [term, Fintype.card_prod]

/-- The sum of the sixteen cell source integrals is the exact work of the lift. -/
theorem lift_source_work : sourceWork lift = 1 / 9 := by
  rw [source_work_eq_boundary lift lift_conforming lift_charge_free, lift_boundary_pairing]

theorem exact_obstruction :
    (∀ c, macDivergence c = 0) ∧
    (∀ j : Current, j.Conforming → j.ChargeFree → (∀ c, j.x c 1 3 = 0) → sourceWork j = 0) ∧
    ∃ j : Current, j.Conforming ∧ j.ChargeFree ∧ sourceWork j = 1 / 9 :=
  ⟨mac_divergence_zero, affine_rt1_source_work_zero,
    ⟨lift, lift_conforming, lift_charge_free, lift_source_work⟩⟩

/--
info: 'Mhd.RT1TraceObstruction.affine_obstruction_of_boundary_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms affine_obstruction_of_boundary_identity

/--
info: 'Mhd.RT1TraceObstruction.exact_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_obstruction

end Mhd.RT1TraceObstruction
