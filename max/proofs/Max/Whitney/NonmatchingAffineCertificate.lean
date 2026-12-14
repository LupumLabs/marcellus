import Max.Whitney.NonmatchingAffineActions
import Max.Whitney.NonmatchingAffinePhysical
import Max.Whitney.NonmatchingAffineSteady

/-! The steady circuit and the physical benchmark use the same oriented face fluxes. -/

namespace Max.NonmatchingAffineCertificate

open Max.BoxFluxHeat (Side)

set_option autoImplicit false

noncomputable section

/-- Map the physical half intervals to the lexicographic circuit cells. -/
def circuitCell (i : NonmatchingAffinePhysical.Cell) : NonmatchingAffineSteady.Cell := Fin.ofNat 8 (4 * i.1.val + 2 * i.2.1.val + i.2.2.val)

private def realPoint (p : NonmatchingAffineSteady.Point) : NonmatchingAffinePhysical.Point :=
  ((p 0 : ℝ), (p 1 : ℝ), (p 2 : ℝ))

private def rationalCenter (i : NonmatchingAffinePhysical.Cell) (a : NonmatchingAffineSteady.Axis) : ℚ :=
  ((![i.1.val, i.2.1.val, i.2.2.val] a : ℕ) : ℚ) / 2 + 1 / 4

private theorem cell_centers : ∀ (i : NonmatchingAffinePhysical.Cell) (a : NonmatchingAffineSteady.Axis),
    NonmatchingAffineSteady.cellCentre (circuitCell i) a = rationalCenter i a := by decide +kernel

private theorem real_center (i : NonmatchingAffinePhysical.Cell) :
    realPoint (NonmatchingAffineSteady.cellCentre (circuitCell i)) = NonmatchingAffinePhysical.center i := by
  norm_num [realPoint, cell_centers, rationalCenter, NonmatchingAffinePhysical.center, Matrix.cons_val]
  rfl

private theorem field_at_realPoint (p : NonmatchingAffineSteady.Point) (a : Fin 3) :
    (NonmatchingAffineSteady.field p a : ℝ) =
      NonmatchingAffinePhysical.component a (NonmatchingAffinePhysical.field (realPoint p)) := by
  fin_cases a <;>
    norm_num [NonmatchingAffineSteady.field, NonmatchingAffinePhysical.field,
      NonmatchingAffinePhysical.component, realPoint]

private theorem field_sample (i : NonmatchingAffinePhysical.Cell) (a : NonmatchingAffineSteady.Axis) :
    (NonmatchingAffineSteady.field (NonmatchingAffineSteady.cellCentre (circuitCell i)) a : ℝ) =
      NonmatchingAffinePhysical.component a (NonmatchingAffinePhysical.field (NonmatchingAffinePhysical.center i)) := by
  rw [field_at_realPoint, real_center]

private theorem gradient_component (a : NonmatchingAffineSteady.Axis) :
    (NonmatchingAffineSteady.driveGradient a : ℝ) =
      NonmatchingAffinePhysical.component a NonmatchingAffinePhysical.gradient := by
  fin_cases a <;>
    norm_num [NonmatchingAffineSteady.driveGradient, NonmatchingAffinePhysical.component,
      NonmatchingAffinePhysical.gradient]

/-- Both steady circuit faces normal to an axis have the physical cell flux.
Their common axis-positive value gives the constant normal reconstruction. -/
theorem face_flux_of_cell (s : ℚ) (i : NonmatchingAffinePhysical.Cell) (a : Fin 3) (side : Side) :
    ((NonmatchingAffineSteady.circuit s).replay (NonmatchingAffineSteady.steadyPotential s)
      (NonmatchingAffineSteady.slotFace (circuitCell i) a side) : ℝ) =
      NonmatchingAffinePhysical.component a (NonmatchingAffinePhysical.cellCurrent (s : ℝ) i) / 4 := by
  rw [NonmatchingAffineSteady.replay_eq_current, NonmatchingAffineSteady.slot_current]
  push_cast [NonmatchingAffineSteady.faceArea]
  rw [field_sample, gradient_component]
  fin_cases a <;>
    simp [NonmatchingAffinePhysical.cellCurrent, NonmatchingAffinePhysical.current,
      NonmatchingAffinePhysical.component] <;> ring

/-- On the same steady currents, circuit heat and the reconstructed volume heat agree. -/
theorem reconstructed_heat (s : ℚ) :
    ((NonmatchingAffineSteady.circuit s).heat ((NonmatchingAffineSteady.circuit s).replay (NonmatchingAffineSteady.steadyPotential s)) : ℝ) = NonmatchingAffinePhysical.circuitHeat (s : ℝ) := by
  rw [NonmatchingAffineSteady.steady_heat, NonmatchingAffinePhysical.circuitHeat_eq]
  push_cast
  ring

/-- Negating the oriented voltage pairing gives the physical power delivered to the fluid. -/
theorem reconstructed_work (s : ℚ) :
    -(NonmatchingAffineSteady.voltageWork s : ℝ) = NonmatchingAffinePhysical.fluidWork (NonmatchingAffinePhysical.reconstructedCurrent (s : ℝ)) := by
  rw [NonmatchingAffineSteady.voltage_work, NonmatchingAffinePhysical.reconstructed_fluidWork]
  push_cast
  ring

/-- The fixed affine variance translates the two reconstructed targets with opposite signs. -/
theorem continuum_targets (s : ℚ) :
    NonmatchingAffinePhysical.exactHeat (s : ℝ) =
      ((NonmatchingAffineSteady.circuit s).heat ((NonmatchingAffineSteady.circuit s).replay (NonmatchingAffineSteady.steadyPotential s)) : ℝ) + 1 / 8 ∧
    NonmatchingAffinePhysical.fluidWork (NonmatchingAffinePhysical.current (s : ℝ)) = -(NonmatchingAffineSteady.voltageWork s : ℝ) - 1 / 8 := by
  constructor
  · rw [reconstructed_heat]
    linarith only [NonmatchingAffinePhysical.heat_variance (s : ℝ)]
  · rw [reconstructed_work, NonmatchingAffinePhysical.continuum_fluidWork, NonmatchingAffinePhysical.reconstructed_fluidWork]
    ring

/-- Any interval enclosing the unique circuit steady heat lifts to the affine reference. -/
theorem continuum_heat_of_circuit_interval (s : ℚ) {lo hi : ℝ}
    (encloses : ∀ h : ℚ, (NonmatchingAffineSteady.circuit s).IsSteadyHeat h → lo ≤ (h : ℝ) ∧ (h : ℝ) ≤ hi) :
    lo + 1 / 8 ≤ NonmatchingAffinePhysical.exactHeat (s : ℝ) ∧ NonmatchingAffinePhysical.exactHeat (s : ℝ) ≤ hi + 1 / 8 := by
  obtain ⟨lower, upper⟩ := encloses _ ⟨_, NonmatchingAffineSteady.steady s, rfl⟩
  rw [(continuum_targets s).1]
  constructor <;> linarith

section Native

open Max.NonmatchingAffineActions
open Max.RegisteredBoxTransfer (axis)
open Max.BoxTransferAssembly (tick)
open Max.BoxTransferConstructor (axisInput)
open Max.BoxTransferEntities (EntityIndex)

/-- The transfer's face lookup and the circuit's face order represent the
same normal and the same three knot indices. -/
theorem registered_faces : ∀ f : Fin 36,
    axis (faceAt f).axis = NonmatchingAffineSteady.faceAxis f ∧
      ∀ d : Fin 3, (faceAt f).coordinate d = NonmatchingAffineSteady.faceKnots f d := by
  decide +kernel

/-- The decoded forward action is exactly the circuit's prescribed motion. -/
theorem registered_motion : ∀ f : Fin 36,
    (voltageCount (faceAt f) : ℚ) / 16 = NonmatchingAffineSteady.motionalVoltage f := by
  decide +kernel

private theorem current_counts : ∀ (positive : Bool) (f : Fin 36),
    (currentCount positive (faceAt f) : ℚ) / 8 =
      NonmatchingAffineSteady.current (sign positive : ℚ) f := by
  decide +kernel

/-- The transpose input consists of the replayed steady currents in native order. -/
theorem registered_current (positive : Bool) (f : Fin 36) :
    (currentCount positive (faceAt f) : ℚ) / 8 =
      (NonmatchingAffineSteady.circuit (sign positive : ℚ)).replay
        (NonmatchingAffineSteady.steadyPotential (sign positive : ℚ)) f := by
  rw [NonmatchingAffineSteady.replay_eq_current]
  exact current_counts positive f

private def fieldKnot (d : Fin 3) (k : Nat) : ℚ :=
  (tick (axisInput xAxis yAxis zAxis d).field k : ℚ) / 4

private def edgeStart (e : EntityIndex) (d : Fin 3) : ℚ := fieldKnot d (e.coordinate d)

private def edgeLength (e : EntityIndex) : ℚ :=
  let d := axis e.axis
  fieldKnot d (e.coordinate d + 1) - edgeStart e d

private theorem field_counts : ∀ i : Fin 75,
    let e := edgeAt i
    (fieldCount e : ℚ) / 16 =
      edgeLength e * NonmatchingAffineSteady.field (edgeStart e) (axis e.axis) := by
  decide +kernel

/-- The field input decodes to actual increasing-coordinate line integrals
on the registered field edges, with one quarter metre per knot tick. -/
theorem registered_circulation (i : Fin 75) :
    let e := edgeAt i
    (fieldCount e : ℝ) / 16 =
      NonmatchingAffinePhysical.edgeCirculation (axis e.axis)
        (realPoint (edgeStart e)) (edgeLength e : ℝ) := by
  dsimp only
  rw [NonmatchingAffinePhysical.edgeCirculation_eq, ← field_at_realPoint]
  exact_mod_cast field_counts i

/-- Both extracted actions give the signed physical work of the same
steady reconstruction. The circuit heat and the affine reference are
related by the exact transverse variance. -/
theorem checked_fixture (positive : Bool) :
    let s := (sign positive : ℚ)
    ∃ run : NativeActions positive,
      let fluidWork := NonmatchingAffinePhysical.fluidWork
        (NonmatchingAffinePhysical.reconstructedCurrent (s : ℝ))
      (signedVoltageWork positive run.self run.voltage : ℝ) = fluidWork ∧
      (signedLoadWork run.self run.load : ℝ) = fluidWork ∧
      (NonmatchingAffineSteady.circuit s).IsSteadyHeat
        (19 / 8 - 18 * s + 162 * s ^ 2) ∧
      NonmatchingAffinePhysical.exactHeat (s : ℝ) =
        (19 / 8 - 18 * s + 162 * s ^ 2 : ℝ) + 1 / 8 ∧
      NonmatchingAffinePhysical.fluidWork (NonmatchingAffinePhysical.current (s : ℝ)) =
        fluidWork - 1 / 8 := by
  obtain ⟨run⟩ := affine_native_actions positive
  dsimp
  refine ⟨run, ?_, ?_, ⟨_, NonmatchingAffineSteady.steady _, NonmatchingAffineSteady.steady_heat _⟩,
    ?_, ?_⟩
  · rw [run.voltageWork, NonmatchingAffinePhysical.reconstructed_fluidWork]
    push_cast
    ring
  · rw [run.loadWork, NonmatchingAffinePhysical.reconstructed_fluidWork]
    push_cast
    ring
  · rw [NonmatchingAffinePhysical.exactHeat_eq]
    ring
  · rw [NonmatchingAffinePhysical.continuum_fluidWork, NonmatchingAffinePhysical.reconstructed_fluidWork]
    ring

end Native

end
end Max.NonmatchingAffineCertificate

/-- info: 'Max.NonmatchingAffineCertificate.checked_fixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffineCertificate.checked_fixture
