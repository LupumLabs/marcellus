import Navier.PersistentConditioning.Continuation

/-!
# Exact feasible image of a finite cell partition

For the declared law and query rows, summing atom weights by cell preserves
every row whose coefficients factor through the cell map. The reverse lift
places each cell mass at its chosen representative.
-/

open scoped BigOperators

namespace Navier.SharedPriorEndpoint.Projection

open Navier.PersistentConditioning.Continuation

/-- A cell map with a chosen atom in every cell. -/
structure Partition (Atom Cell : Type*) where
  cellOf : Atom → Cell
  representative : Cell → Atom
  cellOf_representative : ∀ c, cellOf (representative c) = c

/-- A normalized, nonnegative rational prior satisfying the supplied checks. -/
def Feasible {Index : Type*} [Fintype Index] (check : (Index → ℚ) → Prop) :
    Set (Index → ℚ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ check w}

theorem point_mem_feasible {Index : Type*} [Fintype Index] [DecidableEq Index]
    (i : Index) : Weights.point i ∈ Feasible (fun _ => True) := by
  refine ⟨fun j => ?_, ?_, trivial⟩
  · by_cases h : j = i <;> simp [Weights.point, h]
  · simpa only [Weights.readout_apply, one_mul] using
      (Weights.readout_point (fun _ => 1) i)

namespace Partition

variable {Atom Cell : Type*} (p : Partition Atom Cell)

theorem surjective : Function.Surjective p.cellOf :=
  fun c => ⟨p.representative c, p.cellOf_representative c⟩

/-- Sum the original weights in each cell. -/
noncomputable def aggregate [Fintype Atom] : (Atom → ℚ) →ₗ[ℚ] (Cell → ℚ) :=
  Weights.transport fun a => some (p.cellOf a)

/-- Assign each cell's mass to its representative. -/
noncomputable def lift [Fintype Cell] : (Cell → ℚ) →ₗ[ℚ] (Atom → ℚ) :=
  Weights.transport fun c => some (p.representative c)

open Classical in
theorem aggregate_apply [Fintype Atom] (w : Atom → ℚ) (c : Cell) :
    p.aggregate w c = ∑ a, if p.cellOf a = c then w a else 0 := by
  simp [aggregate]

@[simp] theorem aggregate_lift [Fintype Atom] [Fintype Cell] (z : Cell → ℚ) :
    p.aggregate (p.lift z) = z := by
  rw [aggregate, lift, Weights.transport_comp]
  have route : (fun c => (some (p.representative c)).bind fun a => some (p.cellOf a)) = some :=
    funext fun c => congrArg some (p.cellOf_representative c)
  rw [route, Weights.transport_id]

theorem aggregate_point [Fintype Atom] [DecidableEq Atom] [DecidableEq Cell] (a : Atom) :
    p.aggregate (Weights.point a) = Weights.point (p.cellOf a) :=
  Weights.transport_point (fun i => some (p.cellOf i)) a

theorem aggregate_nonneg [Fintype Atom] {w : Atom → ℚ} (nonneg : ∀ a, 0 ≤ w a) :
    ∀ c, 0 ≤ p.aggregate w c :=
  Weights.transport_nonneg (fun a => some (p.cellOf a)) nonneg

theorem lift_nonneg [Fintype Cell] {z : Cell → ℚ} (nonneg : ∀ c, 0 ≤ z c) :
    ∀ a, 0 ≤ p.lift z a :=
  Weights.transport_nonneg (fun c => some (p.representative c)) nonneg

theorem readout_aggregate [Fintype Atom] [Fintype Cell] (row : Cell → ℚ) (w : Atom → ℚ) :
    Weights.readout row (p.aggregate w) = Weights.readout (row ∘ p.cellOf) w :=
  Weights.readout_transport (fun a => some (p.cellOf a)) row w

theorem readout_of_factor [Fintype Atom] [Fintype Cell] {atomRow : Atom → ℚ}
    {cellRow : Cell → ℚ} (factor : ∀ a, atomRow a = cellRow (p.cellOf a)) (w : Atom → ℚ) :
    Weights.readout atomRow w = Weights.readout cellRow (p.aggregate w) := by
  rw [p.readout_aggregate, show atomRow = cellRow ∘ p.cellOf from funext factor]

theorem total_mass [Fintype Atom] [Fintype Cell] (w : Atom → ℚ) :
    (∑ c, p.aggregate w c) = ∑ a, w a := by
  simpa only [Weights.readout_apply, Function.comp_apply, one_mul] using
    p.readout_aggregate (fun _ => 1) w

/-- Exact image when the original checks are pulled back from the cell weights. -/
theorem feasible_image [Fintype Atom] [Fintype Cell] (check : (Cell → ℚ) → Prop) :
    p.aggregate '' Feasible (fun w => check (p.aggregate w)) = Feasible check := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨w, ⟨nonneg, normalized, checked⟩, rfl⟩
    exact ⟨p.aggregate_nonneg nonneg, (p.total_mass w).trans normalized, checked⟩
  · rintro ⟨nonneg, normalized, checked⟩
    refine ⟨p.lift z, ⟨p.lift_nonneg nonneg, ?_, ?_⟩, p.aggregate_lift z⟩
    · rw [← p.total_mass (p.lift z), p.aggregate_lift]
      exact normalized
    · simpa only [p.aggregate_lift] using checked

/-- The same predicate on the declared row values retains all right-hand sides
and comparison senses. The original checks must be given by these rows. -/
theorem feasible_image_of_rows [Fintype Atom] [Fintype Cell] {Row : Type*}
    (atomRows : Row → Atom → ℚ) (cellRows : Row → Cell → ℚ)
    (factor : ∀ r a, atomRows r a = cellRows r (p.cellOf a)) (accept : (Row → ℚ) → Prop) :
    p.aggregate '' Feasible (fun w => accept fun r => Weights.readout (atomRows r) w) =
      Feasible (fun z => accept fun r => Weights.readout (cellRows r) z) := by
  have rows_eq (w : Atom → ℚ) :
      (fun r => Weights.readout (atomRows r) w) =
        fun r => Weights.readout (cellRows r) (p.aggregate w) :=
    funext fun r => p.readout_of_factor (factor r) w
  simpa only [← rows_eq] using
    p.feasible_image (fun z => accept fun r => Weights.readout (cellRows r) z)

/-- A row is determined by cell masses on all normalized priors exactly when
its coefficients factor through the cell map. Unit point masses test necessity. -/
theorem row_factors_iff_readout_agrees [Fintype Atom] [Fintype Cell] (row : Atom → ℚ) :
    (∃ cellRow : Cell → ℚ, ∀ a, row a = cellRow (p.cellOf a)) ↔
      ∀ w w' : Atom → ℚ, w ∈ Feasible (fun _ => True) → w' ∈ Feasible (fun _ => True) →
        p.aggregate w = p.aggregate w' → Weights.readout row w = Weights.readout row w' := by
  constructor
  · rintro ⟨cellRow, factor⟩ w w' _ _ same
    rw [p.readout_of_factor factor w, p.readout_of_factor factor w', same]
  · intro agrees
    classical
    refine ⟨row ∘ p.representative, fun a => ?_⟩
    have same : p.aggregate (Weights.point a) =
        p.aggregate (Weights.point (p.representative (p.cellOf a))) := by
      rw [p.aggregate_point, p.aggregate_point, p.cellOf_representative]
    simpa only [Weights.readout_point, Function.comp_apply] using
      agrees _ _ (point_mem_feasible _) (point_mem_feasible _) same

end Partition

namespace SplitCell

def oneCell : Partition Bool Unit where
  cellOf _ := ()
  representative _ := false
  cellOf_representative c := by cases c; rfl

/-- The declared query uses a full report and an empty hit event. -/
def currentQueries {Index : Type*} [Fintype Index] (w : Index → ℚ) : ℚ × ℚ :=
  (Weights.readout (fun _ => 1) w, Weights.readout (fun _ => 0) w)

theorem current_queries_preserved (w : Bool → ℚ) :
    currentQueries (oneCell.aggregate w) = currentQueries w := by
  simp only [currentQueries, oneCell.readout_aggregate, Function.comp_def]

/-- A later request keeps the full report and detects only the true atom. -/
def laterDetector (a : Bool) : ℚ := if a then 1 else 0

theorem later_detector_splits_cell :
    let w₀ := Weights.point false
    let w₁ := Weights.point true
    w₀ ∈ Feasible (fun _ => True) ∧ w₁ ∈ Feasible (fun _ => True) ∧
    oneCell.aggregate w₀ = (fun _ => 1) ∧ oneCell.aggregate w₁ = (fun _ => 1) ∧
    currentQueries w₀ = (1, 0) ∧ currentQueries w₁ = (1, 0) ∧
    Weights.readout laterDetector w₁ - Weights.readout laterDetector w₀ = 1 := by
  dsimp only
  have point_mass (a : Bool) : oneCell.aggregate (Weights.point a) = fun _ => 1 := by
    rw [oneCell.aggregate_point]
    funext c
    cases c
    simp [oneCell, Weights.point]
  refine ⟨point_mem_feasible false, point_mem_feasible true,
    point_mass false, point_mass true, ?_, ?_, ?_⟩
  · simp only [currentQueries, Weights.readout_point]
  · simp only [currentQueries, Weights.readout_point]
  · rw [Weights.readout_point, Weights.readout_point]
    norm_num [laterDetector]

end SplitCell

end Navier.SharedPriorEndpoint.Projection
