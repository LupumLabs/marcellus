import Max.Whitney.ConvexGradientInterpolation
import Mathlib.Data.Fin.VecNotation

/-! # Three-site and duplicate-drive controls for convex interpolation

The fixtures use the original ordered pairs, boxes and rational witnesses used in the interpolation certificate.
The strict example requires one shared correction for two cycles. The boundary
example admits a shared table with zero weighted objective.
-/

namespace Max.ConvexGradientInterpolation.Controls

set_option autoImplicit false

/-- Three collinear drives, a free middle horizontal gradient, and fixed remaining entries. -/
def threeSites (right middleY : ℚ) : Input 3 2 ℚ where
  L := 1
  x := ![![0, 0], ![1, 0], ![2, 0]]
  lo := ![![0, 0], ![0, middleY], ![right, 0]]
  hi := ![![0, 0], ![3 / 2, middleY], ![right, 0]]

def gradients (right middleY s : ℚ) : Table 3 2 ℚ :=
  ![![0, 0], ![s, middleY], ![right, 0]]

/-- One half of the two-cycle on each adjacent pair. -/
def mixture : Weights 3 ℚ := ![![0, 1/2, 0], ![1/2, 0, 1/2], ![0, 1/2, 0]]

def strictInput := threeSites (3 / 2) (9 / 20)
def strictGradients := gradients (3 / 2) (9 / 20) (3 / 4)

theorem mixture_witness :
    strictInput.checkReject mixture strictGradients (3 / 200) = true ∧
    strictInput.objective mixture strictGradients = 3 / 200 := by decide +kernel

/-- The minimum over the entire real box is attained at the supplied rational table. -/
theorem mixture_minimum :
    strictInput.toReal.InBox (realTable strictGradients) ∧
    strictInput.toReal.objective (realTable mixture) (realTable strictGradients) = 3 / 200 ∧
    ∀ g, strictInput.toReal.InBox g → 3 / 200 ≤ strictInput.toReal.objective (realTable mixture) g := by
  obtain ⟨atCandidate, minimal⟩ := strictInput.checkReject_minimum mixture_witness.1
  have value : (strictInput.objective mixture strictGradients : ℝ) = 3 / 200 := by
    rw [mixture_witness.2]
    norm_num
  exact ⟨atCandidate, (strictInput.objective_toReal mixture strictGradients).trans value,
    fun g hg => value ▸ minimal g hg⟩

/-- This input is excluded even though the same witness with a zero claimed margin is invalid. -/
theorem mixture_excluded :
    ¬ strictInput.toReal.Feasible ∧ strictInput.checkReject mixture strictGradients 0 = false :=
  ⟨strictInput.checkReject_sound mixture_witness.1, by decide +kernel⟩

inductive Cycle
  | ab | bc | ac | abc | acb

def Cycle.edges : Cycle → List (Fin 3 × Fin 3)
  | .ab => [(0, 1), (1, 0)]
  | .bc => [(1, 2), (2, 1)]
  | .ac => [(0, 2), (2, 0)]
  | .abc => [(0, 1), (1, 2), (2, 0)]
  | .acb => [(0, 2), (2, 1), (1, 0)]

def Cycle.weight {K : Type*} [AddMonoid K] (C : Cycle) (w : Weights 3 K) : K :=
  (C.edges.map fun e => w e.1 e.2).sum

/-- Middle horizontal gradient and exact weight for each individual cycle. -/
def Cycle.counterexample : Cycle → ℚ × ℚ
  | .ab => (1/2, -19/400)
  | .bc => (1, -19/400)
  | .ac => (3/4, -3/4)
  | .abc => (1/4, -61/100)
  | .acb => (5/4, -61/100)

theorem single_cycle_witnesses (C : Cycle) :
    let g := gradients (3 / 2) (9 / 20) C.counterexample.1
    strictInput.InBox g ∧ C.weight (strictInput.edge g) = C.counterexample.2 ∧ C.counterexample.2 < 0 := by
  cases C <;> unfold Input.InBox <;> decide +kernel

/-- Every listed cycle separately takes a strictly negative value in the same real box. -/
theorem single_cycle_fails (C : Cycle) :
    ∃ g, strictInput.toReal.InBox g ∧ C.weight (strictInput.toReal.edge g) < 0 := by
  let g := gradients (3 / 2) (9 / 20) C.counterexample.1
  obtain ⟨box, value, negative⟩ := single_cycle_witnesses C
  have castWeight : C.weight (strictInput.toReal.edge (realTable g)) =
      (C.weight (K := ℚ) (strictInput.edge g) : ℝ) := by cases C <;> simp [Cycle.weight, Cycle.edges]
  refine ⟨realTable g, (strictInput.inBox_toReal g).mpr box, ?_⟩
  rw [castWeight]
  exact_mod_cast value.trans_lt negative

/-- Opposite orientations and cyclic rotations exhaust all two- and three-site simple cycles. -/
private theorem oriented_cycles :
    (∀ i j : Fin 3, i ≠ j → ∃ C : Cycle, ∀ w : Weights 3 ℝ, w i j + w j i = C.weight w) ∧
    (∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ∃ C : Cycle, ∀ w : Weights 3 ℝ,
      w i j + w j k + w k i = C.weight w) := by
  let named : Fin 5 → Cycle := ![.ab, .bc, .ac, .abc, .acb]
  have pairs : ∀ i j : Fin 3, i ≠ j → ∃ r : Fin 5,
      [(i, j), (j, i)].Perm (named r).edges := by decide +kernel
  have triples : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ∃ r : Fin 5,
      [(i, j), (j, k), (k, i)].Perm (named r).edges := by decide +kernel
  constructor
  · intro i j d
    obtain ⟨r, perm⟩ := pairs i j d
    exact ⟨named r, fun w => by simpa [Cycle.weight] using (perm.map (fun e => w e.1 e.2)).sum_eq⟩
  · intro i j k d₁ d₂ d₃
    obtain ⟨r, perm⟩ := triples i j k d₁ d₂ d₃
    exact ⟨named r, fun w => by simpa [Cycle.weight, add_assoc] using (perm.map (fun e => w e.1 e.2)).sum_eq⟩

/-- Each directed simple cycle admits its own correction although the balanced mixture rejects. -/
theorem all_simple_cycles_fail :
    (∀ i j : Fin 3, i ≠ j → ∃ g, strictInput.toReal.InBox g ∧
      strictInput.toReal.edge g i j + strictInput.toReal.edge g j i < 0) ∧
    (∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ∃ g, strictInput.toReal.InBox g ∧
      strictInput.toReal.edge g i j + strictInput.toReal.edge g j k + strictInput.toReal.edge g k i < 0) := by
  constructor
  · intro i j d
    obtain ⟨C, read⟩ := oriented_cycles.1 i j d
    obtain ⟨g, box, negative⟩ := single_cycle_fails C
    exact ⟨g, box, (read (strictInput.toReal.edge g)).trans_lt negative⟩
  · intro i j k d₁ d₂ d₃
    obtain ⟨C, read⟩ := oriented_cycles.2 i j k d₁ d₂ d₃
    obtain ⟨g, box, negative⟩ := single_cycle_fails C
    exact ⟨g, box, (read (strictInput.toReal.edge g)).trans_lt negative⟩

def boundaryInput := threeSites (8 / 5) (2 / 5)
def boundaryGradients := gradients (8 / 5) (2 / 5) (4 / 5)
def boundaryHeights : Fin 3 → ℚ := ![0, 2/5, 8/5]

theorem equality_witness :
    boundaryInput.checkAccept boundaryGradients boundaryHeights = true ∧
    boundaryInput.objective mixture boundaryGradients = 0 := by decide +kernel

/-- The common boundary table meets every ordered-pair inequality, so no strict
rejection witness for this input can succeed. -/
theorem equality_accepted :
    boundaryInput.toReal.Feasible ∧ ∀ A m γ, boundaryInput.checkReject A m γ = false := by
  have feasible := boundaryInput.checkAccept_sound equality_witness.1
  refine ⟨feasible, fun A m γ => ?_⟩
  cases h : boundaryInput.checkReject A m γ with
  | false => rfl
  | true => exact False.elim (boundaryInput.checkReject_sound h feasible)

theorem equality_minimum :
    boundaryInput.toReal.objective (realTable mixture) (realTable boundaryGradients) = 0 ∧
    ∀ g, boundaryInput.toReal.InBox g → 0 ≤ boundaryInput.toReal.objective (realTable mixture) g := by
  have value : boundaryInput.toReal.objective (realTable mixture) (realTable boundaryGradients) = 0 := by
    rw [Input.objective_toReal, equality_witness.2, Rat.cast_zero]
  have signsQ : boundaryInput.BoxSigns mixture boundaryGradients := by unfold Input.BoxSigns; decide +kernel
  have signs := (boundaryInput.boxSigns_toReal mixture boundaryGradients).mpr signsQ
  have Lpos : 0 < boundaryInput.toReal.L := by norm_num [boundaryInput, threeSites, Input.toReal]
  have nonnegQ : ∀ i j, 0 ≤ mixture i j := by decide +kernel
  have nonneg (i j : Fin 3) : 0 ≤ realTable mixture i j := by
    change 0 ≤ (mixture i j : ℝ)
    exact_mod_cast nonnegQ i j
  refine ⟨value, fun g hg => ?_⟩
  linarith [boundaryInput.toReal.box_lower_bound Lpos signs hg,
    boundaryInput.toReal.residual_nonneg Lpos nonneg (g - realTable boundaryGradients)]

/-- Moving the middle vertical gradient one sixteenth to either side of two fifths
gives an exact positive rejection margin on one side and an accepted table on the other. -/
theorem near_equality :
    (threeSites (8 / 5) (37 / 80)).objective mixture (gradients (8 / 5) (37 / 80) (4 / 5)) = 69 / 1280 ∧
    ¬ (threeSites (8 / 5) (37 / 80)).toReal.Feasible ∧ (threeSites (8 / 5) (27 / 80)).toReal.Feasible := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · apply Input.checkReject_sound (A := mixture) (m := gradients (8/5) (37/80) (4/5)) (γ := 69/1280)
    decide +kernel
  · apply Input.checkAccept_sound (g := gradients (8/5) (27/80) (4/5)) (h := boundaryHeights)
    decide +kernel

def duplicateInput : Input 2 2 ℚ where
  L := 1
  x := ![![0, 0], ![0, 0]]
  lo := ![![0, 0], ![3/2, 0]]
  hi := ![![1, 0], ![2, 0]]

theorem duplicate_original_labels :
    duplicateInput.checkDuplicateConflict 1 0 0 = true ∧
    duplicateInput.checkDuplicateConflict 0 1 0 = false ∧ ¬ duplicateInput.toReal.Feasible := by
  have checked : duplicateInput.checkDuplicateConflict 1 0 0 = true := by decide +kernel
  exact ⟨checked, by decide +kernel, duplicateInput.checkDuplicateConflict_sound checked⟩

end Max.ConvexGradientInterpolation.Controls
