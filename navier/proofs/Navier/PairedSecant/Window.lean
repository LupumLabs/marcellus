import Navier.PairedSecant.FluxSecant
import Navier.PairedSecant.Transport

/-! Assemble a frozen shared-flux window on the nodes of a registered mesh. -/

namespace Navier.PairedSecant.Window

open FluxSecant Transport Matrix

noncomputable section

structure InteriorFace (ι : Type*) where
  geometry : Face
  left : ι
  right : ι

variable {ι : Type*}

def InteriorFace.stencil (face : InteriorFace ι) (nodes : ι → ℝ) (center : ι) : Stencil :=
  ⟨nodes face.left, nodes center, nodes face.right⟩

/-- A missing interior face denotes an endpoint with zero flux. -/
def onInterior (mesh : ι → Option (InteriorFace ι)) (value : ι → InteriorFace ι → ℝ) : ι → ℝ :=
  fun i => (mesh i).elim 0 (value i)

def idealFluxes (mesh : ι → Option (InteriorFace ι)) (nonlinearity : ℝ) (nodes : ι → ℝ) : ι → ℝ :=
  onInterior mesh fun i face => flux face.geometry nonlinearity (face.stencil nodes i)

def roundedFluxes (mesh : ι → Option (InteriorFace ι)) (nonlinearity quantum : ℝ)
    (nodes residual : ι → ℝ) : ι → ℝ :=
  fun i => idealFluxes mesh nonlinearity nodes i + quantum * onInterior mesh (fun i _ => residual i) i

def update (nodes faceFluxes : ι → ℝ) (elapsed : ℝ) : ι → ℝ :=
  fun i => nodes i - elapsed * faceFluxes i

def normalized (h : ℝ) (rounded ideal : ι → ℝ) : ι → ℝ := fun i => (rounded i - ideal i) / h

variable [DecidableEq ι]

private def coefficient (node : ι) (weight : ℝ) (input : ι) : ℝ :=
  if input = node then weight else 0

private theorem coefficient_nonneg (node input : ι) {weight : ℝ} (nonneg : 0 ≤ weight) :
    0 ≤ coefficient node weight input := by
  unfold coefficient
  split_ifs <;> positivity

def secantMatrix (mesh : ι → Option (InteriorFace ι)) (nonlinearity elapsed : ℝ)
    (rounded ideal : ι → ℝ) : Matrix ι ι ℝ := fun i j =>
  match mesh i with
  | none => coefficient i 1 j
  | some face =>
    let r := face.stencil rounded i
    let z := face.stencil ideal i
    let left := leftWeight face.geometry nonlinearity elapsed r z
    let right := rightWeight face.geometry nonlinearity elapsed r z
    coefficient face.left left j + coefficient i (1 - left - right) j + coefficient face.right right j

def evolution (mesh : ι → Option (InteriorFace ι)) (nonlinearity elapsed : ℝ)
    (rounded ideal residual : ι → ℝ) : Stage ι :=
  .evolution (secantMatrix mesh nonlinearity elapsed rounded ideal) elapsed
    (onInterior mesh fun i _ => residual i)

variable [Fintype ι]

private theorem sum_coefficient (node : ι) (weight : ℝ) : ∑ j, coefficient node weight j = weight := by
  simp [coefficient]

private theorem sum_coefficient_mul (node : ι) (weight : ℝ) (values : ι → ℝ) :
    ∑ j, coefficient node weight j * values j = weight * values node := by
  simp [coefficient, ite_mul]

theorem secantMatrix_stochastic (mesh : ι → Option (InteriorFace ι)) {nonlinearity elapsed h : ℝ}
    {rounded ideal : ι → ℝ} (nonlinearity_nonneg : 0 ≤ nonlinearity) (nonlinearity_le : nonlinearity ≤ 1 / 20)
    (elapsed_nonneg : 0 ≤ elapsed) (elapsed_le : elapsed ≤ h)
    (admitted : ∀ i face, mesh i = some face →
      2 * h / 3 ≤ face.geometry.leftWidth ∧ 2 * h / 3 ≤ face.geometry.rightWidth ∧
        InTube face.geometry (face.stencil rounded i) ∧ InTube face.geometry (face.stencil ideal i)) :
    RowStochastic (secantMatrix mesh nonlinearity elapsed rounded ideal) := by
  constructor
  · intro i j
    cases found : mesh i with
    | none => simpa only [secantMatrix, found] using coefficient_nonneg i j (by norm_num : (0 : ℝ) ≤ 1)
    | some face =>
      obtain ⟨left_width, right_width, rounded_tube, ideal_tube⟩ := admitted i face found
      obtain ⟨left_nonneg, right_nonneg, center_nonneg⟩ := weights_nonneg face.geometry
        nonlinearity_nonneg nonlinearity_le elapsed_nonneg elapsed_le left_width right_width rounded_tube ideal_tube
      simp only [secantMatrix, found]
      exact add_nonneg (add_nonneg (coefficient_nonneg _ _ left_nonneg)
        (coefficient_nonneg _ _ center_nonneg)) (coefficient_nonneg _ _ right_nonneg)
  · intro i
    cases found : mesh i with
    | none => simp [secantMatrix, found, sum_coefficient]
    | some face =>
      simp only [secantMatrix, found, Finset.sum_add_distrib, sum_coefficient]
      ring

/-- Evaluate the frozen comparison on the same registered face stencil. -/
theorem secantMatrix_action (mesh : ι → Option (InteriorFace ι)) (nonlinearity elapsed : ℝ)
    (rounded ideal v : ι → ℝ) (i : ι) :
    (secantMatrix mesh nonlinearity elapsed rounded ideal *ᵥ v) i =
      match mesh i with
      | none => v i
      | some face => rowValue
        (leftWeight face.geometry nonlinearity elapsed (face.stencil rounded i) (face.stencil ideal i))
        (rightWeight face.geometry nonlinearity elapsed (face.stencil rounded i) (face.stencil ideal i))
        (face.stencil v i) := by
  unfold Matrix.mulVec dotProduct
  cases found : mesh i with
  | none => simp [secantMatrix, found, sum_coefficient_mul]
  | some face =>
    simp [secantMatrix, found, add_mul, Finset.sum_add_distrib, sum_coefficient_mul,
      rowValue, InteriorFace.stencil]

/-- Advance both incoming states using their own flux arrays on the same mesh. -/
theorem evolution_advance (mesh : ι → Option (InteriorFace ι)) (nonlinearity quantum elapsed : ℝ)
    {h : ℝ} (h_ne : h ≠ 0) (rounded ideal residual : ι → ℝ) :
    (evolution mesh nonlinearity elapsed rounded ideal residual).advance (quantum / h)
      (normalized h rounded ideal) =
      normalized h (update rounded (roundedFluxes mesh nonlinearity quantum rounded residual) elapsed)
        (update ideal (idealFluxes mesh nonlinearity ideal) elapsed) := by
  funext i
  simp only [evolution, Stage.advance, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, secantMatrix_action]
  cases found : mesh i with
  | none => simp [normalized, update, roundedFluxes, idealFluxes, onInterior, found]
  | some face =>
    simpa only [normalized, update, roundedFluxes, idealFluxes, onInterior, found, Option.elim_some,
      InteriorFace.stencil, normalizedDifference] using
      (normalized_step_with_residual face.geometry nonlinearity elapsed h_ne
        (face.stencil rounded i) (face.stencil ideal i) quantum (residual i)).symm

omit [DecidableEq ι] in
/-- A paired query inside a frozen window is a convex combination of its two
trace observations on that window's mesh. -/
theorem abs_paired_partial_le (terminal rounded ideal roundedFlux idealFlux : ι → ℝ)
    (h fullDuration : ℝ) {fraction bound : ℝ} (fraction_nonneg : 0 ≤ fraction)
    (fraction_le : fraction ≤ 1) (left : |terminal ⬝ᵥ normalized h rounded ideal| ≤ bound)
    (right : |terminal ⬝ᵥ normalized h (update rounded roundedFlux fullDuration)
      (update ideal idealFlux fullDuration)| ≤ bound) :
    |terminal ⬝ᵥ normalized h (update rounded roundedFlux (fraction * fullDuration))
      (update ideal idealFlux (fraction * fullDuration))| ≤ bound := by
  have affine : normalized h (update rounded roundedFlux (fraction * fullDuration))
      (update ideal idealFlux (fraction * fullDuration)) =
        (1 - fraction) • normalized h rounded ideal +
          fraction • normalized h (update rounded roundedFlux fullDuration)
            (update ideal idealFlux fullDuration) := by
    funext i
    simp only [normalized, update, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [div_eq_mul_inv]
    ring
  rw [affine, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr fraction_le), abs_of_nonneg fraction_nonneg]
  calc
    _ ≤ (1 - fraction) * bound + fraction * bound :=
      add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr fraction_le))
        (mul_le_mul_of_nonneg_left right fraction_nonneg)
    _ = bound := by ring

end

end Navier.PairedSecant.Window

/-- info: 'Navier.PairedSecant.Window.evolution_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.Window.evolution_advance
